import Mathlib
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.UnitNonemptyEven

/-
Critical-density popular sums for two sets of primes.

Let alpha + beta = 1 and let A, B be sets of primes with relative lower densities at least alpha
and beta in every reduced residue class.  For every eta > 0 there is c > 0, depending only on
alpha, beta and eta, such that for all large M at most eta M even n in [M/2, M] have fewer than
c M / (log M)^2 representations n = p + q with p in A and q in B.

Plan of the proof.

Part A (model theorem, Mathlib only).  Let u, v be sequences with values in [0, 1], let E be a set
of N/k targets t in [N/4, N) with small convolution sum_{i <= t} u_i v_{t-i} <= eps, and suppose
that at each t in E the initial sums of u and v are at least alpha (t+1) - eps and beta (t+1) - eps
and that u has at least its share (alpha (t+1) - eps)/d in every class modulo d = k!.  Then
N min(alpha, beta) <= 164 d eps.  The argument: x + y - 1 <= x y on [0, 1] makes v the reflected
complement of u in the l1 sense at every target, so the difference of two targets is an
approximate period of u; by the pigeonhole principle every y <= N/(4k) has a multiple c y with
c <= k among these differences, hence every multiple of d = k! is an approximate period; the
number of pairs of indices in one class modulo d with different values is then small, while the
class densities and the zero-one structure of u force it to be large.

Part B (dense model on Z/N).  For a function below a majorant with small Fourier coefficients
and with the restriction estimate, smoothing twice by a kernel carried by a Bohr set of the large
spectrum gives a function with values in [0, 1 + small] whose Fourier transform is uniformly close
to the original one; two such models have nearly the same convolution in mean square.  The Bohr
set is produced by the pigeonhole principle applied to the boxes of the values of the characters.

Part C (test functions).  Normalised convolutions of indicators of two arithmetic progressions
have an absolutely summable Fourier transform (Cauchy-Schwarz and Parseval), so initial sums over
a residue class pass from a function to its dense model with a small loss.

Part D (primes).  The verified modules give, for the logarithmically weighted indicator of the
primes of A in a class a mod d: the majorant with Fourier decay, the restriction estimate, and
lower bounds for all initial sums, also inside residue classes of the index (these are classes of
the primes to a larger modulus, where the density hypothesis applies again).  A target with few
representations has small convolution of the two prime models, hence of the dense models; the
model theorem bounds the number of such targets in each pair of classes, and every even residue
is a sum of two reduced residues.

Verified community modules used:
* Conjectures.Goldbach.PrimeLocalCompatibleColors (dense_weight_lower, sieveBeta_extension_lp,
  nu_fourier_decay, and through it Conjectures.Goldbach.PolynomialFourierTransference: the
  Fourier formalism E, F, P, conv, corr, inversion, parseF, momentProduct);
* Conjectures.Goldbach.UnitNonemptyEven.
No further hypothesis is used: the result is unconditional.
-/

namespace CriticalPair

open Finset

/-! ## Part A. The model theorem (adaptive periods) -/

theorem abs_le_two_mul_sub {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x + y - 1| ≤ 2 * (x * y) - (x + y - 1) := by
  have h1 : x + y - 1 ≤ x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]
  have h2 : 0 ≤ x * y := mul_nonneg hx0 hy0
  rw [abs_le]
  constructor <;> linarith

theorem sum_shift_le (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (h n m : ℕ) (hnm : n + h ≤ m) :
    ∑ i ∈ range n, g (i + h) ≤ ∑ j ∈ range m, g j := by
  have h1 : ∑ i ∈ range n, g (i + h) = ∑ j ∈ Ico h (h + n), g j := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  · intro j _ _
    exact hg j

theorem sum_reflect (v : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ range (t + 1), v (t - i) = ∑ i ∈ range (t + 1), v i := by
  have h := Finset.sum_range_reflect v (t + 1)
  simpa using h

/-- Step 1: at a target of low convolution the two models are complementary in the l1 sense. -/
theorem l1_complement (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (α β ε : ℝ) (hαβ : α + β = 1) (t : ℕ)
    (hpu : α * ((t : ℝ) + 1) - ε ≤ ∑ i ∈ range (t + 1), u i)
    (hpv : β * ((t : ℝ) + 1) - ε ≤ ∑ i ∈ range (t + 1), v i)
    (hconv : ∑ i ∈ range (t + 1), u i * v (t - i) ≤ ε) :
    ∑ i ∈ range (t + 1), |u i + v (t - i) - 1| ≤ 4 * ε := by
  have hrefl := sum_reflect v t
  have h3 : α * ((t : ℝ) + 1) + β * ((t : ℝ) + 1) = (t : ℝ) + 1 := by
    rw [← add_mul, hαβ, one_mul]
  have hsplit : ∑ i ∈ range (t + 1), (2 * (u i * v (t - i)) - (u i + v (t - i) - 1)) =
      2 * ∑ i ∈ range (t + 1), u i * v (t - i) - ∑ i ∈ range (t + 1), u i
          - ∑ i ∈ range (t + 1), v (t - i) + ((t : ℝ) + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  calc ∑ i ∈ range (t + 1), |u i + v (t - i) - 1|
      ≤ ∑ i ∈ range (t + 1), (2 * (u i * v (t - i)) - (u i + v (t - i) - 1)) :=
        Finset.sum_le_sum fun i _ => abs_le_two_mul_sub (hu i).1 (hu i).2 (hv _).1 (hv _).2
    _ = 2 * ∑ i ∈ range (t + 1), u i * v (t - i) - ∑ i ∈ range (t + 1), u i
          - ∑ i ∈ range (t + 1), v (t - i) + ((t : ℝ) + 1) := hsplit
    _ ≤ 4 * ε := by
        rw [hrefl]
        linarith

/-- The initial-segment sum of the first model is pinned from above at a target of low convolution. -/
theorem prefix_upper (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (α β ε : ℝ) (hαβ : α + β = 1) (t : ℕ)
    (hpv : β * ((t : ℝ) + 1) - ε ≤ ∑ i ∈ range (t + 1), v i)
    (hconv : ∑ i ∈ range (t + 1), u i * v (t - i) ≤ ε) :
    ∑ i ∈ range (t + 1), u i ≤ α * ((t : ℝ) + 1) + 2 * ε := by
  have hrefl := sum_reflect v t
  have h3 : α * ((t : ℝ) + 1) + β * ((t : ℝ) + 1) = (t : ℝ) + 1 := by
    rw [← add_mul, hαβ, one_mul]
  have hpt : ∑ i ∈ range (t + 1), (u i + v (t - i) - 1) ≤ ∑ i ∈ range (t + 1), u i * v (t - i) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hu i).2) (sub_nonneg.mpr (hv (t - i)).2)]
  have hsplit : ∑ i ∈ range (t + 1), (u i + v (t - i) - 1) =
      ∑ i ∈ range (t + 1), u i + ∑ i ∈ range (t + 1), v (t - i) - ((t : ℝ) + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hsplit, hrefl] at hpt
  linarith

/-- Step 2: the first model is nearly zero-one valued. -/
theorem zero_one_defect (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (ε : ℝ) (t : ℕ)
    (h4 : ∑ i ∈ range (t + 1), |u i + v (t - i) - 1| ≤ 4 * ε)
    (hconv : ∑ i ∈ range (t + 1), u i * v (t - i) ≤ ε) :
    ∑ i ∈ range (t + 1), u i * (1 - u i) ≤ 5 * ε := by
  have hpt : ∑ i ∈ range (t + 1), u i * (1 - u i) ≤
      ∑ i ∈ range (t + 1), (u i * v (t - i) + |u i + v (t - i) - 1|) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨h0, h1⟩ := hu i
    have ha := neg_abs_le (u i + v (t - i) - 1)
    have hb := abs_nonneg (u i + v (t - i) - 1)
    have h5 : 0 ≤ u i * (|u i + v (t - i) - 1| + (u i + v (t - i) - 1)) :=
      mul_nonneg h0 (by linarith)
    have h6 : 0 ≤ (1 - u i) * |u i + v (t - i) - 1| := mul_nonneg (by linarith) hb
    nlinarith
  rw [Finset.sum_add_distrib] at hpt
  linarith

/-- The variation of `u` under the shift `h`, over all pairs inside `[0, T]`. -/
noncomputable def V (u : ℕ → ℝ) (h T : ℕ) : ℝ := ∑ i ∈ range (T + 1 - h), |u (i + h) - u i|

theorem V_nonneg (u : ℕ → ℝ) (h T : ℕ) : 0 ≤ V u h T :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Step 4: multiples of a period are periods. -/
theorem V_mul_le (u : ℕ → ℝ) (h T : ℕ) : ∀ m : ℕ, V u (m * h) T ≤ m * V u h T := by
  intro m
  induction m with
  | zero =>
    unfold V
    simp
  | succ m ih =>
    have hsplit : V u ((m + 1) * h) T ≤
        ∑ i ∈ range (T + 1 - (m + 1) * h), (|u (i + m * h + h) - u (i + m * h)| +
          |u (i + m * h) - u i|) := by
      unfold V
      apply Finset.sum_le_sum
      intro i _
      have e : i + (m + 1) * h = i + m * h + h := by ring
      rw [e]
      have := abs_sub_le (u (i + m * h + h)) (u (i + m * h)) (u i)
      linarith
    rw [Finset.sum_add_distrib] at hsplit
    have h1 : ∑ i ∈ range (T + 1 - (m + 1) * h), |u (i + m * h + h) - u (i + m * h)| ≤ V u h T := by
      by_cases hc : (m + 1) * h ≤ T + 1
      · have := sum_shift_le (fun j => |u (j + h) - u j|) (fun j => abs_nonneg _) (m * h)
          (T + 1 - (m + 1) * h) (T + 1 - h) (by
            have e : (m + 1) * h = m * h + h := by ring
            omega)
        exact this
      · have e : T + 1 - (m + 1) * h = 0 := by omega
        rw [e, Finset.range_zero, Finset.sum_empty]
        exact V_nonneg u h T
    have h2 : ∑ i ∈ range (T + 1 - (m + 1) * h), |u (i + m * h) - u i| ≤ V u (m * h) T := by
      unfold V
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        have e : (m + 1) * h = m * h + h := by ring
        omega
      · intro i _ _
        exact abs_nonneg _
    push_cast
    linarith

/-- Step 3: the difference of two targets of low convolution is a period. -/
theorem V_pair_le (u v : ℕ → ℝ) (ε : ℝ) (t' t'' T : ℕ) (hT : T ≤ t') (h12 : t' < t'')
    (h4' : ∑ i ∈ range (t' + 1), |u i + v (t' - i) - 1| ≤ 4 * ε)
    (h4'' : ∑ i ∈ range (t'' + 1), |u i + v (t'' - i) - 1| ≤ 4 * ε) :
    V u (t'' - t') T ≤ 8 * ε := by
  have hsub : V u (t'' - t') T ≤ ∑ i ∈ range (t' + 1), |u (i + (t'' - t')) - u i| := by
    unfold V
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact abs_nonneg _
  have hpt : ∑ i ∈ range (t' + 1), |u (i + (t'' - t')) - u i| ≤
      ∑ i ∈ range (t' + 1), (|u (i + (t'' - t')) + v (t'' - (i + (t'' - t'))) - 1| +
        |u i + v (t' - i) - 1|) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have e : t'' - (i + (t'' - t')) = t' - i := by omega
    rw [e]
    have h := abs_sub_le (u (i + (t'' - t')) + v (t' - i) - 1) 0 (u i + v (t' - i) - 1)
    have e2 : u (i + (t'' - t')) + v (t' - i) - 1 - (u i + v (t' - i) - 1) =
        u (i + (t'' - t')) - u i := by ring
    rw [e2, sub_zero, zero_sub, abs_neg] at h
    exact h
  rw [Finset.sum_add_distrib] at hpt
  have hshift := sum_shift_le (fun j => |u j + v (t'' - j) - 1|) (fun j => abs_nonneg _) (t'' - t')
    (t' + 1) (t'' + 1) (by omega)
  linarith

/-- Step 5: a dense set of targets has a difference among the first `k` multiples of any small `y`. -/
theorem exists_small_multiple_diff (E : Finset ℕ) (L N k y : ℕ) (hE : E ⊆ Ico L N)
    (hcard : N ≤ k * E.card) (hEne : E.Nonempty) (hy : 0 < y) (hky : k * y ≤ L) :
    ∃ c, 1 ≤ c ∧ c ≤ k ∧ ∃ t' ∈ E, ∃ t'' ∈ E, t' < t'' ∧ t'' - t' = c * y := by
  classical
  have hmaps : ∀ p ∈ E ×ˢ range (k + 1), p.1 + p.2 * y ∈ Ico L (N + k * y) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range] at hp
    have h1 := Finset.mem_Ico.mp (hE hp.1)
    rw [Finset.mem_Ico]
    have h2 : p.2 * y ≤ k * y := Nat.mul_le_mul_right y (by omega)
    omega
  have hlt : (Ico L (N + k * y)).card < (E ×ˢ range (k + 1)).card := by
    rw [Nat.card_Ico, Finset.card_product, Finset.card_range]
    have h1 : 0 < E.card := Finset.card_pos.mpr hEne
    have h2 : E.card * (k + 1) = k * E.card + E.card := by ring
    rw [h2]
    omega
  obtain ⟨p, hp, q, hq, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have key : ∀ (e₁ a₁ e₂ a₂ : ℕ), e₁ ∈ E → e₂ ∈ E → a₂ ≤ k → a₁ < a₂ →
      e₁ + a₁ * y = e₂ + a₂ * y →
      ∃ c, 1 ≤ c ∧ c ≤ k ∧ ∃ t' ∈ E, ∃ t'' ∈ E, t' < t'' ∧ t'' - t' = c * y := by
    intro e₁ a₁ e₂ a₂ he₁ he₂ ha₂ hlt' h
    obtain ⟨c, rfl⟩ : ∃ c, a₂ = a₁ + c := ⟨a₂ - a₁, by omega⟩
    have hc : 1 ≤ c := by omega
    rw [Nat.add_mul] at h
    have hcy : 0 < c * y := Nat.mul_pos (by omega) hy
    exact ⟨c, hc, by omega, e₂, he₂, e₁, he₁, by omega, by omega⟩
  rw [Finset.mem_product, Finset.mem_range] at hp hq
  rcases lt_trichotomy p.2 q.2 with h | h | h
  · exact key p.1 p.2 q.1 q.2 hp.1 hq.1 (by omega) h heq
  · exfalso
    apply hne
    have h1 : p.1 = q.1 := by
      rw [h] at heq
      omega
    exact Prod.ext h1 h
  · exact key q.1 q.2 p.1 p.2 hq.1 hp.1 (by omega) h heq.symm

/-- Distance of the values of `u` at two indices of the same class modulo `d`. -/
noncomputable def gd (u : ℕ → ℝ) (d : ℕ) (i j : ℕ) : ℝ := if j % d = i % d then |u j - u i| else 0

theorem gd_symm (u : ℕ → ℝ) (d i j : ℕ) : gd u d i j = gd u d j i := by
  unfold gd
  by_cases h : j % d = i % d
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

theorem gd_diag (u : ℕ → ℝ) (d i : ℕ) : gd u d i i = 0 := by
  unfold gd
  simp

theorem sym_double_sum (g : ℕ → ℕ → ℝ) (hsymm : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0)
    (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, g i j = 2 * ∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, g i j := by
  have h1 : ∀ i ∈ range n, ∑ j ∈ range n, g i j =
      ∑ j ∈ range i, g i j + ∑ j ∈ Ico (i + 1) n, g i j := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_range_add_sum_Ico (fun j => g i j) (show i + 1 ≤ n by omega),
      Finset.sum_range_succ, hdiag, add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ range n, ∑ j ∈ range i, g i j = ∑ j ∈ range n, ∑ i ∈ Ico (j + 1) n, g i j := by
    apply Finset.sum_comm'
    intro i j
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have h3 : ∑ j ∈ range n, ∑ i ∈ Ico (j + 1) n, g i j = ∑ j ∈ range n, ∑ i ∈ Ico (j + 1) n, g j i :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hsymm i j
  rw [h2, h3]
  ring

theorem add_mod_eq_iff_dvd (d i h : ℕ) : ((i + h) % d = i % d) ↔ d ∣ h := by
  constructor
  · intro hh
    have h1 : i + h ≡ i + 0 [MOD d] := by
      rw [add_zero]
      exact hh
    have h2 := Nat.ModEq.add_left_cancel' i h1
    exact (Nat.modEq_zero_iff_dvd).mp h2
  · intro hh
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hh, add_zero, Nat.mod_mod]

theorem one_sided_eq (u : ℕ → ℝ) (d T : ℕ) :
    ∑ i ∈ range (T + 1), ∑ j ∈ Ico (i + 1) (T + 1), gd u d i j =
      ∑ h' ∈ range (T + 1), (if d ∣ h' + 1 then V u (h' + 1) T else 0) := by
  have s1 : ∑ i ∈ range (T + 1), ∑ j ∈ Ico (i + 1) (T + 1), gd u d i j =
      ∑ i ∈ range (T + 1), ∑ h' ∈ range (T - i),
        (if d ∣ h' + 1 then |u (i + (h' + 1)) - u i| else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have e0 : T + 1 - (i + 1) = T - i := by omega
    rw [e0]
    refine Finset.sum_congr rfl fun h' _ => ?_
    have e1 : i + 1 + h' = i + (h' + 1) := by ring
    unfold gd
    rw [e1]
    by_cases hdv : d ∣ h' + 1
    · rw [if_pos hdv, if_pos ((add_mod_eq_iff_dvd d i (h' + 1)).mpr hdv)]
    · rw [if_neg hdv, if_neg (fun hh => hdv ((add_mod_eq_iff_dvd d i (h' + 1)).mp hh))]
  have s2 : ∑ i ∈ range (T + 1), ∑ h' ∈ range (T - i),
        (if d ∣ h' + 1 then |u (i + (h' + 1)) - u i| else 0) =
      ∑ h' ∈ range (T + 1), ∑ i ∈ range (T - h'),
        (if d ∣ h' + 1 then |u (i + (h' + 1)) - u i| else 0) := by
    apply Finset.sum_comm'
    intro i h'
    simp only [Finset.mem_range]
    omega
  rw [s1, s2]
  refine Finset.sum_congr rfl fun h' _ => ?_
  unfold V
  have e2 : T + 1 - (h' + 1) = T - h' := by omega
  rw [e2]
  by_cases hdv : d ∣ h' + 1
  · rw [if_pos hdv]
    exact Finset.sum_congr rfl fun i _ => by rw [if_pos hdv]
  · rw [if_neg hdv]
    exact Finset.sum_eq_zero fun i _ => by rw [if_neg hdv]

theorem one_sided_le (u : ℕ → ℝ) (d T : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hper : ∀ ℓ, 1 ≤ ℓ → ℓ * d ≤ T → V u (ℓ * d) T ≤ B) :
    ∑ h' ∈ range (T + 1), (if d ∣ h' + 1 then V u (h' + 1) T else 0) ≤ (((T + 1) / d : ℕ) : ℝ) * B := by
  rw [← Finset.sum_filter]
  calc ∑ h' ∈ (range (T + 1)).filter (fun h' => d ∣ h' + 1), V u (h' + 1) T
      ≤ ∑ _h' ∈ (range (T + 1)).filter (fun h' => d ∣ h' + 1), B := by
        apply Finset.sum_le_sum
        intro h' hh'
        rw [Finset.mem_filter, Finset.mem_range] at hh'
        obtain ⟨ℓ, hℓ⟩ := hh'.2
        by_cases hT : h' + 1 ≤ T
        · have h1 : 1 ≤ ℓ := by
            rcases Nat.eq_zero_or_pos ℓ with h0 | h0
            · rw [h0, Nat.mul_zero] at hℓ
              omega
            · exact h0
          have h2 : h' + 1 = ℓ * d := by rw [hℓ, Nat.mul_comm]
          rw [h2]
          exact hper ℓ h1 (by omega)
        · have h3 : T + 1 - (h' + 1) = 0 := by omega
          unfold V
          rw [h3, Finset.range_zero, Finset.sum_empty]
          exact hB
    _ = (((T + 1) / d : ℕ) : ℝ) * B := by
        rw [Finset.sum_const, Nat.card_multiples, nsmul_eq_mul]

theorem class_abs_lower (u : ℕ → ℝ) (C : Finset ℕ) (x : ℝ) :
    |(C.card : ℝ) * x - ∑ j ∈ C, u j| ≤ ∑ j ∈ C, |u j - x| := by
  have h : (C.card : ℝ) * x - ∑ j ∈ C, u j = ∑ j ∈ C, (x - u j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => abs_sub_comm _ _

theorem abs_sub_ge (α β x : ℝ) (_hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : min α β - 2 * (x * (1 - x)) ≤ |x - α| := by
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  rcases le_total x α with hx | hx
  · rw [abs_of_nonpos (by linarith)]
    rcases le_total α (1 - α) with hm | hm
    · rw [min_eq_left hm]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx), mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * α)]
    · rw [min_eq_right hm]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * α - 1) (sub_nonneg.mpr h1)]
  · rw [abs_of_nonneg (by linarith)]
    rcases le_total α (1 - α) with hm | hm
    · rw [min_eq_left hm]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1),
        mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * α)]
    · rw [min_eq_right hm]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * α - 1) (sub_nonneg.mpr h1)]

theorem card_class_bounds (n d i : ℕ) (hd : 0 < d) :
    (n : ℝ) / d - 1 ≤ (((range n).filter (fun j => j % d = i % d)).card : ℝ) ∧
    (((range n).filter (fun j => j % d = i % d)).card : ℝ) ≤ (n : ℝ) / d + 1 := by
  have h := Nat.count_modEq_card n hd i
  rw [Nat.count_eq_card_filter_range] at h
  have h' : ((range n).filter (fun j => j % d = i % d)).card =
      n / d + if i % d < n % d then 1 else 0 := by
    rw [← h]
    rfl
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h3 : (n : ℝ) = d * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h4 : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast h2
  have h5 : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : (n : ℝ) / d = ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) / d := by
    rw [h3]
    field_simp
  have h7 : ((n % d : ℕ) : ℝ) / d < 1 := by rw [div_lt_one hd']; exact h4
  have h8 : 0 ≤ ((n % d : ℕ) : ℝ) / d := div_nonneg h5 hd'.le
  rw [h']
  push_cast
  constructor
  · split_ifs <;> linarith
  · split_ifs <;> linarith

/-- The model theorem. -/
theorem model_bound (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) (hε : 1 ≤ ε)
    (k L N : ℕ) (hk : 4 ≤ k) (hLN : N ≤ 4 * L) (hN : 0 < N)
    (E : Finset ℕ) (hE : E ⊆ Ico L N) (hcard : N ≤ k * E.card)
    (hpu : ∀ t ∈ E, α * ((t : ℝ) + 1) - ε ≤ ∑ i ∈ range (t + 1), u i)
    (hpv : ∀ t ∈ E, β * ((t : ℝ) + 1) - ε ≤ ∑ i ∈ range (t + 1), v i)
    (hcls : ∀ t ∈ E, ∀ r < k.factorial,
      (α * ((t : ℝ) + 1) - ε) / (k.factorial : ℝ) ≤
        ∑ i ∈ (range (t + 1)).filter (fun i => i % k.factorial = r), u i)
    (hconv : ∀ t ∈ E, ∑ i ∈ range (t + 1), u i * v (t - i) ≤ ε) :
    (N : ℝ) * min α β ≤ 164 * (k.factorial : ℝ) * ε := by
  classical
  have hEne : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.card_empty, Nat.mul_zero] at hcard
    omega
  obtain ⟨T, hTE, hTmin⟩ : ∃ T ∈ E, ∀ t ∈ E, T ≤ t :=
    ⟨E.min' hEne, Finset.min'_mem E hEne, fun t ht => Finset.min'_le E t ht⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = k.factorial := ⟨_, rfl⟩
  rw [← hd] at hcls ⊢
  have hdpos : 0 < d := by rw [hd]; exact Nat.factorial_pos k
  have hd4 : 4 * k ≤ d := by
    rw [hd]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.factorial_succ]
    have h6 : Nat.factorial 3 ≤ Nat.factorial k' := Nat.factorial_le (by omega)
    have h7 : Nat.factorial 3 = 6 := by decide
    nlinarith
  have hε0 : 0 ≤ ε := by linarith
  have hTL := Finset.mem_Ico.mp (hE hTE)
  have h4 : ∀ t ∈ E, ∑ i ∈ range (t + 1), |u i + v (t - i) - 1| ≤ 4 * ε := fun t ht =>
    l1_complement u v hu hv α β ε hαβ t (hpu t ht) (hpv t ht) (hconv t ht)
  -- every multiple of d is a period
  have hper : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ * d ≤ T → V u (ℓ * d) T ≤ 8 * d * ε := by
    intro ℓ hℓ hℓd
    have h1 : 4 * (k * ℓ) ≤ ℓ * d := by
      calc 4 * (k * ℓ) = (4 * k) * ℓ := by ring
        _ ≤ d * ℓ := Nat.mul_le_mul_right ℓ hd4
        _ = ℓ * d := by ring
    have hkℓ : k * ℓ ≤ L := by omega
    obtain ⟨c, hc1, hck, t', ht', t'', ht'', hlt, hdiff⟩ :=
      exists_small_multiple_diff E L N k ℓ hE hcard hEne (by omega) hkℓ
    have hV : V u (c * ℓ) T ≤ 8 * ε := by
      rw [← hdiff]
      exact V_pair_le u v ε t' t'' T (hTmin t' ht') hlt (h4 t' ht') (h4 t'' ht'')
    obtain ⟨e, he⟩ : c ∣ d := by
      rw [hd]
      exact Nat.dvd_factorial (by omega) hck
    have hmul : ℓ * d = e * (c * ℓ) := by rw [he]; ring
    have hed : (e : ℝ) ≤ d := by
      have : e ≤ d := by
        rw [he]
        exact Nat.le_mul_of_pos_left e (by omega)
      exact_mod_cast this
    rw [hmul]
    calc V u (e * (c * ℓ)) T ≤ e * V u (c * ℓ) T := V_mul_le u (c * ℓ) T e
      _ ≤ e * (8 * ε) := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg e)
      _ ≤ d * (8 * ε) := mul_le_mul_of_nonneg_right hed (by positivity)
      _ = 8 * d * ε := by ring
  -- the quantities at T
  have h4T := h4 T hTE
  have hZ := zero_one_defect u v hu ε T h4T (hconv T hTE)
  have hU := prefix_upper u v hu hv α β ε hαβ T (hpv T hTE) (hconv T hTE)
  have hm0 : 0 < min α β := lt_min hα hβ
  have hm1 : min α β ≤ 1 := by
    have := min_le_left α β
    linarith
  have hα1 : α ≤ 1 := by linarith
  have hD : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (T : ℝ) + 1 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hn]
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  -- upper bound of the double sum
  have hupper : ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), gd u d i j ≤ 16 * n * ε := by
    rw [sym_double_sum (gd u d) (gd_symm u d) (gd_diag u d) (T + 1), one_sided_eq u d T]
    have hle := one_sided_le u d T (8 * d * ε) (by positivity) hper
    have hdiv : (((T + 1) / d : ℕ) : ℝ) * d ≤ n := by
      rw [hn]
      have : (T + 1) / d * d ≤ T + 1 := Nat.div_mul_le_self (T + 1) d
      exact_mod_cast this
    have h9 : (((T + 1) / d : ℕ) : ℝ) * (8 * d * ε) ≤ 8 * n * ε := by
      have : (((T + 1) / d : ℕ) : ℝ) * (8 * d * ε) = ((((T + 1) / d : ℕ) : ℝ) * d) * (8 * ε) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ 8 * ε)]
    linarith
  -- lower bound of the double sum
  have hlower : ∑ i ∈ range (T + 1), (min α β * (n / d - 1) - 2 * (n / d + 1) * (u i * (1 - u i))
      - 4 * ε) ≤ ∑ i ∈ range (T + 1), ∑ j ∈ range (T + 1), gd u d i j := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨C, hC⟩ : ∃ C : Finset ℕ, C = (range (T + 1)).filter (fun j => j % d = i % d) := ⟨_, rfl⟩
    have hsum : ∑ j ∈ range (T + 1), gd u d i j = ∑ j ∈ C, |u j - u i| := by
      rw [hC, Finset.sum_filter]
      rfl
    rw [hsum]
    have hcard' := card_class_bounds (T + 1) d i hdpos
    rw [← hC] at hcard'
    have hcast : ((T + 1 : ℕ) : ℝ) = n := by rw [hn]; push_cast; ring
    rw [hcast] at hcard'
    obtain ⟨hc_lo, hc_hi⟩ := hcard'
    have hS_lo : (α * n - ε) / d ≤ ∑ j ∈ C, u j := by
      rw [hC, hn]
      exact hcls T hTE (i % d) (Nat.mod_lt i hdpos)
    have hS_hi : ∑ j ∈ C, u j ≤ α * n / d + 3 * ε := by
      have hfib : ∑ r ∈ range d, ∑ j ∈ (range (T + 1)).filter (fun j => j % d = r), u j =
          ∑ j ∈ range (T + 1), u j :=
        Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hdpos)) _
      have hmem : i % d ∈ range d := Finset.mem_range.mpr (Nat.mod_lt i hdpos)
      have hsplit := Finset.add_sum_erase (range d)
        (fun r => ∑ j ∈ (range (T + 1)).filter (fun j => j % d = r), u j) hmem
      have hrest : (((range d).erase (i % d)).card : ℝ) * ((α * n - ε) / d) ≤
          ∑ r ∈ (range d).erase (i % d), ∑ j ∈ (range (T + 1)).filter (fun j => j % d = r), u j := by
        have := Finset.card_nsmul_le_sum ((range d).erase (i % d))
          (fun r => ∑ j ∈ (range (T + 1)).filter (fun j => j % d = r), u j) ((α * n - ε) / d)
          (fun r hr => by
            rw [hn]
            exact hcls T hTE r (Finset.mem_range.mp (Finset.mem_of_mem_erase hr)))
        rw [nsmul_eq_mul] at this
        exact this
      rw [Finset.card_erase_of_mem hmem, Finset.card_range, Nat.cast_pred hdpos] at hrest
      have hCeq : ∑ j ∈ C, u j = ∑ j ∈ (range (T + 1)).filter (fun j => j % d = i % d), u j := by
        rw [hC]
      rw [hCeq]
      have hU' : ∑ j ∈ range (T + 1), u j ≤ α * n + 2 * ε := by rw [hn]; exact hU
      have hexp : ((d : ℝ) - 1) * ((α * n - ε) / d) = (α * n - ε) - (α * n - ε) / d := by
        field_simp
      have hεd : 0 ≤ ε / d := div_nonneg hε0 hD.le
      have hdiv2 : (α * n - ε) / d = α * n / d - ε / d := by ring
      linarith
    have habs := class_abs_lower u C (u i)
    obtain ⟨hu0, hu1⟩ := hu i
    have hpt := abs_sub_ge α β (u i) hα hβ hαβ hu0 hu1
    have hz : 0 ≤ u i * (1 - u i) := mul_nonneg hu0 (by linarith)
    -- |card * u i - S| ≥ card * |u i - α| - |S - card * α|
    have htri : (C.card : ℝ) * |u i - α| - |∑ j ∈ C, u j - (C.card : ℝ) * α| ≤
        |(C.card : ℝ) * u i - ∑ j ∈ C, u j| := by
      have e : (C.card : ℝ) * u i - ∑ j ∈ C, u j =
          (C.card : ℝ) * (u i - α) - (∑ j ∈ C, u j - (C.card : ℝ) * α) := by ring
      rw [e]
      have h := abs_sub_abs_le_abs_sub ((C.card : ℝ) * (u i - α)) (∑ j ∈ C, u j - (C.card : ℝ) * α)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg C.card)] at h
      exact h
    have hSabs : |∑ j ∈ C, u j - (C.card : ℝ) * α| ≤ 4 * ε := by
      have hεd : ε / d ≤ ε := div_le_self hε0 hD1
      have hdiv2 : (α * n - ε) / d = α * (n / d) - ε / d := by ring
      have hdiv3 : α * n / d = α * (n / d) := by ring
      have hc1 : α * (n / d) ≤ α * ((C.card : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      have hc2 : α * ((C.card : ℝ) - 1) ≤ α * (n / d) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      rw [abs_le]
      constructor <;> nlinarith
    have hcnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
    have hmain : min α β * (n / d - 1) - 2 * (n / d + 1) * (u i * (1 - u i)) ≤
        (C.card : ℝ) * |u i - α| := by
      have h1 : (C.card : ℝ) * (min α β - 2 * (u i * (1 - u i))) ≤ (C.card : ℝ) * |u i - α| :=
        mul_le_mul_of_nonneg_left hpt hcnn
      have h2 : min α β * (n / d - 1) ≤ min α β * (C.card : ℝ) :=
        mul_le_mul_of_nonneg_left hc_lo hm0.le
      have h3 : (C.card : ℝ) * (u i * (1 - u i)) ≤ (n / d + 1) * (u i * (1 - u i)) :=
        mul_le_mul_of_nonneg_right hc_hi hz
      nlinarith
    linarith
  -- combine
  have hsumlow : ∑ i ∈ range (T + 1), (min α β * (n / d - 1) - 2 * (n / d + 1) * (u i * (1 - u i))
      - 4 * ε) = n * (min α β * (n / d - 1)) - 2 * (n / d + 1) * ∑ i ∈ range (T + 1), u i * (1 - u i)
      - n * (4 * ε) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul]
    have hcast : ((T + 1 : ℕ) : ℝ) = n := by rw [hn]; push_cast; ring
    rw [hcast]
  rw [hsumlow] at hlower
  have hnd : n / d ≤ n := div_le_self (by linarith) hD1
  have hnd0 : 0 ≤ n / d := div_nonneg (by linarith) hD.le
  have h10 : 2 * (n / d + 1) * ∑ i ∈ range (T + 1), u i * (1 - u i) ≤ 2 * (n / d + 1) * (5 * ε) :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  have h11 : n * (min α β * (n / d)) ≤ 41 * n * ε := by
    have e1 : n * (min α β * (n / d - 1)) = n * (min α β * (n / d)) - n * min α β := by ring
    have e2 : n * min α β ≤ n * ε := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : 2 * (n / d + 1) * (5 * ε) ≤ 20 * n * ε := by
      have : n / d + 1 ≤ 2 * n := by linarith
      nlinarith
    linarith
  have h12 : min α β * (n / d) ≤ 41 * ε := by
    have h13 : n * (min α β * (n / d)) ≤ n * (41 * ε) := by linarith
    exact le_of_mul_le_mul_left h13 (by linarith)
  have h14 : min α β * n ≤ 41 * d * ε := by
    have e : min α β * (n / d) = min α β * n / d := by ring
    rw [e, div_le_iff₀ hD] at h12
    linarith
  have h15 : (N : ℝ) ≤ 4 * n := by
    rw [hn]
    have h16 : N ≤ 4 * (T + 1) := by omega
    exact_mod_cast h16
  calc (N : ℝ) * min α β ≤ 4 * n * min α β := mul_le_mul_of_nonneg_right h15 hm0.le
    _ = 4 * (min α β * n) := by ring
    _ ≤ 4 * (41 * d * ε) := by linarith
    _ = 164 * d * ε := by ring

open PolynomialTransfer
open scoped ComplexConjugate BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## Part B. A dense model on the cyclic group -/

theorem ch_add_left (r s x : G N) : ch r x * ch s x = ch (r + s) x := by
  unfold ch
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem ch_add_right (r x y : G N) : ch r (x + y) = ch r x * ch r y := by
  unfold ch
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem C_ch (r : G N) : C (fun x : G N => ch r x) = if r = 0 then 1 else 0 := by
  have h := Fone (N := N) r
  simp only [F, Complex.ofReal_one, one_mul] at h
  exact h

/-- The Fourier transform of a function given by a trigonometric sum. -/
theorem F_of_P (h : G N → ℝ) (a : G N → ℂ) (hh : ∀ x, (h x : ℂ) = P a x) (r : G N) :
    F h r = a (-r) := by
  classical
  unfold F
  have e : (fun x : G N => (h x : ℂ) * ch r x) = fun x => ∑ s, a s * ch (s + r) x := by
    funext x
    rw [hh x]
    unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, ch_add_left]
  rw [e, Csum]
  simp only [Cmul, C_ch]
  rw [Finset.sum_eq_single (-r)]
  · simp
  · intro s _ hs
    have h1 : s + r ≠ 0 := fun h0 => hs (eq_neg_of_add_eq_zero_left h0)
    simp [h1]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

theorem conj_C (φ : G N → ℂ) : conj (C φ) = C (fun x => conj (φ x)) := by
  unfold C
  rw [map_div₀ (starRingEnd ℂ), map_sum (starRingEnd ℂ), Complex.conj_natCast]

theorem F_neg (h : G N → ℝ) (r : G N) : F h (-r) = conj (F h r) := by
  unfold F
  rw [conj_C]
  congr 1
  funext x
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, cconj]

theorem F_corr (b g : G N → ℝ) (r : G N) : F (corr b g) r = conj (F g r) * F b r := by
  rw [F_of_P (corr b g) (coeff b g) (fun x => (CorrP b g x).symm) r]
  unfold coeff
  rw [F_neg, F_neg, Complex.conj_conj]

theorem F_corr_corr (b g : G N → ℝ) (r : G N) :
    F (corr b (corr b g)) r = F g r * (conj (F b r) * F b r) := by
  rw [F_corr, F_corr, map_mul, Complex.conj_conj]
  ring

theorem norm_F_corr_corr (b g : G N → ℝ) (r : G N) :
    ‖F (corr b (corr b g)) r‖ = ‖F g r‖ * ‖F b r‖ ^ 2 := by
  rw [F_corr_corr, norm_mul, norm_mul, Complex.norm_conj]
  ring

theorem F_reflect (g : G N → ℝ) (r : G N) : F (fun z => g (-z)) r = conj (F g r) := by
  unfold F
  rw [conj_C]
  unfold C
  congr 1
  have h1 : ∑ x : G N, ((g (-x) : ℝ) : ℂ) * ch r x = ∑ x : G N, ((g x : ℝ) : ℂ) * ch r (-x) :=
    Fintype.sum_equiv (Equiv.neg (G N)) _ _ (fun x => by simp)
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  show ((g x : ℝ) : ℂ) * ch r (-x) = (starRingEnd ℂ) (((g x : ℝ) : ℂ) * ch r x)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, cflip]

theorem conv_eq_corr (f g : G N → ℝ) : conv f g = corr f (fun z => g (-z)) := by
  funext n
  unfold conv corr
  congr 1
  funext x
  show f x * g (n - x) = f x * g (-(x - n))
  rw [neg_sub]

theorem F_conv (f g : G N → ℝ) (r : G N) : F (conv f g) r = F f r * F g r := by
  rw [conv_eq_corr, F_corr, F_reflect, Complex.conj_conj]
  ring

/-- A function is bounded by the l1 norm of its Fourier transform. -/
theorem abs_le_sum_norm_F (h : G N → ℝ) (x : G N) : |h x| ≤ ∑ r, ‖F h r‖ := by
  have h1 := inversion h x
  have h2 : ‖((h x : ℝ) : ℂ)‖ ≤ ∑ r, ‖F h r‖ := by
    rw [← h1]
    unfold P
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [norm_mul, cn, mul_one]
  rwa [Complex.norm_real, Real.norm_eq_abs] at h2

theorem corr_one (b : G N → ℝ) (x : G N) : corr b (fun _ => 1) x = E b := by
  unfold corr
  simp

theorem corr_sub (b g₁ g₂ : G N → ℝ) (x : G N) :
    corr b (fun z => g₁ z - g₂ z) x = corr b g₁ x - corr b g₂ x := by
  unfold corr
  rw [← Esub]
  congr 1
  funext n
  ring

theorem corr_nonneg (b g : G N → ℝ) (hb : ∀ x, 0 ≤ b x) (hg : ∀ x, 0 ≤ g x) (x : G N) :
    0 ≤ corr b g x :=
  Enonneg fun n => mul_nonneg (hb n) (hg _)

theorem corr_mono (b g₁ g₂ : G N → ℝ) (hb : ∀ x, 0 ≤ b x) (hg : ∀ x, g₁ x ≤ g₂ x) (x : G N) :
    corr b g₁ x ≤ corr b g₂ x :=
  Emono fun n => mul_le_mul_of_nonneg_left (hg _) (hb n)

/-- The twice smoothed majorant is close to one. -/
theorem smooth_majorant_le (b ν : G N → ℝ) (hb : ∀ x, 0 ≤ b x) (hmass : E b = 1) (K εν : ℝ)
    (hcap : ∀ x, b x ≤ K) (hν : ∀ r, ‖F (fun x => ν x - 1) r‖ ≤ εν) (x : G N) :
    corr b (corr b ν) x ≤ 1 + K * εν := by
  have hεν : 0 ≤ εν := le_trans (norm_nonneg _) (hν 0)
  have h1 : ∀ y, corr b ν y = corr b (fun z => ν z - 1) y + 1 := by
    intro y
    rw [corr_sub, corr_one, hmass]
    ring
  have h2 : corr b (corr b ν) x = corr b (corr b (fun z => ν z - 1)) x + 1 := by
    have e : corr b ν = fun y => corr b (fun z => ν z - 1) y - (-1) := by
      funext y
      rw [h1 y]
      ring
    rw [e, corr_sub]
    have e2 : corr b (fun _ => (-1 : ℝ)) x = -1 := by
      unfold corr
      have e3 : (fun n : G N => b n * (-1 : ℝ)) = fun n => (-1 : ℝ) * b n := by
        funext n
        ring
      rw [e3, Emul, hmass]
      ring
    rw [e2]
    ring
  have h3 : |corr b (corr b (fun z => ν z - 1)) x| ≤ K * εν := by
    refine le_trans (abs_le_sum_norm_F _ x) ?_
    have h4 : ∀ r, ‖F (corr b (corr b (fun z => ν z - 1))) r‖ ≤ εν * ‖F b r‖ ^ 2 := by
      intro r
      rw [norm_F_corr_corr]
      exact mul_le_mul_of_nonneg_right (hν r) (by positivity)
    refine le_trans (Finset.sum_le_sum fun r _ => h4 r) ?_
    rw [← Finset.mul_sum, parseF]
    have h5 : E (fun x => b x ^ 2) ≤ K := by
      have h6 := Emono (f := fun x => b x ^ 2) (g := fun x => K * b x) (fun x => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hcap x) (hb x))
      rw [Emul, hmass, mul_one] at h6
      exact h6
    calc εν * E (fun x => b x ^ 2) ≤ εν * K := mul_le_mul_of_nonneg_left h5 hεν
      _ = K * εν := by ring
  have h7 := (abs_le.mp h3).2
  linarith

/-- A kernel concentrated where a character is close to one has Fourier coefficient close to one. -/
theorem F_kernel_close (b : G N → ℝ) (hb : ∀ x, 0 ≤ b x) (hmass : E b = 1) (r : G N) (θ : ℝ)
    (hθ : ∀ x, b x ≠ 0 → ‖ch r x - 1‖ ≤ θ) : ‖F b r - 1‖ ≤ θ := by
  have h1 : F b r - 1 = C (fun x => (b x : ℂ) * (ch r x - 1)) := by
    have e1 : (1 : ℂ) = C (fun x : G N => (b x : ℂ)) := by
      rw [Cof, hmass]
      simp
    have e2 : F b r - C (fun x : G N => (b x : ℂ)) = C (fun x => (b x : ℂ) * (ch r x - 1)) := by
      unfold F
      rw [← Csub]
      congr 1
      funext x
      ring
    rw [← e2, ← e1]
  rw [h1]
  unfold C
  rw [norm_div, Complex.norm_natCast]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [div_le_iff₀ hN]
  refine le_trans (norm_sum_le _ _) ?_
  have h2 : ∀ x : G N, ‖(b x : ℂ) * (ch r x - 1)‖ ≤ θ * b x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x)]
    by_cases h0 : b x = 0
    · rw [h0]
      simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hθ x h0) (hb x)
  refine le_trans (Finset.sum_le_sum fun x _ => h2 x) ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ x, b x = N := by
    unfold E at hmass
    rw [div_eq_one_iff_eq hN.ne'] at hmass
    exact hmass
  rw [h3]

/-! ### Bohr kernels by the pigeonhole principle -/

/-- The box of a complex number at resolution `m`. -/
def box (m : ℕ) (z : ℂ) : ℤ × ℤ := (⌊(m : ℝ) * z.re⌋, ⌊(m : ℝ) * z.im⌋)

theorem box_mem (m : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    box m z ∈ (Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m) := by
  have h1 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have h2 : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  rw [abs_le] at h1 h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold box
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Int.le_floor]
    push_cast
    nlinarith
  · rw [Int.floor_le_iff]
    push_cast
    nlinarith
  · rw [Int.le_floor]
    push_cast
    nlinarith
  · rw [Int.floor_le_iff]
    push_cast
    nlinarith

theorem box_close (m : ℕ) (hm : 0 < m) (z w : ℂ) (h : box m z = box m w) :
    ‖z - w‖ ≤ 2 / m := by
  unfold box at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst h)
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd h)
  have e1 : (m : ℝ) * z.re - (m : ℝ) * w.re = m * (z - w).re := by
    rw [Complex.sub_re]
    ring
  have e2 : (m : ℝ) * z.im - (m : ℝ) * w.im = m * (z - w).im := by
    rw [Complex.sub_im]
    ring
  rw [e1, abs_mul, abs_of_pos hm'] at h1
  rw [e2, abs_mul, abs_of_pos hm'] at h2
  have h3 := Complex.norm_le_abs_re_add_abs_im (z - w)
  rw [le_div_iff₀ hm']
  nlinarith

theorem exists_bohr_kernel (R : Finset (G N)) (m Rmax : ℕ) (hm : 0 < m) (hR : R.card ≤ Rmax)
    (hN : 2 * ((2 * m + 1) ^ 2) ^ Rmax ≤ N) :
    ∃ b : G N → ℝ, (∀ x, 0 ≤ b x) ∧ E b = 1 ∧
      (∀ x, b x ≤ 2 * ((((2 * m + 1) ^ 2) ^ Rmax : ℕ) : ℝ)) ∧
      ∀ r ∈ R, ∀ x, b x ≠ 0 → ‖ch r x - 1‖ ≤ 2 / m := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ((2 * m + 1) ^ 2) ^ Rmax := ⟨_, rfl⟩
  rw [← hK] at hN ⊢
  have hKpos : 0 < K := by rw [hK]; positivity
  let boxes : Finset (ℤ × ℤ) := (Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)
  let Φ : G N → (G N → ℤ × ℤ) := fun x r => if r ∈ R then box m (ch r x) else (0, 0)
  let t : Finset (G N → ℤ × ℤ) :=
    Fintype.piFinset (fun r => if r ∈ R then boxes else {((0 : ℤ), (0 : ℤ))})
  have hΦ : ∀ x ∈ (Finset.univ : Finset (G N)), Φ x ∈ t := by
    intro x _
    rw [Fintype.mem_piFinset]
    intro r
    by_cases hr : r ∈ R
    · simp only [Φ, if_pos hr]
      exact box_mem m _ (le_of_eq (cn r x))
    · simp only [Φ, if_neg hr]
      exact Finset.mem_singleton_self _
  have hboxes : boxes.card = (2 * m + 1) ^ 2 := by
    simp only [boxes, Finset.card_product, Int.card_Icc]
    have e : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [e]
    ring
  have hcardt : t.card ≤ K := by
    rw [Fintype.card_piFinset]
    have e : ∀ r : G N, (if r ∈ R then boxes else {((0 : ℤ), (0 : ℤ))}).card =
        if r ∈ R then (2 * m + 1) ^ 2 else 1 := by
      intro r
      by_cases hr : r ∈ R
      · rw [if_pos hr, if_pos hr, hboxes]
      · rw [if_neg hr, if_neg hr, Finset.card_singleton]
    rw [Finset.prod_congr rfl (fun r _ => e r), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, hK]
    exact Nat.pow_le_pow_right (by positivity) hR
  have htne : t.Nonempty := ⟨Φ 0, hΦ 0 (Finset.mem_univ _)⟩
  have htpos : 0 < t.card := Finset.card_pos.mpr htne
  obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hΦ htne
    (n := N / t.card) (by
      rw [Finset.card_univ, ZMod.card]
      exact Nat.mul_div_le N t.card)
  obtain ⟨A, hA⟩ : ∃ A : Finset (G N), A = Finset.univ.filter (fun x => Φ x = y) := ⟨_, rfl⟩
  rw [← hA] at hy
  have hAK : N / K ≤ A.card := le_trans (Nat.div_le_div_left hcardt htpos) hy
  have hNK : N < (N / K + 1) * K := by
    have h1 := Nat.div_add_mod N K
    have h2 := Nat.mod_lt N hKpos
    nlinarith
  have hAbig : N ≤ 2 * K * A.card := by
    have h1 : (N / K) * K ≤ A.card * K := Nat.mul_le_mul_right K hAK
    nlinarith
  have hApos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0] at hAbig
      have hN0 : 0 < N := NeZero.pos N
      omega
    · exact h0
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hApos
  have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (G N), B' = A.image (fun x => x - x₀) := ⟨_, rfl⟩
  have hB'card : B'.card = A.card := by
    rw [hB']
    exact Finset.card_image_of_injective A (fun a b hab => sub_left_injective hab)
  have hAr : (0 : ℝ) < B'.card := by rw [hB'card]; exact_mod_cast hApos
  obtain ⟨b, hb⟩ : ∃ b : G N → ℝ, b = fun x => if x ∈ B' then (N : ℝ) / B'.card else 0 := ⟨_, rfl⟩
  have hbx : ∀ x, b x = if x ∈ B' then (N : ℝ) / B'.card else 0 := fun x => by rw [hb]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hbx]
    split_ifs
    · positivity
    · exact le_rfl
  · unfold E
    rw [div_eq_one_iff_eq hNr.ne']
    rw [Finset.sum_congr rfl (fun x _ => hbx x), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    field_simp
  · intro x
    rw [hbx]
    split_ifs
    · rw [div_le_iff₀ hAr, hB'card]
      have h1 : (N : ℝ) ≤ 2 * K * A.card := by exact_mod_cast hAbig
      linarith
    · positivity
  · intro r hr x hx
    have hxB : x ∈ B' := by
      by_contra h
      apply hx
      rw [hbx, if_neg h]
    rw [hB', Finset.mem_image] at hxB
    obtain ⟨a, haA, hax⟩ := hxB
    rw [hA, Finset.mem_filter] at haA hx₀
    have h1 : Φ a r = Φ x₀ r := by rw [haA.2, hx₀.2]
    simp only [Φ, if_pos hr] at h1
    have h2 := box_close m hm _ _ h1
    have hax' : a = x + x₀ := by rw [← hax]; ring
    have h3 : ch r a - ch r x₀ = (ch r x - 1) * ch r x₀ := by
      rw [hax', ch_add_right]
      ring
    rw [h3, norm_mul, cn, mul_one] at h2
    exact h2

/-! ### The dense model -/

/-- The large spectrum has bounded size. -/
theorem card_spectrum_le (f g : G N → ℝ) (M ρ : ℝ) (hρ : 0 < ρ)
    (hFf : ∑ r, ‖F f r‖ ^ (15 / 4 : ℝ) ≤ M ^ (15 / 4 : ℝ))
    (hFg : ∑ r, ‖F g r‖ ^ (15 / 4 : ℝ) ≤ M ^ (15 / 4 : ℝ)) (R : Finset (G N))
    (hR : ∀ r ∈ R, ρ ≤ ‖F f r‖ ∨ ρ ≤ ‖F g r‖) :
    (R.card : ℝ) ≤ 2 * M ^ (15 / 4 : ℝ) / ρ ^ (15 / 4 : ℝ) := by
  have hρp : 0 < ρ ^ (15 / 4 : ℝ) := Real.rpow_pos_of_pos hρ _
  rw [le_div_iff₀ hρp]
  have h1 : (R.card : ℝ) * ρ ^ (15 / 4 : ℝ) ≤
      ∑ r ∈ R, (‖F f r‖ ^ (15 / 4 : ℝ) + ‖F g r‖ ^ (15 / 4 : ℝ)) := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro r hr
    have ha : 0 ≤ ‖F f r‖ ^ (15 / 4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hb : 0 ≤ ‖F g r‖ ^ (15 / 4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    rcases hR r hr with h | h
    · have := Real.rpow_le_rpow hρ.le h (by norm_num : (0 : ℝ) ≤ 15 / 4)
      linarith
    · have := Real.rpow_le_rpow hρ.le h (by norm_num : (0 : ℝ) ≤ 15 / 4)
      linarith
  have h2 : ∑ r ∈ R, (‖F f r‖ ^ (15 / 4 : ℝ) + ‖F g r‖ ^ (15 / 4 : ℝ)) ≤
      ∑ r, (‖F f r‖ ^ (15 / 4 : ℝ) + ‖F g r‖ ^ (15 / 4 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun r _ _ => add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  rw [Finset.sum_add_distrib] at h2
  rw [Finset.sum_add_distrib] at h2
  rw [Finset.sum_add_distrib] at h1
  linarith

theorem sq_le_rpow_mul (X Y Z : ℝ) (hX : 0 ≤ X) (hXY : X ≤ Y) (hXZ : X ≤ Z) :
    X ^ 2 ≤ Y ^ (15 / 8 : ℝ) * Z ^ (1 / 8 : ℝ) := by
  have h1 : X ^ 2 = X ^ (15 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add' hX (by norm_num)]
    have e : (15 / 8 : ℝ) + 1 / 8 = ((2 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  rw [h1]
  exact mul_le_mul (Real.rpow_le_rpow hX hXY (by norm_num)) (Real.rpow_le_rpow hX hXZ (by norm_num))
    (Real.rpow_nonneg hX _) (Real.rpow_nonneg (hX.trans hXY) _)

/-- The effect of the double smoothing on a Fourier coefficient. -/
theorem model_diff (b h : G N → ℝ) (r : G N) :
    F (corr b (corr b h)) r - F h r = F h r * (((‖F b r‖ ^ 2 - 1 : ℝ) : ℂ)) := by
  rw [F_corr_corr, Complex.conj_mul']
  push_cast
  ring

theorem model_close (b h : G N → ℝ) (hb : ∀ x, 0 ≤ b x) (hmass : E b = 1) (r : G N) :
    ‖F (corr b (corr b h)) r - F h r‖ = ‖F h r‖ * (1 - ‖F b r‖ ^ 2) := by
  have hw : ‖F b r‖ ≤ 1 := by
    have := boundF b hb r
    rw [hmass] at this
    exact this
  have hw0 : 0 ≤ ‖F b r‖ := norm_nonneg _
  rw [model_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
  ring

theorem E_le_of_majorant (ν : G N → ℝ) (εν : ℝ) (hν : ∀ r, ‖F (fun x => ν x - 1) r‖ ≤ εν) :
    E ν ≤ 1 + εν := by
  have h := hν 0
  rw [Fzero, Complex.norm_real, Real.norm_eq_abs, Esub, Econst] at h
  have := (abs_le.mp h).2
  linarith

/-- The dense model theorem: a function below a pseudorandom majorant with a restriction estimate
has a bounded model with nearly the same Fourier transform; two such models have nearly the same
convolution in mean square. -/
theorem dense_model (M ρ εν : ℝ) (hρ : 0 < ρ) (hεν1 : εν ≤ 1)
    (m Rmax : ℕ) (hm : 8 ≤ ρ * m) (hRmax : 2 * M ^ (15 / 4 : ℝ) / ρ ^ (15 / 4 : ℝ) ≤ Rmax)
    (f g ν₁ ν₂ : G N → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ ν₁ x) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ ν₂ x)
    (hFf : ∑ r, ‖F f r‖ ^ (15 / 4 : ℝ) ≤ M ^ (15 / 4 : ℝ))
    (hFg : ∑ r, ‖F g r‖ ^ (15 / 4 : ℝ) ≤ M ^ (15 / 4 : ℝ))
    (hν₁ : ∀ r, ‖F (fun x => ν₁ x - 1) r‖ ≤ εν) (hν₂ : ∀ r, ‖F (fun x => ν₂ x - 1) r‖ ≤ εν)
    (hN : 2 * ((2 * m + 1) ^ 2) ^ Rmax ≤ N) :
    ∃ ft gt : G N → ℝ,
      (∀ x, 0 ≤ ft x ∧ ft x ≤ 1 + 2 * ((((2 * m + 1) ^ 2) ^ Rmax : ℕ) : ℝ) * εν) ∧
      (∀ x, 0 ≤ gt x ∧ gt x ≤ 1 + 2 * ((((2 * m + 1) ^ 2) ^ Rmax : ℕ) : ℝ) * εν) ∧
      (∀ r, ‖F ft r - F f r‖ ≤ ρ) ∧ (∀ r, ‖F gt r - F g r‖ ≤ ρ) ∧
      E (fun n => (conv ft gt n - conv f g n) ^ 2) ≤ (4 * ρ) ^ (1 / 8 : ℝ) * M ^ (15 / 4 : ℝ) := by
  classical
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm
      simp at hm
      linarith
    · exact h0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  obtain ⟨R, hRdef⟩ : ∃ R : Finset (G N),
      R = Finset.univ.filter (fun r => ρ ≤ ‖F f r‖ ∨ ρ ≤ ‖F g r‖) := ⟨_, rfl⟩
  have hRmem : ∀ r ∈ R, ρ ≤ ‖F f r‖ ∨ ρ ≤ ‖F g r‖ := by
    intro r hr
    rw [hRdef, Finset.mem_filter] at hr
    exact hr.2
  have hRnot : ∀ r, r ∉ R → ‖F f r‖ < ρ ∧ ‖F g r‖ < ρ := by
    intro r hr
    rw [hRdef, Finset.mem_filter] at hr
    push_neg at hr
    exact hr (Finset.mem_univ r)
  have hRcard : R.card ≤ Rmax := by
    have h1 := card_spectrum_le f g M ρ hρ hFf hFg R hRmem
    exact_mod_cast h1.trans hRmax
  obtain ⟨b, hb0, hmass, hcap, hbohr⟩ := exists_bohr_kernel R m Rmax hmpos hRcard hN
  have hw1 : ∀ r, ‖F b r‖ ≤ 1 := by
    intro r
    have := boundF b hb0 r
    rw [hmass] at this
    exact this
  have hEf : E f ≤ 2 := by
    have h1 := Emono (fun x => (hf x).2)
    have h2 := E_le_of_majorant ν₁ εν hν₁
    linarith
  have hEg : E g ≤ 2 := by
    have h1 := Emono (fun x => (hg x).2)
    have h2 := E_le_of_majorant ν₂ εν hν₂
    linarith
  -- the Fourier coefficients change by at most rho
  have hclose : ∀ (h : G N → ℝ), (∀ x, 0 ≤ h x) → E h ≤ 2 →
      ∀ r, (r ∉ R → ‖F h r‖ < ρ) → ‖F h r‖ * (1 - ‖F b r‖ ^ 2) ≤ ρ := by
    intro h hh0 hEh r hr
    have ha0 : 0 ≤ ‖F h r‖ := norm_nonneg _
    have hw0 : 0 ≤ ‖F b r‖ := norm_nonneg _
    by_cases hrR : r ∈ R
    · have h1 := F_kernel_close b hb0 hmass r (2 / m) (hbohr r hrR)
      have h2 : 1 - 2 / (m : ℝ) ≤ ‖F b r‖ := by
        have h3 := norm_sub_norm_le (1 : ℂ) (1 - F b r)
        rw [norm_one] at h3
        have e : (1 : ℂ) - (1 - F b r) = F b r := by ring
        rw [e, ← norm_neg (1 - F b r), neg_sub] at h3
        linarith
      have h4 : ‖F h r‖ ≤ 2 := (boundF h hh0 r).trans hEh
      have h5 : 1 - ‖F b r‖ ^ 2 ≤ 4 / m := by
        have e : (4 : ℝ) / m = 2 * (2 / m) := by ring
        rw [e]
        nlinarith [hw1 r]
      have h6 : 0 ≤ 1 - ‖F b r‖ ^ 2 := by nlinarith [hw1 r]
      have h7 : (8 : ℝ) / m ≤ ρ := by
        rw [div_le_iff₀ hmr]
        exact hm
      calc ‖F h r‖ * (1 - ‖F b r‖ ^ 2) ≤ 2 * (4 / m) := mul_le_mul h4 h5 h6 (by norm_num)
        _ = 8 / m := by ring
        _ ≤ ρ := h7
    · have h1 := hr hrR
      have h6 : 0 ≤ 1 - ‖F b r‖ ^ 2 := by nlinarith [hw1 r]
      have h7 : 1 - ‖F b r‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith
  have hK0 : (0 : ℝ) ≤ 2 * ((((2 * m + 1) ^ 2) ^ Rmax : ℕ) : ℝ) := by positivity
  refine ⟨corr b (corr b f), corr b (corr b g), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨corr_nonneg b _ hb0 (fun y => corr_nonneg b f hb0 (fun z => (hf z).1) y) x, ?_⟩
    refine le_trans (corr_mono b _ _ hb0 (fun y => corr_mono b f ν₁ hb0 (fun z => (hf z).2) y) x) ?_
    exact smooth_majorant_le b ν₁ hb0 hmass _ εν hcap hν₁ x
  · intro x
    refine ⟨corr_nonneg b _ hb0 (fun y => corr_nonneg b g hb0 (fun z => (hg z).1) y) x, ?_⟩
    refine le_trans (corr_mono b _ _ hb0 (fun y => corr_mono b g ν₂ hb0 (fun z => (hg z).2) y) x) ?_
    exact smooth_majorant_le b ν₂ hb0 hmass _ εν hcap hν₂ x
  · intro r
    rw [model_close b f hb0 hmass r]
    exact hclose f (fun x => (hf x).1) hEf r (fun hr => (hRnot r hr).1)
  · intro r
    rw [model_close b g hb0 hmass r]
    exact hclose g (fun x => (hg x).1) hEg r (fun hr => (hRnot r hr).2)
  · -- mean square comparison of the convolutions
    rw [← parseF]
    have hterm : ∀ r, ‖F (fun n => conv (corr b (corr b f)) (corr b (corr b g)) n - conv f g n) r‖ ^ 2
        ≤ (‖F f r‖ * ‖F g r‖) ^ (15 / 8 : ℝ) * (4 * ρ) ^ (1 / 8 : ℝ) := by
      intro r
      have hw0 : 0 ≤ ‖F b r‖ := norm_nonneg _
      have hw := hw1 r
      have ha0 : 0 ≤ ‖F f r‖ := norm_nonneg _
      have hb0' : 0 ≤ ‖F g r‖ := norm_nonneg _
      have e1 : F (fun n => conv (corr b (corr b f)) (corr b (corr b g)) n - conv f g n) r =
          F f r * F g r * ((((‖F b r‖ ^ 2) ^ 2 - 1 : ℝ) : ℂ)) := by
        rw [Fsub, F_conv, F_conv, F_corr_corr, F_corr_corr, Complex.conj_mul']
        push_cast
        ring
      have hq0 : 0 ≤ 1 - (‖F b r‖ ^ 2) ^ 2 := by
        have : ‖F b r‖ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (‖F b r‖)]
      have hq1 : 1 - (‖F b r‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (‖F b r‖ ^ 2)]
      have hq2 : 1 - (‖F b r‖ ^ 2) ^ 2 ≤ 2 * (1 - ‖F b r‖ ^ 2) := by
        have : ‖F b r‖ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (‖F b r‖)]
      have e2 : ‖F (fun n => conv (corr b (corr b f)) (corr b (corr b g)) n - conv f g n) r‖ =
          ‖F f r‖ * ‖F g r‖ * (1 - (‖F b r‖ ^ 2) ^ 2) := by
        rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        ring
      have hX0 : 0 ≤ ‖F f r‖ * ‖F g r‖ * (1 - (‖F b r‖ ^ 2) ^ 2) := by positivity
      have hXY : ‖F f r‖ * ‖F g r‖ * (1 - (‖F b r‖ ^ 2) ^ 2) ≤ ‖F f r‖ * ‖F g r‖ := by
        have : 0 ≤ ‖F f r‖ * ‖F g r‖ := mul_nonneg ha0 hb0'
        nlinarith
      have hXZ : ‖F f r‖ * ‖F g r‖ * (1 - (‖F b r‖ ^ 2) ^ 2) ≤ 4 * ρ := by
        have h1 := hclose f (fun x => (hf x).1) hEf r (fun hr => (hRnot r hr).1)
        have h2 : ‖F g r‖ ≤ 2 := (boundF g (fun x => (hg x).1) r).trans hEg
        have h3 : 0 ≤ ‖F f r‖ * (1 - ‖F b r‖ ^ 2) := by
          have : ‖F b r‖ ^ 2 ≤ 1 := by nlinarith
          exact mul_nonneg ha0 (by linarith)
        calc ‖F f r‖ * ‖F g r‖ * (1 - (‖F b r‖ ^ 2) ^ 2)
            ≤ ‖F f r‖ * ‖F g r‖ * (2 * (1 - ‖F b r‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hq2 (mul_nonneg ha0 hb0')
          _ = 2 * (‖F f r‖ * (1 - ‖F b r‖ ^ 2)) * ‖F g r‖ := by ring
          _ ≤ 2 * ρ * 2 := by
              apply mul_le_mul _ h2 hb0' (by positivity)
              linarith
          _ = 4 * ρ := by ring
      rw [e2]
      exact sq_le_rpow_mul _ _ _ hX0 hXY hXZ
    refine le_trans (Finset.sum_le_sum fun r _ => hterm r) ?_
    rw [← Finset.sum_mul, mul_comm]
    have hmom := momentProduct (fun r => ‖F f r‖) (fun r => ‖F g r‖) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) hFf hFg
    have e : (15 / 4 : ℝ) / 2 = 15 / 8 := by norm_num
    rw [e] at hmom
    exact mul_le_mul_of_nonneg_left hmom (Real.rpow_nonneg (by positivity) _)

/-- The test function inequality. -/
theorem test_ineq (h ψ : G N → ℝ) (δ : ℝ) (hδ : ∀ r, ‖F h r‖ ≤ δ) :
    |E (fun x => h x * ψ x)| ≤ δ * ∑ r, ‖F ψ r‖ := by
  have h1 : ((E (fun x => h x * ψ x) : ℝ) : ℂ) = ∑ r, F ψ (-r) * F h r := by
    rw [← Cof, ← pair h (fun r => F ψ (-r))]
    congr 1
    funext x
    have e : P (fun r => F ψ (-r)) x = (ψ x : ℂ) := by
      rw [← inversion ψ x]
      unfold P
      refine Fintype.sum_equiv (Equiv.neg (G N)) _ _ (fun r => ?_)
      simp only [Equiv.neg_apply]
      congr 1
      unfold ch
      congr 1
      ring
    rw [e]
    push_cast
    ring
  have h2 : ‖((E (fun x => h x * ψ x) : ℝ) : ℂ)‖ ≤ δ * ∑ r, ‖F ψ r‖ := by
    rw [h1]
    refine le_trans (norm_sum_le _ _) ?_
    have h3 : ∀ r : G N, ‖F ψ (-r) * F h r‖ ≤ δ * ‖F ψ (-r)‖ := by
      intro r
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hδ r) (norm_nonneg _)
    refine le_trans (Finset.sum_le_sum fun r _ => h3 r) ?_
    rw [← Finset.mul_sum]
    have h4 : ∑ r : G N, ‖F ψ (-r)‖ = ∑ r : G N, ‖F ψ r‖ :=
      Fintype.sum_equiv (Equiv.neg (G N)) _ _ (fun r => rfl)
    rw [h4]
  rwa [Complex.norm_real, Real.norm_eq_abs] at h2

/-! ## Part C. Test functions -/

theorem sum_G_eq_range (φ : G N → ℝ) : ∑ x : G N, φ x = ∑ i ∈ range N, φ ((i : ℕ) : G N) := by
  symm
  refine Finset.sum_nbij' (fun i => ((i : ℕ) : G N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro i hi
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro i _
    rfl

/-- Indicator of the residues whose least representative lies in a given set. -/
def ind (I : Finset ℕ) (x : G N) : ℝ := if x.val ∈ I then 1 else 0

theorem ind_nonneg (I : Finset ℕ) (x : G N) : 0 ≤ ind I x := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (I : Finset ℕ) (x : G N) : ind I x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem sum_ind_le (I : Finset ℕ) : ∑ x : G N, ind I x ≤ I.card := by
  classical
  have h1 : ∑ x : G N, ind I x = ((Finset.univ.filter (fun x : G N => x.val ∈ I)).card : ℝ) := by
    unfold ind
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have h2 : (Finset.univ.filter (fun x : G N => x.val ∈ I)).card ≤ I.card := by
    apply Finset.card_le_card_of_injOn (fun x => x.val)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact ZMod.val_injective N hxy
  exact_mod_cast h2

theorem sum_ind_shift_le (J : Finset ℕ) (x : G N) : ∑ w : G N, ind J (x - w) ≤ J.card := by
  have h1 : ∑ w : G N, ind J (x - w) = ∑ z : G N, ind J z :=
    Fintype.sum_equiv ((Equiv.neg (G N)).trans (Equiv.addLeft x)) _ _
      (fun w => by simp [sub_eq_add_neg])
  rw [h1]
  exact sum_ind_le J

theorem sum_ind_shift_eq (J : Finset ℕ) (hJ : ∀ j ∈ J, j < N) (x : G N) :
    ∑ w : G N, ind J (x - w) = J.card := by
  classical
  have h1 : ∑ w : G N, ind J (x - w) = ∑ z : G N, ind J z :=
    Fintype.sum_equiv ((Equiv.neg (G N)).trans (Equiv.addLeft x)) _ _
      (fun w => by simp [sub_eq_add_neg])
  rw [h1, sum_G_eq_range]
  have h2 : ∀ i ∈ range N, ind J ((i : ℕ) : G N) = if i ∈ J then 1 else 0 := by
    intro i hi
    unfold ind
    rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext j
  rw [Finset.mem_inter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hJ j h, h⟩⟩

/-- The trapezoid: normalised convolution of two indicators. -/
def trap (I J : Finset ℕ) (x : G N) : ℝ := ((N : ℝ) / J.card) * conv (ind I) (ind J) x

theorem trap_eq (I J : Finset ℕ) (x : G N) :
    trap I J x = (∑ w : G N, ind I w * ind J (x - w)) / J.card := by
  unfold trap conv E
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem trap_nonneg (I J : Finset ℕ) (x : G N) : 0 ≤ trap I J x := by
  rw [trap_eq]
  exact div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (ind_nonneg I w) (ind_nonneg J _))
    (Nat.cast_nonneg _)

theorem trap_le_one (I J : Finset ℕ) (x : G N) : trap I J x ≤ 1 := by
  rw [trap_eq]
  rcases Nat.eq_zero_or_pos J.card with h0 | h0
  · rw [h0]
    simp
  · have hJ : (0 : ℝ) < J.card := by exact_mod_cast h0
    rw [div_le_one hJ]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (sum_ind_shift_le J x)
    have := mul_le_mul_of_nonneg_right (ind_le_one I w) (ind_nonneg J (x - w))
    rw [one_mul] at this
    exact this

theorem trap_support (I J : Finset ℕ) (x : G N) (h : trap I J x ≠ 0) :
    ∃ w : G N, w.val ∈ I ∧ (x - w).val ∈ J := by
  by_contra hno
  push_neg at hno
  apply h
  rw [trap_eq]
  have hz : ∑ w : G N, ind I w * ind J (x - w) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    unfold ind
    by_cases hw : w.val ∈ I
    · rw [if_pos hw, if_neg (hno w hw), mul_zero]
    · rw [if_neg hw, zero_mul]
  rw [hz, zero_div]

theorem trap_eq_one (I J : Finset ℕ) (hJ : ∀ j ∈ J, j < N) (hJne : 0 < J.card) (x : G N)
    (hcore : ∀ w : G N, (x - w).val ∈ J → w.val ∈ I) : trap I J x = 1 := by
  rw [trap_eq]
  have hJr : (0 : ℝ) < J.card := by exact_mod_cast hJne
  have hshift := sum_ind_shift_eq J hJ x
  rw [div_eq_one_iff_eq hJr.ne', ← hshift]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold ind
  by_cases hw : (x - w).val ∈ J
  · rw [if_pos hw, if_pos (hcore w hw), mul_one]
  · rw [if_neg hw, mul_zero]

theorem F_const_mul (c : ℝ) (h : G N → ℝ) (r : G N) : F (fun x => c * h x) r = c * F h r := by
  unfold F
  rw [← Cmul]
  congr 1
  funext x
  push_cast
  ring

/-- The Fourier transform of a trapezoid is summable with an explicit bound. -/
theorem sum_norm_F_trap_sq_le (I J : Finset ℕ) (hJne : 0 < J.card) :
    (∑ r : G N, ‖F (trap I J) r‖) ^ 2 ≤ (I.card : ℝ) / J.card := by
  have hJr : (0 : ℝ) < J.card := by exact_mod_cast hJne
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h1 : ∀ r : G N, ‖F (trap I J) r‖ = ((N : ℝ) / J.card) * (‖F (ind I) r‖ * ‖F (ind J) r‖) := by
    intro r
    have e : (trap I J : G N → ℝ) = fun x => ((N : ℝ) / J.card) * conv (ind I) (ind J) x := by
      funext x
      rfl
    rw [e, F_const_mul, F_conv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hN hJr)]
  rw [Finset.sum_congr rfl (fun r _ => h1 r), ← Finset.mul_sum, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (G N)) (fun r => ‖F (ind I) r‖)
    (fun r => ‖F (ind J) r‖)
  rw [parseF, parseF] at hcs
  have hI : E (fun x : G N => ind I x ^ 2) ≤ (I.card : ℝ) / N := by
    unfold E
    apply div_le_div_of_nonneg_right _ hN.le
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_ind_le I)
    have h0 := ind_nonneg I x
    have h1' := ind_le_one I x
    nlinarith
  have hJ' : E (fun x : G N => ind J x ^ 2) ≤ (J.card : ℝ) / N := by
    unfold E
    apply div_le_div_of_nonneg_right _ hN.le
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_ind_le J)
    have h0 := ind_nonneg J x
    have h1' := ind_le_one J x
    nlinarith
  have hI0 : 0 ≤ E (fun x : G N => ind I x ^ 2) := Enonneg fun x => sq_nonneg _
  have hJ0 : 0 ≤ E (fun x : G N => ind J x ^ 2) := Enonneg fun x => sq_nonneg _
  have hprod : E (fun x : G N => ind I x ^ 2) * E (fun x : G N => ind J x ^ 2) ≤
      ((I.card : ℝ) / N) * ((J.card : ℝ) / N) :=
    mul_le_mul hI hJ' hJ0 (div_nonneg (Nat.cast_nonneg _) hN.le)
  have hsq : (∑ r : G N, ‖F (ind I) r‖ * ‖F (ind J) r‖) ^ 2 ≤
      ((I.card : ℝ) / N) * ((J.card : ℝ) / N) := hcs.trans hprod
  calc ((N : ℝ) / J.card) ^ 2 * (∑ r : G N, ‖F (ind I) r‖ * ‖F (ind J) r‖) ^ 2
      ≤ ((N : ℝ) / J.card) ^ 2 * (((I.card : ℝ) / N) * ((J.card : ℝ) / N)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (I.card : ℝ) / J.card := by
        field_simp

/-- Transfer of a class-initial-segment lower bound from a function to its dense model. -/
theorem trap_transfer (f ft : G N → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hft0 : ∀ x, 0 ≤ ft x) (ρ : ℝ)
    (hclose : ∀ r, ‖F ft r - F f r‖ ≤ ρ) (e y s r : ℕ) (hr : r < e) (hs : 0 < s)
    (hy : y ≤ N) (hsy : s ≤ y) (Q : ℝ) (hQ1 : 1 ≤ Q)
    (hQ : (((range (y - s)).filter (fun i => i % e = r)).card : ℝ) ≤
      Q * (((range s).filter (fun j => j % e = 0)).card : ℝ)) :
    ∑ i ∈ (Ico s (y - s)).filter (fun i => i % e = r), f ((i : ℕ) : G N) - (N : ℝ) * ρ * Q ≤
      ∑ i ∈ (range y).filter (fun i => i % e = r), ft ((i : ℕ) : G N) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (range (y - s)).filter (fun i => i % e = r) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (range s).filter (fun j => j % e = 0) := ⟨_, rfl⟩
  rw [← hI, ← hJ] at hQ
  have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h0J : 0 ∈ J := by
    rw [hJ, Finset.mem_filter, Finset.mem_range]
    exact ⟨hs, Nat.zero_mod e⟩
  have hJne : 0 < J.card := Finset.card_pos.mpr ⟨0, h0J⟩
  have hJr : (0 : ℝ) < J.card := by exact_mod_cast hJne
  have hJlt : ∀ j ∈ J, j < N := by
    intro j hj
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hj
    omega
  -- Fourier bound for the trapezoid
  have hsumF : ∑ r' : G N, ‖F (trap I J) r'‖ ≤ Q := by
    have h1 := sum_norm_F_trap_sq_le (N := N) I J hJne
    have h2 : (I.card : ℝ) / J.card ≤ Q := by
      rw [div_le_iff₀ hJr]
      exact hQ
    have h3 : 0 ≤ ∑ r' : G N, ‖F (trap I J) r'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  -- support and core of the trapezoid at natural indices
  have hsupp : ∀ i ∈ range N, trap I J ((i : ℕ) : G N) ≠ 0 → i < y ∧ i % e = r := by
    intro i hi hne
    rw [Finset.mem_range] at hi
    obtain ⟨w, hwI, hwJ⟩ := trap_support I J _ hne
    rw [hI, Finset.mem_filter, Finset.mem_range] at hwI
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hwJ
    have hsum : w.val + (((i : ℕ) : G N) - w).val < N := by omega
    have h1 := ZMod.val_add_of_lt hsum
    rw [add_sub_cancel, ZMod.val_cast_of_lt hi] at h1
    refine ⟨by omega, ?_⟩
    rw [h1, Nat.add_mod, hwI.2, hwJ.2, add_zero, Nat.mod_eq_of_lt hr]
  have hcore : ∀ i ∈ (Ico s (y - s)).filter (fun i => i % e = r), trap I J ((i : ℕ) : G N) = 1 := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have hiN : i < N := by omega
    apply trap_eq_one I J hJlt hJne
    intro w hw
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hw
    have hle : (((i : ℕ) : G N) - w).val ≤ (((i : ℕ) : G N)).val := by
      rw [ZMod.val_cast_of_lt hiN]
      omega
    have h1 := ZMod.val_sub hle
    rw [sub_sub_cancel, ZMod.val_cast_of_lt hiN] at h1
    rw [hI, Finset.mem_filter, Finset.mem_range, h1]
    refine ⟨by omega, ?_⟩
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hw.2
    have h2 : i = (i - (((i : ℕ) : G N) - w).val) + e * q := by omega
    have h3 : (i - (((i : ℕ) : G N) - w).val) % e = i % e := by
      conv_rhs => rw [h2]
      rw [Nat.add_mul_mod_self_left]
    rw [h3]
    exact hi.2
  -- lower bound through the model
  have hstep1 : ∑ i ∈ range N, ft ((i : ℕ) : G N) * trap I J ((i : ℕ) : G N) ≤
      ∑ i ∈ (range y).filter (fun i => i % e = r), ft ((i : ℕ) : G N) := by
    have hsub : (range y).filter (fun i => i % e = r) ⊆ range N := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub (f := fun i => ft ((i : ℕ) : G N) * trap I J ((i : ℕ) : G N))]
    · apply Finset.sum_le_sum
      intro i _
      have := mul_le_mul_of_nonneg_left (trap_le_one I J ((i : ℕ) : G N)) (hft0 ((i : ℕ) : G N))
      rw [mul_one] at this
      exact this
    · intro i hi hnot
      by_contra hne
      have hne' : trap I J ((i : ℕ) : G N) ≠ 0 := by
        intro h0
        apply hne
        rw [h0, mul_zero]
      have := hsupp i hi hne'
      apply hnot
      rw [Finset.mem_filter, Finset.mem_range]
      exact this
  have hstep3 : ∑ i ∈ (Ico s (y - s)).filter (fun i => i % e = r), f ((i : ℕ) : G N) ≤
      ∑ i ∈ range N, f ((i : ℕ) : G N) * trap I J ((i : ℕ) : G N) := by
    have hsub : (Ico s (y - s)).filter (fun i => i % e = r) ⊆ range N := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    have h1 : ∑ i ∈ (Ico s (y - s)).filter (fun i => i % e = r), f ((i : ℕ) : G N) =
        ∑ i ∈ (Ico s (y - s)).filter (fun i => i % e = r),
          f ((i : ℕ) : G N) * trap I J ((i : ℕ) : G N) :=
      Finset.sum_congr rfl fun i hi => by rw [hcore i hi, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      mul_nonneg (hf0 _) (trap_nonneg I J _))
  have hstep2 : ∑ i ∈ range N, f ((i : ℕ) : G N) * trap I J ((i : ℕ) : G N) - (N : ℝ) * ρ * Q ≤
      ∑ i ∈ range N, ft ((i : ℕ) : G N) * trap I J ((i : ℕ) : G N) := by
    rw [← sum_G_eq_range (fun x => f x * trap I J x), ← sum_G_eq_range (fun x => ft x * trap I J x)]
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (hclose 0)
    have ht := test_ineq (fun x => ft x - f x) (trap I J) ρ (fun r' => by
      rw [Fsub]
      exact hclose r')
    have hEq : E (fun x => (ft x - f x) * trap I J x) =
        (∑ x : G N, ft x * trap I J x - ∑ x : G N, f x * trap I J x) / N := by
      unfold E
      rw [← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hEq, abs_le] at ht
    have h1 := ht.1
    rw [le_div_iff₀ hNr] at h1
    have h2 : ρ * ∑ r' : G N, ‖F (trap I J) r'‖ ≤ ρ * Q := mul_le_mul_of_nonneg_left hsumF hρ0
    nlinarith
  linarith

end

/-! ## Part D. Primes in a residue class as a weighted model -/

/-- The weight of the index `i` in the class `a` modulo `d`. -/
noncomputable def wt (d a i : ℕ) : ℝ :=
  ((d.totient : ℝ) / d) * GoldbachMajorArc.primeWeight (d * i + a)

theorem primeWeight_nonneg (n : ℕ) : 0 ≤ GoldbachMajorArc.primeWeight n := by
  unfold GoldbachMajorArc.primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

theorem primeWeight_le_log (n : ℕ) : GoldbachMajorArc.primeWeight n ≤ Real.log n := by
  unfold GoldbachMajorArc.primeWeight
  split_ifs with h
  · exact le_rfl
  · exact Real.log_natCast_nonneg n

theorem wt_nonneg (d a i : ℕ) : 0 ≤ wt d a i :=
  mul_nonneg (by positivity) (primeWeight_nonneg _)

theorem wt_le_log (d a i : ℕ) (hd : 0 < d) : wt d a i ≤ Real.log ((d * i + a : ℕ) : ℝ) := by
  unfold wt
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (d.totient : ℝ) / d ≤ 1 := by
    rw [div_le_one hd']
    exact_mod_cast Nat.totient_le d
  have h0 : 0 ≤ (d.totient : ℝ) / d := by positivity
  have h2 := primeWeight_nonneg (d * i + a)
  have h3 := primeWeight_le_log (d * i + a)
  nlinarith

theorem nu_eq_wt (d a N : ℕ) (x : ZMod N) :
    PrimeLocalCompatibleColors.nu d a N x = wt d a x.val := rfl

theorem totient_mul_of_dvd (d e : ℕ) (he : e ∣ d) (he0 : 0 < e) :
    (d * e).totient = d.totient * e := by
  have h := Nat.totient_gcd_mul_totient_mul d e
  rw [Nat.gcd_eq_right he] at h
  have hφ : 0 < e.totient := Nat.totient_pos.mpr he0
  have h2 : e.totient * (d * e).totient = e.totient * (d.totient * e) := by
    rw [h]
    ring
  exact Nat.eq_of_mul_eq_mul_left hφ h2

theorem wt_class (d a e r i : ℕ) (hd : 0 < d) (he : e ∣ d) (he0 : 0 < e) :
    wt d a (r + e * i) = wt (d * e) (a + d * r) i := by
  unfold wt
  have h1 : d * (r + e * i) + a = d * e * i + (a + d * r) := by ring
  rw [h1, totient_mul_of_dvd d e he he0]
  congr 1
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
  push_cast
  field_simp

/-- The error of replacing one low cutoff by a larger one. -/
noncomputable def errR (R : ℕ) : ℝ := ((R : ℝ) + 1) * Real.log ((R : ℝ) + 1)

theorem errR_nonneg (R : ℕ) : 0 ≤ errR R := by
  unfold errR
  have h1 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

theorem low_part_le (d a R y : ℕ) (hd : 0 < d) :
    ∑ i ∈ range y, (if d * i + a ≤ R then wt d a i else 0) ≤ errR R := by
  have h1 : ∀ i ∈ range y, (if d * i + a ≤ R then wt d a i else 0) ≤
      (if i < R + 1 then Real.log ((R : ℝ) + 1) else 0) := by
    intro i _
    by_cases hc : d * i + a ≤ R
    · have hi : i < R + 1 := by
        have : i ≤ d * i := Nat.le_mul_of_pos_left i hd
        omega
      rw [if_pos hc, if_pos hi]
      refine le_trans (wt_le_log d a i hd) ?_
      rcases Nat.eq_zero_or_pos (d * i + a) with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          linarith)
      · apply Real.log_le_log (by exact_mod_cast h0)
        have : ((d * i + a : ℕ) : ℝ) ≤ R := by exact_mod_cast hc
        linarith
    · rw [if_neg hc]
      split_ifs
      · exact Real.log_nonneg (by
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          linarith)
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold errR
  have hlog : 0 ≤ Real.log ((R : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    linarith)
  apply mul_le_mul_of_nonneg_right _ hlog
  have hcard : ((range y).filter (fun i => i < R + 1)).card ≤ R + 1 := by
    calc ((range y).filter (fun i => i < R + 1)).card ≤ (range (R + 1)).card := by
          apply Finset.card_le_card
          intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr hi.2
      _ = R + 1 := Finset.card_range _
  exact_mod_cast hcard

open scoped Classical in
/-- Prefix masses of a dense set of primes in a class, from the verified dense weight lemma. -/
theorem prefix_lower {A : Set ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    {d a : ℕ} (hd2 : 2 ≤ d) (ha1 : 1 ≤ a) (had : a < d) (hcop : a.Coprime d)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hdense : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X ≥ T,
      (θ - ε) * (((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a)).card : ℝ) ≤
        ((((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a)).filter (fun p => p ∈ A)).card : ℝ))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hγ : 0 < γ) :
    ∃ Y₀ : ℕ, ∀ y R : ℕ, Y₀ ≤ y → ⌊(y : ℝ) ^ (1 / 20 : ℝ)⌋₊ ≤ R →
      (θ - γ - 3 * κ) * (y : ℝ) - errR R ≤
        ∑ i ∈ range y, (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) := by
  obtain ⟨N₀, hN₀⟩ := PrimeLocalCompatibleColors.dense_weight_lower hA hd2 ha1 had hcop hθ0 hθ1
    hdense hκ0 hκ1 hγ
  refine ⟨max N₀ 1, ?_⟩
  intro y R hy hR
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  haveI : NeZero y := ⟨by omega⟩
  have h := hN₀ y (le_trans (le_max_left _ _) hy)
  dsimp only at h
  obtain ⟨_, _, _, havg⟩ := h
  unfold PolynomialTransfer.E at havg
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy1
  rw [le_div_iff₀ hyr, sum_G_eq_range] at havg
  have hd0 : 0 < d := by omega
  -- compare termwise
  have hterm : ∀ i ∈ range y,
      (if d * ((i : ℕ) : ZMod y).val + a ∈ A ∧
          ⌊(y : ℝ) ^ (1 / 20 : ℝ)⌋₊ < d * ((i : ℕ) : ZMod y).val + a ∧
          d * ((i : ℕ) : ZMod y).val + a ≤ ⌊(1 - κ) * ((d * y : ℕ) : ℝ)⌋₊
        then PrimeLocalCompatibleColors.nu d a y ((i : ℕ) : ZMod y) else 0) ≤
      (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) +
        (if d * i + a ≤ R then wt d a i else 0) := by
    intro i hi
    rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
    have hw := wt_nonneg d a i
    by_cases h1 : d * i + a ∈ A ∧ ⌊(y : ℝ) ^ (1 / 20 : ℝ)⌋₊ < d * i + a ∧
        d * i + a ≤ ⌊(1 - κ) * ((d * y : ℕ) : ℝ)⌋₊
    · rw [if_pos h1, nu_eq_wt, ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
      by_cases h2 : d * i + a ≤ R
      · rw [if_pos h2]
        split_ifs <;> linarith
      · rw [if_neg h2, if_pos ⟨h1.1, by omega⟩]
        linarith
    · rw [if_neg h1]
      split_ifs <;> linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hlow := low_part_le d a R y hd0
  linarith

open scoped Classical in
/-- Class-initial-segment masses: the same for the indices in a residue class modulo a divisor of `d`. -/
theorem class_prefix_lower {A : Set ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    {d a : ℕ} (hd2 : 2 ≤ d) (ha1 : 1 ≤ a) (had : a < d) (hcop : a.Coprime d)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hdense : ∀ d' r' : ℕ, 0 < d' → r' < d' → Nat.Coprime r' d' → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℕ, ∀ X ≥ T,
      (θ - ε) * (((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d' = r')).card : ℝ) ≤
        ((((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d' = r')).filter (fun p => p ∈ A)).card : ℝ))
    {κ γ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hγ : 0 < γ)
    (e r : ℕ) (he0 : 0 < e) (hed : e ∣ d) (hr : r < e) :
    ∃ Y₀ : ℕ, ∀ y R : ℕ, Y₀ ≤ y / e → ⌊((y / e : ℕ) : ℝ) ^ (1 / 20 : ℝ)⌋₊ ≤ R →
      (θ - γ - 3 * κ) * ((y / e : ℕ) : ℝ) - errR R ≤
        ∑ i ∈ (range y).filter (fun i => i % e = r),
          (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) := by
  have hd0 : 0 < d := by omega
  have hde2 : 2 ≤ d * e := le_trans hd2 (Nat.le_mul_of_pos_right d he0)
  have ha1' : 1 ≤ a + d * r := by omega
  have had' : a + d * r < d * e := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have : d * r ≤ d * e' := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcop' : (a + d * r).Coprime (d * e) := by
    have h1 : (a + d * r).Coprime d := (Nat.coprime_add_mul_left_left a d r).mpr hcop
    exact Nat.Coprime.mul_right h1 (Nat.Coprime.coprime_dvd_right hed h1)
  obtain ⟨Y₀, hY₀⟩ := prefix_lower hA hde2 ha1' had' hcop' hθ0 hθ1
    (hdense (d * e) (a + d * r) (by omega) had' hcop') hκ0 hκ1 hγ
  refine ⟨Y₀, ?_⟩
  intro y R hy hR
  have h := hY₀ (y / e) R hy hR
  refine le_trans h ?_
  -- reindex the class
  have hinj : ∀ i₁ ∈ range (y / e), ∀ i₂ ∈ range (y / e), r + e * i₁ = r + e * i₂ → i₁ = i₂ := by
    intro i₁ _ i₂ _ h12
    have : e * i₁ = e * i₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left he0 this
  have himg : ∑ i ∈ range (y / e),
      (if d * e * i + (a + d * r) ∈ A ∧ R < d * e * i + (a + d * r) then wt (d * e) (a + d * r) i
        else 0) =
      ∑ i' ∈ (range (y / e)).image (fun i => r + e * i),
        (if d * i' + a ∈ A ∧ R < d * i' + a then wt d a i' else 0) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : d * (r + e * i) + a = d * e * i + (a + d * r) := by ring
    rw [h1, wt_class d a e r i hd0 hed he0]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i' hi'
    rw [Finset.mem_image] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · have h1 : e * (i + 1) ≤ e * (y / e) := Nat.mul_le_mul_left e (by omega)
      have h2 : e * (y / e) ≤ y := Nat.mul_div_le y e
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hr
  · intro i' _ _
    split_ifs
    · exact wt_nonneg d a i'
    · exact le_rfl

/-- The full weight has initial-segment sums at most twice the length. -/
theorem nu_prefix_upper {d a : ℕ} (hd : 1 ≤ d) (ha : a < d) (hcop : a.Coprime d)
    {z : ℕ} (hz : 2 ≤ z) (hprimes : ∀ p : ℕ, p.Prime → p ≤ z → p ∣ d)
    {εν : ℝ} (hzε : 2 / (z : ℝ) ≤ εν) (hεν1 : εν ≤ 1) :
    ∃ S₀ : ℕ, ∀ s : ℕ, S₀ ≤ s → ∑ i ∈ range s, wt d a i ≤ 2 * (s : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := PrimeLocalCompatibleColors.nu_fourier_decay hd ha hcop hz hprimes hzε
  refine ⟨max N₀ 1, ?_⟩
  intro s hs
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  haveI : NeZero s := ⟨by omega⟩
  have h := E_le_of_majorant (PrimeLocalCompatibleColors.nu d a s) εν
    (hN₀ s (le_trans (le_max_left _ _) hs))
  unfold PolynomialTransfer.E at h
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs1
  rw [div_le_iff₀ hsr, sum_G_eq_range] at h
  have hterm : ∑ i ∈ range s, PrimeLocalCompatibleColors.nu d a s ((i : ℕ) : ZMod s) =
      ∑ i ∈ range s, wt d a i :=
    Finset.sum_congr rfl fun i hi => by
      rw [nu_eq_wt, ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
  rw [hterm] at h
  nlinarith

open scoped Classical in
/-- The weighted model of a set of primes in the class `a` modulo `d`: indices below `L` whose
prime exceeds the cutoff `R`. -/
noncomputable def fA (A : Set ℕ) (d a R L : ℕ) (i : ℕ) : ℝ :=
  if d * i + a ∈ A ∧ R < d * i + a ∧ i < L then wt d a i else 0

theorem fA_nonneg (A : Set ℕ) (d a R L i : ℕ) : 0 ≤ fA A d a R L i := by
  unfold fA
  split_ifs
  · exact wt_nonneg d a i
  · exact le_rfl

theorem fA_le_wt (A : Set ℕ) (d a R L i : ℕ) : fA A d a R L i ≤ wt d a i := by
  unfold fA
  split_ifs
  · exact le_rfl
  · exact wt_nonneg d a i

open scoped Classical in
theorem fA_eq_of_lt (A : Set ℕ) (d a R L i : ℕ) (hi : i < L) :
    fA A d a R L i = if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0 := by
  unfold fA
  by_cases h : d * i + a ∈ A ∧ R < d * i + a
  · rw [if_pos h, if_pos ⟨h.1, h.2, hi⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

open scoped Classical in
/-- The convolution of two prime models at a target is at most the number of representations
times the square of the logarithm. -/
theorem conv_le_reps {N : ℕ} [NeZero N] (A B : Set ℕ) (d a c R N' t : ℕ) (hd : 0 < d)
    (hN : 2 * N' ≤ N) (ht : t < N') :
    (N : ℝ) * PolynomialTransfer.conv (fun x : ZMod N => fA A d a R N' x.val)
        (fun x : ZMod N => fA B d c R N' x.val) ((t : ℕ) : ZMod N) ≤
      (Real.log ((d * t + (a + c) : ℕ) : ℝ)) ^ 2 *
        (((range (d * t + (a + c) + 1)).filter
          (fun p => p ∈ A ∧ d * t + (a + c) - p ∈ B)).card : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = d * t + (a + c) := ⟨_, rfl⟩
  rw [← hn]
  have hconv : (N : ℝ) * PolynomialTransfer.conv (fun x : ZMod N => fA A d a R N' x.val)
      (fun x : ZMod N => fA B d c R N' x.val) ((t : ℕ) : ZMod N) =
      ∑ x : ZMod N, fA A d a R N' x.val * fA B d c R N' (((t : ℕ) : ZMod N) - x).val := by
    unfold PolynomialTransfer.conv PolynomialTransfer.E
    field_simp
  rw [hconv, sum_G_eq_range]
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ,
      S = (range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B) := ⟨_, rfl⟩
  rw [← hS]
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hterm : ∀ i ∈ range N, fA A d a R N' (((i : ℕ) : ZMod N)).val *
      fA B d c R N' (((t : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)).val ≤
      (if d * i + a ∈ S then (Real.log (n : ℝ)) ^ 2 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ZMod.val_cast_of_lt hi]
    obtain ⟨w, hw⟩ : ∃ w : ZMod N, w = ((t : ℕ) : ZMod N) - ((i : ℕ) : ZMod N) := ⟨_, rfl⟩
    rw [← hw]
    have hpos : 0 ≤ (if d * i + a ∈ S then (Real.log (n : ℝ)) ^ 2 else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    by_cases h1 : d * i + a ∈ A ∧ R < d * i + a ∧ i < N'
    · by_cases h2 : d * w.val + c ∈ B ∧ R < d * w.val + c ∧ w.val < N'
      · have hsum : (((i : ℕ) : ZMod N)).val + w.val < N := by
          rw [ZMod.val_cast_of_lt hi]
          omega
        have hadd := ZMod.val_add_of_lt hsum
        have hiw : ((i : ℕ) : ZMod N) + w = ((t : ℕ) : ZMod N) := by
          rw [hw]
          ring
        rw [hiw, ZMod.val_cast_of_lt (by omega : t < N), ZMod.val_cast_of_lt hi] at hadd
        have hn' : n = d * i + d * w.val + (a + c) := by
          rw [hn, hadd, Nat.mul_add]
        have hmem : d * i + a ∈ S := by
          rw [hS, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, h1.1, ?_⟩
          have e1 : n - (d * i + a) = d * w.val + c := by omega
          rw [e1]
          exact h2.1
        rw [if_pos hmem]
        unfold fA
        rw [if_pos h1, if_pos h2]
        have hp1 : wt d a i ≤ Real.log (n : ℝ) := by
          refine le_trans (wt_le_log d a i hd) ?_
          apply Real.log_le_log
          · have : 0 < d * i + a := by omega
            exact_mod_cast this
          · have : d * i + a ≤ n := by omega
            exact_mod_cast this
        have hp2 : wt d c w.val ≤ Real.log (n : ℝ) := by
          refine le_trans (wt_le_log d c w.val hd) ?_
          apply Real.log_le_log
          · have : 0 < d * w.val + c := by omega
            exact_mod_cast this
          · have : d * w.val + c ≤ n := by omega
            exact_mod_cast this
        rw [sq]
        exact mul_le_mul hp1 hp2 (wt_nonneg _ _ _) hlogn
      · have hz : fA B d c R N' w.val = 0 := by
          unfold fA
          rw [if_neg h2]
        rw [hz, mul_zero]
        exact hpos
    · have hz : fA A d a R N' i = 0 := by
        unfold fA
        rw [if_neg h1]
      rw [hz, zero_mul]
      exact hpos
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hcard : ((range N).filter (fun i => d * i + a ∈ S)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun i => d * i + a)
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h12
      have h3 : d * i₁ = d * i₂ := by
        have : d * i₁ + a = d * i₂ + a := h12
        omega
      exact Nat.eq_of_mul_eq_mul_left hd h3
  exact_mod_cast hcard

open scoped Classical in
/-- A class-initial-segment lower bound for the dense model of a prime model. -/
theorem model_class_lower {N : ℕ} [NeZero N] (A : Set ℕ) (d a R N' : ℕ) (ft : ZMod N → ℝ)
    (hft0 : ∀ x, 0 ≤ ft x) (ρ : ℝ)
    (hclose : ∀ r, ‖PolynomialTransfer.F ft r -
      PolynomialTransfer.F (fun x : ZMod N => fA A d a R N' x.val) r‖ ≤ ρ)
    (e r s y : ℕ) (hr : r < e) (hs : 0 < s) (hy : y ≤ N') (hN' : N' ≤ N) (hsy : 2 * s ≤ y)
    (lo : ℝ)
    (hlow : lo ≤ ∑ i ∈ (range (y - s)).filter (fun i => i % e = r),
      (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0))
    (hup : ∑ i ∈ range s, wt d a i ≤ 2 * (s : ℝ))
    (Q : ℝ) (hQ1 : 1 ≤ Q)
    (hQ : (((range (y - s)).filter (fun i => i % e = r)).card : ℝ) ≤
      Q * (((range s).filter (fun j => j % e = 0)).card : ℝ)) :
    lo - 2 * (s : ℝ) - (N : ℝ) * ρ * Q ≤
      ∑ i ∈ (range y).filter (fun i => i % e = r), ft ((i : ℕ) : ZMod N) := by
  have ht := trap_transfer (fun x : ZMod N => fA A d a R N' x.val) ft
    (fun x => fA_nonneg A d a R N' x.val) hft0 ρ hclose e y s r hr hs (hy.trans hN') (by omega)
    Q hQ1 hQ
  have hval : ∀ i ∈ (Ico s (y - s)).filter (fun i => i % e = r),
      fA A d a R N' (((i : ℕ) : ZMod N)).val =
        (if i % e = r then (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) else 0) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have hiN : i < N := by omega
    rw [ZMod.val_cast_of_lt hiN, fA_eq_of_lt A d a R N' i (by omega), if_pos hi.2]
  have h1 : ∑ i ∈ (Ico s (y - s)).filter (fun i => i % e = r),
      fA A d a R N' (((i : ℕ) : ZMod N)).val =
      ∑ i ∈ Ico s (y - s),
        (if i % e = r then (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) else 0) := by
    rw [Finset.sum_congr rfl hval, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have h2 := Finset.sum_range_add_sum_Ico
    (fun i => if i % e = r then (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) else 0)
    (show s ≤ y - s by omega)
  have h3 : ∑ i ∈ range s,
      (if i % e = r then (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) else 0) ≤
      ∑ i ∈ range s, wt d a i := by
    apply Finset.sum_le_sum
    intro i _
    have hw := wt_nonneg d a i
    split_ifs <;> linarith
  have h4 : ∑ i ∈ range (y - s),
      (if i % e = r then (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) else 0) =
      ∑ i ∈ (range (y - s)).filter (fun i => i % e = r),
        (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0) := by
    rw [Finset.sum_filter]
  rw [h1] at ht
  rw [h4] at h2
  linarith

theorem exists_uniform_threshold (n : ℕ) (P : ℕ → ℕ → Prop)
    (hmono : ∀ r Y Y', Y ≤ Y' → P r Y → P r Y') (h : ∀ r < n, ∃ Y, P r Y) :
    ∃ Y, ∀ r < n, P r Y := by
  induction n with
  | zero => exact ⟨0, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ n ih =>
    obtain ⟨Y₁, hY₁⟩ := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    obtain ⟨Y₂, hY₂⟩ := h n (Nat.lt_succ_self n)
    refine ⟨max Y₁ Y₂, fun r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h1 | h1
    · exact hmono r Y₁ _ (le_max_left _ _) (hY₁ r h1)
    · rw [h1]
      exact hmono n Y₂ _ (le_max_right _ _) hY₂

theorem nat_div_bounds (n e : ℕ) (he : 0 < e) :
    (n : ℝ) / e - 1 ≤ ((n / e : ℕ) : ℝ) ∧ ((n / e : ℕ) : ℝ) ≤ (n : ℝ) / e := by
  have h1 := Nat.div_add_mod n e
  have h2 := Nat.mod_lt n he
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h3 : (n : ℝ) = e * ((n / e : ℕ) : ℝ) + ((n % e : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h4 : ((n % e : ℕ) : ℝ) < e := by exact_mod_cast h2
  have h5 : (0 : ℝ) ≤ ((n % e : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : (n : ℝ) / e = ((n / e : ℕ) : ℝ) + ((n % e : ℕ) : ℝ) / e := by
    rw [h3]
    field_simp
  have h7 : ((n % e : ℕ) : ℝ) / e < 1 := by
    rw [div_lt_one he']
    exact h4
  have h8 : 0 ≤ ((n % e : ℕ) : ℝ) / e := div_nonneg h5 he'.le
  constructor <;> linarith

/-- The cutoff error is negligible. -/
theorem errR_small (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (N : ℕ) (hN : (17 / τ) ^ 3 ≤ (N : ℝ)) :
    errR ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ ≤ τ * N := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hR]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hRle : (R : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [hR]
    exact Nat.floor_le (Real.rpow_nonneg hN0 _)
  have hR20 : (R : ℝ) ^ 20 ≤ N := by
    have h1 : (R : ℝ) ^ 20 ≤ ((N : ℝ) ^ (1 / 20 : ℝ)) ^ 20 := pow_le_pow_left₀ hr0 hRle 20
    have h2 : ((N : ℝ) ^ (1 / 20 : ℝ)) ^ 20 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    rw [h2] at h1
    exact h1
  have herr : errR R ≤ ((R : ℝ) + 1) * R := by
    unfold errR
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (R : ℝ) + 1 by linarith)
    linarith
  have h17 : (0 : ℝ) < 17 / τ := by positivity
  have h17' : (17 : ℝ) ≤ 17 / τ := by
    rw [le_div_iff₀ hτ]
    nlinarith
  rcases le_or_gt (R : ℝ) (17 / τ) with hcase | hcase
  · -- R is bounded
    have h1 : ((R : ℝ) + 1) * R ≤ (17 / τ + 1) * (17 / τ) :=
      mul_le_mul (by linarith) hcase hr0 (by linarith)
    have h2 : (17 / τ + 1) * (17 / τ) ≤ τ * (17 / τ) ^ 3 := by
      have e : τ * (17 / τ) ^ 3 = 17 * (17 / τ) ^ 2 := by
        field_simp
      rw [e]
      nlinarith [sq_nonneg (17 / τ)]
    have h3 : τ * (17 / τ) ^ 3 ≤ τ * N := mul_le_mul_of_nonneg_left hN hτ.le
    linarith
  · -- R is large
    have hR1 : (1 : ℝ) ≤ R := by linarith
    have h1 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 20 := pow_le_pow_right₀ hR1 (by norm_num)
    have h2 : (R : ℝ) ^ 2 * (17 / τ) ≤ (R : ℝ) ^ 3 := by
      have e : (R : ℝ) ^ 3 = (R : ℝ) ^ 2 * R := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hcase.le (sq_nonneg _)
    have h3 : (R : ℝ) ^ 2 * (17 / τ) ≤ N := by linarith
    have h4 : (R : ℝ) ^ 2 * 17 ≤ τ * N := by
      have e : (R : ℝ) ^ 2 * (17 / τ) = (R : ℝ) ^ 2 * 17 / τ := by ring
      rw [e, div_le_iff₀ hτ] at h3
      linarith
    have h5 : ((R : ℝ) + 1) * R ≤ 2 * (R : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (R : ℝ)]

theorem floor_rpow_mono (x y : ℕ) (h : x ≤ y) :
    ⌊(x : ℝ) ^ (1 / 20 : ℝ)⌋₊ ≤ ⌊(y : ℝ) ^ (1 / 20 : ℝ)⌋₊ :=
  Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast h) (by norm_num))

open scoped Classical in
/-- The normalised dense model inherits the class-initial-segment densities of the prime model. -/
theorem normalized_class_lower {N : ℕ} [NeZero N] (A : Set ℕ) (d a R N' : ℕ) (ft : ZMod N → ℝ)
    (τ₀ ρ θ : ℝ) (j dc s e r y : ℕ)
    (hft : ∀ x, 0 ≤ ft x ∧ ft x ≤ 1 + τ₀)
    (hclose : ∀ r, ‖PolynomialTransfer.F ft r -
      PolynomialTransfer.F (fun x : ZMod N => fA A d a R N' x.val) r‖ ≤ ρ)
    (hτ₀ : 0 < τ₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hτ₀j : 100 * τ₀ * j * dc ≤ 1) (hj : 0 < j) (he0 : 0 < e) (hedc : e ≤ dc) (hr : r < e)
    (hN : N = 2 * N') (hy : y ≤ N') (hy4 : N' ≤ 4 * y)
    (hs1 : τ₀ * (N' : ℝ) ≤ s) (hs2 : (s : ℝ) ≤ 2 * τ₀ * N') (hs3 : 2 * e + 2 ≤ s)
    (herr : errR R ≤ 2 * τ₀ * N')
    (hρ : 8 * ρ ≤ τ₀ ^ 2)
    (hup : ∑ i ∈ range s, wt d a i ≤ 2 * (s : ℝ))
    (hlow : (θ - τ₀ - 3 * τ₀) * (((y - s) / e : ℕ) : ℝ) - errR R ≤
      ∑ i ∈ (range (y - s)).filter (fun i => i % e = r),
        (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0)) :
    (θ * (y : ℝ) - (N' : ℝ) / j) / e ≤
      ∑ i ∈ (range y).filter (fun i => i % e = r), ft ((i : ℕ) : ZMod N) / (1 + τ₀) := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he0
  have hdcr : (e : ℝ) ≤ dc := by exact_mod_cast hedc
  have hN'0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg N'
  have hsr : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hje : (1 : ℝ) ≤ (j : ℝ) * e := one_le_mul_of_one_le_of_one_le hjr her
  have hτ₀je : 100 * τ₀ * ((j : ℝ) * e) ≤ 1 := by
    have h1 : (j : ℝ) * e ≤ (j : ℝ) * dc := mul_le_mul_of_nonneg_left hdcr (by linarith)
    have h2 : 100 * τ₀ * j * dc = 100 * τ₀ * ((j : ℝ) * dc) := by ring
    have h3 : 100 * τ₀ * ((j : ℝ) * e) ≤ 100 * τ₀ * ((j : ℝ) * dc) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hτ₀100 : 100 * τ₀ ≤ 1 := by
    have h1 : 100 * τ₀ * 1 ≤ 100 * τ₀ * ((j : ℝ) * e) :=
      mul_le_mul_of_nonneg_left hje (by positivity)
    linarith
  have hs_e : 2 * (e : ℝ) + 2 ≤ s := by exact_mod_cast hs3
  have hs50 : 50 * s ≤ N' := by
    have h1 : 100 * τ₀ * (N' : ℝ) ≤ 1 * N' := mul_le_mul_of_nonneg_right hτ₀100 hN'0
    have : (50 : ℝ) * s ≤ N' := by linarith
    exact_mod_cast this
  have hsy : 2 * s ≤ y := by omega
  have hspos : 0 < s := by omega
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (hclose 0)
  -- the constant Q
  have hQ1 : (1 : ℝ) ≤ 4 / τ₀ := by
    rw [le_div_iff₀ hτ₀]
    linarith
  have hcardI := (card_class_bounds (y - s) e r he0).2
  have hcardJ := (card_class_bounds s e 0 he0).1
  rw [Nat.mod_eq_of_lt hr] at hcardI
  rw [Nat.zero_mod] at hcardJ
  have hys : ((y - s : ℕ) : ℝ) = (y : ℝ) - s := by
    rw [Nat.cast_sub (by omega)]
  have hyr : (y : ℝ) ≤ N' := by exact_mod_cast hy
  have hy4r : (N' : ℝ) ≤ 4 * y := by exact_mod_cast hy4
  have hQ : (((range (y - s)).filter (fun i => i % e = r)).card : ℝ) ≤
      (4 / τ₀) * (((range s).filter (fun j => j % e = 0)).card : ℝ) := by
    have h1 : ((y - s : ℕ) : ℝ) / e + 1 ≤ (N' : ℝ) / e + 1 := by
      have : ((y - s : ℕ) : ℝ) ≤ N' := by rw [hys]; linarith
      have := div_le_div_of_nonneg_right this (by linarith : (0 : ℝ) ≤ e)
      linarith
    have h2 : (s : ℝ) / (2 * e) ≤ (s : ℝ) / e - 1 := by
      have h3 : (s : ℝ) / e - (s : ℝ) / (2 * e) = (s : ℝ) / (2 * e) := by
        field_simp
        ring
      have h4 : (1 : ℝ) ≤ (s : ℝ) / (2 * e) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      linarith
    have h5 : (N' : ℝ) / e + 1 ≤ (4 / τ₀) * ((s : ℝ) / (2 * e)) := by
      have h6 : (4 / τ₀) * ((s : ℝ) / (2 * e)) = 2 * ((s : ℝ) / τ₀) / e := by
        field_simp
        ring
      have h7 : (N' : ℝ) ≤ (s : ℝ) / τ₀ := by
        rw [le_div_iff₀ hτ₀]
        linarith
      have h8 : (N' : ℝ) / e ≤ ((s : ℝ) / τ₀) / e :=
        div_le_div_of_nonneg_right h7 (by linarith)
      have h9 : (1 : ℝ) ≤ (N' : ℝ) / e := by
        rw [le_div_iff₀ (by linarith)]
        have hs50r : (50 : ℝ) * s ≤ N' := by exact_mod_cast hs50
        linarith
      have h10 : 2 * ((s : ℝ) / τ₀) / e = 2 * (((s : ℝ) / τ₀) / e) := by ring
      rw [h6, h10]
      linarith
    have h11 : (4 / τ₀) * ((s : ℝ) / (2 * e)) ≤
        (4 / τ₀) * (((range s).filter (fun j => j % e = 0)).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- the model lower bound
  have hmcl := model_class_lower A d a R N' ft (fun x => (hft x).1) ρ hclose e r s y hr hspos hy
    (by omega) hsy _ hlow hup (4 / τ₀) hQ1 hQ
  -- normalisation
  have hnorm : ∑ i ∈ (range y).filter (fun i => i % e = r), ft ((i : ℕ) : ZMod N) - τ₀ * (y : ℝ) ≤
      ∑ i ∈ (range y).filter (fun i => i % e = r), ft ((i : ℕ) : ZMod N) / (1 + τ₀) := by
    have hpt : ∀ i ∈ (range y).filter (fun i => i % e = r),
        ft ((i : ℕ) : ZMod N) - τ₀ ≤ ft ((i : ℕ) : ZMod N) / (1 + τ₀) := by
      intro i _
      obtain ⟨h0, h1⟩ := hft ((i : ℕ) : ZMod N)
      rw [le_div_iff₀ (by linarith)]
      have hprod := mul_nonneg hτ₀.le (sub_nonneg.mpr h1)
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (((range y).filter (fun i => i % e = r)).card : ℝ) ≤ y := by
      have : ((range y).filter (fun i => i % e = r)).card ≤ y := by
        calc ((range y).filter (fun i => i % e = r)).card ≤ (range y).card := Finset.card_filter_le _ _
          _ = y := Finset.card_range y
      exact_mod_cast this
    have hcτ := mul_le_mul_of_nonneg_right hcard hτ₀.le
    linarith
  -- numerics
  obtain ⟨hX1, hX2⟩ := nat_div_bounds (y - s) e he0
  rw [hys] at hX1 hX2
  have hXterm : (θ - τ₀ - 3 * τ₀) * (((y : ℝ) - s) / e) - 1 ≤
      (θ - τ₀ - 3 * τ₀) * (((y - s) / e : ℕ) : ℝ) := by
    rcases le_total 0 (θ - τ₀ - 3 * τ₀) with hsign | hsign
    · have h1 : (θ - τ₀ - 3 * τ₀) * (((y : ℝ) - s) / e - 1) ≤
          (θ - τ₀ - 3 * τ₀) * (((y - s) / e : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hX1 hsign
      have hc1 : θ - τ₀ - 3 * τ₀ ≤ 1 := by linarith
      linarith
    · have h1 : (θ - τ₀ - 3 * τ₀) * (((y : ℝ) - s) / e) ≤
          (θ - τ₀ - 3 * τ₀) * (((y - s) / e : ℕ) : ℝ) := mul_le_mul_of_nonpos_left hX2 hsign
      linarith
  have hNρQ : (N : ℝ) * ρ * (4 / τ₀) ≤ τ₀ * N' := by
    have hNc : (N : ℝ) = 2 * N' := by rw [hN]; push_cast; ring
    rw [hNc]
    have e1 : 2 * (N' : ℝ) * ρ * (4 / τ₀) = (8 * ρ) * N' / τ₀ := by ring
    rw [e1, div_le_iff₀ hτ₀]
    have hprod := mul_le_mul_of_nonneg_right hρ hN'0
    linarith
  have hmain : θ * (y : ℝ) / e - (s : ℝ) - 4 * τ₀ * N' ≤ (θ - τ₀ - 3 * τ₀) * (((y : ℝ) - s) / e) := by
    have e1 : (θ - τ₀ - 3 * τ₀) * (((y : ℝ) - s) / e) =
        θ * (y : ℝ) / e - θ * ((s : ℝ) / e) - 4 * τ₀ * (((y : ℝ) - s) / e) := by ring
    rw [e1]
    have h1 : (s : ℝ) / e ≤ s := div_le_self hsr her
    have h2 : θ * ((s : ℝ) / e) ≤ s := by
      have : θ * ((s : ℝ) / e) ≤ 1 * ((s : ℝ) / e) :=
        mul_le_mul_of_nonneg_right hθ1 (div_nonneg hsr (by linarith))
      linarith
    have h3 : ((y : ℝ) - s) / e ≤ N' := by
      have h4 : ((y : ℝ) - s) / e ≤ (y : ℝ) - s := div_le_self (by
        have : (s : ℝ) ≤ y := by
          have : s ≤ y := by omega
          exact_mod_cast this
        linarith) her
      linarith
    have hprod := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 4 * τ₀)
    linarith
  have hτN1 : 1 ≤ τ₀ * (N' : ℝ) := by linarith
  have hfinal : (θ * (y : ℝ) - (N' : ℝ) / j) / e ≤ θ * (y : ℝ) / e - 15 * τ₀ * N' := by
    have e1 : (θ * (y : ℝ) - (N' : ℝ) / j) / e = θ * (y : ℝ) / e - (N' : ℝ) / ((j : ℝ) * e) := by
      field_simp
    rw [e1]
    have h1 : 15 * τ₀ * (N' : ℝ) ≤ (N' : ℝ) / ((j : ℝ) * e) := by
      rw [le_div_iff₀ (by linarith)]
      have : 15 * τ₀ * (N' : ℝ) * ((j : ℝ) * e) = (15 * τ₀ * ((j : ℝ) * e)) * N' := by ring
      rw [this]
      have h0 : 0 ≤ τ₀ * ((j : ℝ) * e) := by positivity
      have h15 : 15 * τ₀ * ((j : ℝ) * e) ≤ 1 := by linarith
      have hprod := mul_le_mul_of_nonneg_right h15 hN'0
      linarith
    linarith
  have hτy : τ₀ * (y : ℝ) ≤ τ₀ * N' := mul_le_mul_of_nonneg_left hyr hτ₀.le
  linarith

/-- The interval convolution of the normalised models is bounded by the cyclic convolution. -/
theorem conv_model_le {N : ℕ} [NeZero N] (ft gt : ZMod N → ℝ) (τ₀ : ℝ) (hτ₀ : 0 < τ₀)
    (hft : ∀ x, 0 ≤ ft x) (hgt : ∀ x, 0 ≤ gt x) (t : ℕ) (ht : t < N) :
    ∑ i ∈ range (t + 1), (ft ((i : ℕ) : ZMod N) / (1 + τ₀)) *
        (gt (((t - i : ℕ) : ℕ) : ZMod N) / (1 + τ₀)) ≤
      (N : ℝ) * PolynomialTransfer.conv ft gt ((t : ℕ) : ZMod N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hconv : (N : ℝ) * PolynomialTransfer.conv ft gt ((t : ℕ) : ZMod N) =
      ∑ x : ZMod N, ft x * gt (((t : ℕ) : ZMod N) - x) := by
    unfold PolynomialTransfer.conv PolynomialTransfer.E
    field_simp
  rw [hconv, sum_G_eq_range]
  have hsub : range (t + 1) ⊆ range N := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  refine le_trans (Finset.sum_le_sum (fun i hi => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_nonneg (hft _) (hgt _)))
  rw [Finset.mem_range] at hi
  have hcast : (((t - i : ℕ) : ℕ) : ZMod N) = ((t : ℕ) : ZMod N) - ((i : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast]
  have h0 := hft ((i : ℕ) : ZMod N)
  have h1 := hgt (((t : ℕ) : ZMod N) - ((i : ℕ) : ZMod N))
  have e : ft ((i : ℕ) : ZMod N) / (1 + τ₀) * (gt (((t : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) / (1 + τ₀)) =
      ft ((i : ℕ) : ZMod N) * gt (((t : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) / ((1 + τ₀) * (1 + τ₀)) := by
    field_simp
  rw [e]
  apply div_le_self (mul_nonneg h0 h1)
  nlinarith

open scoped Classical in
set_option maxHeartbeats 4000000 in
/-- The bound for one pair of residue classes. -/
theorem per_class (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (k j : ℕ) (hk : 4 ≤ k) (hj : 164 * (k.factorial : ℝ) < j * min α β)
    (Mabs : ℝ)
    (hlp : ∀ d a N : ℕ, [NeZero N] → 1 ≤ a → a < d → d ≤ N → a.Coprime d →
      ∀ g : ZMod N → ℝ, (∀ x, 0 ≤ g x) →
        (∀ x, g x ≤ 50 * PrimeLocalCompatibleColors.sieveBeta d a
          ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ (x.val : ℤ)) →
        ∑ r : ZMod N, ‖PolynomialTransfer.F g r‖ ^ (15 / 4 : ℝ) ≤ Mabs ^ (15 / 4 : ℝ))
    (τ₀ : ℝ) (hτ₀ : 0 < τ₀) (hτ₀j : 100 * τ₀ * j * k.factorial ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ) (hρQ : 8 * ρ ≤ τ₀ ^ 2)
    (m Rmax : ℕ) (hm : 8 ≤ ρ * m) (hRmax : 2 * Mabs ^ (15 / 4 : ℝ) / ρ ^ (15 / 4 : ℝ) ≤ Rmax)
    (η₃ : ℝ) (hη₃ : (4 * ρ) ^ (1 / 8 : ℝ) * Mabs ^ (15 / 4 : ℝ) ≤ η₃ * τ₀ ^ 2)
    (εν : ℝ) (hενK : 2 * ((((2 * m + 1) ^ 2) ^ Rmax : ℕ) : ℝ) * εν ≤ τ₀) (hεν1 : εν ≤ 1)
    (z : ℕ) (hz2 : 2 ≤ z) (hzε : 2 / (z : ℝ) ≤ εν)
    (d : ℕ) (hd2 : 2 ≤ d) (hprimes : ∀ p : ℕ, p.Prime → p ≤ z → p ∣ d) (hdc : k.factorial ∣ d)
    (c₀ : ℝ) (hc₀0 : 0 ≤ c₀) (hc₀ : c₀ * d ≤ τ₀)
    (A B : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) (hB : ∀ p ∈ B, Nat.Prime p)
    (hdA : ∀ d' r' : ℕ, 0 < d' → r' < d' → Nat.Coprime r' d' → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℕ, ∀ X ≥ T,
      (α - ε) * (((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d' = r')).card : ℝ) ≤
        ((((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d' = r')).filter (fun p => p ∈ A)).card : ℝ))
    (hdB : ∀ d' r' : ℕ, 0 < d' → r' < d' → Nat.Coprime r' d' → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℕ, ∀ X ≥ T,
      (β - ε) * (((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d' = r')).card : ℝ) ≤
        ((((Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d' = r')).filter (fun p => p ∈ B)).card : ℝ))
    (a c : ℕ) (ha1 : 1 ≤ a) (had : a < d) (hacop : a.Coprime d)
    (hc1 : 1 ≤ c) (hcd : c < d) (hccop : c.Coprime d) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((((Icc ((M + 1) / 2) M).filter (fun n => n % d = (a + c) % d ∧
        (((range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
          c₀ * M / (Real.log M) ^ 2)).card : ℝ)) ≤ (1 / k + 2 * η₃) * ((M / d + 1 : ℕ) : ℝ) := by
  obtain ⟨dc, hdcdef⟩ : ∃ dc : ℕ, dc = k.factorial := ⟨_, rfl⟩
  rw [← hdcdef] at hj hτ₀j hdc
  have hdc0 : 0 < dc := by rw [hdcdef]; exact Nat.factorial_pos k
  have hm0 : 0 < min α β := lt_min hα hβ
  have hα1 : α ≤ 1 := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at hj
      have hdcnn : (0 : ℝ) ≤ (dc : ℝ) := Nat.cast_nonneg dc
      simp at hj
      linarith
    · exact h0
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hdcr : (1 : ℝ) ≤ dc := by exact_mod_cast hdc0
  have hjdc : (1 : ℝ) ≤ (j : ℝ) * dc := one_le_mul_of_one_le_of_one_le hjr hdcr
  have hτ₀100 : 100 * τ₀ ≤ 1 := by
    have h1 : 100 * τ₀ * j * dc = 100 * τ₀ * ((j : ℝ) * dc) := by ring
    have h2 : 100 * τ₀ * 1 ≤ 100 * τ₀ * ((j : ℝ) * dc) :=
      mul_le_mul_of_nonneg_left hjdc (by positivity)
    linarith
  have hτ₀4 : τ₀ ≤ 1 / 4 := by linarith
  -- thresholds
  obtain ⟨N_u, hNu⟩ := PrimeLocalCompatibleColors.dense_weight_lower hA hd2 ha1 had hacop hα.le
    hα1 (hdA d a hd0 had hacop) hτ₀ hτ₀4 hτ₀
  obtain ⟨N_v, hNv⟩ := PrimeLocalCompatibleColors.dense_weight_lower hB hd2 hc1 hcd hccop hβ.le
    hβ1 (hdB d c hd0 hcd hccop) hτ₀ hτ₀4 hτ₀
  obtain ⟨N_fa, hNfa⟩ := PrimeLocalCompatibleColors.nu_fourier_decay (by omega : 1 ≤ d) had hacop
    hz2 hprimes hzε
  obtain ⟨N_fc, hNfc⟩ := PrimeLocalCompatibleColors.nu_fourier_decay (by omega : 1 ≤ d) hcd hccop
    hz2 hprimes hzε
  obtain ⟨S_a, hSa⟩ := nu_prefix_upper (by omega : 1 ≤ d) had hacop hz2 hprimes hzε hεν1
  obtain ⟨S_c, hSc⟩ := nu_prefix_upper (by omega : 1 ≤ d) hcd hccop hz2 hprimes hzε hεν1
  obtain ⟨Y_a, hYa⟩ := class_prefix_lower hA hd2 ha1 had hacop hα.le hα1 hdA hτ₀ hτ₀4 hτ₀ 1 0
    one_pos (one_dvd d) one_pos
  obtain ⟨Y_c, hYc⟩ := class_prefix_lower hB hd2 hc1 hcd hccop hβ.le hβ1 hdB hτ₀ hτ₀4 hτ₀ 1 0
    one_pos (one_dvd d) one_pos
  obtain ⟨Y_r, hYr⟩ := exists_uniform_threshold dc
    (fun r Y => ∀ y R : ℕ, Y ≤ y / dc → ⌊((y / dc : ℕ) : ℝ) ^ (1 / 20 : ℝ)⌋₊ ≤ R →
      (α - τ₀ - 3 * τ₀) * ((y / dc : ℕ) : ℝ) - errR R ≤
        ∑ i ∈ (range y).filter (fun i => i % dc = r),
          (if d * i + a ∈ A ∧ R < d * i + a then wt d a i else 0))
    (fun r Y Y' hYY' hP y R hy hR => hP y R (le_trans hYY' hy) hR)
    (fun r hr => class_prefix_lower hA hd2 ha1 had hacop hα.le hα1 hdA hτ₀ hτ₀4 hτ₀ dc r hdc0
      hdc hr)
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℕ, Kn = ((2 * m + 1) ^ 2) ^ Rmax := ⟨_, rfl⟩
  rw [← hKn] at hενK
  obtain ⟨n₅, hn₅⟩ : ∃ n₅ : ℕ, n₅ = ⌈((S_a : ℝ) + S_c + 2 * dc + 4) / τ₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨n₆, hn₆⟩ : ∃ n₆ : ℕ, n₆ = 8 * (dc * (Y_a + Y_c + Y_r + 2)) := ⟨_, rfl⟩
  obtain ⟨n₇, hn₇⟩ : ∃ n₇ : ℕ, n₇ = ⌈(17 / τ₀) ^ 3⌉₊ := ⟨_, rfl⟩
  obtain ⟨Nmin, hNmin⟩ : ∃ Nmin : ℕ,
      Nmin = N_u + N_v + N_fa + N_fc + d + 2 * Kn + j + 20 + n₅ + n₆ + n₇ := ⟨_, rfl⟩
  refine ⟨d * Nmin, ?_⟩
  intro M hM
  obtain ⟨N', hN'def⟩ : ∃ N' : ℕ, N' = M / d + 1 := ⟨_, rfl⟩
  rw [← hN'def]
  have hN'big : Nmin < N' := by
    rw [hN'def]
    have : Nmin ≤ M / d := (Nat.le_div_iff_mul_le hd0).mpr (by rw [Nat.mul_comm]; exact hM)
    omega
  have hMlt : M < d * N' := by
    rw [hN'def, Nat.mul_add, Nat.mul_one]
    have := Nat.lt_div_mul_add hd0 (a := M)
    rw [Nat.mul_comm] at this
    exact this
  have hdN'le : d * N' ≤ M + d := by
    rw [hN'def, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le M d
    omega
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * N' := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ := ⟨_, rfl⟩
  have hN'r : (0 : ℝ) < N' := by
    have : 0 < N' := by omega
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hNc : (N : ℝ) = 2 * N' := by rw [hNdef]; push_cast; ring
  -- the margin s
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌈τ₀ * (N' : ℝ)⌉₊ := ⟨_, rfl⟩
  have hn₅N : ((S_a : ℝ) + S_c + 2 * dc + 4) / τ₀ ≤ N' := by
    have h1 : ((S_a : ℝ) + S_c + 2 * dc + 4) / τ₀ ≤ (n₅ : ℝ) := by
      rw [hn₅]
      exact Nat.le_ceil _
    have h2 : (n₅ : ℝ) ≤ N' := by
      have : n₅ ≤ N' := by omega
      exact_mod_cast this
    linarith
  have hτN : (S_a : ℝ) + S_c + 2 * dc + 4 ≤ τ₀ * N' := by
    rw [div_le_iff₀ hτ₀] at hn₅N
    linarith
  have hSa0 : (0 : ℝ) ≤ S_a := Nat.cast_nonneg _
  have hSc0 : (0 : ℝ) ≤ S_c := Nat.cast_nonneg _
  have hs1 : τ₀ * (N' : ℝ) ≤ s := by
    rw [hsdef]
    exact Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ 2 * τ₀ * N' := by
    have h1 : (s : ℝ) < τ₀ * N' + 1 := by
      rw [hsdef]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsSa : S_a ≤ s := by
    have : (S_a : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hsSc : S_c ≤ s := by
    have : (S_c : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hsdc : 2 * dc + 2 ≤ s := by
    have : (2 : ℝ) * dc + 2 ≤ s := by linarith
    exact_mod_cast this
  have hs50 : 50 * s ≤ N' := by
    have h1 : 100 * τ₀ * (N' : ℝ) ≤ 1 * N' := mul_le_mul_of_nonneg_right hτ₀100 hN'r.le
    have : (50 : ℝ) * s ≤ N' := by linarith
    exact_mod_cast this
  -- the cutoff error
  have herr : errR R ≤ 2 * τ₀ * N' := by
    have h1 : (17 / τ₀) ^ 3 ≤ (N : ℝ) := by
      have h2 : (17 / τ₀) ^ 3 ≤ (n₇ : ℝ) := by
        rw [hn₇]
        exact Nat.le_ceil _
      have h3 : (n₇ : ℝ) ≤ N := by
        have : n₇ ≤ N := by omega
        exact_mod_cast this
      linarith
    have h4 := errR_small τ₀ hτ₀ (by linarith) N h1
    rw [← hRdef] at h4
    rw [hNc] at h4
    linarith
  -- the prime models
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : ZMod N → ℝ, f₁ = fun x => fA A d a R N' x.val := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ZMod N → ℝ, g₁ = fun x => fA B d c R N' x.val := ⟨_, rfl⟩
  have hf₁0 : ∀ x, 0 ≤ f₁ x := fun x => by rw [hf₁]; exact fA_nonneg A d a R N' x.val
  have hg₁0 : ∀ x, 0 ≤ g₁ x := fun x => by rw [hg₁]; exact fA_nonneg B d c R N' x.val
  have hf₁ν : ∀ x, f₁ x ≤ PrimeLocalCompatibleColors.nu d a N x := fun x => by
    rw [hf₁, nu_eq_wt]
    exact fA_le_wt A d a R N' x.val
  have hg₁ν : ∀ x, g₁ x ≤ PrimeLocalCompatibleColors.nu d c N x := fun x => by
    rw [hg₁, nu_eq_wt]
    exact fA_le_wt B d c R N' x.val
  have hcut : ∀ x : ZMod N, ∀ a' : ℕ, a' < d → x.val < N' →
      d * x.val + a' ≤ ⌊(1 - τ₀) * ((d * N : ℕ) : ℝ)⌋₊ := by
    intro x a' ha' hx
    apply Nat.le_floor
    have h2 : d * x.val + a' ≤ d * N' := by
      have : d * (x.val + 1) ≤ d * N' := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have h3 : ((d * x.val + a' : ℕ) : ℝ) ≤ ((d * N' : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : ((d * N : ℕ) : ℝ) = 2 * ((d * N' : ℕ) : ℝ) := by
      rw [hNdef]
      push_cast
      ring
    rw [h4]
    have h5 : (0 : ℝ) ≤ ((d * N' : ℕ) : ℝ) := Nat.cast_nonneg _
    have h6 : (1 - τ₀) * (2 * ((d * N' : ℕ) : ℝ)) =
        ((d * N' : ℕ) : ℝ) + (1 - 2 * τ₀) * ((d * N' : ℕ) : ℝ) := by ring
    have h7 : 0 ≤ (1 - 2 * τ₀) * ((d * N' : ℕ) : ℝ) := mul_nonneg (by linarith) h5
    linarith
  have hNu' := hNu N (by omega)
  dsimp only at hNu'
  obtain ⟨_, _, hfβ, _⟩ := hNu'
  have hNv' := hNv N (by omega)
  dsimp only at hNv'
  obtain ⟨_, _, hgβ, _⟩ := hNv'
  have hf₁β : ∀ x, f₁ x ≤ 50 * PrimeLocalCompatibleColors.sieveBeta d a
      ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ (x.val : ℤ) := by
    intro x
    refine le_trans ?_ (hfβ x)
    rw [hf₁]
    show fA A d a R N' x.val ≤ _
    unfold fA
    by_cases h1 : d * x.val + a ∈ A ∧ R < d * x.val + a ∧ x.val < N'
    · rw [if_pos h1, if_pos ⟨h1.1, by rw [← hRdef]; exact h1.2.1, hcut x a had h1.2.2⟩, nu_eq_wt]
    · rw [if_neg h1]
      split_ifs
      · rw [nu_eq_wt]
        exact wt_nonneg _ _ _
      · exact le_rfl
  have hg₁β : ∀ x, g₁ x ≤ 50 * PrimeLocalCompatibleColors.sieveBeta d c
      ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ (x.val : ℤ) := by
    intro x
    refine le_trans ?_ (hgβ x)
    rw [hg₁]
    show fA B d c R N' x.val ≤ _
    unfold fA
    by_cases h1 : d * x.val + c ∈ B ∧ R < d * x.val + c ∧ x.val < N'
    · rw [if_pos h1, if_pos ⟨h1.1, by rw [← hRdef]; exact h1.2.1, hcut x c hcd h1.2.2⟩, nu_eq_wt]
    · rw [if_neg h1]
      split_ifs
      · rw [nu_eq_wt]
        exact wt_nonneg _ _ _
      · exact le_rfl
  have hFf := hlp d a N ha1 had (by omega) hacop f₁ hf₁0 hf₁β
  have hFg := hlp d c N hc1 hcd (by omega) hccop g₁ hg₁0 hg₁β
  have hν₁ := hNfa N (by omega)
  have hν₂ := hNfc N (by omega)
  obtain ⟨ft, gt, hft, hgt, hcf, hcg, hL2⟩ := dense_model Mabs ρ εν hρ hεν1 m Rmax hm hRmax f₁ g₁
    (PrimeLocalCompatibleColors.nu d a N) (PrimeLocalCompatibleColors.nu d c N)
    (fun x => ⟨hf₁0 x, hf₁ν x⟩) (fun x => ⟨hg₁0 x, hg₁ν x⟩) hFf hFg hν₁ hν₂
    (by rw [← hKn]; omega)
  rw [← hKn] at hft hgt
  have hft' : ∀ x, 0 ≤ ft x ∧ ft x ≤ 1 + τ₀ := fun x => ⟨(hft x).1, by
    have := (hft x).2
    linarith⟩
  have hgt' : ∀ x, 0 ≤ gt x ∧ gt x ≤ 1 + τ₀ := fun x => ⟨(hgt x).1, by
    have := (hgt x).2
    linarith⟩
  rw [hf₁] at hcf
  rw [hg₁] at hcg
  -- the normalised models
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ, u = fun i => ft ((i : ℕ) : ZMod N) / (1 + τ₀) := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : ℕ → ℝ, v = fun i => gt ((i : ℕ) : ZMod N) / (1 + τ₀) := ⟨_, rfl⟩
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i
    rw [hu_def]
    obtain ⟨h0, h1⟩ := hft' ((i : ℕ) : ZMod N)
    exact ⟨div_nonneg h0 (by linarith), by rw [div_le_one (by linarith)]; exact h1⟩
  have hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1 := by
    intro i
    rw [hv_def]
    obtain ⟨h0, h1⟩ := hgt' ((i : ℕ) : ZMod N)
    exact ⟨div_nonneg h0 (by linarith), by rw [div_le_one (by linarith)]; exact h1⟩
  -- the exceptional set of the comparison of convolutions
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : Finset (ZMod N), X₃ = Finset.univ.filter (fun x =>
      τ₀ < PolynomialTransfer.conv ft gt x - PolynomialTransfer.conv f₁ g₁ x) := ⟨_, rfl⟩
  have hX₃card : (X₃.card : ℝ) ≤ η₃ * N := by
    have h1 := hL2.trans hη₃
    unfold PolynomialTransfer.E at h1
    rw [div_le_iff₀ hNr] at h1
    have h2 : (X₃.card : ℝ) * τ₀ ^ 2 ≤ ∑ x : ZMod N,
        (PolynomialTransfer.conv ft gt x - PolynomialTransfer.conv f₁ g₁ x) ^ 2 := by
      calc (X₃.card : ℝ) * τ₀ ^ 2 = ∑ _x ∈ X₃, τ₀ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X₃, (PolynomialTransfer.conv ft gt x - PolynomialTransfer.conv f₁ g₁ x) ^ 2 :=
            Finset.sum_le_sum (fun x hx => by
              rw [hX₃, Finset.mem_filter] at hx
              exact pow_le_pow_left₀ hτ₀.le hx.2.le 2)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
    have h3 : (0 : ℝ) < τ₀ ^ 2 := by positivity
    have h4 : (X₃.card : ℝ) * τ₀ ^ 2 ≤ (η₃ * N) * τ₀ ^ 2 := by linarith
    exact le_of_mul_le_mul_right h4 h3
  -- suppose there are many bad targets
  by_contra hbad
  push_neg at hbad
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ℕ, Bad = (Icc ((M + 1) / 2) M).filter (fun n =>
      n % d = (a + c) % d ∧ (((range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
        c₀ * M / (Real.log M) ^ 2) := ⟨_, rfl⟩
  rw [← hBad] at hbad
  have hM19 : 19 * d ≤ M := by
    have h1 : 19 ≤ M / d := by omega
    have h2 := Nat.div_mul_le_self M d
    exact le_trans (Nat.mul_le_mul_right d h1) h2
  have hBadprop : ∀ n ∈ Bad, ∃ t : ℕ, d * t + (a + c) = n ∧ (N' + 3) / 4 ≤ t ∧ t < N' ∧
      t = (n - (a + c)) / d := by
    intro n hn
    rw [hBad, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hlo, hhi⟩, hmod, _⟩ := hn
    have hac : a + c ≤ n := by omega
    have hdvd : d ∣ n - (a + c) := (Nat.modEq_iff_dvd' hac).mp hmod.symm
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (n - (a + c)) / d := ⟨_, rfl⟩
    have hmul : d * t = n - (a + c) := by rw [ht]; exact Nat.mul_div_cancel' hdvd
    refine ⟨t, by omega, ?_, ?_, ht⟩
    · have e1 : d * (N' + 3) = d * N' + 3 * d := by ring
      have e2 : d * (4 * t) = 4 * (d * t) := by ring
      have h1 : d * (N' + 3) ≤ d * (4 * t) := by
        rw [e1, e2]
        omega
      have h2 := Nat.le_of_mul_le_mul_left h1 hd0
      omega
    · have h1 : d * t < d * N' := by omega
      exact Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Finset ℕ, E₀ = Bad.image (fun n => (n - (a + c)) / d) := ⟨_, rfl⟩
  have hE₀card : E₀.card = Bad.card := by
    rw [hE₀]
    apply Finset.card_image_of_injOn
    intro n₁ hn₁ n₂ hn₂ h12
    obtain ⟨t₁, ht₁, _, _, ht₁'⟩ := hBadprop n₁ hn₁
    obtain ⟨t₂, ht₂, _, _, ht₂'⟩ := hBadprop n₂ hn₂
    have h12' : (n₁ - (a + c)) / d = (n₂ - (a + c)) / d := h12
    rw [← ht₁', ← ht₂'] at h12'
    rw [← ht₁, ← ht₂, h12']
  have hE₀prop : ∀ t ∈ E₀, ∃ n ∈ Bad, d * t + (a + c) = n ∧ (N' + 3) / 4 ≤ t ∧ t < N' := by
    intro t ht
    rw [hE₀, Finset.mem_image] at ht
    obtain ⟨n, hn, hnt⟩ := ht
    obtain ⟨t', ht'1, ht'2, ht'3, ht'4⟩ := hBadprop n hn
    have : t' = t := by rw [ht'4]; exact hnt
    rw [this] at ht'1 ht'2 ht'3
    exact ⟨n, hn, ht'1, ht'2, ht'3⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset ℕ, E = E₀.filter (fun t => ((t : ℕ) : ZMod N) ∉ X₃) := ⟨_, rfl⟩
  have hEcard : (E₀.card : ℝ) ≤ E.card + X₃.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := E₀) (fun t => ((t : ℕ) : ZMod N) ∈ X₃)
    have h2 : (E₀.filter (fun t => ((t : ℕ) : ZMod N) ∈ X₃)).card ≤ X₃.card := by
      apply Finset.card_le_card_of_injOn (fun t => ((t : ℕ) : ZMod N))
      · intro t ht
        exact (Finset.mem_filter.mp ht).2
      · intro t₁ ht₁ t₂ ht₂ h12
        have hlt₁ : t₁ < N := by
          obtain ⟨_, _, _, _, h⟩ := hE₀prop t₁ (Finset.mem_filter.mp ht₁).1
          omega
        have hlt₂ : t₂ < N := by
          obtain ⟨_, _, _, _, h⟩ := hE₀prop t₂ (Finset.mem_filter.mp ht₂).1
          omega
        have h3 : (((t₁ : ℕ) : ZMod N)).val = (((t₂ : ℕ) : ZMod N)).val := by
          have h12' : ((t₁ : ℕ) : ZMod N) = ((t₂ : ℕ) : ZMod N) := h12
          rw [h12']
        rw [ZMod.val_cast_of_lt hlt₁, ZMod.val_cast_of_lt hlt₂] at h3
        exact h3
    have h3 : E₀.card ≤ E.card + X₃.card := by
      rw [hE]
      omega
    exact_mod_cast h3
  have hkr : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hN'kE : N' ≤ k * E.card := by
    have h1 : (N' : ℝ) / k < E.card := by
      have h2 : (Bad.card : ℝ) ≤ E.card + η₃ * N := by
        rw [← hE₀card]
        linarith
      have h3 : (1 / (k : ℝ) + 2 * η₃) * N' = (N' : ℝ) / k + η₃ * N := by
        rw [hNc]
        ring
      linarith
    rw [div_lt_iff₀ hkr] at h1
    have h4 : (N' : ℝ) < (k : ℝ) * E.card := by linarith
    have h5 : N' < k * E.card := by exact_mod_cast h4
    exact h5.le
  have hEsub : E ⊆ Ico ((N' + 3) / 4) N' := by
    intro t ht
    rw [hE, Finset.mem_filter] at ht
    obtain ⟨_, _, _, h1, h2⟩ := hE₀prop t ht.1
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  have hε1 : (1 : ℝ) ≤ (N' : ℝ) / j := by
    rw [le_div_iff₀ (by linarith)]
    have : j ≤ N' := by omega
    have : (j : ℝ) ≤ N' := by exact_mod_cast this
    linarith
  -- threshold facts for a target
  have hythr : ∀ t ∈ E, t + 1 ≤ N' ∧ N' ≤ 4 * (t + 1) ∧
      (Y_a + Y_c + Y_r + 2) * dc ≤ t + 1 - s := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (hEsub ht)
    refine ⟨by omega, by omega, ?_⟩
    have h3 : n₆ ≤ N' := by omega
    rw [hn₆] at h3
    have h4 : (Y_a + Y_c + Y_r + 2) * dc = dc * (Y_a + Y_c + Y_r + 2) := Nat.mul_comm _ _
    rw [h4]
    omega
  have hfloorR : ∀ x : ℕ, x ≤ N → ⌊(x : ℝ) ^ (1 / 20 : ℝ)⌋₊ ≤ R := by
    intro x hx
    rw [hRdef]
    exact floor_rpow_mono x N hx
  -- the hypotheses of the model theorem
  have hpu : ∀ t ∈ E, α * ((t : ℝ) + 1) - (N' : ℝ) / j ≤ ∑ i ∈ range (t + 1), u i := by
    intro t ht
    obtain ⟨hy1, hy2, hy3⟩ := hythr t ht
    have hY : Y_a ≤ (t + 1 - s) / 1 := by
      rw [Nat.div_one]
      have : Y_a ≤ (Y_a + Y_c + Y_r + 2) * dc :=
        le_trans (by omega : Y_a ≤ Y_a + Y_c + Y_r + 2) (Nat.le_mul_of_pos_right _ hdc0)
      omega
    have hlow := hYa (t + 1 - s) R hY (hfloorR _ (by rw [Nat.div_one]; omega))
    have h := normalized_class_lower A d a R N' ft τ₀ ρ α j dc s 1 0 (t + 1) hft' hcf hτ₀ hα.le hα1
      hτ₀j hj0 one_pos hdc0 one_pos hNdef hy1 hy2 hs1 hs2 (by omega) herr hρQ
      (hSa s hsSa) hlow
    have hfil : (range (t + 1)).filter (fun i => i % 1 = 0) = range (t + 1) :=
      Finset.filter_true_of_mem (fun i _ => Nat.mod_one i)
    rw [hfil] at h
    rw [hu_def]
    have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hc] at h
    simpa using h
  have hpv : ∀ t ∈ E, β * ((t : ℝ) + 1) - (N' : ℝ) / j ≤ ∑ i ∈ range (t + 1), v i := by
    intro t ht
    obtain ⟨hy1, hy2, hy3⟩ := hythr t ht
    have hY : Y_c ≤ (t + 1 - s) / 1 := by
      rw [Nat.div_one]
      have : Y_c ≤ (Y_a + Y_c + Y_r + 2) * dc :=
        le_trans (by omega : Y_c ≤ Y_a + Y_c + Y_r + 2) (Nat.le_mul_of_pos_right _ hdc0)
      omega
    have hlow := hYc (t + 1 - s) R hY (hfloorR _ (by rw [Nat.div_one]; omega))
    have h := normalized_class_lower B d c R N' gt τ₀ ρ β j dc s 1 0 (t + 1) hgt' hcg hτ₀ hβ.le hβ1
      hτ₀j hj0 one_pos hdc0 one_pos hNdef hy1 hy2 hs1 hs2 (by omega) herr hρQ
      (hSc s hsSc) hlow
    have hfil : (range (t + 1)).filter (fun i => i % 1 = 0) = range (t + 1) :=
      Finset.filter_true_of_mem (fun i _ => Nat.mod_one i)
    rw [hfil] at h
    rw [hv_def]
    have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hc] at h
    simpa using h
  have hcls : ∀ t ∈ E, ∀ r < dc, (α * ((t : ℝ) + 1) - (N' : ℝ) / j) / (dc : ℝ) ≤
      ∑ i ∈ (range (t + 1)).filter (fun i => i % dc = r), u i := by
    intro t ht r hr
    obtain ⟨hy1, hy2, hy3⟩ := hythr t ht
    have hY : Y_r ≤ (t + 1 - s) / dc := by
      rw [Nat.le_div_iff_mul_le hdc0]
      have : Y_r * dc ≤ (Y_a + Y_c + Y_r + 2) * dc := Nat.mul_le_mul_right dc (by omega)
      omega
    have hle : (t + 1 - s) / dc ≤ N := by
      have := Nat.div_le_self (t + 1 - s) dc
      omega
    have hlow := hYr r hr (t + 1 - s) R hY (hfloorR _ hle)
    have h := normalized_class_lower A d a R N' ft τ₀ ρ α j dc s dc r (t + 1) hft' hcf hτ₀ hα.le hα1
      hτ₀j hj0 hdc0 le_rfl hr hNdef hy1 hy2 hs1 hs2 (by omega) herr hρQ
      (hSa s hsSa) hlow
    rw [hu_def]
    have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hc] at h
    exact h
  have hconvE : ∀ t ∈ E, ∑ i ∈ range (t + 1), u i * v (t - i) ≤ (N' : ℝ) / j := by
    intro t ht
    rw [hE, Finset.mem_filter] at ht
    obtain ⟨n, hn, hnt, _, htN'⟩ := hE₀prop t ht.1
    have hX : PolynomialTransfer.conv ft gt ((t : ℕ) : ZMod N) -
        PolynomialTransfer.conv f₁ g₁ ((t : ℕ) : ZMod N) ≤ τ₀ := by
      by_contra hnot
      push_neg at hnot
      apply ht.2
      rw [hX₃, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hnot⟩
    have h1 := conv_model_le ft gt τ₀ hτ₀ (fun x => (hft' x).1) (fun x => (hgt' x).1) t (by omega)
    have h2N : 2 * N' ≤ N := by omega
    have h2 := conv_le_reps (N := N) A B d a c R N' t hd0 h2N htN'
    rw [← hf₁, ← hg₁, hnt] at h2
    rw [hBad, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hnlo, hnhi⟩, _, hreps⟩ := hn
    -- logarithms
    have hn1 : 1 ≤ n := by omega
    have hM2 : 2 ≤ M := by omega
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have hlognM : Real.log (n : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnhi)
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h3 : (Real.log (n : ℝ)) ^ 2 *
        (((range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) ≤ c₀ * M := by
      have h4 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogn0 hlognM 2
      have h5 : (Real.log (n : ℝ)) ^ 2 *
          (((range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) ≤
          (Real.log (n : ℝ)) ^ 2 * (c₀ * M / (Real.log M) ^ 2) :=
        mul_le_mul_of_nonneg_left hreps.le (sq_nonneg _)
      have h6 : (Real.log (n : ℝ)) ^ 2 * (c₀ * M / (Real.log M) ^ 2) ≤
          (Real.log (M : ℝ)) ^ 2 * (c₀ * M / (Real.log M) ^ 2) :=
        mul_le_mul_of_nonneg_right h4 (div_nonneg (mul_nonneg hc₀0 hMr) (sq_nonneg _))
      have h7 : (Real.log (M : ℝ)) ^ 2 * (c₀ * M / (Real.log M) ^ 2) = c₀ * M := by
        field_simp
      linarith
    have h8 : c₀ * (M : ℝ) ≤ τ₀ * N' := by
      have h9 : (M : ℝ) ≤ d * N' := by
        have : M ≤ d * N' := hMlt.le
        exact_mod_cast this
      have h10 : c₀ * (M : ℝ) ≤ c₀ * (d * N') := mul_le_mul_of_nonneg_left h9 hc₀0
      have h11 : c₀ * (d * (N' : ℝ)) = (c₀ * d) * N' := by ring
      have h12 : (c₀ * d) * (N' : ℝ) ≤ τ₀ * N' := mul_le_mul_of_nonneg_right hc₀ hN'r.le
      linarith
    have h13 : (N : ℝ) * PolynomialTransfer.conv ft gt ((t : ℕ) : ZMod N) ≤
        (N : ℝ) * PolynomialTransfer.conv f₁ g₁ ((t : ℕ) : ZMod N) + (N : ℝ) * τ₀ := by
      have := mul_le_mul_of_nonneg_left hX hNr.le
      linarith
    have hNτ : (N : ℝ) * τ₀ = 2 * τ₀ * N' := by
      rw [hNc]
      ring
    have h14 : ∑ i ∈ range (t + 1), u i * v (t - i) ≤ 3 * τ₀ * N' := by
      rw [hu_def, hv_def]
      exact le_trans h1 (by linarith)
    have h15 : 3 * τ₀ * (N' : ℝ) ≤ (N' : ℝ) / j := by
      rw [le_div_iff₀ (by linarith)]
      have h16 : 3 * τ₀ * (N' : ℝ) * j = (3 * τ₀ * j) * N' := by ring
      rw [h16]
      have h17 : 3 * τ₀ * (j : ℝ) ≤ 1 := by
        have h18 : 100 * τ₀ * j * dc = 100 * (τ₀ * j) * dc := by ring
        have h19 : 100 * (τ₀ * (j : ℝ)) * 1 ≤ 100 * (τ₀ * j) * dc :=
          mul_le_mul_of_nonneg_left hdcr (by positivity)
        have h20 : 0 ≤ τ₀ * (j : ℝ) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right h17 hN'r.le
      linarith
    linarith
  -- apply the model theorem
  have hmb := model_bound u v hu hv α β ((N' : ℝ) / j) hα hβ hαβ hε1 k ((N' + 3) / 4) N' hk
    (by omega) (by omega) E hEsub hN'kE hpu hpv (by rw [← hdcdef]; exact hcls) hconvE
  rw [← hdcdef] at hmb
  have h1 : (N' : ℝ) * min α β * j ≤ 164 * (dc : ℝ) * N' := by
    have h2 : 164 * (dc : ℝ) * ((N' : ℝ) / j) * j = 164 * (dc : ℝ) * N' := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right hmb (by linarith : (0 : ℝ) ≤ j)
    linarith
  have h4 : (N' : ℝ) * ((j : ℝ) * min α β) ≤ (N' : ℝ) * (164 * (dc : ℝ)) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hN'r
  linarith

/-- Every even residue is a sum of two reduced residues (from the verified module
`Conjectures.Goldbach.UnitNonemptyEven`). -/
theorem exists_unit_decomposition (d ρ : ℕ) (hd2 : 2 ≤ d) (hρ : ρ < d) (hρe : Even ρ) :
    ∃ a c : ℕ, 1 ≤ a ∧ a < d ∧ a.Coprime d ∧ 1 ≤ c ∧ c < d ∧ c.Coprime d ∧ (a + c) % d = ρ := by
  have hd0 : 0 < d := by omega
  have h := Conjectures.Goldbach.UnitNonemptyEven d ρ hd0 hρe
  obtain ⟨a, ha⟩ := h
  rw [Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨had, hacop, hccop⟩ := ha
  have hne : ∀ x : ℕ, x.Coprime d → x ≠ 0 := by
    intro x hx h0
    rw [h0, Nat.coprime_zero_left] at hx
    omega
  have hccop' : ((ρ + d - a) % d).Coprime d := by
    have e : Nat.gcd ((ρ + d - a) % d) d = Nat.gcd d (ρ + d - a) := (Nat.gcd_rec d (ρ + d - a)).symm
    unfold Nat.Coprime
    rw [e, Nat.gcd_comm]
    exact hccop
  refine ⟨a, (ρ + d - a) % d, ?_, had, hacop, ?_, Nat.mod_lt _ hd0, hccop', ?_⟩
  · have := hne a hacop
    omega
  · have := hne _ hccop'
    omega
  · rw [Nat.add_mod_mod]
    have e : a + (ρ + d - a) = ρ + d := by omega
    rw [e, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hρ

end CriticalPair

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- The task statement. -/
theorem Conjectures.Goldbach.CriticalPairPopularSums : (by
  classical
  let primes := fun X d r : ℕ => (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = r)
  let localDensity := fun (S : Set ℕ) (θ : ℝ) =>
    ∀ d r : ℕ, 0 < d → r < d → Nat.Coprime r d → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℕ, ∀ X ≥ T, (θ - ε) * ((primes X d r).card : ℝ) ≤
        (((primes X d r).filter (fun p => p ∈ S)).card : ℝ)
  let reps := fun (A B : Set ℕ) (n : ℕ) => ((Finset.range (n+1)).filter (fun p => p ∈ A ∧ n-p ∈ B)).card
  exact ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ A B : Set ℕ,
      (∀ p ∈ A, Nat.Prime p) → (∀ p ∈ B, Nat.Prime p) →
      localDensity A α → localDensity B β →
      ∃ M₀ : ℕ, ∀ M ≥ M₀, (((Finset.Icc ((M+1)/2) M).filter
        (fun n => Even n ∧ (reps A B n : ℝ) < c * (M : ℝ) / (Real.log (M : ℝ))^2)).card : ℝ) ≤ η * M) := by
  classical
  intro primes localDensity reps α β hα hβ hαβ η hη
  obtain ⟨Mabs, hMabs1, hlp⟩ := PrimeLocalCompatibleColors.sieveBeta_extension_lp
  have hm0 : 0 < min α β := lt_min hα hβ
  -- the parameters
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = max 4 ⌈8 / η⌉₊ := ⟨_, rfl⟩
  have hk4 : 4 ≤ k := by rw [hkdef]; exact le_max_left _ _
  have hkη : 8 / η ≤ (k : ℝ) := by
    have h1 : 8 / η ≤ (⌈8 / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈8 / η⌉₊ ≤ k := by rw [hkdef]; exact le_max_right _ _
    have h3 : (⌈8 / η⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  have hkr : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  obtain ⟨dc, hdcdef⟩ : ∃ dc : ℕ, dc = k.factorial := ⟨_, rfl⟩
  have hdc0 : 0 < dc := by rw [hdcdef]; exact Nat.factorial_pos k
  have hdcr : (0 : ℝ) < dc := by exact_mod_cast hdc0
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌈164 * (dc : ℝ) / min α β⌉₊ + 1 := ⟨_, rfl⟩
  have hj0 : 0 < j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hj : 164 * (dc : ℝ) < j * min α β := by
    have h1 : 164 * (dc : ℝ) / min α β ≤ (⌈164 * (dc : ℝ) / min α β⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (j : ℝ) = (⌈164 * (dc : ℝ) / min α β⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
    have h3 : 164 * (dc : ℝ) / min α β < j := by linarith
    rw [div_lt_iff₀ hm0] at h3
    exact h3
  obtain ⟨τ₀, hτ₀def⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / (100 * j * dc) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ₀ := by rw [hτ₀def]; positivity
  have hτ₀j : 100 * τ₀ * j * dc ≤ 1 := by
    rw [hτ₀def]
    have : 100 * (1 / (100 * (j : ℝ) * dc)) * j * dc = 1 := by field_simp
    linarith
  have hτ₀1 : τ₀ ≤ 1 := by
    rw [hτ₀def, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have h2 : (1 : ℝ) ≤ dc := by exact_mod_cast hdc0
    nlinarith
  obtain ⟨η₃, hη₃def⟩ : ∃ η₃ : ℝ, η₃ = η / 16 := ⟨_, rfl⟩
  have hη₃0 : 0 < η₃ := by rw [hη₃def]; positivity
  have hMp : 0 < Mabs ^ (15 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨X₀, hX₀def⟩ : ∃ X₀ : ℝ, X₀ = η₃ * τ₀ ^ 2 / Mabs ^ (15 / 4 : ℝ) := ⟨_, rfl⟩
  have hX₀ : 0 < X₀ := by rw [hX₀def]; positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (τ₀ ^ 2 / 8) (X₀ ^ 8 / 4) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min (by positivity) (by positivity)
  have hρQ : 8 * ρ ≤ τ₀ ^ 2 := by
    have : ρ ≤ τ₀ ^ 2 / 8 := by rw [hρdef]; exact min_le_left _ _
    linarith
  have hη₃ : (4 * ρ) ^ (1 / 8 : ℝ) * Mabs ^ (15 / 4 : ℝ) ≤ η₃ * τ₀ ^ 2 := by
    have h1 : 4 * ρ ≤ X₀ ^ 8 := by
      have : ρ ≤ X₀ ^ 8 / 4 := by rw [hρdef]; exact min_le_right _ _
      linarith
    have h2 : (4 * ρ) ^ (1 / 8 : ℝ) ≤ (X₀ ^ 8) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (X₀ ^ 8) ^ (1 / 8 : ℝ) = X₀ := by
      have := Real.pow_rpow_inv_natCast hX₀.le (show (8 : ℕ) ≠ 0 by norm_num)
      rw [one_div]
      exact_mod_cast this
    rw [h3] at h2
    have h4 : X₀ * Mabs ^ (15 / 4 : ℝ) = η₃ * τ₀ ^ 2 := by
      rw [hX₀def]
      field_simp
    have h5 := mul_le_mul_of_nonneg_right h2 hMp.le
    linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈8 / ρ⌉₊ := ⟨_, rfl⟩
  have hm : 8 ≤ ρ * m := by
    have h1 : 8 / ρ ≤ (m : ℝ) := by rw [hmdef]; exact Nat.le_ceil _
    rw [div_le_iff₀ hρ] at h1
    linarith
  obtain ⟨Rmax, hRmaxdef⟩ : ∃ Rmax : ℕ,
      Rmax = ⌈2 * Mabs ^ (15 / 4 : ℝ) / ρ ^ (15 / 4 : ℝ)⌉₊ := ⟨_, rfl⟩
  have hRmax : 2 * Mabs ^ (15 / 4 : ℝ) / ρ ^ (15 / 4 : ℝ) ≤ Rmax := by
    rw [hRmaxdef]
    exact Nat.le_ceil _
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℕ, Kn = ((2 * m + 1) ^ 2) ^ Rmax := ⟨_, rfl⟩
  have hKn1 : (1 : ℝ) ≤ Kn := by
    have : 1 ≤ Kn := by rw [hKn]; exact Nat.one_le_pow _ _ (by positivity)
    exact_mod_cast this
  obtain ⟨εν, hενdef⟩ : ∃ εν : ℝ, εν = τ₀ / (2 * Kn) := ⟨_, rfl⟩
  have hεν0 : 0 < εν := by rw [hενdef]; positivity
  have hενK : 2 * ((((2 * m + 1) ^ 2) ^ Rmax : ℕ) : ℝ) * εν ≤ τ₀ := by
    rw [← hKn, hενdef]
    have : 2 * (Kn : ℝ) * (τ₀ / (2 * Kn)) = τ₀ := by field_simp
    linarith
  have hεν1 : εν ≤ 1 := by
    rw [hενdef, div_le_one (by positivity)]
    linarith
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ, z = ⌈2 / εν⌉₊ + 2 := ⟨_, rfl⟩
  have hz2 : 2 ≤ z := by omega
  have hzε : 2 / (z : ℝ) ≤ εν := by
    have h1 : 2 / εν ≤ (z : ℝ) := by
      have h2 : 2 / εν ≤ (⌈2 / εν⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (z : ℝ) = (⌈2 / εν⌉₊ : ℝ) + 2 := by rw [hzdef]; push_cast; ring
      linarith
    have hzr : (0 : ℝ) < z := by
      have : 0 < z := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hzr]
    rw [div_le_iff₀ hεν0] at h1
    linarith
  obtain ⟨Pz, hPz⟩ : ∃ Pz : ℕ, Pz = ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, p := ⟨_, rfl⟩
  have hPz0 : 0 < Pz := by
    rw [hPz]
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  obtain ⟨d, hddef⟩ : ∃ d : ℕ, d = 2 * dc * Pz := ⟨_, rfl⟩
  have hd2 : 2 ≤ d := by
    rw [hddef]
    have : 1 ≤ dc * Pz := Nat.mul_pos hdc0 hPz0
    nlinarith
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdeven : Even d := by
    rw [hddef, Nat.mul_assoc]
    exact even_two_mul _
  have hprimes : ∀ p : ℕ, p.Prime → p ≤ z → p ∣ d := by
    intro p hp hpz
    have hmem : p ∈ (Finset.Icc 2 z).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpz⟩, hp⟩
    rw [hddef, hPz]
    exact (Finset.dvd_prod_of_mem (fun p => p) hmem).trans (dvd_mul_left _ _)
  have hdcd : k.factorial ∣ d := by
    rw [hddef, ← hdcdef]
    exact (dvd_mul_left dc 2).trans (dvd_mul_right _ _)
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = τ₀ / d := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀def]; positivity
  have hc₀ : c₀ * d ≤ τ₀ := by
    rw [hc₀def]
    have : τ₀ / d * d = τ₀ := by field_simp
    linarith
  refine ⟨c₀, hc₀0, ?_⟩
  intro A B hA hB hdA hdB
  -- one threshold for every even residue
  have hper : ∀ ρr : ℕ, ρr ∈ (Finset.range d).filter Even → ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((((Finset.Icc ((M + 1) / 2) M).filter (fun n => n % d = ρr ∧
        (((Finset.range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
          c₀ * M / (Real.log M) ^ 2)).card : ℝ)) ≤ (1 / k + 2 * η₃) * ((M / d + 1 : ℕ) : ℝ) := by
    intro ρr hρr
    rw [Finset.mem_filter, Finset.mem_range] at hρr
    obtain ⟨a, c, ha1, had, hacop, hc1, hcd, hccop, hac⟩ :=
      CriticalPair.exists_unit_decomposition d ρr hd2 hρr.1 hρr.2
    have h := CriticalPair.per_class α β hα hβ hαβ k j hk4 (by rw [← hdcdef]; exact hj) Mabs hlp τ₀
      hτ₀ (by rw [← hdcdef]; exact hτ₀j) ρ hρ hρQ m Rmax hm hRmax η₃ hη₃ εν hενK hεν1 z hz2 hzε d hd2
      hprimes hdcd c₀ hc₀0.le hc₀ A B hA hB hdA hdB a c ha1 had hacop hc1 hcd hccop
    rw [hac] at h
    exact h
  choose! M₀f hM₀f using hper
  refine ⟨((Finset.range d).sup M₀f) + d + 2, ?_⟩
  intro M hM
  have hMd : d ≤ M := by omega
  have hsub : (Finset.Icc ((M + 1) / 2) M).filter (fun n => Even n ∧
      (reps A B n : ℝ) < c₀ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2) ⊆
      ((Finset.range d).filter Even).biUnion (fun ρr =>
        (Finset.Icc ((M + 1) / 2) M).filter (fun n => n % d = ρr ∧
          (((Finset.range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
            c₀ * M / (Real.log M) ^ 2)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_biUnion]
    have heven : Even (n % d) := by
      have h1 := Nat.div_add_mod n d
      have h2 : Even (d * (n / d)) := hdeven.mul_right _
      have h3 : Even (d * (n / d) + n % d) := by rw [h1]; exact hn.2.1
      exact (Nat.even_add.mp h3).mp h2
    exact ⟨n % d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hd0), heven⟩,
      Finset.mem_filter.mpr ⟨hn.1, rfl, hn.2.2⟩⟩
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_biUnion_le (s := (Finset.range d).filter Even) (t := fun ρr =>
        (Finset.Icc ((M + 1) / 2) M).filter (fun n => n % d = ρr ∧
          (((Finset.range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
            c₀ * M / (Real.log M) ^ 2))
  have hcard3 : (((Finset.Icc ((M + 1) / 2) M).filter (fun n => Even n ∧
      (reps A B n : ℝ) < c₀ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2)).card : ℝ) ≤
      ∑ ρr ∈ (Finset.range d).filter Even,
        ((((Finset.Icc ((M + 1) / 2) M).filter (fun n => n % d = ρr ∧
          (((Finset.range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
            c₀ * M / (Real.log M) ^ 2)).card : ℝ)) := by
    have := hcard1.trans hcard2
    exact_mod_cast this
  have hterm : ∀ ρr ∈ (Finset.range d).filter Even,
      ((((Finset.Icc ((M + 1) / 2) M).filter (fun n => n % d = ρr ∧
          (((Finset.range (n + 1)).filter (fun p => p ∈ A ∧ n - p ∈ B)).card : ℝ) <
            c₀ * M / (Real.log M) ^ 2)).card : ℝ)) ≤ (1 / k + 2 * η₃) * ((M / d + 1 : ℕ) : ℝ) := by
    intro ρr hρr
    apply hM₀f ρr hρr M
    have h1 : M₀f ρr ≤ (Finset.range d).sup M₀f :=
      Finset.le_sup (f := M₀f) (Finset.mem_filter.mp hρr).1
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcnt : ((((Finset.range d).filter Even).card : ℕ) : ℝ) ≤ d := by
    have : ((Finset.range d).filter Even).card ≤ d := by
      calc ((Finset.range d).filter Even).card ≤ (Finset.range d).card := Finset.card_filter_le _ _
        _ = d := Finset.card_range d
    exact_mod_cast this
  have hN' : (d : ℝ) * ((M / d + 1 : ℕ) : ℝ) ≤ 2 * M := by
    have h1 : d * (M / d + 1) ≤ 2 * M := by
      have h2 := Nat.mul_div_le M d
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact_mod_cast h1
  have hcoef : 1 / (k : ℝ) + 2 * η₃ ≤ η / 4 := by
    have h1 : 1 / (k : ℝ) ≤ η / 8 := by
      rw [div_le_iff₀ hkr]
      rw [div_le_iff₀ hη] at hkη
      linarith
    rw [hη₃def]
    linarith
  have hcoef0 : 0 ≤ 1 / (k : ℝ) + 2 * η₃ := by positivity
  have hN'0 : (0 : ℝ) ≤ ((M / d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc (((Finset.Icc ((M + 1) / 2) M).filter (fun n => Even n ∧
      (reps A B n : ℝ) < c₀ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2)).card : ℝ)
      ≤ ((((Finset.range d).filter Even).card : ℕ) : ℝ) *
          ((1 / k + 2 * η₃) * ((M / d + 1 : ℕ) : ℝ)) := hcard3.trans hsum
    _ ≤ (d : ℝ) * ((1 / k + 2 * η₃) * ((M / d + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcnt (mul_nonneg hcoef0 hN'0)
    _ = (1 / k + 2 * η₃) * ((d : ℝ) * ((M / d + 1 : ℕ) : ℝ)) := by ring
    _ ≤ (1 / k + 2 * η₃) * (2 * M) := mul_le_mul_of_nonneg_left hN' hcoef0
    _ ≤ (η / 4) * (2 * M) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ η * M := by nlinarith
