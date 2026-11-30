import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b
import Conjectures.Goldbach.DigitalMirrorExceptions

/-!
The dyadic Goldbach exceptional set away from multiples of three is o(sqrt X).
The final argument combines the finite-energy concentration bound with a
local Fourier estimate for actual prime representations. It uses the
half-plane and critical-strip theorems for Dirichlet L-functions from Main.
The binary shift estimate uses the verified community theorem
`Conjectures.Goldbach.BinaryShiftExceptionUnion` and its counting definitions.
The strict class-mass inequality gives an unconditional dyadic bound
with an exponent strictly smaller than 393/493. For any function w tending to
infinity, the number of integers up to 4X with common modulus greater than
w(X)√X is o(√X).
The fixed-base palindrome argument uses the community module
`Conjectures.Goldbach.DigitalMirrorExceptions`.
The conditional global estimate has the form of Theorem 1 in
W. Aquila, *Additive energy and the exceptional set in Goldbach's problem*.

For every subset S of the actual dyadic exceptions, its fourth power of
cardinality is at most a constant times X^(319/400) times its additive energy.
The nonzero difference bound in `Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b`
then gives O(X^(2/5)) exceptions
among the distinct integral values of every nonlinear polynomial of bounded
degree, uniformly in its coefficients. The full square-root target reduces
to the exceptions outside bands of radius o(X^(1/10)) about the squares.

The widened arcs use the same smoothed prime sum with denominator cutoff
ceil((4X)^(2/5)). The Vaughan estimate on their complement and the divisor
progression bound give O(X^e) exceptions outside an explicit dyadic residual
for every e > 3/5. The signed reduction tests a single sum on each small-modulus
part and counts positive gaps at the actual modulus on larger fibers.

Counting pairs at equal offsets from polynomial values bounds a band of radius
O(X^b) on every divisor progression of modulus above X^a when b < min(a,1/2).
For all task exceptions in such a polynomial band the square-root saving holds
unconditionally for b < 203/2000. For b < 1/5 a square-root-sized count on
the receipt block forces a negative signed sum in one of three covering windows.
The smooth pole-pole model on the added arcs is O(X^(24/25+η)) for every η > 0,
uniformly for positive targets up to 4X.

At the Dirichlet GRH endpoint, the exponentially damped Mangoldt series gives
|S|^4 ≤ C sqrt(X) (1 + log X)^8 E(S) for every subset of the dyadic exceptions.
Subtracting its coefficients from the rational model preserves their common
sign at all even missing totals. Applying Balog–Szemerédi–Gowers then gives
an integer subset of size at least |S| / O_ε((1 + log X)^8) and difference-set
size at most O_ε((1 + log X)^80) times its size whenever |S| ≥ ε sqrt(X).
The order-eight Freiman model and dense Bogolyubov theorem give a translate
of a T-term integer progression containing at least T/(1+log X)^405 of
the exceptions, for any prescribed polylogarithmic length T. Moving the cubic
Mellin contour, removing the weight at three scales, and averaging the right
endpoint give a fixed-modulus Selberg bound for actual Mangoldt prefixes.
Summed over reduced starting points from X to 2X, their squared discrepancy
is O(X J (1+log X)^4) for every positive modulus q with 3qJ ≤ X.

At l = 1+log X and R = ceil(exp(l^(9/10))), the same inverse theorem allows
a progression of length R^40. On H = R^20 consecutive terms of small
enough span, the reflected compact Mangoldt convolution and finite Parseval
bound the number of missing even totals by O(H (1+l)^6 R^(-1/4)).
This contradicts concentration. Greater strides fit too few points in
the dyadic interval to support a square-root population.
-/

open Goldbach (regularizedL principalFlag logHeight)

namespace Conjectures.Cuts.DyadicExceptions7f13

open Filter
open scoped Topology

private abbrev G := GoldbachPolynomialMinor205.representations
private abbrev E := GoldbachPolynomialMinor205.failedShifts

abbrev Target : Prop :=
  (have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ x1 x7 ∧ ¬(3 : ℕ) ∣ x7}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ))

def Bad (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def region (X : ℕ) : Set ℕ :=
  {n | n ∈ (↑(Finset.Ioc X (2 * X)) : Set ℕ) ∧ Bad n ∧ ¬ 3 ∣ n}

noncomputable def regionFinset (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter (fun n => Bad n ∧ ¬ 3 ∣ n)

theorem region_count (X : ℕ) : (region X).ncard = (regionFinset X).card := by
  classical
  have h : region X = ↑(regionFinset X) := by ext n; simp [region, regionFinset]
  rw [h, Set.ncard_coe_finset]

theorem zero_pairs_of_bad {n : ℕ} (hn : Bad n) : G n = 0 := by
  rw [G, GoldbachPolynomialMinor205.representations, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpair
  have hp' : p ≤ n := by simpa using Finset.mem_range.mp hp
  exact hn.2.2 ⟨p, n - p, hpair.1, hpair.2, by omega⟩

/-- Translation by two is injective even at the closed right endpoint of the block. -/
theorem count_le_shift_union {X : ℕ} (hX : 2 ≤ X) :
    (region X).ncard ≤ (E (X + 2)).card := by
  classical
  rw [region_count]
  refine Finset.card_le_card_of_injOn (fun n : ℕ => n + 2) ?_ ?_
  · intro n hn
    obtain ⟨hI, hbad, _⟩ := Finset.mem_filter.mp (show n ∈ regionFinset X from hn)
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hI
    have htwo : Nat.log 2 4 = 2 := by decide
    have hlog : Nat.log 2 4 ≤ Nat.log 2 (X + 2) := Nat.log_mono_right (by omega)
    have hinterval : n + 2 ∈ Finset.Ico (X + 2) (2 * (X + 2)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    refine Finset.mem_filter.mpr ⟨hinterval, ?_, ?_⟩
    · exact hbad.2.1.add (show Even (2 : ℕ) from ⟨1, rfl⟩)
    · apply Finset.card_pos.mpr
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, ?_⟩⟩
      simpa using zero_pairs_of_bad hbad
  · intro a _ b _ hab
    simpa using hab

theorem dyadic_fifth_power :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (region X).ncard ^ 5 ≤ (X + 2) ^ 4 := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  refine ⟨max 2 N, ?_⟩
  intro X hX
  exact (Nat.pow_le_pow_left (count_le_shift_union ((le_max_left 2 N).trans hX)) 5).trans
    (hN (X + 2) (by omega))

def through (Y : ℕ) : Set ℕ := {n | n ≤ Y ∧ Bad n}

theorem region_le_through (X : ℕ) : (region X).ncard ≤ (through (2 * X)).ncard := by
  apply Set.ncard_le_ncard
  · rintro n ⟨hI, hn, _⟩
    exact ⟨(Finset.mem_Ioc.mp hI).2, hn⟩
  · exact (Set.finite_Iic (2 * X)).subset (fun _ hn => hn.1)

/-- A global exceptional count with any coefficient tending to zero gives the receipt's target. -/
theorem target_of_global_decay {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hbound : ∀ᶠ Y : ℕ in atTop, ((through Y).ncard : ℝ) ≤ Real.sqrt Y * f Y) :
    Target := by
  change ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ((region X).ncard : ℝ) ≤ ε * Real.sqrt X
  intro ε hε
  have hsmall := hf.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hbound.and hsmall)
  refine ⟨N, ?_⟩
  intro X hX
  obtain ⟨hcount, hfactor⟩ := hN (2 * X) (by omega)
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  calc
    ((region X).ncard : ℝ) ≤ (through (2 * X)).ncard := by exact_mod_cast region_le_through X
    _ ≤ Real.sqrt ((2 * X : ℕ) : ℝ) * f (2 * X) := hcount
    _ ≤ Real.sqrt ((2 * X : ℕ) : ℝ) * (ε / 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hfactor) (Real.sqrt_nonneg _)
    _ ≤ ε * Real.sqrt X := by
      push_cast
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (mul_nonneg hε.le (Real.sqrt_nonneg X))]

/-- The constant and the positive exponent in the stretched exponential may be arbitrary. -/
theorem target_of_stretched_exponential {C β : ℝ} (hβ : 0 < β)
    (hcount : ∀ᶠ Y : ℕ in atTop,
      ((through Y).ncard : ℝ) ≤ Real.sqrt Y * (C * Real.exp (-(Real.log (Y : ℝ) ^ β)))) :
    Target := by
  apply target_of_global_decay (f := fun Y : ℕ => C * Real.exp (-(Real.log (Y : ℝ) ^ β))) _ hcount
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop hβ).comp hlog
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).const_mul C


open scoped Pointwise

/-- Three coordinates specify an additive quadruple of integers. -/
theorem energy_le_cube (D : Finset ℤ) : D.addEnergy D ≤ D.card ^ 3 := by
  let quads := ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter
    (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1.1 + x.2.1 = x.1.2 + x.2.2)
  change quads.card ≤ D.card ^ 3
  let forget (x : (ℤ × ℤ) × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1.1, x.1.2, x.2.1)
  have h := Finset.card_le_card_of_injOn (t := D ×ˢ (D ×ˢ D)) forget (s := quads) (by
    intro x hx
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨hc, Finset.mem_product.mpr ⟨hd, (Finset.mem_product.mp hb).1⟩⟩)
    (by
      rintro ⟨⟨a,b⟩,c,d⟩ hx ⟨⟨u,v⟩,w,z⟩ hy h
      have hx' : a + c = b + d := (Finset.mem_filter.mp hx).2
      have hy' : u + w = v + z := (Finset.mem_filter.mp hy).2
      obtain ⟨rfl, rfl, rfl⟩ : a = u ∧ b = v ∧ c = w := by simpa [forget] using h
      have hdz : d = z := by omega
      simp [hdz])
  simpa [pow_succ, Nat.mul_assoc] using h

/-- The members of `P` mapping into `V` under translation by `t`. -/
def slice (V P : Finset ℤ) (t : ℤ) : Finset ℤ :=
  P.filter (fun p => t + p ∈ V)

theorem slice_card (V P : Finset ℤ) (t : ℤ) :
    ((V ×ˢ P).filter (fun x : ℤ × ℤ => x.1 - x.2 = t)).card = (slice V P t).card := by
  apply Finset.card_bij (fun x _ => x.2)
  · rintro ⟨v,p⟩ hx
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, hp⟩ := Finset.mem_product.mp hm
    have heq : t + p = v := by dsimp at he; omega
    exact Finset.mem_filter.mpr ⟨hp, heq.symm ▸ hv⟩
  · rintro ⟨v,p⟩ hx ⟨w,q⟩ hy he
    obtain ⟨_, hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hy⟩ := Finset.mem_filter.mp hy
    change p = q at he
    dsimp at hx hy
    exact Prod.ext (by omega) he
  · intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    exact ⟨(t + p, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hp⟩, by simp⟩, rfl⟩

theorem sum_slice_card (V P : Finset ℤ) :
    ∑ t ∈ V - P, (slice V P t).card = V.card * P.card := by
  simp_rw [← slice_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr, Finset.card_product]
  intro x hx
  exact Finset.sub_mem_sub (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2

theorem card_le_of_energy_bound (D : Finset ℤ) {B : ℝ} (hB : 0 ≤ B)
    (h : (D.card : ℝ) ^ 4 ≤ B * D.addEnergy D) : (D.card : ℝ) ≤ B := by
  have hE : (D.addEnergy D : ℝ) ≤ (D.card : ℝ) ^ 3 := by exact_mod_cast energy_le_cube D
  by_cases hD : D.card = 0
  · simpa [hD] using hB
  · have hp : (0 : ℝ) < D.card := by exact_mod_cast Nat.pos_of_ne_zero hD
    apply le_of_mul_le_mul_right _ (pow_pos hp 3)
    calc
      (D.card : ℝ) * (D.card : ℝ) ^ 3 = (D.card : ℝ) ^ 4 := by ring
      _ ≤ B * (D.addEnergy D : ℝ) := h
      _ ≤ B * (D.card : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hE hB

/-- Translate averaging from Section 5 of Aquila's paper. Relative fourth-moment bounds for
the slices and the size of the difference set `V - P` give an upper bound for `P.card`. -/
theorem translate_length_bound (V P : Finset ℤ) (hV : V.Nonempty) {K L : ℝ}
    (hL : 0 ≤ L) (hg : ((V - P).card : ℝ) ≤ K * V.card)
    (hlocal : ∀ t ∈ V - P, let D := slice V P t
      (D.card : ℝ) ^ 4 ≤ (L * Real.sqrt P.card) * D.addEnergy D) :
    (P.card : ℝ) ≤ (K * L) ^ 2 := by
  have hV' : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hB : 0 ≤ L * Real.sqrt P.card := mul_nonneg hL (Real.sqrt_nonneg _)
  have htotal : (V.card : ℝ) * P.card ≤ ((V - P).card : ℝ) * (L * Real.sqrt P.card) := by
    calc
      _ = ∑ t ∈ V - P, ((slice V P t).card : ℝ) := by exact_mod_cast (sum_slice_card V P).symm
      _ ≤ ∑ _t ∈ V - P, (L * Real.sqrt P.card) :=
        Finset.sum_le_sum (fun t ht => card_le_of_energy_bound _ hB (hlocal t ht))
      _ = _ := by simp
  have hP : (P.card : ℝ) ≤ (K * L) * Real.sqrt P.card := by
    apply le_of_mul_le_mul_left _ hV'
    calc
      _ ≤ ((V - P).card : ℝ) * (L * Real.sqrt P.card) := htotal
      _ ≤ (K * V.card) * (L * Real.sqrt P.card) := mul_le_mul_of_nonneg_right hg hB
      _ = _ := by ring
  by_cases hp : P.card = 0
  · rw [hp, Nat.cast_zero]
    positivity
  have hroot : 0 < Real.sqrt (P.card : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hp)
  have hroot_le : Real.sqrt (P.card : ℝ) ≤ K * L := by
    apply le_of_mul_le_mul_right _ hroot
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg P.card), hP]
  calc
    (P.card : ℝ) = (Real.sqrt (P.card : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg P.card)).symm
    _ ≤ (K * L) ^ 2 := by gcongr

/-- The fixed-width box allows leading zeroes. The membership test below uses the actual
length of the integer, so it tests its ordinary base-b expansion. -/
noncomputable def palBox (b k : ℕ) : Finset ℕ :=
  GoldbachMirrorWord.box b k (Finset.range b)

def RadixPalindrome (b n : ℕ) : Prop := n ∈ palBox b (Nat.log b n + 1)

noncomputable def badPalBox (b k : ℕ) : Finset ℕ := by
  classical
  exact (palBox b k).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)

noncomputable def countPart (X : ℕ) (p : ℕ → Prop) : ℕ := by
  classical
  exact ((regionFinset X).filter p).card

private theorem two_lengths {b X n : ℕ} (hb : 2 ≤ b) (h : n ∈ Finset.Ioc X (2 * X)) :
    Nat.log b n = Nat.log b X ∨ Nat.log b n = Nat.log b X + 1 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp h
  have hl : Nat.log b X ≤ Nat.log b n := Nat.log_mono_right hlo.le
  have hx := Nat.lt_pow_succ_log_self (b := b) (by omega) X
  have hu : n < b ^ (Nat.log b X + 2) := calc
    n ≤ X * b := hhi.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left X hb)
    _ < b ^ (Nat.log b X + 1) * b := Nat.mul_lt_mul_of_pos_right hx (by omega)
    _ = _ := (pow_succ b _).symm
  have := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hu
  omega

private theorem block_palindromes_le_two_boxes {b : ℕ} (hb : 2 ≤ b) (X : ℕ) :
    countPart X (RadixPalindrome b) ≤ (badPalBox b (Nat.log b X + 1)).card +
      (badPalBox b (Nat.log b X + 2)).card := by
  classical
  apply le_trans (Finset.card_le_card (t := badPalBox b (Nat.log b X + 1) ∪
    badPalBox b (Nat.log b X + 2)) ?_) (Finset.card_union_le _ _)
  intro n hn
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hn
  obtain ⟨hI, hbad, _⟩ := Finset.mem_filter.mp (show n ∈ regionFinset X from hm)
  have hbnd : Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := hbad.2
  change n ∈ palBox b (Nat.log b n + 1) at hp
  rcases two_lengths hb hI with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h ▸ hp, hbnd⟩)
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨?_, hbnd⟩
    simpa only [h, Nat.add_assoc] using hp

private theorem palBox_size {b X k : ℕ} (hb : 2 ≤ b) (hX : 1 ≤ X)
    (hk : k ≤ Nat.log b X + 2) :
    1 + ((palBox b k).card : ℝ) ≤ (1 + Real.sqrt ((b : ℝ) ^ 3)) * Real.sqrt X := by
  have hc : (palBox b k).card = b ^ ((k + 1) / 2) := by
    simpa [palBox, GoldbachMirrorWord.Fold.half] using
      (GoldbachMirrorWord.box_card (b := b) (k := k) (A := Finset.range b) hb (by rfl))
  have hsq : (palBox b k).card ^ 2 ≤ b ^ 3 * X := calc
    _ = b ^ (((k + 1) / 2) * 2) := by rw [hc, pow_mul]
    _ ≤ b ^ (Nat.log b X + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = b ^ 3 * b ^ Nat.log b X := by rw [pow_add, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self b (by omega))
  have h := Real.le_sqrt_of_sq_le
    (show ((palBox b k).card : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 * (X : ℝ) by exact_mod_cast hsq)
  rw [Real.sqrt_mul (by positivity)] at h
  have hone : (1 : ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by simpa using (show (1 : ℝ) ≤ X by exact_mod_cast hX))
  linarith only [add_le_add hone h]

/-- For each fixed base, the palindrome portion of the receipt's exceptional set saves
a positive power over the square-root scale on every dyadic block. -/
theorem palindrome_power_saving (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (countPart X (RadixPalindrome b) : ℝ) ≤ C * (Real.sqrt X) ^ (1 - δ) := by
  classical
  obtain ⟨δ, C, hδ, hδ', hC, hglobal⟩ := Conjectures.Goldbach.DigitalMirrorExceptions b hb
    (Finset.range b) (by rfl) (by simpa using hb)
  let J : ℝ := 1 + Real.sqrt ((b : ℝ) ^ 3)
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨δ, 2 * C * J ^ (1 - δ), hδ, hδ', by positivity, ?_⟩
  intro X hX
  have hbox (k : ℕ) (hk : k ≤ Nat.log b X + 2) :
      ((badPalBox b k).card : ℝ) ≤ (C * J ^ (1 - δ)) * (Real.sqrt X) ^ (1 - δ) := calc
    _ ≤ C * (1 + ((palBox b k).card : ℝ)) ^ (1 - δ) := hglobal k
    _ ≤ C * (J * Real.sqrt X) ^ (1 - δ) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (by positivity) (palBox_size hb hX hk) (by linarith)
    _ = _ := by rw [Real.mul_rpow hJ.le (Real.sqrt_nonneg _), mul_assoc]
  have hnat := block_palindromes_le_two_boxes hb X
  have hreal : (countPart X (RadixPalindrome b) : ℝ) ≤
      ((badPalBox b (Nat.log b X + 1)).card : ℝ) + (badPalBox b (Nat.log b X + 2)).card := by
    exact_mod_cast hnat
  linarith only [hreal.trans (add_le_add (hbox _ (by omega)) (hbox _ (le_refl _)))]

theorem palindrome_decay (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (countPart X (RadixPalindrome b) : ℝ) ≤ ε * Real.sqrt X := by
  obtain ⟨δ, C, hδ, _, _, hbound⟩ := palindrome_power_saving b hb
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun X : ℕ => C * (Real.sqrt X) ^ (-δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp hroot).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually (gt_mem_nhds hε)] with X hX hsmall
  have hs : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hX)
  calc
    _ ≤ C * (Real.sqrt X) ^ (1 - δ) := hbound X hX
    _ = (C * (Real.sqrt X) ^ (-δ)) * Real.sqrt X := by
      rw [show 1 - δ = -δ + 1 by ring, Real.rpow_add hs, Real.rpow_one, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hs.le

private theorem target_iff_complement_of_decay (P : ℕ → ℕ → Prop)
    (hP : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (countPart X (P X) : ℝ) ≤ ε * Real.sqrt X) :
    Target ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (countPart X (fun n => ¬ P X n) : ℝ) ≤ ε * Real.sqrt X := by
  classical
  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε * Real.sqrt X) ↔ _
  constructor
  · intro ht ε he
    filter_upwards [eventually_atTop.2 (ht ε he)] with X hX
    rw [region_count] at hX
    have hle (p : ℕ → Prop) : countPart X p ≤ (regionFinset X).card := Finset.card_filter_le _ p
    exact le_trans (by exact_mod_cast hle (fun n => ¬ P X n)) hX
  · intro h ε he
    have he2 : 0 < ε / 2 := half_pos he
    apply eventually_atTop.1
    filter_upwards [hP _ he2, h _ he2] with X hp hn
    have hsum : countPart X (P X) + countPart X (fun n => ¬ P X n) =
        (regionFinset X).card :=
      @Finset.card_filter_add_card_filter_not ℕ (regionFinset X) (P X)
        (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
    rw [region_count]
    have heq : ((regionFinset X).card : ℝ) =
        (countPart X (P X) : ℝ) + countPart X (fun n => ¬ P X n) := by
      exact_mod_cast hsum.symm
    linarith

/-- The remaining estimate can be restricted to non-palindromes in any chosen fixed base. -/
theorem target_iff_nonpalindrome (b : ℕ) (hb : 2 ≤ b) :
    Target ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (countPart X (fun n => ¬ RadixPalindrome b n) : ℝ) ≤ ε * Real.sqrt X :=
  target_iff_complement_of_decay (fun _ => RadixPalindrome b) (palindrome_decay b hb)

private theorem prime_mod_six {p : ℕ} (hp : Nat.Prime p) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => h₂ (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm
  have h3 : ¬ 3 ∣ p := fun h => h₃ (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm
  have hm2 := Nat.mod_mod_of_dvd p (show 2 ∣ 6 by decide)
  have hm3 := Nat.mod_mod_of_dvd p (show 3 ∣ 6 by decide)
  omega

def classPair (r k : ℕ) : Prop :=
  ∃ a b : ℕ, Nat.Prime (6 * a + r) ∧ Nat.Prime (6 * b + r) ∧ a + b = k

/-- For an even target away from three, either the summand 3 occurs or both primes belong
to its single admissible residue class modulo 6. The shift for residue 5 is included in 2*r. -/
theorem represents_in_class {r k : ℕ} (hr : r = 1 ∨ r = 5) (hn : 4 < 6 * k + 2 * r) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 6 * k + 2 * r) ↔
      Nat.Prime (6 * k + 2 * r - 3) ∨ classPair r k := by
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    by_cases hp3 : p = 3
    · left
      rwa [show 6 * k + 2 * r - 3 = q by omega]
    by_cases hq3 : q = 3
    · left
      rwa [show 6 * k + 2 * r - 3 = p by omega]
    have ne_two {u v : ℕ} (hv : v.Prime) (hs : u + v = 6 * k + 2 * r) : u ≠ 2 := by
      intro hu
      have hd : 2 ∣ v := by omega
      have : 2 = v := ((Nat.dvd_prime hv).mp hd).resolve_left (by decide)
      omega
    have hpr := prime_mod_six hp (ne_two hq hsum) hp3
    have hqr := prime_mod_six hq (ne_two hp (by omega)) hq3
    have hpd := Nat.mod_add_div p 6
    have hqd := Nat.mod_add_div q 6
    have hb : p % 6 = r ∧ q % 6 = r := by
      rcases hr with rfl | rfl <;> rcases hpr with h | h <;> rcases hqr with h' | h' <;> omega
    right
    refine ⟨p / 6, q / 6, ?_, ?_, by omega⟩
    · rwa [show 6 * (p / 6) + r = p by omega]
    · rwa [show 6 * (q / 6) + r = q by omega]
  · rintro (h | ⟨a, b, ha, hb, hab⟩)
    · exact ⟨3, _, Nat.prime_three, h, by omega⟩
    · exact ⟨_, _, ha, hb, by omega⟩

noncomputable def classMisses (X r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X + 1)).filter (fun k =>
    X < 6 * k + 2 * r ∧ 6 * k + 2 * r ≤ 2 * X ∧
    ¬ Nat.Prime (6 * k + 2 * r - 3) ∧ ¬ classPair r k)

private theorem mem_classMisses {X r k : ℕ} (hX : 4 ≤ X) (hr : r = 1 ∨ r = 5) :
    k ∈ classMisses X r ↔ 6 * k + 2 * r ∈ regionFinset X := by
  classical
  by_cases hi : X < 6 * k + 2 * r ∧ 6 * k + 2 * r ≤ 2 * X
  · have hk : k < 2 * X + 1 := by omega
    have hn : 4 < 6 * k + 2 * r := by omega
    have he : Even (6 * k + 2 * r) := ⟨3 * k + r, by omega⟩
    have h3 : ¬ 3 ∣ 6 * k + 2 * r := by rcases hr with rfl | rfl <;> omega
    have hb : Bad (6 * k + 2 * r) ↔
        ¬ Nat.Prime (6 * k + 2 * r - 3) ∧ ¬ classPair r k := by
      unfold Bad
      rw [represents_in_class hr hn, not_or]
      exact and_iff_right hn.le |>.trans (and_iff_right he)
    simp only [classMisses, regionFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    tauto
  · simp only [regionFinset, classMisses, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    tauto

/-- The complete count in the receipt is the sum of the misses for the two same-residue
prime convolutions after accounting for representations using 3. -/
theorem count_by_prime_residue (X : ℕ) (hX : 4 ≤ X) :
    (region X).ncard = (classMisses X 1).card + (classMisses X 5).card := by
  classical
  let f (r k : ℕ) := 6 * k + 2 * r
  let S (r : ℕ) := (classMisses X r).image (f r)
  have ht : regionFinset X = S 1 ∪ S 5 := by
    ext n
    constructor
    · intro h
      obtain ⟨hI, hbad, h3⟩ := Finset.mem_filter.mp (show n ∈ regionFinset X from h)
      have hl := (Finset.mem_Ioc.mp hI).1
      obtain ⟨j, hj⟩ := hbad.2.1
      have hm2 := Nat.mod_mod_of_dvd n (show 2 ∣ 6 by decide)
      have hm3 := Nat.mod_mod_of_dvd n (show 3 ∣ 6 by decide)
      have hd := Nat.mod_add_div n 6
      have hs : n % 6 = 2 ∨ n % 6 = 4 := by omega
      have memS {r k : ℕ} (hr : r = 1 ∨ r = 5) (hk : f r k = n) : n ∈ S r := by
        exact Finset.mem_image.mpr ⟨k, (mem_classMisses hX hr).mpr (by
          change f r k ∈ regionFinset X
          rwa [hk]), hk⟩
      rcases hs with h2 | h4
      · exact Finset.mem_union_left _ (memS (k := n / 6) (Or.inl rfl) (by dsimp [f]; omega))
      · exact Finset.mem_union_right _ (memS (k := n / 6 - 1) (Or.inr rfl) (by dsimp [f]; omega))
    · intro h
      have back {r : ℕ} (hr : r = 1 ∨ r = 5) (hs : n ∈ S r) : n ∈ regionFinset X := by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
        exact (mem_classMisses hX hr).mp hk
      exact (Finset.mem_union.mp h).elim (back (Or.inl rfl)) (back (Or.inr rfl))
  have hd : Disjoint (S 1) (S 5) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₅
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h₁
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h₅
    dsimp [f] at ha hb
    omega
  have hcard (r : ℕ) : (S r).card = (classMisses X r).card := by
    apply Finset.card_image_of_injective
    intro a b hab
    dsimp [f] at hab
    omega
  rw [region_count, ht, Finset.card_union_of_disjoint hd, hcard, hcard]

def classBound (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ((classMisses X r).card : ℝ) ≤ ε * Real.sqrt X

theorem target_iff_class_bounds : Target ↔ classBound 1 ∧ classBound 5 := by
  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε * Real.sqrt X) ↔ _
  have h4 : ∀ᶠ X : ℕ in atTop, 4 ≤ X := eventually_ge_atTop 4
  constructor
  · intro ht
    have bound (r : ℕ) (hr : r = 1 ∨ r = 5) : classBound r := by
      intro ε hε
      filter_upwards [h4, eventually_atTop.2 (ht ε hε)] with X hX h
      have hc := count_by_prime_residue X hX
      have hle : (classMisses X r).card ≤ (region X).ncard := by
        rcases hr with rfl | rfl <;> omega
      exact le_trans (by exact_mod_cast hle) h
    exact ⟨bound 1 (Or.inl rfl), bound 5 (Or.inr rfl)⟩
  · rintro ⟨h₁, h₅⟩ ε hε
    apply eventually_atTop.1
    filter_upwards [h4, h₁ (ε / 2) (half_pos hε), h₅ (ε / 2) (half_pos hε)] with X hX ha hb
    have hc : ((region X).ncard : ℝ) =
        ((classMisses X 1).card : ℝ) + (classMisses X 5).card := by
      exact_mod_cast count_by_prime_residue X hX
    linarith

/-- The polynomial major-arc cutoff used in the verified binary-shift estimate. -/
private noncomputable abbrev initialMajorCutoff : GoldbachMajorCutoff := by
  let P (X : ℕ) := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  have bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
      let x : ℝ := (4 * X : ℕ)
      x ^ (203 / 1000 : ℝ) ≤ 2 * (P X : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ P X ∧
        (P X : ℝ) ≤ x ^ (41 / 200 : ℝ) := by
    intro x
    have hx : (2 : ℝ) ^ 200 ≤ x := by
      change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
      exact_mod_cast hX
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2 ^ 200).trans hx
    have h2 : (2 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 200) hx
        (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      norm_num at h
      exact h
    have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hdouble : 2 * x ^ (1 / 5 : ℝ) ≤ x ^ (41 / 200 : ℝ) := calc
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < x)]; norm_num
    have hf : x ^ (41 / 200 : ℝ) < (P X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (203 / 1000 : ℝ) ≤ 41 / 200)
    exact ⟨by linarith, by linarith, Nat.floor_le (Real.rpow_nonneg (by positivity) _)⟩
  exact ⟨P, fun X h => (bounds X h).1, fun X h => (bounds X h).2.1,
    fun X h => (bounds X h).2.2⟩

/-!
The comparison at the common modulus uses the weight
`q ^ ((493 / 100) * (β - 1))`. For the capped zeros the loss from taking
`q ≤ X ^ a` is at most `exp(((493/100)*a - 1)*L)` in each mass. The strict
class-mass bound absorbs its square for some `a > 100/493`. Counting the
remaining multiples costs `O(X ^ (1-a))`. The minor arcs contribute
`O(X ^ (797 / 1000) * (log X) ^ 9)`.

The conductor embedding, signed major-arc comparison, and Bessel estimates below
adapt 归零幻想's PR #4220 (Apache-2.0) in this repository,
`Conjectures.Goldbach.BinaryShiftExceptionUnion`, commit e99b54412.
The variation and coefficient cancellation are from yanze6767's
`Conjectures.Goldbach.DigitalMirrorExceptions`, commit 116c5be88.
-/

namespace ConductorEndpoint

open Finset Filter MeasureTheory Complex GoldbachTwistedMellin DirichletCharacter
open GoldbachSignedPairs GoldbachWeightedMajorResidual GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale representations)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical Topology

variable {cut : GoldbachMajorCutoff}

/-- The cap on the normalized zero gap bounds the loss when the modulus exponent
is increased from 100/493 to a. -/
private theorem capped_power_comparison {x q β a L : ℝ}
    (hx : 0 < x) (hq : 0 < q) (hβ : β ≤ 1) (ha : 100 / 493 ≤ a)
    (hQ : q ≤ x ^ a) (hgap : (1 - β) * Real.log x ≤ L) :
    x ^ (β - 1) ≤ Real.exp (((493 / 100 : ℝ) * a - 1) * L) *
      q ^ ((493 / 100 : ℝ) * (β - 1)) := by
  have hlog := Real.log_le_log hq hQ
  rw [Real.log_rpow hx] at hlog
  have hden := mul_le_mul_of_nonpos_right hlog
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 493 / 100) (sub_nonpos.mpr hβ))
  have hcap := mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ (493 / 100 : ℝ) * a - 1 by linarith only [ha])
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hq, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hcap, hden]

private theorem classMassSq_const_mul {ι κ : Type*} (S : Finset ι) (key : ι → κ)
    (w : ι → ℝ) (A : ℝ) :
    classMassSq S key (fun i => A * w i) = A ^ 2 * classMassSq S key w := by
  unfold classMassSq
  simp_rw [← Finset.mul_sum, mul_pow]
  rw [Finset.mul_sum]

/-- A strict class-mass bound stays below the floor budget on a right
neighborhood of the original conductor exponent. -/
private theorem choose_conductor_exponent {θ θ' : ℝ} (hθ : θ < θ') (L : ℝ) :
    ∃ a : ℝ, 100 / 493 < a ∧ a < 203 / 1000 ∧
      Real.exp (((493 / 100 : ℝ) * a - 1) * L) ^ 2 * θ ≤ θ' := by
  let f (a : ℝ) := Real.exp (((493 / 100 : ℝ) * a - 1) * L) ^ 2 * θ
  have hcont : Continuous f := by unfold f; fun_prop
  have heq : f (100 / 493) = θ := by norm_num [f]
  have hlim : Tendsto f (𝓝[>] (100 / 493 : ℝ)) (𝓝 θ) := by
    rw [← heq]
    exact (hcont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hbudget := hlim.eventually (gt_mem_nhds hθ)
  have hupper : ∀ᶠ a : ℝ in 𝓝[>] (100 / 493 : ℝ), a < 203 / 1000 :=
    (gt_mem_nhds (by norm_num : (100 / 493 : ℝ) < 203 / 1000)).filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ a : ℝ in 𝓝[>] (100 / 493 : ℝ), 100 / 493 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hU, hB⟩ := (hright.and (hupper.and hbudget)).exists
  exact ⟨a, ha, hU, hB.le⟩


private theorem mem_modulusZeros {q : ℕ} [NeZero q] {L T : ℝ}
    {p : DirichletCharacter ℂ q × ℂ} :
    p ∈ modulusZeros q L T ↔ p.1≠1 ∧ p.2 ∈ exceptionalZeros p.1 T ∧
      (1-p.2.re)*Real.log (q:ℝ) ≤ L := by
  rcases p with ⟨χ,z⟩
  simp only [modulusZeros,mem_image,mem_sigma,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨ψ,w⟩,⟨hψ,hz,hGap⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hψ,hz,hGap⟩
  · rintro ⟨hχ,hz,hGap⟩
    exact ⟨⟨χ,z⟩,⟨hχ,hz,hGap⟩,rfl⟩

private theorem global_mode_lift_nonpole {q : ℕ} {i : GlobalMode} (hn : i ≠ none)
    (hd : globalLevel i ∣ q) :
    globalLift q i = some ⟨liftedSpectralCharacter q i,spectralPoint i⟩ := by
  rcases i with _ | ⟨r,χ,z⟩
  · exact (hn rfl).elim
  have hd' : r ∣ q := hd
  simp only [globalLift,dite_eq_left hd,dite_eq_left hd',liftedSpectralCharacter,globalSourceCharacter,spectralPoint]
  rfl

set_option maxHeartbeats 800000 in
private theorem class_mass_with_cap {q X m K H : ℕ} [NeZero q]
    {L T a : ℝ} (ha : 100 / 493 ≤ a) (ha₁ : a ≤ 1) (hX : 0 < X) (hMod : q = classModulus (cappedGlobalModes X L) globalLevel H m)
    (hQ : (q:ℝ) ≤ (X:ℝ)^a)
    (hLarge : ∀ i ∈ compactNonpoleModes X m L T H, 1 < globalLevel i) :
    massSquareByClass q K X (compactNonpoleModes X m L T H) ≤
      Real.exp (((493 / 100 : ℝ) * a - 1) * L) ^ 2 * modulusClassMassSquare q K L T := by
  let S := compactNonpoleModes X m L T H
  let D := modulusZeros q L T
  let f (i : GlobalMode) := (liftedSpectralCharacter q i,spectralPoint i)
  let key (i : GlobalMode) := conductorClass K (liftedSpectralCharacter q i)
  let k (p : DirichletCharacter ℂ q × ℂ) := conductorClass K p.1
  have hDiv (i : GlobalMode) (hi : i ∈ S) : globalLevel i ∣ q :=
    hMod.symm ▸ compactNonpole_level_dvd_class hi
  have hData (i : GlobalMode) (hi : i ∈ S) := mem_compactNonpoleModes.mp hi
  have hG (i : GlobalMode) (hi : i ∈ S) : i ∈ globalModesAt X :=
    (mem_filter.mp (hData i hi).2.1).1
  let hmap : Set.MapsTo f (S:Set GlobalMode) D := by
    intro i hi
    have hm : i ∈ S := hi
    obtain ⟨hn,hi',_,ht⟩ := hData i hm
    have hs := hG i hm
    obtain ⟨hz,hO⟩ := liftedSpectralCharacter_zero_and_order hs hn (hDiv i hm)
    have hχ : liftedSpectralCharacter q i ≠ 1 := by
      intro h1
      have hh := liftedSpectralCharacter_conductor hs (hDiv i hm)
      rw [h1,conductor_one] at hh
      exact (ne_of_gt (hLarge i hm)) hh.symm
    have hβ : 1/2 < (spectralPoint i).re := by
      rcases i with _ | ⟨r,χ,z⟩
      · exact (hn rfl).elim
      obtain ⟨hr,_,_,hMem⟩ := (mem_globalModesAt_zero χ z).mp hs
      let _ : NeZero r := ⟨(Nat.zero_lt_one.trans_le hr).ne'⟩
      have hMem' : z ∈ (exceptionalZeros χ (heightCut (X:ℝ))).filter (shortNearZero X r) := by
        simpa only [globalShortZeros,dite_eq_left (NeZero.ne r)] using hMem
      exact ((mem_exceptionalZeros _ _ _).mp (mem_filter.mp hMem').1).1
    have hqX : (q:ℝ) ≤ X := hQ.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hX : (1:ℝ)≤X) ha₁)
    have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
    have hGap := mul_le_mul_of_nonneg_left (Real.log_le_log hq0 hqX)
      (sub_nonneg.mpr (spectralPoint_re_bounds hs).2)
    have hCap := (mem_filter.mp hi').2
    have hEq : (1-(spectralPoint i).re)*Real.log (X:ℝ) = modeGap X i := by
      cases i <;> simp [spectralPoint,modeGap]
    rw [hEq] at hGap
    exact mem_modulusZeros.mpr ⟨hχ,(mem_exceptionalZeros _ _ _).mpr ⟨hβ,ht,hz⟩,hGap.trans hCap⟩
  have hinj : Set.InjOn f (S:Set GlobalMode) := by
    intro i hi j hj he
    have hiS : i ∈ S := hi
    have hjS : j ∈ S := hj
    have hiD := hDiv i hiS
    have hjD := hDiv j hjS
    have hiG := hG i hiS
    have hjG := hG j hjS
    have hEq : globalLift q i = globalLift q j := by
      rw [global_mode_lift_nonpole (hData i hiS).1 hiD,
        global_mode_lift_nonpole (hData j hjS).1 hjD]
      exact congrArg (fun p : DirichletCharacter ℂ q × ℂ => (some ⟨p.1,p.2⟩ : Mode q)) he
    exact globalLift_injective (mem_filter.mpr ⟨hiG,hiD⟩) (mem_filter.mpr ⟨hjG,hjD⟩) hEq
  have hEqMass : massSquareByClass q K X S = classMassSq S key (modeMass X) := by
    unfold massSquareByClass classMassSq
    dsimp only [key]
    apply sum_congr
    · ext c
      simp only [mem_image]
    · intro c _
      congr 1
      apply sum_congr
      · ext j
        simp only [mem_filter]
      · intro j _
        rfl
  let A := Real.exp (((493 / 100 : ℝ) * a - 1) * L)
  change massSquareByClass q K X S ≤ A ^ 2 * classMassSq D k (modulusModeMass q)
  rw [hEqMass, ← classMassSq_const_mul]
  refine classMassSq_le_of_injection hmap hinj (fun _ _ => rfl)
    (fun i _ => modeMass_nonneg X i) (fun _ _ => mul_nonneg (Real.exp_pos _).le (by unfold modulusModeMass; positivity)) ?_
  intro i hi
  have hOrder := (liftedSpectralCharacter_zero_and_order (hG i hi) (hData i hi).1 (hDiv i hi)).2
  have hgap : (1 - (spectralPoint i).re) * Real.log (X : ℝ) ≤ L := by
    have h := (mem_filter.mp (hData i hi).2.1).2
    have he : (1 - (spectralPoint i).re) * Real.log (X : ℝ) = modeGap X i := by
      cases i <;> simp [spectralPoint, modeGap]
    exact he ▸ h
  change modeMass X i ≤ A * ((analyticOrderNatAt (regularizedL (liftedSpectralCharacter q i))
    (spectralPoint i) : ℝ) * (q : ℝ) ^ ((493 / 100 : ℝ) * ((spectralPoint i).re - 1)))
  rw [hOrder, modeMass_eq_spectral_power hX (hG i hi), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (capped_power_comparison
    (Nat.cast_pos.mpr hX) (Nat.cast_pos.mpr (NeZero.pos q)) (spectralPoint_re_bounds (hG i hi)).2
    ha hQ hgap) (Nat.cast_nonneg _)

private theorem compact_class_mass_with_cap {θ θ' a : ℝ} (hθ' : 0 ≤ θ') (hBound : FixedModulusClassBound θ)
    (ha : 100 / 493 ≤ a) (ha₁ : a ≤ 1)
    {K H : ℕ} (hH : 0 < H) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hBudget : Real.exp (((493 / 100 : ℝ) * a - 1) * L) ^ 2 * θ ≤ θ') :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m →
      (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ) ≤ (X:ℝ)^a →
      massSquareByClass (classModulus (cappedGlobalModes X L) globalLevel H m) K X
        (compactNonpoleModes X m L T H) ≤ θ' := by
  obtain ⟨q₀,hq₀⟩ := hBound K L T
  filter_upwards [eventually_bounded_modes_have_large_level (max q₀ 1) hL hT,
    eventually_ge_atTop (1:ℕ)] with X hX hX1 m hm hModBound
  let S := compactNonpoleModes X m L T H
  let q := classModulus (cappedGlobalModes X L) globalLevel H m
  have hq : 0 < q := commonModulus_pos hH hm L
  let _ : NeZero q := ⟨hq.ne'⟩
  have hLarge (i : GlobalMode) (hi : i ∈ S) : max q₀ 1 < globalLevel i := by
    obtain ⟨hn,hi',_,ht⟩ := mem_compactNonpoleModes.mp hi
    exact hX _ (mem_filter.mp hi').1 hn (mem_filter.mp hi').2 ht
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi⟩ := hS
    have hd : globalLevel i ∣ q := compactNonpole_level_dvd_class hi
    have hq' : q₀ ≤ q := (le_max_left _ _).trans ((hLarge _ hi).le.trans (Nat.le_of_dvd hq hd))
    exact (class_mass_with_cap (cut := cut) (X:=X) (q:=q) (K:=K) ha ha₁ hX1 rfl
      hModBound (fun i hi => (le_max_right _ _).trans_lt (hLarge i hi))).trans
      ((mul_le_mul_of_nonneg_left (hq₀ q hq' _) (sq_nonneg _)).trans hBudget)
  · have hEmpty : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    change massSquareByClass q K X S ≤ θ'
    simp only [hEmpty,massSquareByClass,image_empty,sum_empty]
    exact hθ'

private theorem large_modulus_count {C : ℕ} (hC : 0 < C) (L : ℝ) {a : ℝ} (ha : a ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop,
      (((range (4*X+1)).filter (fun m =>
        (X:ℝ)^a < (classModulus (cappedGlobalModes X L) globalLevel C m:ℝ))).card:ℝ)
      ≤ A*(X:ℝ)^(1-a) := by
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  refine ⟨(2:ℝ)^N*(4*(C:ℝ)+1),by positivity,?_⟩
  filter_upwards [hN,eventually_ge_atTop (1:ℕ)] with X hNX hX
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx1
  have hT := Real.rpow_pos_of_pos hx0 a
  have hp := large_classModulus_card_le (cappedGlobalModes X L) globalLevel (B:=4*X) hC hT
  refine hp.trans ?_
  have heq : (C:ℝ)*((4*X:ℕ):ℝ)/(X:ℝ)^a =
      (4*(C:ℝ))*(X:ℝ)^(1-a) := by
    push_cast
    calc
      _ = (4*(C:ℝ))*((X:ℝ)/(X:ℝ)^a) := by ring
      _ = (4*(C:ℝ))*((X:ℝ)^(1:ℝ)/(X:ℝ)^a) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hx0]
  rw [heq]
  have hpow := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hNX
  have h1 := Real.one_le_rpow hx1 (sub_nonneg.mpr ha)
  calc
    _ ≤ (2:ℝ)^N*((4*(C:ℝ))*(X:ℝ)^(1-a)+1) := by gcongr
    _ ≤ (2:ℝ)^N*((4*(C:ℝ))*(X:ℝ)^(1-a)+(X:ℝ)^(1-a)) := by gcongr
    _ = _ := by ring

/-- Among integers up to 4X, the count with common modulus greater than w(X)√X
is o(√X) for every w tending to infinity. -/
theorem large_modulus_sqrt_decay {C : ℕ} (hC : 0 < C) (L : ℝ)
    {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (((range (4 * X + 1)).filter (fun n =>
      w X * Real.sqrt X < (classModulus (cappedGlobalModes X L) globalLevel C n : ℝ))).card : ℝ)
      ≤ ε * Real.sqrt X := by
  obtain ⟨N, hN⟩ := eventually_capped_mode_card_bounded L
  let A : ℝ := 2 ^ N
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : Tendsto (fun X : ℕ => A * (4 * (C : ℝ) / w X + (Real.sqrt X)⁻¹))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (((tendsto_inv_atTop_zero.comp hw).const_mul (4 * (C : ℝ))).add
        (tendsto_inv_atTop_zero.comp hs)).const_mul A
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ), hw.eventually_gt_atTop 0,
    hsmall.eventually (gt_mem_nhds hε)] with X hNX hX hwX hsmallX
  have hroot : 0 < Real.sqrt X := Real.sqrt_pos.2 (by exact_mod_cast hX)
  have hT := large_classModulus_card_le (cappedGlobalModes X L) globalLevel (B := 4 * X)
    hC (mul_pos hwX hroot)
  have hA : (2 : ℝ) ^ (cappedGlobalModes X L).card ≤ A :=
    pow_le_pow_right₀ (by norm_num) hNX
  have heq : (C : ℝ) * ((4 * X : ℕ) : ℝ) / (w X * Real.sqrt X) + 1 =
      (4 * (C : ℝ) / w X + (Real.sqrt X)⁻¹) * Real.sqrt X := by
    calc
      _ = (4 * (C : ℝ)) * (Real.sqrt X) ^ 2 / (w X * Real.sqrt X) + 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg X)]
        push_cast
        ring
      _ = _ := by field_simp
  exact hT.trans (by
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hA (by positivity)).trans hsmallX.le) hroot.le)

/-- Removing the large common moduli preserves the task's square-root estimate. -/
theorem target_iff_bounded_class_modulus {C : ℕ} (hC : 0 < C) (L : ℝ)
    {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    Target ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (countPart X (fun n => (classModulus (cappedGlobalModes X L) globalLevel C n : ℝ)
        ≤ w X * Real.sqrt X) : ℝ) ≤ ε * Real.sqrt X := by
  let P (X n : ℕ) := w X * Real.sqrt X <
    (classModulus (cappedGlobalModes X L) globalLevel C n : ℝ)
  have hP (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
      (countPart X (P X) : ℝ) ≤ ε * Real.sqrt X := by
    filter_upwards [large_modulus_sqrt_decay (cut := cut) hC L hw ε hε] with X hX
    apply le_trans _ hX
    exact_mod_cast card_le_card (show (regionFinset X).filter (P X) ⊆
        (range (4 * X + 1)).filter (P X) from by
      intro n hn
      obtain ⟨hn, hp⟩ := mem_filter.mp hn
      have hI := (mem_Ioc.mp (mem_filter.mp (show n ∈ regionFinset X from hn)).1).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
  simpa only [P, not_lt] using target_iff_complement_of_decay P hP

private theorem norm_sub_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 3500000 in
private theorem signed_floor_with_cap {θ₀ θ η L a : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ₀)
    (ha : 100 / 493 ≤ a) (ha₁ : a ≤ 1)
    (hBudget : Real.exp (((493 / 100 : ℝ) * a - 1) * L) ^ 2 * θ₀ ≤ θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) :
    ∃ (B : ℕ → Finset ℕ) (D c : ℝ), 0 ≤ D ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ((B X).card:ℝ) ≤ D*(X:ℝ)^(1-a)) ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        m ∉ B X → c*(X:ℝ) ≤ (shortSignedCoefficient X m).re) := by
  let ε := (1-θ)/40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K,H,hK,hH,hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A,hA,hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H:=H) hK
  obtain ⟨T,hT,hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨D,hD,hExc⟩ := large_modulus_count (cut := cut) hH L ha₁
  obtain ⟨s,hs,hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := compact_class_mass_with_cap (cut := cut) (K:=K) hθ hSharp ha ha₁ hH hL
    (zero_le_one.trans hT) hBudget
  let B (X : ℕ) := (range (4*X+1)).filter (fun m =>
    (X:ℝ)^a < (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ))
  refine ⟨B,D,((1-θ)/8)*s,hD,mul_pos (by linarith only [hθ₁]) hs,hExc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped,hSupport,hFull,hCompact,hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0:ℝ)<16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hB
  obtain ⟨hm₁,hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4*X := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X from hX)
  have hLeft : (5/2:ℝ)*(X:ℝ) ≤ (m:ℝ) := by
    have h' : (5:ℝ)*(X:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m:ℝ) ≤ (7/2:ℝ)*(X:ℝ) := by
    have h' : (2:ℝ)*(m:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have hMod : (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ) ≤
      (X:ℝ)^a := by
    by_contra! h
    exact hB (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖ ≤
      ε*(X:ℝ)*S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A*(X:ℝ)*S*(X:ℝ)^(-(η/16)) ≤ ε*(X:ℝ)*S
    calc
      _ = (A*(X:ℝ)^(-(η/16)))*((X:ℝ)*S) := by ring
      _ ≤ ε*((X:ℝ)*S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m-compactFullCoefficient X m L T K H‖ ≤
      5*ε*(X:ℝ)*S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m-shortSmoothCoefficient X m‖+
        ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖+
        ‖cappedSmoothCoefficient X m L-supportedSmoothCoefficient X m L K H‖+
        ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖+
        ‖supportedFullCoefficient X m L K H-compactFullCoefficient X m L T K H‖ := by
          have h₁ := norm_sub_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := norm_sub_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := norm_sub_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := norm_sub_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
            (cappedSmoothCoefficient X m L)
          linarith only [h₁,h₂,h₃,h₄]
      _ ≤ _ := by linarith only [a₁,a₂,a₃,a₄,a₅,
        show (1-θ)/40*(X:ℝ)*S = ε*(X:ℝ)*S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re-5*ε*(X:ℝ)*S ≤ (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m-compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m-compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr,hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1-θ)/8)*(X:ℝ)*S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1-θ)/8)*(X:ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1-θ)/8)*(X:ℝ)*s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1-θ)/8)*(X:ℝ)*S = (1-θ)*((X:ℝ)/4)*S-5*ε*(X:ℝ)*S := by
        dsimp only [ε]; ring
      linarith only [hFloor,hRe,hr]

open GoldbachSmoothWindow GoldbachPrincipalSeries
open GoldbachMovingWindows (primeLog primeLog_energy)

private theorem pointwise_at_cutoff : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ P : ℕ, 1 ≤ P → P ≤ 4*X → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ GoldbachNarrowMajor.arcs (4*X) P → ‖primeSeries X t‖ ≤
        D * (100000 * Real.log (4*X : ℕ)^4 * scale (4*X) P) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨D, hD, hvar⟩ := DigitalSlicesMinor.variation_uniform
  obtain ⟨N, hN⟩ := eventually_atTop.1 GoldbachNarrowMajor.weighted_minor_prefix
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with X hX P hP hPn t ht hnot
  have hX2 : 2 ≤ X := (le_max_right N 2).trans hX
  rw [primeSeries_eq_block (by omega : 0 < X)]
  have h := hN (4*X) (by omega) P hP hPn t ht hnot X (2*X-1) (by omega) (by omega)
    (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
  exact h.trans (mul_le_mul_of_nonneg_right (hvar X (by omega)) (by unfold scale; positivity))

private theorem minor_pointwise : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ DigitalSlicesMinor.minorRegion X →
      ‖primeSeries X t‖ ≤ D * (100000 * Real.log (4 * X : ℕ) ^ 4 * scale (4 * X) (cutoff X)) := by
  obtain ⟨D, hD, h⟩ := pointwise_at_cutoff
  refine ⟨D, hD, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2^200 : ℕ)] with X hb hX
  obtain ⟨hP, _, _, hPn, _⟩ := chosen_cutoff_bounds (X := X) (by omega)
  exact hb (cutoff X) hP (by omega)

private theorem minor_fourth_moment : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ,
    let n : ℕ := 4 * X
    (∑ m ∈ Finset.range M, ‖minorCoefficient X m‖ ^ 2) ≤
      (D * (100000 * Real.log n ^ 4 * scale n (cutoff X))) ^ 2 *
        (Real.log 4 * (n : ℝ) * Real.log n) := by
  obtain ⟨D, hD, hsup⟩ := minor_pointwise (cut := cut)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hsup] with X hminor M
  let n := 4 * X
  let P := cutoff X
  let B := 100000 * Real.log (n : ℝ) ^ 4 * scale n P
  have hB : 0 ≤ B := by unfold B scale; positivity
  have hParseval := Conjectures.Goldbach.ContinuousParseval (4 * X) (primeWeight X)
  change (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) =
    ∑ k ∈ range (4 * X + 1), (primeWeight X k) ^ 2 at hParseval
  have hEnergy := hParseval.symm.le.trans (DigitalSlicesMinor.primeSeries_l2 X)
  exact (WindowBessel.minorFourthMoment n M (primeWeight X) (GoldbachNarrowMajor.arcs n P)
    (D * B) (GoldbachEstermann.measurable_block_arcs _ _) (mul_nonneg hD.le hB) hminor).trans
      (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _))

private theorem scale_sq_le {n P : ℕ} (hn : 0 < (n : ℝ)) (hP : 0 < (P : ℝ)) :
    (scale n P)^2 ≤ 2*((n : ℝ)*((n : ℝ)/P+(n : ℝ)^(3/5 : ℝ))) := by
  let u := (n : ℝ)/Real.sqrt P
  let v := (n : ℝ)^(4/5 : ℝ)
  have hu : u^2 = (n : ℝ)*((n : ℝ)/P) := by
    dsimp [u]; rw [div_pow,Real.sq_sqrt hP.le]; ring
  have hv : v^2 = (n : ℝ)*(n : ℝ)^(3/5 : ℝ) := by
    dsimp [v]; rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_one_add' hn.le (by norm_num)]
    norm_num
  change (u+v)^2 ≤ _
  calc (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith only [sq_nonneg (u-v)]
       _ = _ := by rw [hu,hv]; ring

private theorem scale_budget {n P : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ)) :
    (scale n P)^2 ≤ 2 * (n : ℝ) * (3 * (n : ℝ) ^ (797 / 1000 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (n : ℝ) / P ≤ 2 * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    apply (div_le_iff₀ hP0).mpr
    have h := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg hn0.le (797/1000 : ℝ))
    rw [← Real.rpow_add hn0, show (797 / 1000 : ℝ) + 203 / 1000 = 1 by norm_num, Real.rpow_one] at h
    linarith only [h]
  have hterms : (n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ) ≤ 3 * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    linarith only [hq, Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3/5 : ℝ) ≤ 797/1000)]
  calc
    _ ≤ 2 * ((n : ℝ) * ((n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ))) :=
      scale_sq_le hn0 hP0
    _ = 2 * (n : ℝ) * ((n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hterms (by positivity)

private theorem central_count_of_major_floor {a : ℝ} (ha : (797 / 1000 : ℝ) < a)
    (B : ℕ → Finset ℕ) (H : MajorFloorOutside B) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (((GoldbachCenterWindows.centralWindow X).filter (fun m => ordinaryException m ∧ m ∉ B X)).card : ℝ) ≤
      C * (X : ℝ) ^ a := by
  obtain ⟨c, hc, hmajor⟩ := H
  obtain ⟨D, hD, hmoment⟩ := minor_fourth_moment (cut := cut)
  let C : ℝ := (96 * (D * 100000) ^ 2 * Real.log 4 * 3 ^ 9 * (4 : ℝ) ^ (797 / 1000 : ℝ)) / c ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hs := ((isLittleO_log_rpow_rpow_atTop (9 : ℝ) (sub_pos.mpr ha)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hmajor, hmoment, hs, eventually_ge_atTop (2 ^ 200 : ℕ)] with X hmaj hmoment hlog hX
  let n := 4 * X
  let P := cutoff X
  let E := (GoldbachCenterWindows.centralWindow X).filter (fun m => ordinaryException m ∧ m ∉ B X)
  have hX2 : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hn : 2 ^ 200 ≤ n := hX.trans (by dsimp [n]; omega)
  have hn0 : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnX : (n : ℝ) = 4 * (X : ℝ) := by simp [n]
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hlognX : Real.log (n : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    rw [hnX, Real.log_mul (by norm_num) hXR.ne']
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [hlog4]
    have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2R]
  obtain ⟨hP, _, _, _, _⟩ := GoldbachWeightedException.chosen_cutoff_bounds (X:=X) hn
  have hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ) := GoldbachMajorCutoff.lower X hn
  have hE : E ⊆ Finset.range (n + 1) := by
    intro m hm
    obtain ⟨hhi, _⟩ := mem_filter.mp hm
    have hi := (GoldbachCenterWindows.mem_centralWindow.mp hhi).2
    exact mem_range.mpr (by dsimp [n]; omega)
  have hterm (m : ℕ) (hm : m ∈ E) : c * (X : ℝ) ≤ ‖minorCoefficient X m‖ := by
    obtain ⟨hcen, ⟨he, hrep⟩, hnot⟩ := mem_filter.mp hm
    have hmaj' := hmaj m hcen he hnot
    have hzero := congrArg Complex.re (DigitalSlicesMinor.coefficients_cancel (X := X) hrep)
    simp only [Complex.add_re, Complex.zero_re] at hzero
    have hnrm := (abs_le.mp (Complex.abs_re_le_norm (minorCoefficient X m))).1
    linarith only [hmaj', hzero, hnrm]
  have he : (E.card : ℝ) * (c * (X : ℝ)) ^ 2 ≤
      (D * (100000 * Real.log (n : ℝ) ^ 4 * scale n P)) ^ 2 *
        (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) := calc
    _ = ∑ _m ∈ E, (c * (X : ℝ)) ^ 2 := by simp
    _ ≤ ∑ m ∈ E, ‖minorCoefficient X m‖ ^ 2 := Finset.sum_le_sum fun m hm =>
      pow_le_pow_left₀ (by positivity) (hterm m hm) 2
    _ ≤ ∑ m ∈ Finset.range (n+1), ‖minorCoefficient X m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hmoment (n+1)
  have hbudget : (D * (100000 * Real.log (n : ℝ) ^ 4 * scale n P)) ^ 2 *
        (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) ≤
      (C * (Real.log X) ^ 9 * (X : ℝ) ^ (797 / 1000 : ℝ)) * (c * (X : ℝ)) ^ 2 := calc
    _ = ((D * 100000) ^ 2 * Real.log 4 * (n : ℝ) * Real.log (n : ℝ) ^ 9) * (scale n P)^2 := by ring
    _ ≤ ((D * 100000) ^ 2 * Real.log 4 * (n : ℝ) * Real.log (n : ℝ) ^ 9) *
        (2 * (n : ℝ) * (3 * (n : ℝ) ^ (797 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_left (scale_budget hn0 hP hcut) (by positivity)
    _ = ((6 * (D * 100000) ^ 2 * Real.log 4 * (n : ℝ)^2) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
        Real.log (n : ℝ) ^ 9 := by ring
    _ ≤ ((6 * (D * 100000) ^ 2 * Real.log 4 * (n : ℝ)^2) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
        (3 * Real.log (X : ℝ)) ^ 9 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlogn hlognX 9) (by positivity)
    _ = _ := by
      rw [hnX, Real.mul_rpow (by norm_num) hXR.le]
      dsimp [C]
      field_simp
      ring
  have hcount := le_of_mul_le_mul_right (he.trans hbudget) (sq_pos_of_pos (mul_pos hc hXR))
  have hlog' : (Real.log (X : ℝ)) ^ 9 ≤ (X : ℝ) ^ (a - 797 / 1000) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs, Real.rpow_ofNat,
      abs_of_nonneg (Real.rpow_nonneg hXR.le _), abs_of_nonneg (pow_nonneg hlogX _), one_mul] using hlog
  refine hcount.trans ?_
  calc
    _ ≤ C * (X : ℝ) ^ (a - 797 / 1000) * (X : ℝ) ^ (797 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hC.le) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hXR, sub_add_cancel]

private theorem dyadic_count_of_major_floor {e : ℝ} (he : 797 / 1000 < e)
    (B : ℕ → Finset ℕ) (H : MajorFloorOutside B)
    {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ᶠ X : ℕ in atTop, ((B X).card:ℝ) ≤ K*(X:ℝ)^e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℕ in atTop,
      (((Finset.Icc Z (2*Z)).filter ordinaryException).card:ℝ) ≤ C*(Z:ℝ)^e := by
  obtain ⟨C,hC,hcen⟩ := central_count_of_major_floor (cut := cut) he B H
  have hcen' : ∀ᶠ X : ℕ in atTop,
      (((GoldbachCenterWindows.centralWindow X).filter ordinaryException).card:ℝ) ≤
        (C+K)*(X:ℝ)^e := by
    filter_upwards [hcen,hB] with X h₁ h₂
    let A := (GoldbachCenterWindows.centralWindow X).filter ordinaryException
    let F := (GoldbachCenterWindows.centralWindow X).filter
      (fun m => ordinaryException m ∧ m ∉ B X)
    have hsub : A ⊆ F ∪ B X := by
      intro m hm
      obtain ⟨hwindow,hE⟩ := mem_filter.mp hm
      by_cases hb : m ∈ B X
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_filter.mpr ⟨hwindow,hE,hb⟩)
    have hcard : (A.card:ℝ) ≤ (F.card:ℝ)+(B X).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact hcard.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcen'
  have hm : 0<C+K := add_pos_of_pos_of_nonneg hC hK
  refine ⟨3*(C+K),by positivity,eventually_atTop.2 ?_⟩
  exact ⟨max 100 (3*N+1), GoldbachCenterWindows.dyadic_count_of_central_bound ordinaryException
    hm.le (by linarith only [he]) N hN⟩

end ConductorEndpoint

open GoldbachSignedPairs GoldbachWeightedMajorResidual GoldbachWeightedException in
/-- Unconditional count for all even integers in the closed dyadic interval without a prime pair. -/
theorem even_exception_power_saving :
    ∃ e : ℝ, 797 / 1000 < e ∧ e < 393 / 493 ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.Icc X (2 * X)).filter ordinaryException).card : ℝ) ≤
        C * (X : ℝ) ^ e := by
  classical
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨θ₀, hθ₀, hθ₀₁, hClass⟩ := fixedModulusClassBound_via_public_square
  let θ := (θ₀ + 1) / 2
  have hθgap : θ₀ < θ := by dsimp [θ]; linarith only [hθ₀₁]
  have hθ₁ : θ < 1 := by dsimp [θ]; linarith only [hθ₀₁]
  obtain ⟨L, hL, hCap⟩ := exists_uniform_gap_cap
    (div_pos (sub_pos.mpr hθ₁) (by norm_num : (0 : ℝ) < 40))
  obtain ⟨a, ha, ha', hBudget⟩ := ConductorEndpoint.choose_conductor_exponent hθgap L
  have ha₁ : a ≤ 1 := by linarith only [ha']
  have he : 797 / 1000 < 1 - a := by linarith only [ha']
  obtain ⟨cut, η, hη, hSep⟩ := exists_majorCutoff_separated L
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨B, K, c, hK, hc, hB, hFloor⟩ := ConductorEndpoint.signed_floor_with_cap (cut := cut)
    (hθ₀.trans hθgap.le) hθ₁ hClass ha.le ha₁ hBudget hη hL hSep (hCap.mono (fun X h => h cut))
  have hmodel : MajorFloorOutside B := by
    refine ⟨c / 2, half_pos hc, ?_⟩
    filter_upwards [hFloor, signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc] with X hF he
    intro m hm hEven hNot
    have hf : c * (X : ℝ) ≤ (signedModelCoefficient shortNearArcCorrection X m).re :=
      hF m hm hEven hNot
    have hd := (abs_le.mp (Complex.abs_re_le_norm
      (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
    simp only [Complex.sub_re] at hd
    linarith only [hf, he m, hd]
  exact ⟨1 - a, he, by linarith only [ha],
    ConductorEndpoint.dyadic_count_of_major_floor (cut := cut) he B hmodel hK hB⟩

open GoldbachWeightedException in
theorem even_exception_bound_393_493 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.Icc X (2 * X)).filter ordinaryException).card : ℝ) ≤
        C * (X : ℝ) ^ (393 / 493 : ℝ) := by
  obtain ⟨e, _, he, C, hC, h⟩ := even_exception_power_saving
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hX h1
  exact hX.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) he.le) hC.le)

open GoldbachWeightedException in
/-- Restriction to the half-open interval and to the two residue classes in the task. -/
theorem dyadic_exception_power_saving :
    ∃ e : ℝ, 797 / 1000 < e ∧ e < 393 / 493 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ X : ℕ in atTop, ((region X).ncard : ℝ) ≤ C * (X : ℝ) ^ e := by
  classical
  obtain ⟨e, he, he', C, hC, hCount⟩ := even_exception_power_saving
  refine ⟨e, he, he', C, hC, ?_⟩
  filter_upwards [hCount] with X h
  rw [region_count]
  apply le_trans _ h
  exact_mod_cast Finset.card_le_card (show regionFinset X ⊆
      (Finset.Icc X (2 * X)).filter ordinaryException from by
    intro n hn
    obtain ⟨hi, hb, _⟩ := Finset.mem_filter.mp (show n ∈ regionFinset X from hn)
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.le, hu⟩,
      hb.2.1, zero_pairs_of_bad hb⟩)

theorem dyadic_exception_bound_393_493 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((region X).ncard : ℝ) ≤ C * (X : ℝ) ^ (393 / 493 : ℝ) := by
  obtain ⟨e, _, he, C, hC, h⟩ := dyadic_exception_power_saving
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hX h1
  exact hX.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) he.le) hC.le)

theorem dyadic_exception_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ((region X).ncard : ℝ) ≤ C * (X : ℝ) ^ (319 / 400 : ℝ) := by
  obtain ⟨C, hC, h⟩ := dyadic_exception_bound_393_493
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hX h1
  apply hX.trans (mul_le_mul_of_nonneg_left _ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by norm_num)

private theorem small_of_power_bound {f : ℕ → ℝ} {C e a : ℝ} (he : e < a)
    (h : ∀ᶠ X : ℕ in atTop, f X ≤ C*(X : ℝ)^e) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, f X ≤ ε*(X : ℝ)^a := by
  have hlim : Tendsto (fun X : ℕ => C*(X : ℝ)^(-(a-e))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  filter_upwards [h, hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℕ)]
    with X hb hsmall hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  calc
    _ ≤ _ := hb
    _ = (C*(X : ℝ)^(-(a-e)))*(X : ℝ)^a := by
      rw [mul_assoc, ← Real.rpow_add hx, show -(a-e)+a=e by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg hx.le _)

/-- The strict gain at the conductor cutoff removes any fixed coefficient at
the former exponent. -/
theorem dyadic_exception_little_o_393_493 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((region X).ncard : ℝ) ≤ ε*(X : ℝ)^(393/493 : ℝ) := by
  obtain ⟨_, _, he, _, _, h⟩ := dyadic_exception_power_saving
  exact small_of_power_bound he h ε hε

namespace SparseEnergy
noncomputable section
open Finset Filter MeasureTheory GoldbachSignedPairs GoldbachWeightedException
open GoldbachPolynomialMinor205 (wave representations)
open scoped Pointwise Topology Classical

/-- Orthogonality identifies the fourth moment of a masked exceptional set
with the number of its additive quadruples. -/
private theorem fourth_eq_energy (S : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ S, wave (-(n : ℝ) * t)‖ ^ 4) =
      (S.addEnergy S : ℝ) := by
  let f := fun n : ℕ => -(n : ℤ)
  have h := Conjectures.Cuts.Task15427979739773da697a0459 f S 2
  have hsum (t : ℝ) :
      (∑ n ∈ S, wave (-(n : ℝ) * t)) =
        ∑ n : S, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (f n : ℂ) * (t : ℂ)) := by
    rw [← Finset.sum_attach S]
    apply sum_congr rfl
    intro n _
    unfold wave
    congr 1
    dsimp [f]
    push_cast
    ring
  simp_rw [hsum]
  rw [show (4 : ℕ) = 2 * 2 by decide, h, Finset.addEnergy_eq_card_filter]
  congr 1
  apply Finset.card_bij (fun z _ => (((z.1 0 : ℕ), (z.1 1 : ℕ)), ((z.2 0 : ℕ), (z.2 1 : ℕ))))
  · intro z hz
    obtain ⟨_, he⟩ := mem_filter.mp hz
    simp only [Fin.sum_univ_two, f] at he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(z.1 0).2, (z.1 1).2⟩,
      mem_product.mpr ⟨(z.2 0).2, (z.2 1).2⟩⟩, by dsimp; omega⟩
  · intro z _ v _ he
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := (show
      ((z.1 0 : ℕ) = v.1 0 ∧ (z.1 1 : ℕ) = v.1 1) ∧
      (z.2 0 : ℕ) = v.2 0 ∧ (z.2 1 : ℕ) = v.2 1
      by simpa only [Prod.mk.injEq] using he)
    apply Prod.ext <;> funext j <;> apply Subtype.ext <;> fin_cases j <;> assumption
  · rintro ⟨⟨a, b⟩, c, d⟩ hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    obtain ⟨hab, hcd⟩ := mem_product.mp hm
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hc, hd⟩ := mem_product.mp hcd
    refine ⟨(![⟨a, ha⟩, ⟨b, hb⟩], ![⟨c, hc⟩, ⟨d, hd⟩]), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    change a+b=c+d at he
    simp [Fin.sum_univ_two, f]
    omega

/-- If all elements lie on one divisor progression, so do all pair sums.
Cauchy–Schwarz then bounds the fourth power of the number of elements. -/
private theorem divisor_energy (S : Finset ℕ) {H q B : ℕ} (hH : 0 < H) (hq : 0 < q)
    (hB : ∀ n ∈ S, n ≤ B) (hd : ∀ n ∈ S, q ∣ H*n) :
    (S.card : ℝ)^4 ≤ ((H : ℝ)*(2*B)/q + 1) * (S.addEnergy S : ℝ) := by
  have hsum (n : ℕ) (hn : n ∈ S + S) : n ≤ 2*B ∧ q ∣ H*n := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hn
    exact ⟨by have := hB a ha; have := hB b hb; omega,
      by rw [Nat.mul_add]; exact dvd_add (hd a ha) (hd b hb)⟩
  have hcard := Finset.card_le_card_of_injOn (s := S + S) (t := range (H*(2*B)/q+1))
    (fun n => H*n/q) (by
      intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.mul_le_mul_left H (hsum n hn).1)))) (by
      intro a ha b hb he
      have hm := congrArg (· * q) he
      change H*a/q*q = H*b/q*q at hm
      rw [Nat.div_mul_cancel (hsum a ha).2, Nat.div_mul_cancel (hsum b hb).2] at hm
      exact Nat.eq_of_mul_eq_mul_left hH hm)
  rw [card_range] at hcard
  have hdiv : ((H*(2*B)/q : ℕ) : ℝ) ≤ (H : ℝ)*(2*B)/q :=
    (le_div_iff₀ (by exact_mod_cast hq)).mpr (by exact_mod_cast Nat.div_mul_le_self (H*(2*B)) q)
  have hc : ((S+S).card : ℝ) ≤ (H : ℝ)*(2*B)/q + 1 :=
    (show ((S+S).card : ℝ) ≤ ((H*(2*B)/q : ℕ) : ℝ) + 1 by exact_mod_cast hcard).trans
      (add_le_add hdiv le_rfl)
  calc
    _ ≤ ((S+S).card : ℝ)*(S.addEnergy S : ℝ) := by
      exact_mod_cast (show S.card^4 ≤ (S+S).card * S.addEnergy S by
        simpa only [show S.card^4 = S.card^2 * S.card^2 by ring] using le_card_add_mul_addEnergy S S)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

/-- Optimizing the splitting threshold makes the fourth moment homogeneous in the set. -/
private theorem fourth_from_split {M A U E : ℝ} (hM : 0 < M) (hA : 0 < A)
    (h : ∀ W : ℝ, 0 < W → M ≤ W*A + U^2/W^3*E) : M^4 ≤ 16*A^3*U^2*E := by
  let W := M / (2*A)
  have hW : 0 < W := div_pos hM (by positivity)
  have hwA : W*A = M/2 := by dsimp [W]; field_simp
  have hb := h W hW
  rw [hwA] at hb
  have hh : (M/2)*W^3 ≤ U^2*E := by
    calc
      _ ≤ (U^2/W^3*E)*W^3 :=
        mul_le_mul_of_nonneg_right (by linarith only [hb]) (pow_nonneg hW.le 3)
      _ = _ := by field_simp [hW.ne']
  calc
    M^4 = (16*A^3)*((M/2)*W^3) := by dsimp [W]; field_simp; ring
    _ ≤ (16*A^3)*(U^2*E) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

private theorem budget_at_cutoff (Q : ℕ → ℕ) {b e : ℝ} (he : b < e)
    (hQ : ∀ᶠ X : ℕ in atTop, let n := 4*X
      1 ≤ Q X ∧ Q X ≤ n ∧ (GoldbachPolynomialMinor205.scale n (Q X))^2 ≤
        2*(n : ℝ)*(3*(n : ℝ)^b)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ U : ℝ, 0 ≤ U ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4*X) (Q X) → ‖primeSeries X t‖ ≤ U) ∧
      U^2 * (Real.log 4 * ((4*X : ℕ) : ℝ) * Real.log (4*X : ℕ))^3 ≤ D*(X : ℝ)^4*(X : ℝ)^e := by
  obtain ⟨V, hV, hsup⟩ := ConductorEndpoint.pointwise_at_cutoff
  have hlog := ((isLittleO_log_rpow_rpow_atTop (11 : ℝ) (sub_pos.mpr he)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlog
  let D := 6*(V*100000)^2*(Real.log 4)^3
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D*4^4*(4 : ℝ)^e, by positivity, ?_⟩
  filter_upwards [hsup, hQ, eventually_ge_atTop (max N 1)] with X hs hq hX
  let n := 4*X
  let P := Q X
  let U := V*(100000*Real.log (n : ℝ)^4*GoldbachPolynomialMinor205.scale n P)
  have hnpos : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hL : Real.log (n : ℝ)^11 ≤ (n : ℝ)^(e-b) := by
    refine (le_abs_self _).trans ?_
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hnR.le _), one_mul] using hN n (by dsimp [n]; omega)
  have hU : 0 ≤ U := by dsimp [U, GoldbachPolynomialMinor205.scale]; positivity
  refine ⟨U, hU, hs P hq.1 hq.2.1, ?_⟩
  let F := (V*100000)^2*(Real.log 4)^3*(n : ℝ)^3*Real.log (n : ℝ)^11
  have hF : 0 ≤ F := by dsimp [F]; positivity
  calc
    _ = F*(GoldbachPolynomialMinor205.scale n P)^2 := by dsimp [U,F,n,P]; ring
    _ ≤ F*(2*(n : ℝ)*(3*(n : ℝ)^b)) := mul_le_mul_of_nonneg_left hq.2.2 hF
    _ = D*(n : ℝ)^4*((n : ℝ)^b*Real.log (n : ℝ)^11) := by dsimp [D,F]; ring
    _ ≤ D*(n : ℝ)^4*((n : ℝ)^b*(n : ℝ)^(e-b)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hnR, add_sub_cancel,
        show (n : ℝ) = 4*(X : ℝ) by simp [n], Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]
      ring

/-- The minor-arc supremum squared times the cube of the prime second moment. -/
private theorem minor_energy_budget {cut : GoldbachMajorCutoff} {e : ℝ} (he : 797/1000 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ U : ℝ, 0 ≤ U ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ DigitalSlicesMinor.minorRegion X → ‖primeSeries X t‖ ≤ U) ∧
      U^2 * (Real.log 4 * ((4*X : ℕ) : ℝ) * Real.log (4*X : ℕ))^3 ≤ D*(X : ℝ)^4*(X : ℝ)^e := by
  apply budget_at_cutoff cutoff he
  filter_upwards [eventually_ge_atTop (2^200 : ℕ)] with X hX
  have hn : 2^200 ≤ 4*X := by omega
  obtain ⟨hP, _, _, hPn, _⟩ := chosen_cutoff_bounds (X := X) hn
  exact ⟨hP, by omega, ConductorEndpoint.scale_budget (by omega) hP (GoldbachMajorCutoff.lower X hn)⟩

private theorem minor_subset_fourth {cut : GoldbachMajorCutoff} {c e : ℝ}
    (hc : 0 < c) (he : 797/1000 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ n ∈ T, representations n = 0) → (∀ n ∈ T, c*(X : ℝ) ≤ (majorCoefficient X n).re) →
      (T.card : ℝ)^4 ≤ D*(X : ℝ)^e*(T.addEnergy T : ℝ) := by
  obtain ⟨D, hD, hbudget⟩ := minor_energy_budget (cut := cut) he
  refine ⟨16*D/c^4, by positivity, ?_⟩
  filter_upwards [hbudget, eventually_ge_atTop (1 : ℕ)] with X hb hX T hr hf
  obtain ⟨U, hU, hu, hbound⟩ := hb
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hn : (1 : ℝ) < ((4*X : ℕ) : ℝ) := by exact_mod_cast (show 1 < 4*X by omega)
  let A := Real.log 4 * ((4*X : ℕ) : ℝ) * Real.log (4*X : ℕ)
  have hA : 0 < A := by dsimp [A]; exact mul_pos (mul_pos (Real.log_pos (by norm_num)) (zero_lt_one.trans hn)) (Real.log_pos hn)
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsplit (W : ℝ) (hW : 0 < W) :
      c*(X : ℝ)*T.card ≤ W*A + U^2/W^3*(T.addEnergy T : ℝ) := by
    have hh := DigitalSlicesMinor.weighted_sum_moment_bound X T id (fun _ => 1)
      (fun _ _ => zero_le_one) c hr hf hU hW 3 hu
    rw [← fourth_eq_energy T]
    simpa [A] using hh
  have hfour := fourth_from_split (mul_pos (mul_pos hc hx) hTpos) hA hsplit
  apply le_of_mul_le_mul_left (a := (c*(X : ℝ))^4) _ (by positivity)
  calc
    _ = (c*(X : ℝ)*T.card)^4 := (mul_pow _ _ _).symm
    _ ≤ 16*A^3*U^2*(T.addEnergy T : ℝ) := hfour
    _ = 16*(U^2*A^3)*(T.addEnergy T : ℝ) := by ring
    _ ≤ 16*(D*(X : ℝ)^4*(X : ℝ)^e)*(T.addEnergy T : ℝ) := by gcongr
    _ = _ := by field_simp

namespace WideArcs

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachPolynomialMinor205 (scale series)

noncomputable def denominatorCutoff (X : ℕ) : ℕ := ⌈((4*X : ℕ) : ℝ)^(2/5 : ℝ)⌉₊

def arcs (X : ℕ) : Set ℝ := GoldbachNarrowMajor.arcs (4*X) (denominatorCutoff X)

noncomputable def coefficient (A : Set ℝ) (X m : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, A.indicator (integrand X m) t

private theorem cutoff_budget {e : ℝ} (he : 3/5 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ U : ℝ, 0 ≤ U ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcs X → ‖primeSeries X t‖ ≤ U) ∧
      U^2*(Real.log 4*((4*X : ℕ) : ℝ)*Real.log (4*X : ℕ))^3 ≤ D*(X : ℝ)^4*(X : ℝ)^e := by
  apply budget_at_cutoff denominatorCutoff he
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  let n := 4*X
  let Q := denominatorCutoff X
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hpow : (n : ℝ)^(2/5 : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ : 0 < Q := by exact_mod_cast (Real.rpow_pos_of_pos hn0 _).trans_le hpow
  have hqle : Q ≤ n := Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2/5 : ℝ) ≤ 1))
  refine ⟨hQ, hqle, (ConductorEndpoint.scale_sq_le hn0 (by exact_mod_cast hQ)).trans ?_⟩
  have hratio : (n : ℝ)/Q ≤ (n : ℝ)^(3/5 : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hQ)).mpr
    calc
      _ = (n : ℝ)^(3/5 : ℝ)*(n : ℝ)^(2/5 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hb : (n : ℝ)/Q+(n : ℝ)^(3/5 : ℝ) ≤ 3*(n : ℝ)^(3/5 : ℝ) := by linarith [Real.rpow_nonneg hn0.le (3/5 : ℝ)]
  calc
    _ ≤ 2*((n : ℝ)*(3*(n : ℝ)^(3/5 : ℝ))) := by gcongr
    _ = _ := by ring

private theorem continuous_integrand (X m : ℕ) : Continuous (integrand X m) := by
  unfold integrand primeSeries series wave
  fun_prop

private theorem coefficient_cancel {X m : ℕ} (h : ordinaryException m) :
    coefficient (arcs X) X m = -coefficient (arcs X)ᶜ X m := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hi := (continuous_integrand X m).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hw := WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (denominatorCutoff X) (4*X)) hi
  have hn := WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (cutoff X) (4*X)) hi
  have hzero := DigitalSlicesMinor.coefficients_cancel (X := X) h.2
  rw [major_eq_indicator] at hzero
  exact eq_neg_of_add_eq_zero_left (hw.trans (hn.symm.trans hzero))

/-- Sum the coefficients before taking the norm. This keeps the Fourier
polynomial of the selected frequencies, whose fourth moment is their energy. -/
private theorem sum_coefficient_fourth {X : ℕ} (hX : 0 < X) (A : Set ℝ) (hA : MeasurableSet A)
    (S : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → ‖primeSeries X t‖ ≤ U) :
    ‖∑ m ∈ S, coefficient A X m‖^4 ≤
      16*(Real.log 4*((4*X : ℕ) : ℝ)*Real.log (4*X : ℕ))^3*U^2*(S.addEnergy S : ℝ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let F (t : ℝ) := ∑ m ∈ S, wave (-(m : ℝ)*t)
  let P := primeSeries X
  have hF : Continuous F := by dsimp [F]; unfold wave; fun_prop
  have hP : Continuous P := DigitalSlicesMinor.primeSeries_continuous X
  have heq : ∑ m ∈ S, coefficient A X m = ∫ t in (0 : ℝ)..1,
      A.indicator (fun t => (P t)^2*F t) t := by
    simp only [coefficient]
    rw [← intervalIntegral.integral_finsetSum (fun m (_ : m ∈ S) => by
      have hi := (continuous_integrand X m).intervalIntegrable (μ := volume) (0 : ℝ) 1
      exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩)]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ A <;> simp [ht, F, P, integrand, mul_sum]
  have hi := ((hP.norm.pow 2).mul hF.norm).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hnorm : ‖∑ m ∈ S, coefficient A X m‖ ≤
      ∫ t in (0 : ℝ)..1, A.indicator (fun t => ‖P t‖^2*‖F t‖) t := by
    rw [heq]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun t _ => by
      by_cases ht : t ∈ A <;> simp [ht, norm_pow]) ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have hn : (1 : ℝ) < ((4*X : ℕ) : ℝ) := by exact_mod_cast (show 1 < 4*X by omega)
  have hmass : 0 < Real.log 4*((4*X : ℕ) : ℝ)*Real.log (4*X : ℕ) :=
    mul_pos (mul_pos (Real.log_pos (by norm_num)) (zero_lt_one.trans hn)) (Real.log_pos hn)
  rcases (norm_nonneg (∑ m ∈ S, coefficient A X m)).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow (by decide : 4 ≠ 0)]; positivity
  apply fourth_from_split hpos hmass
  intro W hW
  have hsplit := DigitalSlicesMinor.interval_moment_split hA hP hF hU hW 3 hsup
  have henergy : (∫ t in (0 : ℝ)..1, ‖F t‖^(3+1)) = (S.addEnergy S : ℝ) := fourth_eq_energy S
  rw [henergy] at hsplit
  exact hnorm.trans (hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left (DigitalSlicesMinor.primeSeries_l2 X) hW.le) le_rfl))

/-- On the actual exceptions the full prime convolution vanishes. The sum of
widened major coefficients therefore has the same norm as the deep sum. -/
theorem exception_sum_fourth {e : ℝ} (he : 3/5 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ m ∈ S, ordinaryException m) → ‖∑ m ∈ S, coefficient (arcs X) X m‖^4 ≤
      D*(X : ℝ)^4*(X : ℝ)^e*(S.addEnergy S : ℝ) := by
  obtain ⟨D,hD,hb⟩ := cutoff_budget he
  refine ⟨16*D, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with X hX h1 S hbad
  obtain ⟨U,hU,hu,hB⟩ := hX
  have hsum : ∑ m ∈ S, coefficient (arcs X) X m = -∑ m ∈ S, coefficient (arcs X)ᶜ X m := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m hm => coefficient_cancel (hbad m hm)
  rw [hsum, norm_neg]
  calc
    _ ≤ _ := sum_coefficient_fourth (X := X) h1 (arcs X)ᶜ
      (GoldbachEstermann.measurable_block_arcs (denominatorCutoff X) (4*X)).compl S hU hu
    _ = 16*(U^2*(Real.log 4*((4*X : ℕ) : ℝ)*Real.log (4*X : ℕ))^3)*(S.addEnergy S : ℝ) := by ring
    _ ≤ 16*(D*(X : ℝ)^4*(X : ℝ)^e)*(S.addEnergy S : ℝ) := by gcongr
    _ = _ := by ring

private theorem fourth_of_norm_floor {c e : ℝ} (hc : 0 < c) (he : 3/5 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ m ∈ S, ordinaryException m) → c*(X : ℝ)*S.card ≤ ‖∑ m ∈ S, coefficient (arcs X) X m‖ →
      (S.card : ℝ)^4 ≤ K*(X : ℝ)^e*(S.addEnergy S : ℝ) := by
  obtain ⟨D,hD,h⟩ := exception_sum_fourth he
  refine ⟨D/c^4, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hb hX S hbad hfloor
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  apply le_of_mul_le_mul_left (a := (c*(X : ℝ))^4) _ (by positivity)
  calc
    _ = (c*(X : ℝ)*S.card)^4 := (mul_pow _ _ _).symm
    _ ≤ ‖∑ m ∈ S, coefficient (arcs X) X m‖^4 := pow_le_pow_left₀ (by positivity) hfloor 4
    _ ≤ _ := hb S hbad
    _ = _ := by field_simp

/-- A mean floor suffices, even when individual major coefficients have different signs. -/
theorem fourth_of_mean_floor {c e : ℝ} (hc : 0 < c) (he : 3/5 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ m ∈ S, ordinaryException m) → c*(X : ℝ)*S.card ≤ (∑ m ∈ S, coefficient (arcs X) X m).re →
      (S.card : ℝ)^4 ≤ K*(X : ℝ)^e*(S.addEnergy S : ℝ) := by
  obtain ⟨K,hK,h⟩ := fourth_of_norm_floor hc he
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with X hb S hbad hfloor
  exact hb S hbad (hfloor.trans (Complex.re_le_norm _))

/-- The annulus is the part gained by enlarging the original rational arcs. -/
def middle (cut : GoldbachMajorCutoff) (X : ℕ) : Set ℝ :=
  arcs X \ GoldbachNarrowMajor.arcs (4*X) (@cutoff cut X)

private theorem coefficient_split {cut : GoldbachMajorCutoff} {X : ℕ} (hn : 2^200 ≤ 4*X) (m : ℕ) :
    coefficient (arcs X) X m = @majorCoefficient cut X m + coefficient (middle cut X) X m := by
  let n := 4*X
  let A := GoldbachNarrowMajor.arcs n (cutoff X)
  let B := arcs X
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hcut : cutoff X ≤ denominatorCutoff X := by
    have h := (chosen_cutoff_bounds (X := X) hn).2.2.1
    exact_mod_cast h.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (41/200 : ℝ) ≤ 2/5)).trans
      (Nat.le_ceil ((n : ℝ)^(2/5 : ℝ))))
  have hsub : A ⊆ B := by
    rintro t ⟨q,a,hq,hqA,ha,hcop,ht⟩
    refine ⟨q,a,hq,hqA.trans hcut,ha,hcop,ht.trans ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcut) (by positivity)
  have hA : MeasurableSet A := GoldbachEstermann.measurable_block_arcs _ _
  have hB : MeasurableSet B := GoldbachEstermann.measurable_block_arcs _ _
  have hd : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  have hi := (continuous_integrand X m).intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [major_eq_indicator]
  change (∫ t in (0 : ℝ)..1, B.indicator (integrand X m) t) = _
  rw [← Set.union_sdiff_cancel hsub, Set.indicator_union_of_disjoint hd,
    intervalIntegral.integral_add (show IntervalIntegrable (A.indicator (integrand X m)) volume 0 1 from
      ⟨hi.1.indicator hA, hi.2.indicator hA⟩) (show IntervalIntegrable ((B \ A).indicator (integrand X m)) volume 0 1 from
      ⟨hi.1.indicator (hB.diff hA), hi.2.indicator (hB.diff hA)⟩)]
  rfl

/-- Within the conductor range where the established major-arc floor holds,
the only way to lose the widened floor is a negative contribution on the added arcs. -/
theorem floor_outside_middle_deficit :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (@cappedGlobalModes cut X L) globalLevel H m : ℝ) ≤
          (X : ℝ)^(81/400 : ℝ) → -(c*(X : ℝ)) ≤ (coefficient (middle cut X) X m).re →
        c*(X : ℝ) ≤ (coefficient (arcs X) X m).re := by
  obtain ⟨cut, L, H, c, hH, hc, h⟩ := digital_actual_major_floor_explicit
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut, L, H, c/2, hH, half_pos hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2^200 : ℕ)] with X hf hX m hm he hq hs
  have hfloor := hf m hm he hq
  rw [coefficient_split (cut := cut) (by omega), Complex.add_re]
  linarith only [hfloor, hs]

end WideArcs

/-- The large-modulus points split into finitely many divisor classes. Within
one class all pair sums lie on the same progression. -/
private theorem large_divisor_fourth {ι : Type*} (A : Finset ι) (r : ι → ℕ)
    (S : Finset ℕ) {H X : ℕ} (hH : 0 < H) (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 1)
    (hS : ∀ n ∈ S, n ≤ 4*X) :
    ((S.filter (fun n => (X : ℝ)^a < (classModulus A r H n : ℝ))).card : ℝ)^4 ≤
      ((2 : ℝ)^A.card)^4*(8*H+1)*(X : ℝ)^(1-a)*(S.addEnergy S : ℝ) := by
  let key := divisorClass A r H
  let Z := S.filter (fun n => (X : ℝ)^a < (classModulus A r H n : ℝ))
  let fiber (F : Finset ι) := Z.filter (fun n => key n = F)
  have hmap : (Z : Set ℕ).MapsTo key A.powerset := fun n _ => mem_powerset.mpr (filter_subset _ _)
  obtain ⟨F, _, hmax⟩ := exists_max_image A.powerset (fun F => (fiber F).card)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have htotal : Z.card ≤ 2^A.card * (fiber F).card := calc
    _ = ∑ G ∈ A.powerset, (fiber G).card := by
      simpa [fiber] using (sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _G ∈ A.powerset, (fiber F).card := sum_le_sum hmax
    _ = _ := by simp
  let K := 8*(H : ℝ)+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hlocal : ((fiber F).card : ℝ)^4 ≤ K*(X : ℝ)^(1-a)*(S.addEnergy S : ℝ) := by
    rcases (fiber F).eq_empty_or_nonempty with he | ⟨m, hm⟩
    · rw [he, card_empty, Nat.cast_zero, zero_pow (by decide : 4 ≠ 0)]
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hx0.le _)) (Nat.cast_nonneg _)
    let q := F.lcm r
    have hq (n : ℕ) (hn : n ∈ fiber F) : classModulus A r H n = q := by
      change (key n).lcm r = F.lcm r
      rw [(mem_filter.mp hn).2]
    have hcut := (mem_filter.mp (mem_filter.mp hm).1).2
    rw [hq m hm] at hcut
    have hq0 : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos hx0 a).trans hcut
    have hsub : fiber F ⊆ S := fun n hn => (mem_filter.mp (mem_filter.mp hn).1).1
    have hdiv := divisor_energy (fiber F) hH hq0 (fun n hn => hS n (hsub hn))
      (fun n hn => hq n hn ▸ (show (divisorClass A r H n).lcm r ∣ H*n from
        Finset.lcm_dvd fun _ hi => (mem_filter.mp hi).2))
    have hmain : (H : ℝ)*(2*(4*(X : ℝ)))/q ≤ 8*H*(X : ℝ)^(1-a) := by
      apply (div_le_iff₀ (by exact_mod_cast hq0)).mpr
      calc
        _ = 8*H*(X : ℝ)^(1-a)*(X : ℝ)^a := by
          rw [mul_assoc, ← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcut.le (by positivity)
    have hfactor : (H : ℝ)*(2*(4*(X : ℝ)))/q+1 ≤ K*(X : ℝ)^(1-a) := by
      dsimp [K]; rw [add_mul, one_mul]
      exact add_le_add hmain (Real.one_le_rpow hx (sub_nonneg.mpr ha))
    have henergy : ((fiber F).addEnergy (fiber F) : ℝ) ≤ (S.addEnergy S : ℝ) :=
      by exact_mod_cast Finset.addEnergy_mono hsub hsub
    push_cast at hdiv
    exact hdiv.trans (mul_le_mul hfactor henergy (Nat.cast_nonneg _) (by positivity))
  change (Z.card : ℝ)^4 ≤ _
  calc
    _ ≤ ((2 : ℝ)^A.card*((fiber F).card : ℝ))^4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast htotal) 4
    _ = ((2 : ℝ)^A.card)^4*((fiber F).card : ℝ)^4 := mul_pow _ _ _
    _ ≤ ((2 : ℝ)^A.card)^4*(K*(X : ℝ)^(1-a)*(S.addEnergy S : ℝ)) :=
      mul_le_mul_of_nonneg_left hlocal (by positivity)
    _ = _ := by dsimp [K]; ring

private theorem fourth_under_cover {S T V : Finset ℕ} {B : ℝ} (hs : S ⊆ T ∪ V)
    (hT : (T.card : ℝ)^4 ≤ B) (hV : (V.card : ℝ)^4 ≤ B) : (S.card : ℝ)^4 ≤ 16*B := by
  have hc := (card_le_card hs).trans (card_union_le T V)
  have hm : (S.card : ℝ) ≤ 2*max (T.card : ℝ) (V.card : ℝ) := by
    exact_mod_cast (show S.card ≤ 2*max T.card V.card by omega)
  calc
    _ ≤ (2*max (T.card : ℝ) (V.card : ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 4
    _ = 16*(max (T.card : ℝ) (V.card : ℝ))^4 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases le_total (T.card : ℝ) (V.card : ℝ) with h | h
      · simpa only [max_eq_right h] using hV
      · simpa only [max_eq_left h] using hT

/-- Every subset of the central Goldbach exceptions satisfies the same
fourth-moment inequality, with constants independent of the subset. -/
theorem central_exception_fourth :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ GoldbachCenterWindows.centralWindow X → (∀ n ∈ S, ordinaryException n) →
      (S.card : ℝ)^4 ≤ K*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) := by
  obtain ⟨cut, L, H, c, hH, hc, hfloor⟩ := digital_actual_major_floor_explicit
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨N, hN⟩ := eventually_capped_mode_card_bounded L
  obtain ⟨D, hD, hminor⟩ := minor_subset_fourth (cut := cut) hc (by norm_num : (797/1000 : ℝ) < 319/400)
  let B := ((2 : ℝ)^N)^4*(8*H+1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨16*(D+B), by positivity, ?_⟩
  filter_upwards [hfloor, hN, hminor, eventually_ge_atTop (1 : ℕ)] with X hf hN' hm hX S hW hbad
  let A := cappedGlobalModes X L
  let q := classModulus A globalLevel H
  let T := S.filter (fun n => (q n : ℝ) ≤ (X : ℝ)^(81/400 : ℝ))
  let V := S.filter (fun n => (X : ℝ)^(81/400 : ℝ) < (q n : ℝ))
  have ht := hm T (fun n hn => (hbad n (mem_filter.mp hn).1).2) (by
    intro n hn
    obtain ⟨hS, hq⟩ := mem_filter.mp hn
    exact hf n (hW hS) (hbad n hS).1 hq)
  have hTsub : T ⊆ S := filter_subset _ _
  have heT : (T.addEnergy T : ℝ) ≤ (S.addEnergy S : ℝ) := by exact_mod_cast Finset.addEnergy_mono hTsub hTsub
  have hT : (T.card : ℝ)^4 ≤ (D+B)*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) :=
    ht.trans (by gcongr; linarith only [hB])
  have hv := large_divisor_fourth A globalLevel S hH hX (by norm_num : (81/400 : ℝ) ≤ 1)
    (fun n hn => (mem_Icc.mp (mem_filter.mp (hW hn)).1).2)
  rw [show 1-(81/400 : ℝ) = 319/400 by norm_num] at hv
  have hBN : ((2 : ℝ)^A.card)^4*(8*H+1) ≤ B := by dsimp [B]; gcongr; norm_num
  have hV : (V.card : ℝ)^4 ≤ (D+B)*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) :=
    hv.trans (by gcongr; linarith only [hBN,hD])
  have hsub : S ⊆ T ∪ V := by
    intro n hn
    rcases le_or_gt (q n : ℝ) ((X : ℝ)^(81/400 : ℝ)) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  exact (fourth_under_cover hsub hT hV).trans_eq (by ring)

private theorem dense_cover_window {N Z : ℕ} (hZ : max 100 (3*N+1) ≤ Z)
    (S : Finset ℕ) (part : ℕ → Finset ℕ)
    (hcover : S ⊆ part (Z/3) ∪ part (4*Z/9) ∪ part (16*Z/27)) :
    ∃ x ∈ ({Z/3,4*Z/9,16*Z/27} : Finset ℕ), N ≤ x ∧ x ≤ Z ∧ S.card ≤ 3*(part x).card := by
  have hc := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  by_cases ha : S.card ≤ 3*(part (Z/3)).card
  · exact ⟨Z/3, by simp, by omega, by omega, ha⟩
  by_cases hb : S.card ≤ 3*(part (4*Z/9)).card
  · exact ⟨4*Z/9, by simp, by omega, by omega, hb⟩
  exact ⟨16*Z/27, by simp, by omega, by omega, by omega⟩

/-- A dyadic interval is covered by three central windows. At least one
contains a third of S, and its energy is bounded by the energy of S. -/
theorem dyadic_exception_fourth :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Icc X (2*X) → (∀ n ∈ S, ordinaryException n) →
      (S.card : ℝ)^4 ≤ K*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨K, hK, h⟩ := central_exception_fourth
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨81*K, by positivity, eventually_atTop.2 ⟨max 100 (3*N+1), ?_⟩⟩
  intro X hX S hI hE
  let part (x : ℕ) := S ∩ GoldbachCenterWindows.centralWindow x
  have hcover : S ⊆ part (X/3) ∪ part (4*X/9) ∪ part (16*X/27) := by
    intro n hn
    have hw := GoldbachCenterWindows.centralWindows_cover X (le_of_max_le_left hX) (hI hn)
    simpa only [part, mem_union, mem_inter, hn, true_and] using hw
  obtain ⟨x,_,hxN,hxX,hs⟩ := dense_cover_window hX S part hcover
  have hsub : part x ⊆ S := inter_subset_left
  have hm := hN x hxN (part x) inter_subset_right (fun n hn => hE n (hsub hn))
  have he : ((part x).addEnergy (part x) : ℝ) ≤ (S.addEnergy S : ℝ) := by
    exact_mod_cast Finset.addEnergy_mono hsub hsub
  calc
    _ ≤ (3*((part x).card : ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) 4
    _ = 81*((part x).card : ℝ)^4 := by ring
    _ ≤ 81*(K*(x : ℝ)^(319/400 : ℝ)*((part x).addEnergy (part x) : ℝ)) := by gcongr
    _ ≤ 81*(K*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ)) := by gcongr
    _ = _ := by ring

private theorem region_in_dyadic (X : ℕ) : regionFinset X ⊆ Icc X (2*X) := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp (show n ∈ regionFinset X from hn)).1
  exact mem_Icc.mpr ⟨hl.le, hu⟩

private theorem ordinary_of_region {X n : ℕ} (hn : n ∈ regionFinset X) : ordinaryException n := by
  have hb : Bad n := (mem_filter.mp (show n ∈ regionFinset X from hn)).2.1
  exact ⟨hb.2.1, zero_pairs_of_bad hb⟩

/-- It suffices to save an arbitrary factor on X^(481/400) in the additive
energy of the actual exceptions in the task interval. -/
theorem target_of_dyadic_energy
    (hE : ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
      ((regionFinset X).addEnergy (regionFinset X) : ℝ) ≤ δ*(X : ℝ)^(481/400 : ℝ)) : Target := by
  obtain ⟨K, hK, h⟩ := dyadic_exception_fourth
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  apply eventually_atTop.1
  filter_upwards [h, hE (ε^4/K) (by positivity), eventually_ge_atTop (1 : ℕ)] with X hb he hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hprod : (X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(481/400 : ℝ) = (X : ℝ)^2 := by
    rw [← Real.rpow_add hx, show (319/400 : ℝ)+481/400 = 2 by norm_num, Real.rpow_two]
  rw [region_count]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  calc
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*((regionFinset X).addEnergy (regionFinset X) : ℝ) :=
      hb _ (region_in_dyadic X) (fun _ hn => ordinary_of_region hn)
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*(ε^4/K*(X : ℝ)^(481/400 : ℝ)) := by gcongr
    _ = ε^4*((X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(481/400 : ℝ)) := by field_simp
    _ = (ε*Real.sqrt (X : ℝ))^4 := by
      rw [hprod, mul_pow, show (Real.sqrt (X : ℝ))^4 = ((Real.sqrt (X : ℝ))^2)^2 by ring, Real.sq_sqrt hx.le]

/-- A fourth moment of size at most X^(41/40) gives a power saving at the square root. -/
theorem central_subset_of_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ GoldbachCenterWindows.centralWindow X → (∀ n ∈ S, ordinaryException n) →
      (S.addEnergy S : ℝ) ≤ (X : ℝ)^(41/40 : ℝ) →
      (S.card : ℝ) ≤ K*(X : ℝ)^(159/320 : ℝ) := by
  obtain ⟨K, hK, h⟩ := central_exception_fourth
  let D := max 1 K
  have hD : 1 ≤ D := le_max_left _ _
  have hKD : K ≤ D^4 := (le_max_right _ _).trans (le_self_pow₀ hD (by decide))
  refine ⟨D, zero_lt_one.trans_le hD, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hb hX S hW hS hE
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (zero_le_one.trans hD) (by positivity))
  calc
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) := hb S hW hS
    _ ≤ D^4*(X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(41/40 : ℝ) := by gcongr
    _ = D^4*(X : ℝ)^((319/400 : ℝ)+41/40) := by rw [mul_assoc, ← Real.rpow_add hx0]
    _ ≤ D^4*(X : ℝ)^((159/320 : ℝ)*(4 : ℕ)) := by gcongr; norm_num
    _ = _ := by rw [Real.rpow_mul_natCast hx0.le, mul_pow]

/-- It suffices to control the energy of subsets of at most floor(√X)
exceptions. The constants in the central estimate are uniform over such subsets. -/
theorem dyadic_of_sampled_energy (P : ℕ → Prop)
    (hE : ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ (GoldbachCenterWindows.centralWindow X).filter (fun n => P n ∧ ordinaryException n) →
      S.card ≤ X.sqrt → (S.addEnergy S : ℝ) ≤ (X : ℝ)^(41/40 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℕ in atTop,
      (((Icc Z (2*Z)).filter (fun n => P n ∧ ordinaryException n)).card : ℝ) ≤
        K*(Z : ℝ)^(159/320 : ℝ) := by
  obtain ⟨K, hK, h⟩ := central_subset_of_energy
  have hsmall := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^(159/320 : ℝ))
    (by norm_num : (159/320 : ℝ) < 1/2) (Eventually.of_forall fun _ => le_rfl)
    (1/4) (by norm_num)
  have hcentral : ∀ᶠ X : ℕ in atTop,
      (((GoldbachCenterWindows.centralWindow X).filter (fun n => P n ∧ ordinaryException n)).card : ℝ)
        ≤ K*(X : ℝ)^(159/320 : ℝ) := by
    filter_upwards [h, hE, hsmall, eventually_ge_atTop (1 : ℕ)] with X hb he hs hX
    let V := (GoldbachCenterWindows.centralWindow X).filter (fun n => P n ∧ ordinaryException n)
    have hbound (S : Finset ℕ) (hS : S ⊆ V) (hc : S.card ≤ X.sqrt) :=
      hb S (hS.trans (filter_subset _ _)) (fun n hn => (mem_filter.mp (hS hn)).2.2) (he S hS hc)
    by_cases hv : V.card ≤ X.sqrt
    · exact hbound V Subset.rfl hv
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (le_of_not_ge hv)
    have hh := hbound S hS hcard.le
    rw [hcard] at hh
    have hm : 1 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
    have hm' : (1 : ℝ) ≤ (X.sqrt : ℝ) := by exact_mod_cast hm
    have hx' : (X : ℝ) < ((X.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' X
    have hx : Real.sqrt (X : ℝ) < (X.sqrt : ℝ)+1 :=
      (Real.sqrt_lt (by positivity) (by positivity)).mpr hx'
    rw [← Real.sqrt_eq_rpow] at hs
    linarith
  obtain ⟨cut, _⟩ := digital_actual_major_floor_explicit
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨M, hM⟩ := eventually_atTop.1 hcentral
  exact ⟨3*K, by positivity, eventually_atTop.2 ⟨max 100 (3*M+1),
    GoldbachCenterWindows.dyadic_count_of_central_bound _ hK.le (by norm_num) M hM⟩⟩

/-- Low additive energy suffices for a power saving over the square-root scale,
even when the ambient set is selected from the exceptions themselves. -/
theorem dyadic_of_energy (P : ℕ → Prop)
    (hE : ∀ᶠ X : ℕ in atTop,
      let S := (Icc 0 (4*X)).filter (fun n => P n ∧ ordinaryException n)
      (S.addEnergy S : ℝ) ≤ (X : ℝ)^(41/40 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℕ in atTop,
      (((Icc Z (2*Z)).filter (fun n => P n ∧ ordinaryException n)).card : ℝ) ≤
        K*(Z : ℝ)^(159/320 : ℝ) := by
  apply dyadic_of_sampled_energy P
  filter_upwards [hE] with X he S hS _
  have hfull : S ⊆ (Icc 0 (4*X)).filter (fun n => P n ∧ ordinaryException n) := by
    intro n hn
    obtain ⟨hnW, hnE⟩ := mem_filter.mp (hS hn)
    exact mem_filter.mpr ⟨(mem_filter.mp hnW).1, hnE⟩
  exact le_trans (by exact_mod_cast Finset.addEnergy_mono hfull hfull) he

def inTaskResidues (n : ℕ) : Prop := 4 ≤ n ∧ ¬ 3 ∣ n

private theorem target_of_dyadic_task_bound {K : ℝ}
    (h : ∀ᶠ X : ℕ in atTop,
      (((Icc X (2*X)).filter (fun n => inTaskResidues n ∧ ordinaryException n)).card : ℝ)
        ≤ K*(X : ℝ)^(159/320 : ℝ)) : Target := by
  have hb : ∀ᶠ X : ℕ in atTop, ((region X).ncard : ℝ) ≤ K*(X : ℝ)^(159/320 : ℝ) := by
    filter_upwards [h] with X hX
    rw [region_count]
    apply le_trans _ hX
    exact_mod_cast card_le_card (show regionFinset X ⊆ (Icc X (2*X)).filter
        (fun n => inTaskResidues n ∧ ordinaryException n) from by
      intro n hn
      obtain ⟨hi, hn, h3⟩ := mem_filter.mp (show n ∈ regionFinset X from hn)
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.le, hu⟩, ⟨hn.1, h3⟩, hn.2.1, zero_pairs_of_bad hn⟩)
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  simp_rw [Real.sqrt_eq_rpow]
  exact eventually_atTop.1 (small_of_power_bound (by norm_num : (159/320 : ℝ) < 1/2) hb ε hε)

/-- A fourth moment bound on the full set of relevant exceptions would
imply the frozen declaration, including its arbitrary positive coefficient. -/
theorem target_of_exception_energy
    (hE : ∀ᶠ X : ℕ in atTop,
      let S := (Icc 0 (4*X)).filter (fun n => inTaskResidues n ∧ ordinaryException n)
      (S.addEnergy S : ℝ) ≤ (X : ℝ)^(41/40 : ℝ)) : Target := by
  obtain ⟨_, _, h⟩ := dyadic_of_energy inTaskResidues hE
  exact target_of_dyadic_task_bound h

namespace Gaps

private def delta (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - p.1

private def support (S : Finset ℕ) : Finset ℤ := (S ×ˢ S).image delta

/-- Number of ordered pairs of points of S separated by the signed displacement h. -/
def gapCount (S : Finset ℕ) (h : ℤ) : ℕ := ((S ×ˢ S).filter (fun p => delta p = h)).card

/-- Each strictly positive displacement is counted once, regardless of multiplicity. -/
noncomputable def popular (S : Finset ℕ) (R : ℝ) : Finset ℤ :=
  (support S).filter (fun h => 0 < h ∧ R < (gapCount S h : ℝ))

private theorem gapCount_le (S : Finset ℕ) (h : ℤ) : gapCount S h ≤ S.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have h₁ : (b : ℤ)-a = h := (mem_filter.mp hab).2
    have h₂ : (d : ℤ)-c = h := (mem_filter.mp hcd).2
    change a = c at he
    exact Prod.ext he (by omega)

private theorem gapCount_neg (S : Finset ℕ) (h : ℤ) : gapCount S (-h) = gapCount S h := by
  unfold gapCount
  apply card_nbij' Prod.swap Prod.swap
  all_goals rintro ⟨a,b⟩ hm
  · obtain ⟨hab,he⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hab).2,(mem_product.mp hab).1⟩,
      by dsimp [delta] at he ⊢; omega⟩
  · obtain ⟨hab,he⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hab).2,(mem_product.mp hab).1⟩,
      by dsimp [delta] at he ⊢; omega⟩
  · rfl
  · rfl

private theorem neg_mem_support {S : Finset ℕ} {h : ℤ} (hh : h ∈ support S) : -h ∈ support S := by
  obtain ⟨⟨a,b⟩, hm, rfl⟩ := mem_image.mp hh
  exact mem_image.mpr ⟨(b,a), mem_product.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1⟩,
    by dsimp [delta]; ring⟩

private theorem popular_mono {S T : Finset ℕ} (hst : S ⊆ T) (R : ℝ) : popular S R ⊆ popular T R := by
  intro h hh
  obtain ⟨hu,hpos,hlarge⟩ := mem_filter.mp hh
  have hprod := product_subset_product hst hst
  have hcount : gapCount S h ≤ gapCount T h := card_le_card (filter_subset_filter _ hprod)
  exact mem_filter.mpr ⟨image_subset_image hprod hu, hpos, hlarge.trans_le (by exact_mod_cast hcount)⟩

private theorem energy_eq_sum (S : Finset ℕ) : S.addEnergy S = ∑ h ∈ support S, gapCount S h ^ 2 := by
  have heq : S.addEnergy S = (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => delta z.1 = delta z.2)).card := by
    unfold Finset.addEnergy
    apply card_nbij' (fun z => (z.1,z.2.swap)) (fun z => (z.1,z.2.swap))
    all_goals rintro ⟨⟨a,b⟩,c,d⟩ hz
    · obtain ⟨hp, h⟩ := mem_filter.mp hz
      obtain ⟨hab,hcd⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hab, mem_product.mpr ⟨(mem_product.mp hcd).2,(mem_product.mp hcd).1⟩⟩, ?_⟩
      change a+c=b+d at h
      dsimp [delta]; omega
    · obtain ⟨hp, h⟩ := mem_filter.mp hz
      obtain ⟨hab,hcd⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hab, mem_product.mpr ⟨(mem_product.mp hcd).2,(mem_product.mp hcd).1⟩⟩, ?_⟩
      change (b : ℤ)-a = (d : ℤ)-c at h
      change a+d = b+c
      omega
    · rfl
    · rfl
  rw [heq, GoldbachPolyCollision.card_equal_fibers_sum (S ×ˢ S) delta]
  change ∑ p ∈ S ×ˢ S, gapCount S (delta p) = _
  have hm : ∀ p ∈ S ×ˢ S, delta p ∈ support S := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm (fun p => gapCount S (delta p))]
  apply sum_congr rfl
  intro h _
  calc
    _ = ∑ _p ∈ (S ×ˢ S).filter (fun p => delta p = h), gapCount S h :=
      sum_congr rfl (fun p hp => congrArg (gapCount S) (mem_filter.mp hp).2)
    _ = _ := by simp [gapCount, sq]

private theorem gap_mass (S : Finset ℕ) : ∑ h ∈ support S, gapCount S h = S.card^2 := by
  have hm : ∀ p ∈ S ×ˢ S, delta p ∈ support S := fun p hp => mem_image_of_mem _ hp
  have hh := sum_card_fiberwise_eq_card_filter (S ×ˢ S) (support S) delta
  rw [filter_eq_self.mpr hm, card_product, ← sq] at hh
  exact hh

private theorem energy_le_card_cube (S : Finset ℕ) : (S.addEnergy S : ℝ) ≤ (S.card : ℝ)^3 := by
  have hmass : ∑ h ∈ support S, (gapCount S h : ℝ) = (S.card : ℝ)^2 := by exact_mod_cast gap_mass S
  calc
    _ = ∑ h ∈ support S, (gapCount S h : ℝ)^2 := by simp [energy_eq_sum]
    _ ≤ ∑ h ∈ support S, (gapCount S h : ℝ)*S.card := by
      apply sum_le_sum
      intro h _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast gapCount_le S h) (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul, hmass]; ring

private theorem card_of_fourth {S : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : (S.card : ℝ)^4 ≤ B*(S.addEnergy S : ℝ)) : (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa using hB
  have hc := h.trans (mul_le_mul_of_nonneg_left (energy_le_card_cube S) hB)
  apply le_of_mul_le_mul_right (a := (S.card : ℝ)^3) _ (by exact_mod_cast pow_pos hs.card_pos 3)
  simpa only [show (S.card : ℝ)^4 = (S.card : ℝ)*(S.card : ℝ)^3 by ring] using hc

/-- The diagonal costs one copy of the squared cardinality. Each popular
positive gap contributes at most two more copies, including its reflection. -/
theorem energy_le_popular (S : Finset ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (S.addEnergy S : ℝ) ≤ (S.card : ℝ)^2*(R+1+2*((popular S R).card : ℝ)) := by
  let D := support S
  let H := D.filter (fun z => R < (gapCount S z : ℝ))
  let P := popular S R
  have hsub : H ⊆ insert 0 (P ∪ P.image (fun z => -z)) := by
    intro z hz
    obtain ⟨hd, hlarge⟩ := mem_filter.mp hz
    rcases lt_trichotomy z 0 with hn | rfl | hp
    · have hm : -z ∈ P := mem_filter.mpr ⟨neg_mem_support hd, neg_pos.mpr hn, by rwa [gapCount_neg]⟩
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨-z,hm,neg_neg z⟩))
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hd,hp,hlarge⟩))
  have hsize : H.card ≤ 1+2*P.card := by
    have h₁ := (card_le_card hsub).trans (card_insert_le _ _)
    have h₂ := card_union_le P (P.image (fun z => -z))
    have h₃ : (P.image (fun z => -z)).card ≤ P.card := card_image_le
    omega
  have hmass : ∑ z ∈ D, (gapCount S z : ℝ) = (S.card : ℝ)^2 := by exact_mod_cast gap_mass S
  have hind : ∑ z ∈ D, (if R < (gapCount S z : ℝ) then (S.card : ℝ)^2 else 0) =
      (H.card : ℝ)*(S.card : ℝ)^2 := by rw [← sum_filter]; simp [H, nsmul_eq_mul]
  calc
    _ = ∑ z ∈ D, (gapCount S z : ℝ)^2 := by rw [energy_eq_sum, Nat.cast_sum]; simp [D]
    _ ≤ ∑ z ∈ D, ((gapCount S z : ℝ)*R + if R < (gapCount S z : ℝ) then (S.card : ℝ)^2 else 0) := by
      apply sum_le_sum
      intro z _
      split_ifs with hz
      · exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) hR)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast gapCount_le S z) 2)
      · rw [add_zero, sq]; exact mul_le_mul_of_nonneg_left (le_of_not_gt hz) (Nat.cast_nonneg _)
    _ = (S.card : ℝ)^2*R+(H.card : ℝ)*(S.card : ℝ)^2 := by rw [sum_add_distrib, ← sum_mul, hmass, hind]
    _ ≤ (S.card : ℝ)^2*R+(1+2*(P.card : ℝ))*(S.card : ℝ)^2 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hsize : (H.card : ℝ) ≤ 1+2*(P.card : ℝ)) (sq_nonneg _))
    _ = _ := by dsimp [P]; ring

private theorem square_of_fourth (S : Finset ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hfour : (S.card : ℝ)^4 ≤ B*(S.addEnergy S : ℝ)) :
    (S.card : ℝ)^2 ≤ B*(R+1+2*((popular S R).card : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  have h := hfour.trans (mul_le_mul_of_nonneg_left (energy_le_popular S hR) hB)
  apply le_of_mul_le_mul_left (a := (S.card : ℝ)^2) _ (by exact_mod_cast pow_pos hs.card_pos 2)
  calc
    _ = (S.card : ℝ)^4 := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- At a fixed threshold it suffices to bound the number of popular gaps in
any ambient set containing the sample. -/
private theorem card_of_few_gaps {X : ℕ} (hx : 1 ≤ X) {e γ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 < K)
    {S T : Finset ℕ} (hST : S ⊆ T) (hfour : (S.card : ℝ)^4 ≤ K*(X : ℝ)^e*(S.addEnergy S : ℝ))
    (hgap : ((popular T ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) :
    (S.card : ℝ) ≤ max 1 (4*K)*(X : ℝ)^((e+γ)/2) := by
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx1
  let C := max 1 (4*K)
  have hC : 1 ≤ C := le_max_left _ _
  have hKC : 4*K ≤ C^2 := (le_max_right _ _).trans (le_self_pow₀ hC (by decide))
  have hr := Real.one_le_rpow hx1 hγ
  have hp : ((popular S ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ :=
    (show ((popular S ((X : ℝ)^γ)).card : ℝ) ≤ (popular T ((X : ℝ)^γ)).card by
      exact_mod_cast card_le_card (popular_mono hST _)).trans hgap
  have hs := square_of_fourth S (by positivity) (Real.rpow_nonneg hx0.le γ) hfour
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (zero_le_one.trans hC) (by positivity))
  calc
    _ ≤ _ := hs
    _ ≤ K*(X : ℝ)^e*(4*(X : ℝ)^γ) := mul_le_mul_of_nonneg_left (by linarith only [hp,hr]) (by positivity)
    _ = (4*K)*((X : ℝ)^e*(X : ℝ)^γ) := by ring
    _ ≤ C^2*((X : ℝ)^e*(X : ℝ)^γ) := by gcongr
    _ = _ := by
      have hpow : (X : ℝ)^e*(X : ℝ)^γ = ((X : ℝ)^((e+γ)/2))^2 := by
        rw [← Real.rpow_add hx0, ← Real.rpow_mul_natCast hx0.le]
        congr 1
        push_cast
        ring
      rw [hpow, mul_pow]

/-- A failure on the original dyadic blocks forces polynomially many distinct
positive differences, each shared by polynomially many pairs of exceptions. -/
theorem many_gaps_of_target_failure (hf : ¬ Target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X ≥ N, δ*(X : ℝ)^(81/400 : ℝ) <
      ((popular (regionFinset X) (δ*(X : ℝ)^(81/400 : ℝ))).card : ℝ) := by
  by_contra! few
  apply hf
  obtain ⟨K,hK,h⟩ := dyadic_exception_fourth
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  let δ := ε^2/(4*K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := few δ hδ
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<81/400)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.1
  filter_upwards [h, ht.eventually (eventually_ge_atTop (1/δ)), eventually_ge_atTop (max N 1)] with X hb ht hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (le_max_right N 1).trans hX
  have hr : 1 ≤ δ*(X : ℝ)^(81/400 : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hδ).mp ht
  have hp := hN X ((le_max_left N 1).trans hX)
  let S := regionFinset X
  have hsq := square_of_fourth S (by positivity) (by positivity : 0 ≤ δ*(X : ℝ)^(81/400 : ℝ))
    (hb S (region_in_dyadic X) (fun _ hn => ordinary_of_region hn))
  rw [region_count]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  calc
    _ ≤ _ := hsq
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*(4*(δ*(X : ℝ)^(81/400 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by dsimp [S]; linarith only [hr,hp]) (by positivity)
    _ = ε^2*((X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(81/400 : ℝ)) := by dsimp [δ]; field_simp
    _ = _ := by rw [← Real.rpow_add hx, show (319/400 : ℝ)+81/400=1 by norm_num, Real.rpow_one,
      mul_pow, Real.sq_sqrt hx.le]

end Gaps

namespace WideArcs

noncomputable def centralTask (X : ℕ) : Finset ℕ :=
  (GoldbachCenterWindows.centralWindow X).filter (fun n => inTaskResidues n ∧ ordinaryException n)

private theorem target_of_central_decay (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((centralTask X).card : ℝ) ≤ ε*Real.sqrt X) : Target := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/3) (by positivity))
  simp only [Real.sqrt_eq_rpow] at hN ⊢
  refine ⟨max 100 (3*N+1), ?_⟩
  intro X hX
  have hc := GoldbachCenterWindows.dyadic_count_of_central_bound
    (fun n => inTaskResidues n ∧ ordinaryException n) (by positivity : 0 ≤ ε/3) (by norm_num : 0 ≤ (1/2 : ℝ)) N hN X hX
  rw [show 3*(ε/3) = ε by ring] at hc
  rw [region_count]
  apply le_trans _ hc
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨_,hb,h3⟩ := mem_filter.mp (show n ∈ regionFinset X from hn)
  exact mem_filter.mpr ⟨region_in_dyadic X hn, ⟨hb.1,h3⟩, ordinary_of_region hn⟩

/-- Once the mean of the actual widened coefficients is bounded away from
zero, only O(X^e) exceptions remain for every e greater than three fifths. -/
theorem count_of_norm_floor {c e : ℝ} (hc : 0 < c) (he : 3/5 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ m ∈ S, ordinaryException m) → c*(X : ℝ)*S.card ≤ ‖∑ m ∈ S, coefficient (arcs X) X m‖ →
      (S.card : ℝ) ≤ K*(X : ℝ)^e := by
  obtain ⟨K,hK,h⟩ := fourth_of_norm_floor hc he
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with X hb S hbad hfloor
  exact Gaps.card_of_fourth (by positivity) (hb S hbad hfloor)

/-- If the positive gaps with large multiplicity are sufficiently few, a
sample with a widened mean floor has a power saving below the square root. -/
private theorem few_gaps_and_floor {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hγ' : γ < 2/5) :
    ∃ a K : ℝ, a < 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S T : Finset ℕ, S ⊆ T →
      (∀ m ∈ S, ordinaryException m) → c*(X : ℝ)*S.card ≤ ‖∑ m ∈ S, coefficient (arcs X) X m‖ →
      ((Gaps.popular T ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ → (S.card : ℝ) ≤ K*(X : ℝ)^a := by
  let e := ((3/5 : ℝ) + (1-γ))/2
  have he : 3/5 < e := by dsimp [e]; linarith only [hγ']
  obtain ⟨K,hK,h⟩ := fourth_of_norm_floor hc he
  refine ⟨(e+γ)/2, max 1 (4*K), by dsimp [e]; linarith only [hγ'],
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hb hX S T hST hbad hfloor hp
  exact Gaps.card_of_few_gaps hX hγ hK hST (hb S hbad hfloor) hp

/-- On a sequence of central windows witnessing failure, either many positive
gaps repeat, or the normalized widened coefficient sum is arbitrarily small. -/
theorem small_mean_or_many_gaps (hf : ¬ Target) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 2/5) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ X ≥ N,
      ε*Real.sqrt X < ((centralTask X).card : ℝ) ∧
      (‖∑ m ∈ centralTask X, coefficient (arcs X) X m‖ < c*(X : ℝ)*(centralTask X).card ∨
        (X : ℝ)^γ < ((Gaps.popular (centralTask X) ((X : ℝ)^γ)).card : ℝ)) := by
  obtain ⟨ε,hε,hlarge⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ X ≥ N,
      ε*Real.sqrt X < ((centralTask X).card : ℝ) := by
    by_contra! h
    exact hf (target_of_central_decay (fun ε hε => eventually_atTop.2 (h ε hε)))
  refine ⟨ε,hε,?_⟩
  intro c hc N
  obtain ⟨a,K,ha,_,h⟩ := few_gaps_and_floor hc hγ hγ'
  have hs := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^a) ha
    (Eventually.of_forall (fun _ => le_rfl)) ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.and hs)
  obtain ⟨X,hX,hcount⟩ := hlarge (max N M)
  refine ⟨X,(le_max_left _ _).trans hX,hcount,?_⟩
  by_contra! hnot
  obtain ⟨hb,hsmall⟩ := hM X ((le_max_right _ _).trans hX)
  have hbound := hb _ _ Subset.rfl (fun n (hn : n ∈ centralTask X) => (mem_filter.mp hn).2.2) hnot.1 hnot.2
  rw [← Real.sqrt_eq_rpow] at hsmall
  exact hcount.not_ge (hbound.trans hsmall)

/-- The residual analytic condition counts true exceptions in the intermediate
conductor band or with a negative middle-arc coefficient at a small conductor. -/
noncomputable def residual (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c W : ℝ) (X : ℕ) : Finset ℕ :=
  (centralTask X).filter fun m =>
    let q : ℝ := classModulus (@cappedGlobalModes cut X L) globalLevel H m
    ((X : ℝ)^(81/400 : ℝ) < q ∧ q ≤ W) ∨
      (q ≤ (X : ℝ)^(81/400 : ℝ) ∧ (coefficient (middle cut X) X m).re < -(c*(X : ℝ)))

/-- A large conductor puts the pair sums on one divisor progression per
class. Its fourth-moment cost is X^(1-α) at the threshold X^α. On the
remaining targets outside the residual set the deep-arc cost is X^(3/5+η). -/
theorem fourth_outside_residual :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ α e : ℝ, α ≤ 1 → 3/5 < e → 1-α ≤ e → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
        ∀ S : Finset ℕ, S ⊆ centralTask X \ residual cut L H c ((X : ℝ)^α) X →
          (S.card : ℝ)^4 ≤ K*(X : ℝ)^e*(S.addEnergy S : ℝ) := by
  obtain ⟨cut,L,H,c,hH,hc,hfloor⟩ := floor_outside_middle_deficit
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut,L,H,c,hH,hc,?_⟩
  intro α e hα he hαe
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  obtain ⟨D,hD,hd⟩ := fourth_of_mean_floor hc he
  let B := ((2 : ℝ)^N)^4*(8*H+1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨16*(D+B), by positivity, ?_⟩
  filter_upwards [hfloor,hN,hd,eventually_ge_atTop (1 : ℕ)] with X hf hN' hdeep hX S hS
  let A := cappedGlobalModes X L
  let q (n : ℕ) : ℝ := classModulus A globalLevel H n
  let T := S.filter (fun n => c*(X : ℝ) ≤ (coefficient (arcs X) X n).re)
  let V := S.filter (fun n => (X : ℝ)^α < q n)
  have htask (n : ℕ) (hn : n ∈ S) : n ∈ centralTask X := (mem_sdiff.mp (hS hn)).1
  have hcover : S ⊆ T ∪ V := by
    intro n hn
    obtain ⟨hw,_,hbad⟩ := mem_filter.mp (htask n hn)
    have hnot := (mem_sdiff.mp (hS hn)).2
    by_cases hbig : (X : ℝ)^α < q n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hbig⟩)
    have hsmall : q n ≤ (X : ℝ)^(81/400 : ℝ) := by
      by_contra! hu
      exact hnot (mem_filter.mpr ⟨htask n hn, Or.inl ⟨hu,le_of_not_gt hbig⟩⟩)
    have hmid : -(c*(X : ℝ)) ≤ (coefficient (middle cut X) X n).re := by
      by_contra! hm
      exact hnot (mem_filter.mpr ⟨htask n hn, Or.inr ⟨hsmall,hm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hn, hf n hw hbad.1 hsmall hmid⟩)
  have ht := hdeep T (fun n hn => (mem_filter.mp (htask n (mem_filter.mp hn).1)).2.2) (by
    rw [Complex.re_sum]
    calc
      _ = ∑ _n ∈ T, c*(X : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun n hn => (mem_filter.mp hn).2)
  have hTsub : T ⊆ S := filter_subset _ _
  have hE : (T.addEnergy T : ℝ) ≤ (S.addEnergy S : ℝ) := by exact_mod_cast addEnergy_mono hTsub hTsub
  have hT : (T.card : ℝ)^4 ≤ (D+B)*(X : ℝ)^e*(S.addEnergy S : ℝ) :=
    ht.trans (by gcongr; linarith only [hB])
  have hv := large_divisor_fourth A globalLevel S hH hX hα (fun n hn =>
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp (htask n hn)).1).1).2)
  have hBN : ((2 : ℝ)^A.card)^4*(8*H+1) ≤ B := by dsimp [B]; gcongr; norm_num
  have hcoef : ((2 : ℝ)^A.card)^4*(8*H+1) ≤ D+B := by linarith only [hD,hBN]
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hV : (V.card : ℝ)^4 ≤ (D+B)*(X : ℝ)^e*(S.addEnergy S : ℝ) :=
    hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le hx hαe)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) (Nat.cast_nonneg _))
  exact (fourth_under_cover hcover hT hV).trans_eq (by ring)

/-- Keep a task exception only if none of the three covering windows controls
it. An overlap is resolved in favor of any window in which the point is good. -/
noncomputable def dyadicResidual (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c α : ℝ) (Z : ℕ) : Finset ℕ :=
  let good (x : ℕ) := centralTask x \ residual cut L H c ((x : ℝ)^α) x
  regionFinset Z \ (good (Z/3) ∪ good (4*Z/9) ∪ good (16*Z/27))

/-- The same energy estimate holds on the exact receipt interval for every
subset outside its residual, including subsets chosen after examining the exceptions. -/
theorem dyadic_fourth_outside_residual :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ α e : ℝ, α ≤ 1 → 3/5 < e → 1-α ≤ e → ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℕ in atTop,
        ∀ S : Finset ℕ, S ⊆ regionFinset Z \ dyadicResidual cut L H c α Z →
          (S.card : ℝ)^4 ≤ K*(Z : ℝ)^e*(S.addEnergy S : ℝ) := by
  obtain ⟨cut,L,H,c,hH,hc,h⟩ := fourth_outside_residual
  refine ⟨cut,L,H,c,hH,hc,?_⟩
  intro α e hα he ha
  obtain ⟨K,hK,hfour⟩ := h α e hα he ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hfour
  refine ⟨81*K, by positivity, eventually_atTop.2 ⟨max 100 (3*N+1), ?_⟩⟩
  intro Z hZ S hsub
  let good (x : ℕ) := centralTask x \ residual cut L H c ((x : ℝ)^α) x
  let part (x : ℕ) := S ∩ good x
  have hcover : S ⊆ part (Z/3) ∪ part (4*Z/9) ∪ part (16*Z/27) := by
    intro n hn
    obtain ⟨hr,hnot⟩ := mem_sdiff.mp (hsub hn)
    have hgood : n ∈ good (Z/3) ∪ good (4*Z/9) ∪ good (16*Z/27) := by
      by_contra hmiss
      exact hnot (mem_sdiff.mpr ⟨hr,hmiss⟩)
    simpa only [part, mem_union, mem_inter, hn, true_and] using hgood
  obtain ⟨x,_,hNx,hxZ,hsize⟩ := dense_cover_window hZ S part hcover
  have hh := hN x hNx (part x) inter_subset_right
  have hx : (x : ℝ)^e ≤ (Z : ℝ)^e := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxZ) (by linarith only [he])
  have hs : part x ⊆ S := inter_subset_left
  have henergy : ((part x).addEnergy (part x) : ℝ) ≤ (S.addEnergy S : ℝ) := by exact_mod_cast addEnergy_mono hs hs
  calc
    _ ≤ (3*((part x).card : ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsize) 4
    _ = 81*((part x).card : ℝ)^4 := by ring
    _ ≤ 81*(K*(x : ℝ)^e*((part x).addEnergy (part x) : ℝ)) := by gcongr
    _ ≤ 81*(K*(Z : ℝ)^e*(S.addEnergy S : ℝ)) := by gcongr
    _ = _ := by ring

/-- Apart from a single subset of the actual task exceptions, at most
O(Z^e) exceptions remain for any e greater than three fifths. -/
theorem dyadic_residual_bound :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ e : ℝ, 3/5 < e → ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℕ in atTop,
        ((region Z).ncard : ℝ) ≤ (dyadicResidual cut L H c (2/5) Z).card + K*(Z : ℝ)^e := by
  obtain ⟨cut,L,H,c,hH,hc,h⟩ := dyadic_fourth_outside_residual
  refine ⟨cut,L,H,c,hH,hc,?_⟩
  intro e he
  obtain ⟨K,hK,hfour⟩ := h (2/5) e (by norm_num) he (by linarith only [he])
  refine ⟨K,hK,?_⟩
  filter_upwards [hfour] with Z hb
  let V := dyadicResidual cut L H c (2/5) Z
  have hsub : V ⊆ regionFinset Z := sdiff_subset
  have hsize := Gaps.card_of_fourth (by positivity) (hb (regionFinset Z \ V) Subset.rfl)
  rw [region_count]
  have hcard : ((regionFinset Z).card : ℝ) = (V.card : ℝ) + (regionFinset Z \ V).card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hsub).symm.trans (Nat.add_comm _ _)
  exact hcard.le.trans (add_le_add le_rfl hsize)

/-- Two estimates on the original dyadic block suffice for the frozen task.
The residual count uses conductors only up to x^α within a covering window.
Outside it, at most Z^γ positive gaps may each occur more than Z^γ times,
where γ is below both α and two fifths. -/
theorem target_of_middle_and_gaps :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ α γ : ℝ, α ≤ 1 → 0 ≤ γ → γ < α → γ < 2/5 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ Z : ℕ in atTop,
        ((dyadicResidual cut L H c α Z).card : ℝ) ≤ ε*Real.sqrt Z) →
      (∀ᶠ Z : ℕ in atTop, let S := regionFinset Z \ dyadicResidual cut L H c α Z
        ((Gaps.popular S ((Z : ℝ)^γ)).card : ℝ) ≤ (Z : ℝ)^γ) → Target := by
  obtain ⟨cut,L,H,c,hH,hc,h⟩ := dyadic_fourth_outside_residual
  refine ⟨cut,L,H,c,hH,hc,?_⟩
  intro α γ hα hγ hγα hγ' hres hgap
  let e := (max (3/5 : ℝ) (1-α) + (1-γ))/2
  have hmax : max (3/5 : ℝ) (1-α) < 1-γ := max_lt (by linarith only [hγ']) (by linarith only [hγα])
  have he : max (3/5 : ℝ) (1-α) < e := by dsimp [e]; linarith only [hmax]
  obtain ⟨K,hK,hfour⟩ := h α e hα ((le_max_left _ _).trans_lt he) ((le_max_right _ _).trans he.le)
  let V (Z : ℕ) := dyadicResidual cut L H c α Z
  let S (Z : ℕ) := regionFinset Z \ V Z
  have ha : (e+γ)/2 < 1/2 := by dsimp [e]; linarith only [hmax]
  have hpower : ∀ᶠ Z : ℕ in atTop, ((S Z).card : ℝ) ≤ max 1 (4*K)*(Z : ℝ)^((e+γ)/2) := by
    filter_upwards [hfour,hgap,eventually_ge_atTop (1 : ℕ)] with Z hb hg hZ
    exact Gaps.card_of_few_gaps hZ hγ hK (Subset.rfl : S Z ⊆ S Z) (hb _ Subset.rfl) hg
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Z ≥ N, ((region Z).ncard : ℝ) ≤ ε*Real.sqrt Z
  intro ε hε
  apply eventually_atTop.1
  filter_upwards [hres (ε/2) (half_pos hε), small_of_power_bound ha hpower (ε/2) (half_pos hε)] with Z hr hs
  rw [← Real.sqrt_eq_rpow] at hs
  have hV : V Z ⊆ regionFinset Z := sdiff_subset
  have hcard : ((S Z).card : ℝ)+((V Z).card : ℝ) = (regionFinset Z).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card hV
  change ((V Z).card : ℝ) ≤ _ at hr
  rw [region_count]
  linarith only [hcard,hr,hs]

def commonModulus (cut : GoldbachMajorCutoff) (L : ℝ) (H X n : ℕ) : ℕ :=
  classModulus (@cappedGlobalModes cut X L) globalLevel H n

noncomputable def smallPart (cut : GoldbachMajorCutoff) (L : ℝ) (H X : ℕ) : Finset ℕ :=
  (centralTask X).filter (fun n => (commonModulus cut L H X n : ℝ) ≤ (X : ℝ)^(81/400 : ℝ))

noncomputable def modulusFiber (cut : GoldbachMajorCutoff) (L : ℝ) (H X q : ℕ) : Finset ℕ :=
  (centralTask X).filter (fun n => commonModulus cut L H X n = q)

private theorem modulus_dvd (cut : GoldbachMajorCutoff) (L : ℝ) (H X n : ℕ) :
    commonModulus cut L H X n ∣ H*n := Finset.lcm_dvd fun _ hi => (mem_filter.mp hi).2

/-- In a single nonempty divisor class, many exceptions at the square-root
scale require many gaps with multiplicity proportional to q. -/
private theorem divisor_fiber_bound {X H q : ℕ} (hX : 0 < X) (hH : 0 < H) (hq : 0 < q)
    (hcap : q ≤ 4*H*X) (S : Finset ℕ) (hs : ∀ n ∈ S, n ≤ 4*X) (hd : ∀ n ∈ S, q ∣ H*n)
    {δ : ℝ} (hδ : 0 < δ) (hR : 1 ≤ δ*q)
    (hp : ((Gaps.popular S (δ*q)).card : ℝ) ≤ δ*q) :
    (S.card : ℝ)^2 ≤ 48*δ*H*X := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcapR : (q : ℝ) ≤ 4*(H : ℝ)*X := by exact_mod_cast hcap
  have hfour := divisor_energy S hH hq hs hd
  push_cast at hfour
  have hh := Gaps.square_of_fourth S (by positivity) (by positivity : 0 ≤ δ*(q : ℝ)) hfour
  calc
    _ ≤ _ := hh
    _ ≤ ((H : ℝ)*(2*(4*(X : ℝ)))/q+1)*(4*(δ*q)) := mul_le_mul_of_nonneg_left
      (by linarith only [hR,hp]) (by positivity)
    _ = 4*δ*(8*(H : ℝ)*X+q) := by field_simp; ring
    _ ≤ 4*δ*(8*(H : ℝ)*X+4*(H : ℝ)*X) := by gcongr
    _ = _ := by ring

private theorem large_fibers_decay (cut : GoldbachMajorCutoff) (L : ℝ) {H : ℕ} (hH : 0 < H)
    (hgap : ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, (X : ℝ)^(81/400 : ℝ) < q →
      ((Gaps.popular (modulusFiber cut L H X q) (δ*q)).card : ℝ) ≤ δ*q)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    (((centralTask X).filter (fun n => (X : ℝ)^(81/400 : ℝ) < (commonModulus cut L H X n : ℝ))).card : ℝ)
      ≤ ε*Real.sqrt X := by
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  let η := ε/(2 : ℝ)^N
  let δ := η^2/(48*(H : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 81/400)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hN,hgap δ hδ,ht.eventually (eventually_ge_atTop (1/δ)),eventually_ge_atTop (1 : ℕ)]
    with X hand hp hscale hX
  let g := commonModulus cut L H X
  let A := cappedGlobalModes X L
  let U := A.powerset.image (fun F => F.lcm globalLevel)
  let V := (centralTask X).filter (fun n => (X : ℝ)^(81/400 : ℝ) < (g n : ℝ))
  have hmap : ∀ n ∈ V, g n ∈ U := fun n _ => mem_image.mpr
    ⟨divisorClass A globalLevel H n, mem_powerset.mpr (filter_subset _ _), rfl⟩
  have hU : (U.card : ℝ) ≤ (2 : ℝ)^N := by
    have hnat := (card_image_le : U.card ≤ A.powerset.card).trans_eq (card_powerset A)
    exact_mod_cast hnat.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hand)
  have hsum : V.card = ∑ q ∈ U, (V.filter (fun n => g n = q)).card := by
    simpa using (sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))).symm
  have hlocal (q : ℕ) : ((V.filter (fun n => g n = q)).card : ℝ) ≤ η*Real.sqrt X := by
    let T := V.filter (fun n => g n = q)
    change (T.card : ℝ) ≤ _
    rcases T.eq_empty_or_nonempty with hz | ⟨m,hm⟩
    · rw [hz,card_empty,Nat.cast_zero]; positivity
    have hval (n : ℕ) (hn : n ∈ T) : g n = q := (mem_filter.mp hn).2
    have hclass (n : ℕ) (hn : n ∈ T) : n ∈ centralTask X := (mem_filter.mp (mem_filter.mp hn).1).1
    have hdiv (n : ℕ) (hn : n ∈ T) : q ∣ H*n := hval n hn ▸ modulus_dvd cut L H X n
    have hbound (n : ℕ) (hn : n ∈ T) : n ≤ 4*X := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hclass n hn)).1).1).2
    have hlarge := (mem_filter.mp (mem_filter.mp hm).1).2
    rw [hval m hm] at hlarge
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    have hq : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans hlarge
    have hR : 1 ≤ δ*(q : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hδ).mp (hscale.trans hlarge.le)
    have hm0 : 0 < m := by
      have hw := (GoldbachCenterWindows.mem_centralWindow.mp (mem_filter.mp (hclass m hm)).1).1
      omega
    have hcap := (Nat.le_of_dvd (Nat.mul_pos hH hm0) (hdiv m hm)).trans (Nat.mul_le_mul_left H (hbound m hm))
    have hTsub : T ⊆ modulusFiber cut L H X q := fun n hn => mem_filter.mpr ⟨hclass n hn,hval n hn⟩
    have hrep := (show ((Gaps.popular T (δ*q)).card : ℝ) ≤ (Gaps.popular (modulusFiber cut L H X q) (δ*q)).card by
      exact_mod_cast card_le_card (Gaps.popular_mono hTsub _)).trans (hp q hlarge)
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ ≤ 48*δ*H*X := divisor_fiber_bound hX hH hq (by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hcap)
        T hbound hdiv hδ hR hrep
      _ = (η*Real.sqrt (X : ℝ))^2 := by rw [mul_pow, Real.sq_sqrt hx.le]; dsimp [δ]; field_simp
  change (V.card : ℝ) ≤ _
  calc
    _ = ∑ q ∈ U, ((V.filter (fun n => g n = q)).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _q ∈ U, η*Real.sqrt X := sum_le_sum (fun q _ => hlocal q)
    _ = (U.card : ℝ)*(η*Real.sqrt X) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ)^N*(η*Real.sqrt X) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := by dsimp [η]; field_simp

/-- A uniformly o(X) term per target can be subtracted before testing the
signed sum. Its contribution is absorbed in the original positive floor. -/
private theorem target_of_perturbed_middle_and_fiber_gaps :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ), 0 < H ∧ ∀ γ : ℝ, 0 ≤ γ → γ < 2/5 →
      ∀ F : ℕ → ℕ → ℂ, (∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
        ∀ m ∈ smallPart cut L H X, ‖F X m‖ ≤ η*(X : ℝ)) →
      (∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, -(η*(X : ℝ)*Real.sqrt X) ≤
        (∑ m ∈ smallPart cut L H X, (coefficient (middle cut X) X m-F X m)).re) →
      (∀ᶠ X : ℕ in atTop, ((Gaps.popular (smallPart cut L H X) ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, (X : ℝ)^(81/400 : ℝ) < q →
        ((Gaps.popular (modulusFiber cut L H X q) (δ*q)).card : ℝ) ≤ δ*q) → Target := by
  obtain ⟨cut,L,H,c,hH,hc,hfloor⟩ := digital_actual_major_floor_explicit
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut,L,H,hH,?_⟩
  intro γ hγ hγ' F hF hband hsmallgap hlargegap
  obtain ⟨a,K,ha,_,hb⟩ := few_gaps_and_floor (half_pos hc) hγ hγ'
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
      ((smallPart cut L H X).card : ℝ) ≤ ε*Real.sqrt X := by
    have hscale := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^a) ha
      (Eventually.of_forall fun _ => le_rfl) ε hε
    filter_upwards [hfloor,hb,hscale,hband (c/4*ε) (by positivity),hF (c/4) (by positivity),hsmallgap,
      eventually_ge_atTop (2^200 : ℕ)] with X hf hh hs hm herr hgap hX
    let S := smallPart cut L H X
    by_cases hsize : (S.card : ℝ) ≤ ε*Real.sqrt X
    · exact hsize
    have hX0 : 0 < X := (by positivity : 0 < (2^200 : ℕ)).trans_le hX
    have hx : (0 : ℝ) < X := by exact_mod_cast hX0
    have hdata (m : ℕ) (hm : m ∈ S) : m ∈ GoldbachCenterWindows.centralWindow X ∧ ordinaryException m ∧
        (commonModulus cut L H X m : ℝ) ≤ (X : ℝ)^(81/400 : ℝ) := by
      obtain ⟨ht,hq⟩ := mem_filter.mp hm
      obtain ⟨hw,_,he⟩ := mem_filter.mp ht
      exact ⟨hw,he,hq⟩
    have hmajor : c*(X : ℝ)*S.card ≤ (∑ m ∈ S, majorCoefficient X m).re := by
      rw [Complex.re_sum]
      calc
        _ = ∑ _m ∈ S, c*(X : ℝ) := by simp [nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun m h => hf m (hdata m h).1 (hdata m h).2.1.1 (hdata m h).2.2
    have herror : ‖∑ m ∈ S, F X m‖ ≤ c/4*(X : ℝ)*S.card := calc
      _ ≤ ∑ m ∈ S, ‖F X m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ S, c/4*(X : ℝ) := sum_le_sum fun m hn => herr m hn
      _ = _ := by simp [nsmul_eq_mul]; ring
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans herror)).1
    change -(c/4*ε*(X : ℝ)*Real.sqrt X) ≤ (∑ m ∈ S, (coefficient (middle cut X) X m-F X m)).re at hm
    rw [sum_sub_distrib,Complex.sub_re] at hm
    have hscale' := mul_le_mul_of_nonneg_left (le_of_not_ge hsize) (by positivity : 0 ≤ c/4*(X : ℝ))
    have hmid : -(c/2*(X : ℝ)*(S.card : ℝ)) ≤ (∑ m ∈ S, coefficient (middle cut X) X m).re :=
      by linarith only [hm,hreal,hscale']
    have hwide : c/2*(X : ℝ)*S.card ≤ (∑ m ∈ S, coefficient (arcs X) X m).re := by
      simp_rw [coefficient_split (cut := cut) (show 2^200 ≤ 4*X by omega)]
      rw [sum_add_distrib, Complex.add_re]
      linarith only [hmajor,hmid]
    have hp := hh S S Subset.rfl (fun m hn => (hdata m hn).2.1) (hwide.trans (Complex.re_le_norm _)) hgap
    rw [← Real.sqrt_eq_rpow] at hs
    exact hp.trans hs
  apply target_of_central_decay
  intro ε hε
  filter_upwards [hsmall (ε/2) (half_pos hε),large_fibers_decay cut L hH hlargegap (ε/2) (half_pos hε)] with X hs hl
  let g := commonModulus cut L H X
  let V := (centralTask X).filter (fun n => (X : ℝ)^(81/400 : ℝ) < (g n : ℝ))
  have hcover : centralTask X ⊆ smallPart cut L H X ∪ V := by
    intro n hn
    rcases le_or_gt (g n : ℝ) ((X : ℝ)^(81/400 : ℝ)) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  have htotal : ((centralTask X).card : ℝ) ≤ (smallPart cut L H X).card + (V.card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  change (V.card : ℝ) ≤ _ at hl
  linarith only [htotal,hs,hl]

/-- A second reduction keeps cancellation between different exceptional targets.
The analytic input is one signed middle-arc sum on the small-modulus part of
each window. On larger moduli the gap test runs in each actual divisor fiber
with its own modulus as the scale. -/
theorem target_of_signed_middle_and_fiber_gaps :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ), 0 < H ∧ ∀ γ : ℝ, 0 ≤ γ → γ < 2/5 →
      (∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, -(η*(X : ℝ)*Real.sqrt X) ≤
        (∑ m ∈ smallPart cut L H X, coefficient (middle cut X) X m).re) →
      (∀ᶠ X : ℕ in atTop, ((Gaps.popular (smallPart cut L H X) ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, (X : ℝ)^(81/400 : ℝ) < q →
        ((Gaps.popular (modulusFiber cut L H X q) (δ*q)).card : ℝ) ≤ δ*q) → Target := by
  obtain ⟨cut,L,H,hH,h⟩ := target_of_perturbed_middle_and_fiber_gaps
  refine ⟨cut,L,H,hH,?_⟩
  intro γ hγ hγ' hband hsmall hlarge
  apply h γ hγ hγ' (fun _ _ => 0) _ _ hsmall hlarge
  · intro η hη
    exact Eventually.of_forall fun X _ _ => by simpa using mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) X)
  · simpa only [sub_zero] using hband

end WideArcs

/-- Number of ordered pairs in a finite set with the specified sum. -/
def pairCount (S : Finset ℕ) (u : ℕ) : ℕ := ((S ×ˢ S).filter (fun z => z.1 + z.2 = u)).card

private theorem energy_of_pair_cap (S : Finset ℕ) {R : ℝ}
    (h : ∀ u ∈ S + S, (pairCount S u : ℝ) ≤ R) : (S.addEnergy S : ℝ) ≤ (S.card : ℝ)^2 * R := by
  have hsum : ∑ u ∈ S + S, pairCount S u = S.card^2 := by
    unfold pairCount
    rw [sum_card_fiberwise_eq_card_filter (S ×ˢ S) (S + S) (fun z => z.1+z.2)]
    rw [filter_eq_self.mpr (fun z hz => Finset.add_mem_add (mem_product.mp hz).1 (mem_product.mp hz).2),
      card_product, sq]
  have hsum' : ∑ u ∈ S + S, (pairCount S u : ℝ) = (S.card : ℝ)^2 := by exact_mod_cast hsum
  rw [Finset.addEnergy_eq_sum_sq', Nat.cast_sum]
  calc
    _ = ∑ u ∈ S + S, (pairCount S u : ℝ)^2 := by simp [pairCount]
    _ ≤ ∑ u ∈ S + S, (pairCount S u : ℝ)*R := by
      apply sum_le_sum
      intro u hu
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h u hu) (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul, hsum']

/-- Some sum of two members of any nonempty exceptional subset carries a
quantitative share of its pair mass, independently of the subset. -/
private theorem dyadic_popular_sum :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Icc X (2*X) → (∀ n ∈ S, ordinaryException n) → S.Nonempty →
      ∃ u ∈ S+S, (S.card : ℝ)^2 ≤ K*(X : ℝ)^(319/400 : ℝ)*(pairCount S u : ℝ) := by
  obtain ⟨K, hK, h⟩ := dyadic_exception_fourth
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with X hb S hS he hs
  obtain ⟨u, hu, hm⟩ := exists_max_image (S+S) (pairCount S) (hs.add hs)
  have hcap := energy_of_pair_cap S (R := (pairCount S u : ℝ)) (fun v hv => by exact_mod_cast hm v hv)
  refine ⟨u, hu, le_of_mul_le_mul_left (a := (S.card : ℝ)^2) ?_ (by exact_mod_cast pow_pos hs.card_pos 2)⟩
  calc
    _ = (S.card : ℝ)^4 := by ring
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) := hb _ hS he
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*((S.card : ℝ)^2*(pairCount S u : ℝ)) := by gcongr
    _ = _ := by ring

/-- A uniform little-o bound on the largest pair multiplicity in each task
block suffices. The summands are both exceptions from that very block. -/
theorem target_of_dyadic_pair_bounds
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ u ∈ regionFinset X + regionFinset X,
      (pairCount (regionFinset X) u : ℝ) ≤ δ*(X : ℝ)^(81/400 : ℝ)) : Target := by
  obtain ⟨K, hK, h⟩ := dyadic_popular_sum
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  apply eventually_atTop.1
  filter_upwards [h, hp (ε^2/K) (by positivity), eventually_ge_atTop (1 : ℕ)] with X hh hp' hX
  rw [region_count]
  rcases (regionFinset X).eq_empty_or_nonempty with he | hs
  · rw [he, card_empty, Nat.cast_zero]; positivity
  obtain ⟨u, hu, hpair⟩ := hh _ (region_in_dyadic X) (fun _ hn => ordinary_of_region hn) hs
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  calc
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*(pairCount (regionFinset X) u : ℝ) := hpair
    _ ≤ K*(X : ℝ)^(319/400 : ℝ)*(ε^2/K*(X : ℝ)^(81/400 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (hp' u hu) (by positivity)
    _ = ε^2*((X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(81/400 : ℝ)) := by field_simp
    _ = (ε*Real.sqrt (X : ℝ))^2 := by
      rw [← Real.rpow_add hx, show (319/400 : ℝ)+81/400 = 1 by norm_num,
        Real.rpow_one, mul_pow, Real.sq_sqrt hx.le]

/-- On arbitrarily large dyadic blocks, failure would force a sum with more
than a fixed positive multiple of X^(81/400) ordered decompositions. -/
theorem dyadic_popular_sums_of_failure (hf : ¬ Target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X ≥ N, ∃ u ∈ regionFinset X + regionFinset X,
      δ*(X : ℝ)^(81/400 : ℝ) < (pairCount (regionFinset X) u : ℝ) := by
  by_contra! h
  apply hf
  apply target_of_dyadic_pair_bounds
  intro δ hδ
  exact eventually_atTop.2 (h δ hδ)

/-- If no individual sum has many representations by two relevant exceptions,
the whole dyadic exceptional count satisfies the square-root target. -/
theorem target_of_pair_cap
    (hpair : ∀ᶠ X : ℕ in atTop, ∀ u : ℕ,
      (pairCount ((Icc 0 (4*X)).filter (fun n => inTaskResidues n ∧ ordinaryException n)) u : ℝ)
        ≤ (X : ℝ)^(1/40 : ℝ)) : Target := by
  obtain ⟨K, _, hh⟩ := dyadic_of_sampled_energy inTaskResidues (by
    filter_upwards [hpair, eventually_ge_atTop (1 : ℕ)] with X hp hX S hS hs
    let B := (Icc 0 (4*X)).filter (fun n => inTaskResidues n ∧ ordinaryException n)
    have hSB : S ⊆ B := by
      intro n hn
      obtain ⟨hnW, hnE⟩ := mem_filter.mp (hS hn)
      exact mem_filter.mpr ⟨(mem_filter.mp hnW).1, hnE⟩
    have h := energy_of_pair_cap S (R := (X : ℝ)^(1/40 : ℝ)) (fun u _ =>
      (show (pairCount S u : ℝ) ≤ (pairCount B u : ℝ) by
        exact_mod_cast card_le_card (filter_subset_filter _ (product_subset_product hSB hSB))).trans (hp u))
    have hs' : (S.card : ℝ)^2 ≤ X := by
      exact_mod_cast (Nat.pow_le_pow_left hs 2).trans (Nat.sqrt_le' X)
    calc
      _ ≤ _ := h
      _ ≤ (X : ℝ)*(X : ℝ)^(1/40 : ℝ) := mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = _ := by
        rw [mul_comm, ← Real.rpow_add_one (by exact_mod_cast (show X ≠ 0 by omega))]
        norm_num)
  exact target_of_dyadic_task_bound hh

/-- Failure of the full target would force, on arbitrarily large scales, one
integer admitting more than X^(1/40) ordered decompositions into exceptions. -/
theorem repeated_sum_of_target_failure (h : ¬ Target) (N : ℕ) :
    ∃ X ≥ N, ∃ u : ℕ, (X : ℝ)^(1/40 : ℝ) <
      (pairCount ((Icc 0 (4*X)).filter (fun n => inTaskResidues n ∧ ordinaryException n)) u : ℝ) := by
  by_contra! hn
  exact h (target_of_pair_cap (eventually_atTop.2 ⟨N, hn⟩))

/-- Select one integral preimage of every distinct value. Equal sums yield
pairs with equal polynomial differences, and all these differences have size
at most X, independently of the polynomial's coefficients and preimages. -/
private theorem polynomial_image_energy {X : ℕ} (S : Finset ℕ) (hI : S ⊆ Icc X (2*X))
    (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (hs : ∀ n ∈ S, ∃ t : ℤ, P.eval t = (n : ℤ))
    {C η : ℝ} (hC : 0 < C) (hη : 0 ≤ η)
    (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C*(m : ℝ)^η) :
    (S.addEnergy S : ℝ) ≤ ((P.natDegree : ℝ)^2 + 2*P.natDegree*C*(X : ℝ)^η)*(S.card : ℝ)^2 := by
  let g (n : ℕ) : ℤ := if h : n ∈ S then (hs n h).choose else 0
  have hg (n : ℕ) (hn : n ∈ S) : P.eval (g n) = (n : ℤ) := by
    simpa only [g, dite_eq_left hn] using (hs n hn).choose_spec
  have hinj {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (he : g a = g b) : a = b := by
    exact_mod_cast (hg a ha).symm.trans ((congrArg P.eval he).trans (hg b hb))
  let B := S.image g
  let f (p : ℤ × ℤ) := P.eval p.2 - P.eval p.1
  have hmap (n : ℕ) (hn : n ∈ S) : g n ∈ B := mem_image_of_mem _ hn
  have hquad : S.addEnergy S ≤
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun z => f z.1 = f z.2)).card := by
    rw [addEnergy_eq_card_filter]
    apply card_le_card_of_injOn (fun z => ((g z.2.1, g z.1.1), (g z.1.2, g z.2.2)))
    · rintro ⟨⟨a,b⟩,c,d⟩ hz
      simp only [mem_coe, mem_filter, mem_product] at hz
      obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩, he⟩ := hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hmap c hc, hmap a ha⟩,
        mem_product.mpr ⟨hmap b hb, hmap d hd⟩⟩, ?_⟩
      change P.eval (g a) - P.eval (g c) = P.eval (g d) - P.eval (g b)
      rw [hg a ha, hg b hb, hg c hc, hg d hd]
      change a+b = c+d at he
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ hz ⟨⟨a',b'⟩,c',d'⟩ hz' he
      simp only [mem_coe, mem_filter, mem_product] at hz hz'
      obtain ⟨⟨hc,ha⟩,hb,hd⟩ : (g c = g c' ∧ g a = g a') ∧ g b = g b' ∧ g d = g d' := by
        simpa only [Prod.mk.injEq] using he
      exact Prod.ext (Prod.ext (hinj hz.1.1.1 hz'.1.1.1 ha) (hinj hz.1.1.2 hz'.1.1.2 hb))
        (Prod.ext (hinj hz.1.2.1 hz'.1.2.1 hc) (hinj hz.1.2.2 hz'.1.2.2 hd))
  have hvalues (t : ℤ) (ht : t ∈ B) : (X : ℤ) ≤ P.eval t ∧ P.eval t ≤ 2*(X : ℤ) := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    rw [hg n hn]
    exact_mod_cast mem_Icc.mp (hI hn)
  have hdiff (z : ℤ × ℤ) (hz : z ∈ B ×ˢ B) (hu : f z ≠ 0) :
      ((GoldbachPolynomialDifference.differencePairs P B (f z)).card : ℝ) ≤
        2*P.natDegree*C*(X : ℝ)^η := by
    obtain ⟨hl₁, hh₁⟩ := hvalues z.1 (mem_product.mp hz).1
    obtain ⟨hl₂, hh₂⟩ := hvalues z.2 (mem_product.mp hz).2
    have hmag : ((f z).natAbs : ℤ) ≤ X := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    have hdiv := GoldbachPolynomialDifference.differencePairs_card_le P B (f z) hP hu
    calc
      _ ≤ 2*(P.natDegree : ℝ)*((f z).natAbs.divisors.card : ℝ) := by exact_mod_cast hdiv
      _ ≤ 2*P.natDegree*(C*((f z).natAbs : ℝ)^η) :=
        mul_le_mul_of_nonneg_left (hτ _ (Int.natAbs_pos.mpr hu)) (by positivity)
      _ ≤ 2*P.natDegree*(C*(X : ℝ)^η) := by
        gcongr
        exact_mod_cast hmag
      _ = _ := by ring
  rw [GoldbachPolyCollision.card_equal_fibers_sum (B ×ˢ B) f] at hquad
  change S.addEnergy S ≤ ∑ z ∈ B ×ˢ B, (GoldbachPolynomialDifference.differencePairs P B (f z)).card at hquad
  have hagg := GoldbachPolyCollisionAggregation.aggregate P B (by omega) _ (by positivity) hdiff
  have hsize : (B.card : ℝ) ≤ S.card := by exact_mod_cast (card_image_le : B.card ≤ S.card)
  exact (show (S.addEnergy S : ℝ) ≤ ∑ z ∈ B ×ˢ B, ((GoldbachPolynomialDifference.differencePairs P B (f z)).card : ℝ)
    by exact_mod_cast hquad).trans (hagg.trans (by gcongr))

/-- Uniformly over all integral polynomials of bounded degree at least two,
including all their translates, the number of distinct exception values in a
dyadic interval is at most a constant times X^(2/5). -/
theorem dyadic_polynomial_image_bound (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → P.natDegree ≤ d →
      (((Icc X (2*X)).filter (fun n : ℕ => (∃ t : ℤ, P.eval t = (n : ℤ)) ∧ ordinaryException n)).card : ℝ)
        ≤ K*(X : ℝ)^(2/5 : ℝ) := by
  obtain ⟨D, hD, h⟩ := dyadic_exception_fourth
  obtain ⟨C, hC, hτ⟩ := GoldbachPolynomialDivisors.divisor_bound (by norm_num : (0 : ℝ) < 1/400)
  let B := (d : ℝ)^2 + 2*d*C
  let K := max 1 (D*B)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 1 ≤ K := le_max_left _ _
  have hDB : D*B ≤ K^2 := (le_max_right _ _).trans (le_self_pow₀ hK (by decide))
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hb hX P hp hpd
  let S := (Icc X (2*X)).filter (fun n : ℕ => (∃ t : ℤ, P.eval t = (n : ℤ)) ∧ ordinaryException n)
  change (S.card : ℝ) ≤ K*(X : ℝ)^(2/5 : ℝ)
  rcases S.eq_empty_or_nonempty with he | hs
  · rw [he, card_empty, Nat.cast_zero]; positivity
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hcoef : (P.natDegree : ℝ)^2 + 2*P.natDegree*C*(X : ℝ)^(1/400 : ℝ) ≤ B*(X : ℝ)^(1/400 : ℝ) := by
    dsimp [B]; rw [add_mul]
    have hd : (P.natDegree : ℝ) ≤ d := by exact_mod_cast hpd
    apply add_le_add _ (by gcongr)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hx (by norm_num)))
  have hE := polynomial_image_energy S (filter_subset _ _) P hp
    (fun n hn => (mem_filter.mp hn).2.1) hC (by norm_num : (0 : ℝ) ≤ 1/400) hτ
  have hh := hb S (filter_subset _ _) (fun n hn => (mem_filter.mp hn).2.2)
  have hcancel : (S.card : ℝ)^2*(S.card : ℝ)^2 ≤ (S.card : ℝ)^2*(K*(X : ℝ)^(2/5 : ℝ))^2 := calc
    _ = (S.card : ℝ)^4 := by ring
    _ ≤ D*(X : ℝ)^(319/400 : ℝ)*(S.addEnergy S : ℝ) := hh
    _ ≤ D*(X : ℝ)^(319/400 : ℝ)*(B*(X : ℝ)^(1/400 : ℝ)*(S.card : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))) (by positivity)
    _ = (S.card : ℝ)^2*((D*B)*((X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(1/400 : ℝ))) := by ring
    _ ≤ (S.card : ℝ)^2*(K^2*((X : ℝ)^(319/400 : ℝ)*(X : ℝ)^(1/400 : ℝ))) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx0, show (319/400 : ℝ)+1/400 = (2/5 : ℝ)*(2 : ℕ) by norm_num,
        Real.rpow_mul_natCast hx0.le, mul_pow]
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    (le_of_mul_le_mul_left hcancel (sq_pos_of_pos hc))

/-- The bound also applies to the positive-parameter subfamily. -/
theorem dyadic_polynomial_values (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (hgrowth : ∀ t : ℕ, 1 ≤ t → (t : ℤ)^2 ≤ P.eval (t : ℤ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℕ in atTop,
      (((Icc Z (2*Z)).filter (fun n : ℕ =>
        (∃ t : ℕ, 1 ≤ t ∧ P.eval (t : ℤ) = (n : ℤ)) ∧ ordinaryException n)).card : ℝ)
          ≤ K*(Z : ℝ)^(159/320 : ℝ) := by
  -- The stronger estimate applies to every integral preimage.
  have _ := hgrowth
  obtain ⟨K, hK, h⟩ := dyadic_polynomial_image_bound P.natDegree
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with Z hb hZ
  refine le_trans ?_ ((hb P hdeg le_rfl).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hZ) (by norm_num : (2/5 : ℝ) ≤ 159/320)) hK.le))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hI, ⟨t, _, ht⟩, he⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hI, ⟨(t : ℤ), ht⟩, he⟩

/-- The radius is measured in integers on both sides of each square. -/
def nearSquare (H n : ℕ) : Prop := ∃ t : ℤ, |(n : ℤ)-t^2| ≤ (H : ℤ)

/-- The same constant works for every radius, so the band can grow with the scale. -/
theorem near_square_count :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (countPart X (nearSquare H) : ℝ) ≤ (2*(H : ℝ)+1)*K*(X : ℝ)^(2/5 : ℝ) := by
  obtain ⟨K, hK, h⟩ := dyadic_polynomial_image_bound 2
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with X hb H
  let U := Icc (-(H : ℤ)) (H : ℤ)
  let A (u : ℤ) := (Icc X (2*X)).filter (fun n : ℕ =>
    (∃ t : ℤ, t^2+u = (n : ℤ)) ∧ ordinaryException n)
  have hcard (u : ℤ) : ((A u).card : ℝ) ≤ K*(X : ℝ)^(2/5 : ℝ) := by
    let P : Polynomial ℤ := Polynomial.X^2 + Polynomial.C u
    have hd : P.natDegree = 2 := by
      dsimp [P]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
      simp
    simpa [A,P] using hb P hd.ge hd.le
  have hsub : (regionFinset X).filter (nearSquare H) ⊆ U.biUnion A := by
    intro n hn
    obtain ⟨hreg, t, ht⟩ := mem_filter.mp hn
    refine mem_biUnion.mpr ⟨(n : ℤ)-t^2, mem_Icc.mpr (abs_le.mp ht), ?_⟩
    refine mem_filter.mpr ⟨region_in_dyadic X hreg, ⟨t, by ring⟩, ordinary_of_region hreg⟩
  have hsum : countPart X (nearSquare H) ≤ ∑ u ∈ U, (A u).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hU : U.card = 2*H+1 := by dsimp [U]; rw [Int.card_Icc]; omega
  calc
    _ ≤ ∑ u ∈ U, ((A u).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _u ∈ U, K*(X : ℝ)^(2/5 : ℝ) := sum_le_sum (fun u _ => hcard u)
    _ = _ := by simp [hU, nsmul_eq_mul, mul_assoc]

/-- When the radius is little-o of X^(1/10), the exceptions near all squares
together already satisfy the required bound. Only the complementary targets remain. -/
theorem target_iff_far_from_squares (H : ℕ → ℕ)
    (hH : ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, (H X : ℝ) ≤ δ*(X : ℝ)^(1/10 : ℝ)) :
    Target ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (countPart X (fun n => ∀ t : ℤ, (H X : ℤ) < |(n : ℤ)-t^2|) : ℝ) ≤ ε*Real.sqrt X := by
  obtain ⟨K, hK, h⟩ := near_square_count
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
      (countPart X (nearSquare (H X)) : ℝ) ≤ ε*Real.sqrt X := by
    have hs := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^(2/5 : ℝ))
      (by norm_num : (2/5 : ℝ) < 1/2) (Eventually.of_forall (fun _ => le_rfl)) (ε/2) (half_pos hε)
    filter_upwards [h, hs, hH (ε/(4*K)) (by positivity), eventually_ge_atTop (1 : ℕ)] with X hb hs hrad hX
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    have hpow : (X : ℝ)^(1/10 : ℝ)*(X : ℝ)^(2/5 : ℝ) = (X : ℝ)^(1/2 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (2*(H X : ℝ)+1)*K*(X : ℝ)^(2/5 : ℝ) := hb (H X)
      _ ≤ (2*(ε/(4*K)*(X : ℝ)^(1/10 : ℝ))+1)*K*(X : ℝ)^(2/5 : ℝ) := by gcongr
      _ = (ε/2)*(X : ℝ)^(1/2 : ℝ) + K*(X : ℝ)^(2/5 : ℝ) := by rw [← hpow]; field_simp; ring
      _ ≤ _ := by linarith only [hs]
  simpa only [nearSquare, not_exists, not_le] using
    target_iff_complement_of_decay (fun X => nearSquare (H X)) hnear

namespace PolynomialBands

/-- Integer targets at distance at most W from an integral value of P. -/
def NearValue (P : Polynomial ℤ) (W n : ℕ) : Prop := ∃ t : ℤ, |(n : ℤ)-P.eval t| ≤ (W : ℤ)

private theorem collision_cauchy {α β : Type*} [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α → β) (hm : ∀ n ∈ S, f n ∈ U) :
    S.card^2 ≤ U.card*((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  classical
  let count (u : β) := (S.filter (fun n => f n = u)).card
  have hsum : S.card = ∑ u ∈ U, count u := card_eq_sum_card_fiberwise hm
  have hpairs : ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card = ∑ u ∈ U, count u^2 := by
    rw [GoldbachPolyCollision.card_equal_fibers_sum S f]
    change ∑ n ∈ S, count (f n) = _
    rw [← sum_fiberwise_of_maps_to hm (fun n => count (f n))]
    apply sum_congr rfl
    intro u _
    calc
      _ = ∑ _n ∈ S.filter (fun n => f n = u), count u :=
        sum_congr rfl fun n hn => congrArg count (mem_filter.mp hn).2
      _ = _ := by simp [count,sq]
  rw [hsum,hpairs]
  exact sq_sum_le_card_mul_sum_sq

private def difference (p : ℕ × ℕ) : ℤ := (p.2 : ℤ)-p.1

private theorem difference_size {S : Finset ℕ} {B : ℕ} (hs : ∀ n ∈ S, n ≤ B)
    {p : ℕ × ℕ} (hp : p ∈ S ×ˢ S) : (difference p).natAbs ≤ B := by
  have ha := hs p.1 (mem_product.mp hp).1
  have hb := hs p.2 (mem_product.mp hp).2
  have h : ((difference p).natAbs : ℤ) ≤ B := by
    rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨by dsimp [difference]; omega, by dsimp [difference]; omega⟩
  exact_mod_cast h

/-- All signed differences fit in an interval after dividing out the progression modulus. -/
private theorem difference_support_bound (D : Finset ℤ) {B H q : ℕ} (hH : 0 < H) (hq : 0 < q)
    (hb : ∀ u ∈ D, u.natAbs ≤ B) (hd : ∀ u ∈ D, (q : ℤ) ∣ H*u) :
    D.card ≤ 2*(H*B/q)+1 := by
  let M := H*B/q
  let key (u : ℤ) := (H : ℤ)*u/q
  have hkey (u : ℤ) (hu : u ∈ D) : key u*(q : ℤ) = H*u := Int.ediv_mul_cancel (hd u hu)
  have h := card_le_card_of_injOn (s := D) (t := Icc (-(M : ℤ)) (M : ℤ)) key (by
    intro u hu
    have he := congrArg Int.natAbs (hkey u hu)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at he
    have hle : (key u).natAbs ≤ M := (Nat.le_div_iff_mul_le hq).mpr
      (he.le.trans (Nat.mul_le_mul_left H (hb u hu)))
    have hcast : ((key u).natAbs : ℤ) ≤ M := by exact_mod_cast hle
    rw [Int.natCast_natAbs] at hcast
    exact mem_Icc.mpr (abs_le.mp hcast)) (by
    intro u hu v hv he
    have hmul := (hkey u hu).symm.trans ((congrArg (· * (q : ℤ)) he).trans (hkey v hv))
    exact mul_left_cancel₀ (by exact_mod_cast hH.ne' : (H : ℤ) ≠ 0) hmul)
  have hcard : (Icc (-(M : ℤ)) (M : ℤ)).card = 2*M+1 := by rw [Int.card_Icc]; omega
  exact h.trans_eq hcard

/-- Within one progression, equal offsets turn pairs of targets into polynomial
differences. Separation of length 2W makes the selected parameters injective.
The bound is uniform in the coefficients, the residue and the parameter range. -/
theorem progression_count (S : Finset ℕ) (P : Polynomial ℤ) {B H q W : ℕ}
    (hP : 2 ≤ P.natDegree) (hH : 0 < H) (hq : 0 < q) (hsep : H*(2*W) < q)
    (hbound : ∀ n ∈ S, n ≤ B) (hband : ∀ n ∈ S, NearValue P W n)
    (hcong : ∀ a ∈ S, ∀ b ∈ S, (q : ℤ) ∣ (H : ℤ)*((b : ℤ)-a))
    {D : ℝ} (hD : 0 ≤ D) (hτ : ∀ k : ℕ, 0 < k → k ≤ B → (k.divisors.card : ℝ) ≤ D) :
    (S.card : ℝ)^2 ≤ (2*(W : ℝ)+1)*((S.card : ℝ) +
      (2*((H : ℝ)*B/q)+1)*(2*(P.natDegree : ℝ)*D)) := by
  let g (n : ℕ) : ℤ := if h : n ∈ S then (hband n h).choose else 0
  let r (n : ℕ) : ℤ := (n : ℤ)-P.eval (g n)
  have hr (n : ℕ) (hn : n ∈ S) : |r n| ≤ (W : ℤ) := by
    simpa only [r,g,dite_eq_left hn] using (hband n hn).choose_spec
  have hinj {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (he : g a = g b) : a = b := by
    have h₁ := abs_le.mp (hr a ha)
    have h₂ := abs_le.mp (hr b hb)
    dsimp only [r] at h₁ h₂
    rw [he] at h₁
    have hab : |(b : ℤ)-a| ≤ 2*(W : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    have hz := Int.eq_zero_of_abs_lt_dvd (hcong a ha b hb) (show |(H : ℤ)*((b : ℤ)-a)| < q by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg H)]
      exact (mul_le_mul_of_nonneg_left hab (Int.natCast_nonneg _)).trans_lt (by exact_mod_cast hsep))
    have hd := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hH.ne')
    omega
  let U := Icc (-(W : ℤ)) (W : ℤ)
  let T := (S ×ˢ S).filter (fun p => r p.1 = r p.2)
  let V := T.image difference
  let A := S.image g
  have hU : U.card = 2*W+1 := by dsimp [U]; rw [Int.card_Icc]; omega
  have hCS : S.card^2 ≤ (2*W+1)*T.card := hU ▸ collision_cauchy S U r (fun n hn => mem_Icc.mpr (abs_le.mp (hr n hn)))
  have hV : V.card ≤ 2*(H*B/q)+1 := difference_support_bound V hH hq (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact difference_size hbound (mem_filter.mp hp).1) (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    exact hcong p.1 h₁ p.2 h₂)
  let fiber (z : ℤ) := T.filter (fun p => difference p = z)
  have hzero : (fiber 0).card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      have h₁ : (b : ℤ)-a = 0 := (mem_filter.mp hab).2
      have h₂ : (d : ℤ)-c = 0 := (mem_filter.mp hcd).2
      exact Prod.ext he (by change a = c at he; omega)
  have hnonzero (z : ℤ) (hz : z ∈ V) (hn : z ≠ 0) : ((fiber z).card : ℝ) ≤ 2*P.natDegree*D := by
    obtain ⟨p,hp,hpval⟩ := mem_image.mp hz
    have hmag := difference_size hbound (mem_filter.mp hp).1
    rw [hpval] at hmag
    have hin : (fiber z).card ≤ (GoldbachPolynomialDifference.differencePairs P A z).card := by
      apply card_le_card_of_injOn (fun p => (g p.1,g p.2))
      · intro v hv
        obtain ⟨ht,hd⟩ := mem_filter.mp hv
        obtain ⟨hs,he⟩ := mem_filter.mp ht
        obtain ⟨ha,hb⟩ := mem_product.mp hs
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩, ?_⟩
        change P.eval (g v.2)-P.eval (g v.1) = z
        dsimp [r] at he; dsimp [difference] at hd; omega
      · intro a ha b hb he
        have has := mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1
        have hbs := mem_product.mp (mem_filter.mp (mem_filter.mp hb).1).1
        exact Prod.ext (hinj has.1 hbs.1 (congrArg Prod.fst he)) (hinj has.2 hbs.2 (congrArg Prod.snd he))
    calc
      _ ≤ 2*(P.natDegree : ℝ)*z.natAbs.divisors.card := by
        exact_mod_cast hin.trans (GoldbachPolynomialDifference.differencePairs_card_le P A z hP hn)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hτ _ (Int.natAbs_pos.mpr hn) hmag) (by positivity)
  have hsum : (T.card : ℝ) = ∑ z ∈ V, ((fiber z).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (fun p (hp : p ∈ T) => mem_image_of_mem difference hp) :
      T.card = ∑ z ∈ V, (fiber z).card)
  have hzsum : (∑ z ∈ V, if z = 0 then (S.card : ℝ) else 0) ≤ S.card := by
    by_cases h : (0 : ℤ) ∈ V <;> simp [h]
  have hcoef : (0 : ℝ) ≤ 2*P.natDegree*D := by positivity
  have hdiv : ((H*B/q : ℕ) : ℝ) ≤ (H : ℝ)*B/q := (le_div_iff₀ (by exact_mod_cast hq)).mpr
    (by exact_mod_cast Nat.div_mul_le_self (H*B) q)
  have hV' : (V.card : ℝ) ≤ 2*((H : ℝ)*B/q)+1 :=
    (by exact_mod_cast hV : (V.card : ℝ) ≤ 2*((H*B/q : ℕ) : ℝ)+1).trans (by gcongr)
  have hT : (T.card : ℝ) ≤ S.card + (2*((H : ℝ)*B/q)+1)*(2*P.natDegree*D) := calc
    _ = _ := hsum
    _ ≤ ∑ z ∈ V, ((if z = 0 then (S.card : ℝ) else 0) + 2*P.natDegree*D) := by
      apply sum_le_sum
      intro z hz
      split_ifs with h
      · subst z; exact (by exact_mod_cast hzero : ((fiber 0).card : ℝ) ≤ S.card).trans (le_add_of_nonneg_right hcoef)
      · simpa only [zero_add] using hnonzero z hz h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add hzsum (mul_le_mul_of_nonneg_right hV' hcoef)
  exact (by exact_mod_cast hCS : (S.card : ℝ)^2 ≤ (2*(W : ℝ)+1)*T.card).trans
    (mul_le_mul_of_nonneg_left hT (by positivity))

/-- A radius of order X^b in a progression with modulus above X^a has a
power saving below the square root when b is below both a and one half. -/
theorem progression_power (d H : ℕ) (hH : 0 < H) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hbhalf : b < 1/2) (ha : a ≤ 1) (L : ℝ) (hL : 0 ≤ L) :
    ∃ e K : ℝ, 0 ≤ e ∧ e < 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ (W q : ℕ) (P : Polynomial ℤ) (S : Finset ℕ),
      (W : ℝ) ≤ L*(X : ℝ)^b → (X : ℝ)^a < q → 2 ≤ P.natDegree → P.natDegree ≤ d →
      (∀ n ∈ S, n ≤ 4*X) → (∀ n ∈ S, NearValue P W n) →
      (∀ m ∈ S, ∀ n ∈ S, (q : ℤ) ∣ (H : ℤ)*((n : ℤ)-m)) → (S.card : ℝ) ≤ K*(X : ℝ)^e := by
  let η := (a-b)/2
  let v := 1-a+η
  let e := max b ((b+v)/2)
  have hη : 0 < η := by dsimp [η]; linarith only [hba]
  have he : e < 1/2 := max_lt hbhalf (by dsimp [v,η]; linarith only [hba])
  obtain ⟨C,hC,hτ⟩ := GoldbachPolynomialDivisors.divisor_bound hη
  let A := 2*L+1
  let F := (8*(H : ℝ)+1)*(2*d*C*(4 : ℝ)^η)
  let K := max 1 (A^2+2*A*F)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hK : 1 ≤ K := le_max_left _ _
  have hK2 : A^2+2*A*F ≤ K^2 := (le_max_right _ _).trans (le_self_pow₀ hK (by decide))
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨e,K,hb.trans (le_max_left _ _),he,zero_lt_one.trans_le hK,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(H : ℝ)*L)), eventually_ge_atTop (1 : ℕ)]
    with X hfactor hX W q P S hW hq hp hpd hs hnear hcong
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hq0 : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos hx0 a).trans hq
  have hsep : H*(2*W) < q := by
    have hh : (H : ℝ)*(2*(W : ℝ)) ≤ (X : ℝ)^a := calc
      _ ≤ (H : ℝ)*(2*(L*(X : ℝ)^b)) := by gcongr
      _ = (2*(H : ℝ)*L)*(X : ℝ)^b := by ring
      _ ≤ (X : ℝ)^(a-b)*(X : ℝ)^b := mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0,sub_add_cancel]
    exact_mod_cast hh.trans_lt hq
  have hB : ((4*X : ℕ) : ℝ) = 4*(X : ℝ) := by push_cast; rfl
  have hD : 0 ≤ C*(4*(X : ℝ))^η := by positivity
  have hcount := progression_count S P hp hH hq0 hsep hs hnear hcong hD (fun k hk hkB =>
    (hτ k hk).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkB) hη.le) hC.le))
  rw [hB] at hcount
  have hwidth : 2*(W : ℝ)+1 ≤ A*(X : ℝ)^b := by
    dsimp [A]; rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num)) (Real.one_le_rpow hx hb)
  have hratio : (X : ℝ)/q ≤ (X : ℝ)^(1-a) := by
    apply (div_le_iff₀ (by exact_mod_cast hq0)).mpr
    calc
      _ = (X : ℝ)^(1-a)*(X : ℝ)^a := by rw [← Real.rpow_add hx0,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq.le (by positivity)
  have hmod : 2*((H : ℝ)*(4*(X : ℝ))/q)+1 ≤ (8*H+1)*(X : ℝ)^(1-a) := by
    rw [show 2*((H : ℝ)*(4*(X : ℝ))/q) = (8*H)*((X : ℝ)/q) by ring,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) (Real.one_le_rpow hx (sub_nonneg.mpr ha))
  have htail : (2*((H : ℝ)*(4*(X : ℝ))/q)+1)*(2*P.natDegree*(C*(4*(X : ℝ))^η)) ≤ F*(X : ℝ)^v := calc
    _ ≤ ((8*H+1)*(X : ℝ)^(1-a))*(2*d*(C*(4*(X : ℝ))^η)) := by gcongr
    _ = _ := by dsimp [v,F]; rw [Real.mul_rpow (by norm_num) hx0.le, Real.rpow_add hx0]; ring
  have hh : (S.card : ℝ)^2 ≤ (A*(X : ℝ)^b)*((S.card : ℝ)+F*(X : ℝ)^v) :=
    hcount.trans (mul_le_mul hwidth (add_le_add le_rfl htail) (by positivity) (by positivity))
  have hx2 : b*(2 : ℕ) ≤ e*(2 : ℕ) := by exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by norm_num)
  have hxv : b+v ≤ e*(2 : ℕ) := by dsimp [e]; linarith only [le_max_right b ((b+v)/2)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (zero_le_one.trans hK) (by positivity))
  calc
    _ ≤ (A*(X : ℝ)^b)^2 + 2*(A*(X : ℝ)^b)*(F*(X : ℝ)^v) := by nlinarith only [hh,sq_nonneg ((S.card : ℝ)-A*(X : ℝ)^b)]
    _ = A^2*(X : ℝ)^(b*(2 : ℕ)) + (2*A*F)*(X : ℝ)^(b+v) := by
      rw [Real.rpow_mul_natCast hx0.le b 2,Real.rpow_add hx0 b v]; ring
    _ ≤ A^2*(X : ℝ)^(e*(2 : ℕ)) + (2*A*F)*(X : ℝ)^(e*(2 : ℕ)) := by gcongr
    _ = (A^2+2*A*F)*(X : ℝ)^(e*(2 : ℕ)) := by ring
    _ ≤ K^2*(X : ℝ)^(e*(2 : ℕ)) := by gcongr
    _ = _ := by rw [Real.rpow_mul_natCast hx0.le,mul_pow]

/-- The common moduli are indexed by subsets of a uniformly bounded set of
modes. Summing the progression estimate keeps it uniform in P, even when P
and the band radius are chosen separately on every scale. -/
theorem high_modulus_band (cut : GoldbachMajorCutoff) (L : ℝ) {H : ℕ} (hH : 0 < H) (d : ℕ)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (hbhalf : b < 1/2) (ha : a ≤ 1) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ e K : ℝ, 0 ≤ e ∧ e < 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ (W : ℕ) (P : Polynomial ℤ),
      (W : ℝ) ≤ J*(X : ℝ)^b → 2 ≤ P.natDegree → P.natDegree ≤ d →
      (((range (4*X+1)).filter (fun n => NearValue P W n ∧ (X : ℝ)^a <
        (WideArcs.commonModulus cut L H X n : ℝ))).card : ℝ) ≤ K*(X : ℝ)^e := by
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  obtain ⟨e,K,he,he',hK,h⟩ := progression_power d H hH hb hba hbhalf ha J hJ
  refine ⟨e, (2 : ℝ)^N*K,he,he',by positivity,?_⟩
  filter_upwards [hN,h] with X hn hprog W P hW hp hpd
  let g := WideArcs.commonModulus cut L H X
  let A := cappedGlobalModes X L
  let U := A.powerset.image (fun F => F.lcm globalLevel)
  let S := (range (4*X+1)).filter (fun n => NearValue P W n ∧ (X : ℝ)^a < (g n : ℝ))
  let fiber (q : ℕ) := S.filter (fun n => g n = q)
  have hmap : ∀ n ∈ S, g n ∈ U := fun n _ => mem_image.mpr
    ⟨divisorClass A globalLevel H n,mem_powerset.mpr (filter_subset _ _),rfl⟩
  have hU : (U.card : ℝ) ≤ (2 : ℝ)^N := by
    have hc := (card_image_le : U.card ≤ A.powerset.card).trans_eq (card_powerset A)
    exact_mod_cast hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hf (q : ℕ) : ((fiber q).card : ℝ) ≤ K*(X : ℝ)^e := by
    rcases (fiber q).eq_empty_or_nonempty with he | ⟨n,hn⟩
    · rw [he,card_empty,Nat.cast_zero]; positivity
    have hq := (mem_filter.mp (mem_filter.mp hn).1).2.2
    rw [(mem_filter.mp hn).2] at hq
    have hsub : fiber q ⊆ S := filter_subset _ _
    apply hprog W q P (fiber q) hW hq hp hpd
    · intro m hm; exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hsub hm)).1)
    · intro m hm; exact (mem_filter.mp (hsub hm)).2.1
    · have hd (m : ℕ) (hm : m ∈ fiber q) : q ∣ H*m := (mem_filter.mp hm).2 ▸ WideArcs.modulus_dvd cut L H X m
      intro m hm k hk
      rw [mul_sub]
      exact dvd_sub (by exact_mod_cast hd k hk) (by exact_mod_cast hd m hm)
  change (S.card : ℝ) ≤ _
  calc
    _ = ∑ q ∈ U, ((fiber q).card : ℝ) := by exact_mod_cast (card_eq_sum_card_fiberwise hmap : S.card = ∑ q ∈ U, (fiber q).card)
    _ ≤ ∑ _q ∈ U, K*(X : ℝ)^e := sum_le_sum (fun q _ => hf q)
    _ = (U.card : ℝ)*(K*(X : ℝ)^e) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ)^N*(K*(X : ℝ)^e) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := by ring

/-- For a gap larger than twice the radius, fixing both offsets leaves a
nonzero polynomial difference. On each offset pair the chosen parameters
identify the targets, even if the polynomial takes a value several times. -/
private theorem gap_off_band (P : Polynomial ℤ) (S : Finset ℕ) {B W : ℕ} {h : ℤ}
    (hp : 2 ≤ P.natDegree) (hs : ∀ n ∈ S, n ≤ B) (hb : ∀ n ∈ S, NearValue P W n)
    (hh : 2*(W : ℤ) < h) {D : ℝ} (hD : 0 ≤ D)
    (hτ : ∀ k : ℕ, 0 < k → k ≤ B+2*W → (k.divisors.card : ℝ) ≤ D) :
    (Gaps.gapCount S h : ℝ) ≤ (2*(W : ℝ)+1)^2*(2*P.natDegree*D) := by
  let g (n : ℕ) : ℤ := if hm : n ∈ S then (hb n hm).choose else 0
  let r (n : ℕ) := (n : ℤ)-P.eval (g n)
  let U := Icc (-(W : ℤ)) (W : ℤ)
  let T := (S ×ˢ S).filter (fun p => difference p = h)
  let key (p : ℕ × ℕ) := (r p.1,r p.2)
  let fiber (z : ℤ × ℤ) := T.filter (fun p => key p = z)
  let A := S.image g
  have hr (n : ℕ) (hn : n ∈ S) : r n ∈ U := mem_Icc.mpr (abs_le.mp (by
    simpa only [r,g,dite_eq_left hn] using (hb n hn).choose_spec))
  have hmap : ∀ p ∈ T, key p ∈ U ×ˢ U := by
    intro p ht
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ht).1
    exact mem_product.mpr ⟨hr p.1 ha,hr p.2 hb⟩
  change (T.card : ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with ht | ⟨p₀,hp₀⟩
  · rw [ht,card_empty,Nat.cast_zero]; positivity
  have hmag := difference_size hs (mem_filter.mp hp₀).1
  rw [(mem_filter.mp hp₀).2] at hmag
  have hf (z : ℤ × ℤ) (hz : z ∈ U ×ˢ U) : ((fiber z).card : ℝ) ≤ 2*P.natDegree*D := by
    let k := h+z.1-z.2
    obtain ⟨hu₁,hu₂⟩ := mem_product.mp hz
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp hu₁
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hu₂
    have hk : 0 < k := by dsimp [k]; omega
    have hnat : k.natAbs ≤ B+2*W := by
      have hc : (h.natAbs : ℤ) ≤ B := by exact_mod_cast hmag
      rw [Int.natCast_natAbs] at hc
      have hh' := (abs_le.mp hc).2
      have hbound : (k.natAbs : ℤ) ≤ (B : ℤ)+2*W := by rw [Int.natAbs_of_nonneg hk.le]; dsimp [k]; omega
      exact_mod_cast hbound
    have hin : (fiber z).card ≤ (GoldbachPolynomialDifference.differencePairs P A k).card := by
      apply card_le_card_of_injOn (fun p => (g p.1,g p.2))
      · intro p hp
        obtain ⟨ht,he⟩ := mem_filter.mp hp
        obtain ⟨hs,hd⟩ := mem_filter.mp ht
        obtain ⟨hm₁,hm₂⟩ := mem_product.mp hs
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hm₁,mem_image_of_mem _ hm₂⟩, ?_⟩
        change P.eval (g p.2)-P.eval (g p.1) = k
        dsimp [key,r] at h₁ h₂; dsimp [difference] at hd; dsimp [k]; omega
      · intro u hu v hv he
        have hk' := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
        have h₁ := congrArg Prod.fst hk'
        have h₂ := congrArg Prod.snd hk'
        have hg₁ : g u.1 = g v.1 := congrArg Prod.fst he
        have hg₂ : g u.2 = g v.2 := congrArg Prod.snd he
        dsimp [key,r] at h₁ h₂
        rw [hg₁] at h₁; rw [hg₂] at h₂
        exact Prod.ext (by omega) (by omega)
    calc
      _ ≤ 2*(P.natDegree : ℝ)*k.natAbs.divisors.card := by
        exact_mod_cast hin.trans (GoldbachPolynomialDifference.differencePairs_card_le P A k hp hk.ne')
      _ ≤ _ := mul_le_mul_of_nonneg_left (hτ _ (Int.natAbs_pos.mpr hk.ne') hnat) (by positivity)
  have hU : U.card = 2*W+1 := by dsimp [U]; rw [Int.card_Icc]; omega
  calc
    _ = ∑ z ∈ U ×ˢ U, ((fiber z).card : ℝ) := by
      exact_mod_cast (card_eq_sum_card_fiberwise hmap : T.card = ∑ z ∈ U ×ˢ U, (fiber z).card)
    _ ≤ ∑ _z ∈ U ×ˢ U, (2*(P.natDegree : ℝ)*D) := sum_le_sum hf
    _ = _ := by simp [card_product,hU,nsmul_eq_mul,sq]

/-- Uniform positive-gap dispersion for every subset of a polynomial band.
The only untreated gaps are at most twice the width. -/
theorem band_gap_dispersion (d : ℕ) {b γ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hγ : 2*b < γ)
    (J : ℝ) (hJ : 0 ≤ J) : ∀ᶠ X : ℕ in atTop, ∀ (P : Polynomial ℤ) (W : ℕ) (S : Finset ℕ),
      2 ≤ P.natDegree → P.natDegree ≤ d → (W : ℝ) ≤ J*(X : ℝ)^b →
      (∀ n ∈ S, n ≤ 4*X) → (∀ n ∈ S, NearValue P W n) →
      ((Gaps.popular S ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ := by
  let η := (γ-2*b)/2
  have hη : 0 < η := by dsimp [η]; linarith only [hγ]
  obtain ⟨C,hC,hτ⟩ := GoldbachPolynomialDivisors.divisor_bound hη
  let K := (2*J+1)^2*(2*d*C*(4+2*J)^η)
  have hs := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^(2*b+η))
    (show 2*b+η < γ by dsimp [η]; linarith only [hγ]) (Eventually.of_forall fun _ => le_rfl) 1 zero_lt_one
  have hw := small_of_power_bound (f := fun X : ℕ => (2*J)*(X : ℝ)^b) (show b < γ by linarith only [hb,hγ])
    (Eventually.of_forall fun _ => le_rfl) 1 zero_lt_one
  filter_upwards [hs,hw,eventually_ge_atTop (1 : ℕ)] with X hsmall hwidth hX P W S hp hpd hW hS hband
  rw [one_mul] at hsmall hwidth
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hB : ((4*X+2*W : ℕ) : ℝ) ≤ (4+2*J)*(X : ℝ) := by
    have hp : (X : ℝ)^b ≤ X := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hb1
    have hW' := hW.trans (mul_le_mul_of_nonneg_left hp hJ)
    push_cast; linarith only [hW']
  have hfac : 2*(W : ℝ)+1 ≤ (2*J+1)*(X : ℝ)^b := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num)) (Real.one_le_rpow hx hb)
  have hsub : Gaps.popular S ((X : ℝ)^γ) ⊆ Icc (1 : ℤ) (2*(W : ℤ)) := by
    intro h hh
    obtain ⟨_,hhpos,hhbig⟩ := mem_filter.mp hh
    refine mem_Icc.mpr ⟨by omega,?_⟩
    by_contra! hfar
    have hD : 0 ≤ C*((4+2*J)*(X : ℝ))^η := by positivity
    have hupper := gap_off_band P S hp hS hband hfar hD (fun k hk hkB => (hτ k hk).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k)
        ((by exact_mod_cast hkB : (k : ℝ) ≤ ((4*X+2*W : ℕ) : ℝ)).trans hB) hη.le) hC.le))
    apply hhbig.not_ge
    refine hupper.trans (le_trans ?_ hsmall)
    calc
      _ ≤ ((2*J+1)*(X : ℝ)^b)^2*(2*d*(C*((4+2*J)*(X : ℝ))^η)) := by gcongr
      _ = K*(X : ℝ)^(2*b+η) := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4+2*J) hx0.le, Real.rpow_add hx0,
          show (2 : ℝ)*b = b*(2 : ℕ) by push_cast; ring,Real.rpow_mul_natCast hx0.le]
        dsimp [K]; ring
  have hcard : (Icc (1 : ℤ) (2*(W : ℤ))).card = 2*W := by rw [Int.card_Icc]; omega
  have hnum : ((Gaps.popular S ((X : ℝ)^γ)).card : ℝ) ≤ 2*(W : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans_eq hcard
  exact hnum.trans ((mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 2)).trans (by linarith only [hwidth]))

/-- On a chosen set of central targets, combine the analytic fourth moment at
small common moduli with the unconditional progression bound at every larger one. -/
private theorem central_power_of_fourth (cut : GoldbachMajorCutoff) (L : ℝ) {H : ℕ} (hH : 0 < H)
    (G : ℕ → Finset ℕ) (hG : ∀ X, G X ⊆ WideArcs.centralTask X) (d : ℕ) {b γ e : ℝ}
    (hb : 0 ≤ b) (hba : b < 81/400) (hγ : 2*b < γ) (hsave : e+γ < 1)
    (hfour : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ G X →
      (∀ n ∈ S, (WideArcs.commonModulus cut L H X n : ℝ) ≤ (X : ℝ)^(81/400 : ℝ)) →
      (S.card : ℝ)^4 ≤ D*(X : ℝ)^e*(S.addEnergy S : ℝ)) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ t K : ℝ, 0 ≤ t ∧ t < 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ (W : ℕ) (P : Polynomial ℤ),
      (W : ℝ) ≤ J*(X : ℝ)^b → 2 ≤ P.natDegree → P.natDegree ≤ d →
      (((G X).filter (NearValue P W)).card : ℝ) ≤ K*(X : ℝ)^t := by
  obtain ⟨u,K,hu,hu',hK,hhigh⟩ := high_modulus_band cut L hH d hb hba
    (by linarith only [hba]) (by norm_num) J hJ
  obtain ⟨D,hD,hsmall⟩ := hfour
  let v := (e+γ)/2
  let A := max 1 (4*D)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hv : v < 1/2 := by dsimp [v]; linarith only [hsave]
  have hγ0 : 0 ≤ γ := by linarith only [hb,hγ]
  refine ⟨max u v,K+A,hu.trans (le_max_left _ _),max_lt hu' hv,add_pos hK hA,?_⟩
  filter_upwards [hhigh,hsmall,band_gap_dispersion d hb (by linarith only [hba]) hγ J hJ,
    eventually_ge_atTop (1 : ℕ)] with X hh hf hgap hX W P hW hp hpd
  let S := (G X).filter (NearValue P W)
  let T := S.filter (fun n => (WideArcs.commonModulus cut L H X n : ℝ) ≤ (X : ℝ)^(81/400 : ℝ))
  let V := (range (4*X+1)).filter (fun n => NearValue P W n ∧
    (X : ℝ)^(81/400 : ℝ) < (WideArcs.commonModulus cut L H X n : ℝ))
  have hST : T ⊆ S := filter_subset _ _
  have hnB (n : ℕ) (hn : n ∈ S) : n ≤ 4*X :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hG X (mem_filter.mp hn).1)).1).1).2
  have hsT := hf T (hST.trans (filter_subset _ _)) (fun n hn => (mem_filter.mp hn).2)
  have hg := hgap P W S hp hpd hW hnB (fun n hn => (mem_filter.mp hn).2)
  have hT := Gaps.card_of_few_gaps hX hγ0 hD hST hsT hg
  have hV := hh W P hW hp hpd
  have hsub : S ⊆ V ∪ T := by
    intro n hn
    rcases le_or_gt (WideArcs.commonModulus cut L H X n : ℝ) ((X : ℝ)^(81/400 : ℝ)) with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hnB n hn)),(mem_filter.mp hn).2,h⟩)
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ (V.card : ℝ)+T.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ K*(X : ℝ)^u+A*(X : ℝ)^v := add_le_add hV hT
    _ ≤ K*(X : ℝ)^(max u v)+A*(X : ℝ)^(max u v) := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) hK.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)) hA.le)
    _ = _ := by ring

/-- Transfer a uniform band bound without freezing the polynomial or radius
across scales. All three covering windows have scale at least Z/4. -/
private theorem transfer (G : ℕ → Finset ℕ) (d : ℕ) {b t J K : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (h : ∀ᶠ x : ℕ in atTop, ∀ (W : ℕ) (P : Polynomial ℤ), (W : ℝ) ≤ (J*4^b)*(x : ℝ)^b →
      2 ≤ P.natDegree → P.natDegree ≤ d → (((G x).filter (NearValue P W)).card : ℝ) ≤ K*(x : ℝ)^t) :
    ∀ᶠ Z : ℕ in atTop, ∀ (W : ℕ) (P : Polynomial ℤ) (S : Finset ℕ), (W : ℝ) ≤ J*(Z : ℝ)^b →
      2 ≤ P.natDegree → P.natDegree ≤ d → S ⊆ G (Z/3) ∪ G (4*Z/9) ∪ G (16*Z/27) →
      (∀ n ∈ S, NearValue P W n) → (S.card : ℝ) ≤ (3*K)*(Z : ℝ)^t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨max 100 (3*N+1), ?_⟩
  intro Z hZ W P S hW hp hpd hs hnear
  let A (x : ℕ) := (G x).filter (NearValue P W)
  have hbnd (x : ℕ) (hNx : N ≤ x) (hxZ : x ≤ Z) (hZx : Z ≤ 4*x) : ((A x).card : ℝ) ≤ K*(Z : ℝ)^t := by
    have hw : (W : ℝ) ≤ (J*4^b)*(x : ℝ)^b := calc
      _ ≤ J*(Z : ℝ)^b := hW
      _ ≤ J*(4*(x : ℝ))^b := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hZx) hb) hJ
      _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg x)]; ring
    exact (hN x hNx W P hw hp hpd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxZ) ht) hK)
  have hcov : S ⊆ A (Z/3) ∪ A (4*Z/9) ∪ A (16*Z/27) := by
    intro n hn
    simpa only [A,mem_union,mem_filter,hnear n hn,and_true] using hs hn
  have hcard : (S.card : ℝ) ≤ ((A (Z/3)).card : ℝ)+(A (4*Z/9)).card+(A (16*Z/27)).card := by
    exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [hcard,hbnd (Z/3) (by omega) (by omega) (by omega),
    hbnd (4*Z/9) (by omega) (by omega) (by omega),hbnd (16*Z/27) (by omega) (by omega) (by omega)]

/-- On the original dyadic block, a power saving below the square root holds
throughout every polynomial band of radius O(Z^b) with b < 203/2000. The
polynomial may vary with the block, with only its degree bounded. -/
theorem unconditional_dyadic_band (d : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 203/2000)
    (J : ℝ) (hJ : 0 ≤ J) : ∃ t K : ℝ, 0 ≤ t ∧ t < 1/2 ∧ 0 < K ∧ ∀ᶠ Z : ℕ in atTop,
      ∀ (W : ℕ) (P : Polynomial ℤ), (W : ℝ) ≤ J*(Z : ℝ)^b → 2 ≤ P.natDegree → P.natDegree ≤ d →
      (countPart Z (NearValue P W) : ℝ) ≤ K*(Z : ℝ)^t := by
  let γ := (2*b+(203/1000 : ℝ))/2
  let e := ((797/1000 : ℝ)+(1-γ))/2
  have hγ : 2*b < γ := by dsimp [γ]; linarith only [hb']
  have he : 797/1000 < e := by dsimp [e,γ]; linarith only [hb']
  have heγ : e+γ < 1 := by dsimp [e,γ]; linarith only [hb']
  obtain ⟨cut,L,H,c,hH,hc,hfloor⟩ := digital_actual_major_floor_explicit
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨D,hD,hminor⟩ := minor_subset_fourth (cut := cut) hc he
  have hfour : ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ WideArcs.centralTask X →
      (∀ n ∈ S, (WideArcs.commonModulus cut L H X n : ℝ) ≤ (X : ℝ)^(81/400 : ℝ)) →
      (S.card : ℝ)^4 ≤ D*(X : ℝ)^e*(S.addEnergy S : ℝ) := by
    filter_upwards [hminor,hfloor] with X hm hf S hS hq
    exact hm S (fun n hn => (mem_filter.mp (hS hn)).2.2.2) (fun n hn =>
      hf n (mem_filter.mp (hS hn)).1 (mem_filter.mp (hS hn)).2.2.1 (hq n hn))
  obtain ⟨t,K,ht,ht',hK,hlocal⟩ := central_power_of_fourth cut L hH WideArcs.centralTask
    (fun _ => Subset.rfl) d hb (by linarith only [hb']) hγ heγ
    ⟨D,hD,hfour⟩ (J*4^b) (by positivity)
  have h := transfer WideArcs.centralTask d hb ht hJ hK.le hlocal
  refine ⟨t,3*K,ht,ht',by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (100 : ℕ)] with Z hZ h100 W P hW hp hpd
  let S := (regionFinset Z).filter (NearValue P W)
  apply hZ W P S hW hp hpd _ (fun n hn => (mem_filter.mp hn).2)
  intro n hn
  have hr := (mem_filter.mp (show n ∈ S from hn)).1
  have hw := GoldbachCenterWindows.centralWindows_cover Z h100 (region_in_dyadic Z hr)
  obtain ⟨_,hbad,hthree⟩ := mem_filter.mp hr
  have ht : inTaskResidues n ∧ ordinaryException n := ⟨⟨hbad.1,hthree⟩,ordinary_of_region hr⟩
  simpa only [WideArcs.centralTask,mem_union,mem_filter,ht,and_true] using hw

/-- At every width exponent below one fifth, all band exceptions outside the
small-modulus negative middle-arc residual satisfy a strict power saving.
Setting the conductor exponent of the residual to zero empties its intermediate
conductor band on all sufficiently large covering windows. -/
theorem dyadic_band_outside_middle :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ (d : ℕ) (b J : ℝ), 0 ≤ b → b < 1/5 → 0 ≤ J →
      ∃ t K : ℝ, 0 ≤ t ∧ t < 1/2 ∧ 0 < K ∧ ∀ᶠ Z : ℕ in atTop, ∀ (W : ℕ) (P : Polynomial ℤ),
        (W : ℝ) ≤ J*(Z : ℝ)^b → 2 ≤ P.natDegree → P.natDegree ≤ d →
        (countPart Z (fun n => NearValue P W n ∧ n ∉ WideArcs.dyadicResidual cut L H c 0 Z) : ℝ)
          ≤ K*(Z : ℝ)^t := by
  obtain ⟨cut,L,H,c,hH,hc,hfloor⟩ := WideArcs.floor_outside_middle_deficit
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut,L,H,c,hH,hc,?_⟩
  intro d b J hb hb' hJ
  let G (x : ℕ) := WideArcs.centralTask x \ WideArcs.residual cut L H c ((x : ℝ)^(0 : ℝ)) x
  let γ := (2*b+(2/5 : ℝ))/2
  let e := ((3/5 : ℝ)+(1-γ))/2
  have hγ : 2*b < γ := by dsimp [γ]; linarith only [hb']
  have he : 3/5 < e := by dsimp [e,γ]; linarith only [hb']
  have heγ : e+γ < 1 := by dsimp [e,γ]; linarith only [hb']
  obtain ⟨D,hD,hwide⟩ := WideArcs.fourth_of_mean_floor hc he
  have hfour : ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ G X →
      (∀ n ∈ S, (WideArcs.commonModulus cut L H X n : ℝ) ≤ (X : ℝ)^(81/400 : ℝ)) →
      (S.card : ℝ)^4 ≤ D*(X : ℝ)^e*(S.addEnergy S : ℝ) := by
    filter_upwards [hfloor,hwide] with X hf hw S hS hq
    have hm (n : ℕ) (hn : n ∈ S) := (mem_sdiff.mp (hS hn)).1
    apply hw S (fun n hn => (mem_filter.mp (hm n hn)).2.2)
    rw [Complex.re_sum]
    calc
      _ = ∑ _n ∈ S, c*(X : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hcen,_,hbad⟩ := mem_filter.mp (hm n hn)
        apply hf n hcen hbad.1 (hq n hn)
        by_contra! hneg
        exact (mem_sdiff.mp (hS hn)).2 (mem_filter.mpr ⟨hm n hn,Or.inr ⟨hq n hn,hneg⟩⟩)
  obtain ⟨t,K,ht,ht',hK,hlocal⟩ := central_power_of_fourth cut L hH G (fun _ => sdiff_subset) d hb
    (by linarith only [hb']) hγ heγ ⟨D,hD,hfour⟩ (J*4^b) (by positivity)
  have h := transfer G d hb ht hJ hK.le hlocal
  refine ⟨t,3*K,ht,ht',by positivity,?_⟩
  filter_upwards [h] with Z hZ W P hW hp hpd
  let S := (regionFinset Z).filter (fun n => NearValue P W n ∧ n ∉ WideArcs.dyadicResidual cut L H c 0 Z)
  have hid : countPart Z (fun n => NearValue P W n ∧ n ∉ WideArcs.dyadicResidual cut L H c 0 Z) = S.card := by
    unfold countPart; apply congrArg Finset.card
    ext n; simp only [S,mem_filter]
  rw [hid]
  apply hZ W P S hW hp hpd _ (fun n hn => (mem_filter.mp hn).2.1)
  intro n hn
  obtain ⟨hr,_,hnot⟩ := mem_filter.mp (show n ∈ S from hn)
  by_contra hmiss
  exact hnot (mem_sdiff.mpr ⟨hr,hmiss⟩)

/-- Such a band may be deleted altogether in the narrower unconditional range,
including when both the coefficients and the width vary from block to block. -/
theorem target_iff_outside_band (P : ℕ → Polynomial ℤ) (W : ℕ → ℕ) (d : ℕ) {b J : ℝ}
    (hb : 0 ≤ b) (hb' : b < 203/2000) (hJ : 0 ≤ J)
    (hdata : ∀ᶠ X : ℕ in atTop, (W X : ℝ) ≤ J*(X : ℝ)^b ∧ 2 ≤ (P X).natDegree ∧ (P X).natDegree ≤ d) :
    Target ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (countPart X (fun n => ¬ NearValue (P X) (W X) n) : ℝ) ≤ ε*Real.sqrt X := by
  obtain ⟨t,K,_,ht,_,h⟩ := unconditional_dyadic_band d hb hb' J hJ
  apply target_iff_complement_of_decay (fun X => NearValue (P X) (W X))
  intro ε hε
  simp_rw [Real.sqrt_eq_rpow]
  apply small_of_power_bound (C := K) ht _ ε hε
  filter_upwards [h,hdata] with X hx hX
  exact hx (W X) (P X) hX.1 hX.2.1 hX.2.2

end PolynomialBands

namespace PrincipalMiddle

open DirichletCharacter Conjectures.Goldbach.TwistedGoldbachSingularSeries

/-- The pole-pole term in the verified smooth Ramanujan model at an arbitrary
integer cutoff. Both its denominator range and its window radius use P. -/
noncomputable def model (X P m : ℕ) : ℂ := ∑ d ∈ Icc 1 P, globalPairCoefficient m d none none *
  pairIntegral (adaptiveArcRadius P X d) m (smoothGlobalProfile X) none none

noncomputable def middle (cut : GoldbachMajorCutoff) (X m : ℕ) : ℂ :=
  model X (WideArcs.denominatorCutoff X) m - model X (@cutoff cut X) m

theorem narrow_model (cut : GoldbachMajorCutoff) (X m : ℕ) :
    model X (@cutoff cut X) m = @smoothDenominatorSum cut X m none none := by
  simp only [model,smoothDenominatorSum,@adaptiveArcRadius_eq_arcRadius cut]

private theorem coefficient_tail {η : ℝ} (hη : 0 < η) : ∃ A : ℝ, 0 < A ∧ ∀ {X m : ℕ},
    0 < m → m ≤ 4*X → ∀ (T : ℝ), 0 < T → ∀ V : Finset ℕ,
    ∑ q ∈ V.filter (fun q : ℕ => T < (q : ℝ)), ‖globalPairCoefficient m q none none‖ ≤
      A*(X : ℝ)^η*T^(-(1/4 : ℝ)) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨C,hC,h⟩ := fixed_pair_absolute_tail_finite hη
  refine ⟨C*(4 : ℝ)^η,by positivity,?_⟩
  intro X m hm hmX T hT V
  let χ : DirichletCharacter ℂ 1 := 1
  have hχ : χ.IsPrimitive := isPrimitive_one_level_one
  have hcoeff (q : ℕ) : globalPairCoefficient m q none none =
      Conjectures.Goldbach.TwistedGoldbachSingularSeries.coefficient χ χ m q := by
    rw [globalPairCoefficient_eq_coefficient]
    change Conjectures.Goldbach.TwistedGoldbachSingularSeries.coefficient ((1 : DirichletCharacter ℂ 1)⁻¹)
      ((1 : DirichletCharacter ℂ 1)⁻¹) m q = _
    simp only [inv_one,χ]
  have hone : Conjectures.Goldbach.TwistedGoldbachSingularSeries.coefficient χ χ m 1 = 1 := by
    rw [show χ = 1 by rfl,ordinaryCoefficient_eq_majorCoefficient]
    exact Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.coefficient_one m
  have hb := h χ χ hχ hχ m hm T hT V
  simp only [hcoeff]
  calc
    _ ≤ C*(m : ℝ)^η*T^(-(1/4 : ℝ)) := by simpa [hone,show (-1/4 : ℝ) = -(1/4) by ring] using hb
    _ ≤ C*(4*(X : ℝ))^η*T^(-(1/4 : ℝ)) := by
      gcongr; exact_mod_cast hmX
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]; ring

private noncomputable def core (X m : ℕ) : ℂ :=
  (∑ d ∈ Icc 1 ⌊(X : ℝ)^(4/25 : ℝ)⌋₊, globalPairCoefficient m d none none)*fullGlobalPair X m none none

/-- Below X^(4/25) the Fourier window can be extended to the full convolution.
Above it the absolute Ramanujan tail supplies the same X^(-1/25) factor. -/
private theorem norm_sub_core {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧ ∀ {X P m : ℕ},
    1 ≤ X → 0 < m → m ≤ 4*X → (X : ℝ)^(1/5 : ℝ) ≤ P →
    ‖model X P m - core X m‖ ≤ K*(X : ℝ)^(24/25+η : ℝ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨A,hA,htail⟩ := coefficient_tail hη
  obtain ⟨C,hC,harch⟩ := norm_fullGlobalPair_sub_smooth_pairIntegral_le
  let M := A*(1/2 : ℝ)^(-(1/4 : ℝ))
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M*(4*C)+A, by positivity, ?_⟩
  intro X P m hX hm hmX hP
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx := zero_lt_one.trans_le hx1
  have hP0 : (0 : ℝ) < P := (Real.rpow_pos_of_pos hx _).trans_le hP
  have hpole : (none : GlobalMode) ∈ globalModesAt X := by simp [globalModesAt]
  have hmass : modeMass X none = 1 := by simp [modeMass,modeOrder,modeGap]
  let T := (X : ℝ)^(4/25 : ℝ)
  let U : Finset ℕ := Icc 1 ⌊T⌋₊
  let V : Finset ℕ := (Icc 1 P).filter (fun d : ℕ => T < (d : ℝ))
  let coeff (d : ℕ) := globalPairCoefficient m d none none
  let I (d : ℕ) := pairIntegral (adaptiveArcRadius P X d) m (smoothGlobalProfile X) none none
  let F := fullGlobalPair X m none none
  have hT : 0 < T := Real.rpow_pos_of_pos hx _
  have hTP : ⌊T⌋₊ ≤ P := by
    have hle : (⌊T⌋₊ : ℝ) ≤ P := (Nat.floor_le hT.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4/25 : ℝ) ≤ 1/5)).trans hP)
    exact_mod_cast hle
  have hlow : (Icc 1 P).filter (fun d : ℕ => (d : ℝ) ≤ T) = U := by
    ext d
    simp only [U,mem_filter,mem_Icc,← Nat.le_floor_iff hT.le]
    omega
  have hsum : model X P m = (∑ d ∈ U, coeff d*I d) + ∑ d ∈ V, coeff d*I d := by
    simpa only [model,V,coeff,I,hlow,not_le] using
      (sum_filter_add_sum_filter_not (s := Icc 1 P) (fun d : ℕ => (d : ℝ) ≤ T) (fun d => coeff d*I d)).symm
  have hU : ∑ d ∈ U, ‖coeff d‖ ≤ M*(X : ℝ)^η := by
    have h := htail hm hmX (1/2) (by norm_num) U
    rw [filter_eq_self.mpr (fun d hd => by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      linarith only [h1])] at h
    exact h.trans_eq (by dsimp [M]; ring)
  have hV : ∑ d ∈ V, ‖coeff d‖ ≤ A*(X : ℝ)^η*(X : ℝ)^(-(1/25 : ℝ)) := by
    have h := htail hm hmX T hT (Icc 1 P)
    simpa only [T,← Real.rpow_mul hx.le,show (4/25 : ℝ)*(-(1/4)) = -(1/25) by norm_num] using h
  have hI (d : ℕ) : ‖I d‖ ≤ X := by
    simpa only [I,hmass,mul_one] using norm_smooth_pairIntegral_le (m := m) hX hpole hpole (adaptiveArcRadius P X d)
  have hdiff (d : ℕ) (hd : d ∈ U) : ‖I d-F‖ ≤ 4*C*(X : ℝ)^(24/25 : ℝ) := by
    have hd0 := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hdT : (d : ℝ) ≤ T := (Nat.le_floor_iff hT.le).mp (mem_Icc.mp hd).2
    let R := adaptiveArcRadius P X d
    have hR : 0 < R := by dsimp [R,adaptiveArcRadius]; positivity
    have hs : |(spectralPoint none).im| ≤ Real.pi*((X : ℝ)*R) := by simp [spectralPoint]; positivity
    have hh := harch (X := X) (m := m) hX hR hpole hpole hs hs
    have hfac : (X : ℝ)/((X : ℝ)*R) ≤ 4*(X : ℝ)^(24/25 : ℝ) := by
      rw [show (X : ℝ)*R = (P : ℝ)/(4*d) from mul_adaptiveArcRadius hX hd0, div_div_eq_mul_div]
      apply (div_le_iff₀ hP0).mpr
      calc
        _ ≤ (X : ℝ)*(4*T) := by gcongr
        _ = (4*(X : ℝ)^(24/25 : ℝ))*(X : ℝ)^(1/5 : ℝ) := by
          have hid : T*(X : ℝ) = (X : ℝ)^(24/25 : ℝ)*(X : ℝ)^(1/5 : ℝ) := by
            rw [← Real.rpow_add_one hx.ne',← Real.rpow_add hx]; norm_num [T]
          linarith only [hid]
        _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
    rw [norm_sub_rev]
    exact (show ‖F-I d‖ ≤ C*((X : ℝ)/((X : ℝ)*R)) by simpa only [F,I,R,hmass,mul_one] using hh).trans
      ((mul_le_mul_of_nonneg_left hfac hC).trans_eq (by ring))
  have hsmall : ‖∑ d ∈ U, coeff d*(I d-F)‖ ≤ (M*(4*C))*(X : ℝ)^(24/25+η : ℝ) := calc
    _ ≤ ∑ d ∈ U, ‖coeff d‖*(4*C*(X : ℝ)^(24/25 : ℝ)) :=
      (norm_sum_le _ _).trans (sum_le_sum fun d hd => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hdiff d hd) (norm_nonneg _))
    _ ≤ (M*(X : ℝ)^η)*(4*C*(X : ℝ)^(24/25 : ℝ)) := by rw [← sum_mul]; gcongr
    _ = _ := by rw [Real.rpow_add hx]; ring
  have hlarge : ‖∑ d ∈ V, coeff d*I d‖ ≤ A*(X : ℝ)^(24/25+η : ℝ) := calc
    _ ≤ ∑ d ∈ V, ‖coeff d‖*(X : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum fun d _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hI d) (norm_nonneg _))
    _ ≤ (A*(X : ℝ)^η*(X : ℝ)^(-(1/25 : ℝ)))*(X : ℝ) := by rw [← sum_mul]; gcongr
    _ = _ := by
      have heq : (X : ℝ)^(-(1/25 : ℝ))*(X : ℝ) = (X : ℝ)^(24/25 : ℝ) := by
        rw [← Real.rpow_add_one hx.ne']; norm_num
      rw [mul_assoc,heq,Real.rpow_add hx]; ring
  have hsplit : model X P m-core X m = (∑ d ∈ U, coeff d*(I d-F)) + ∑ d ∈ V, coeff d*I d := by
    rw [hsum]; simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
    change _ + _ - (∑ d ∈ U, coeff d)*F = _
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hsmall hlarge).trans_eq (by ring))

/-- The principal component of the added arcs is o(X), uniformly in every
positive target up to 4X. This estimates the pole model of the signed expansion. -/
theorem middle_bound (cut : GoldbachMajorCutoff) {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 4*X → ‖middle cut X m‖ ≤ K*(X : ℝ)^(24/25+η : ℝ) := by
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨D,hD,h⟩ := norm_sub_core hη
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^200 : ℕ)] with X hX m hm hmX
  have hx : 1 ≤ X := (by norm_num : 1 ≤ 2^(200 : ℕ)).trans hX
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hpow : (X : ℝ)^(1/5 : ℝ) ≤ ((4*X : ℕ) : ℝ)^(1/5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show X ≤ 4*X by omega)) (by norm_num)
  have hN := hpow.trans (chosen_cutoff_bounds (X := X) (by omega)).2.1
  have hn1 : 1 ≤ ((4*X : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hW : (X : ℝ)^(1/5 : ℝ) ≤ WideArcs.denominatorCutoff X :=
    hpow.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5 : ℝ) ≤ 2/5)).trans (Nat.le_ceil _))
  have hw := h hx hm hmX hW
  have hn := h hx hm hmX hN
  calc
    ‖middle cut X m‖ ≤ ‖model X (WideArcs.denominatorCutoff X) m - core X m‖ +
        ‖core X m-model X (cutoff X) m‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D*(X : ℝ)^(24/25+η : ℝ) + D*(X : ℝ)^(24/25+η : ℝ) := by rw [norm_sub_rev (core X m)]; exact add_le_add hw hn
    _ = _ := by ring

/-- Uniformly over the targets in a window, the pole contribution of its
middle arcs is smaller than any prescribed positive multiple of the scale. -/
theorem middle_small (cut : GoldbachMajorCutoff) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 4*X → ‖middle cut X m‖ ≤ ε*(X : ℝ) := by
  obtain ⟨K,_,h⟩ := middle_bound cut (by norm_num : (0 : ℝ) < 1/100)
  have hs := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^(24/25+1/100 : ℝ))
    (by norm_num : (24/25+1/100 : ℝ) < 1) (Eventually.of_forall fun _ => le_rfl) ε hε
  filter_upwards [h,hs] with X hb hsmall m hm hmX
  exact (hb m hm hmX).trans (by simpa only [Real.rpow_one] using hsmall)

/-- Every residual point left by the wider polynomial-band theorem still has
a linear negative contribution after removing the principal model. -/
theorem residual_after_subtraction (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ m ∈ WideArcs.residual cut L H c ((X : ℝ)^(0 : ℝ)) X,
      (WideArcs.commonModulus cut L H X m : ℝ) ≤ (X : ℝ)^(81/400 : ℝ) ∧
        (WideArcs.coefficient (WideArcs.middle cut X) X m-middle cut X m).re < -(c/2*(X : ℝ)) := by
  let _ : GoldbachMajorCutoff := cut
  filter_upwards [middle_small cut (c/2) (half_pos hc),eventually_ge_atTop (1 : ℕ)] with X hb hX m hm
  obtain ⟨ht,hcases⟩ := mem_filter.mp hm
  have hw := (mem_filter.mp ht).1
  have hw' := GoldbachCenterWindows.mem_centralWindow.mp hw
  have hm0 : 0 < m := by omega
  have hmX := (mem_Icc.mp (mem_filter.mp hw).1).2
  have hpow := Real.one_le_rpow (by exact_mod_cast hX : (1 : ℝ) ≤ X) (by norm_num : (0 : ℝ) ≤ 81/400)
  rcases hcases with ⟨hlo,hhi⟩ | ⟨hq,hdef⟩
  · rw [Real.rpow_zero] at hhi; exact False.elim ((hpow.trans_lt hlo).not_ge hhi)
  · refine ⟨hq,?_⟩
    have hp := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hb m hm0 hmX))).1
    rw [Complex.sub_re]
    linarith only [hdef,hp]

/-- For the full task it suffices to estimate the signed difference from the
principal model on the small-modulus exceptions. The original gap tests apply. -/
theorem target_after_principal_subtraction :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ), 0 < H ∧ ∀ γ : ℝ, 0 ≤ γ → γ < 2/5 →
      (∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, -(η*(X : ℝ)*Real.sqrt X) ≤
        (∑ m ∈ WideArcs.smallPart cut L H X,
          (WideArcs.coefficient (WideArcs.middle cut X) X m-middle cut X m)).re) →
      (∀ᶠ X : ℕ in atTop, ((Gaps.popular (WideArcs.smallPart cut L H X) ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, (X : ℝ)^(81/400 : ℝ) < q →
        ((Gaps.popular (WideArcs.modulusFiber cut L H X q) (δ*q)).card : ℝ) ≤ δ*q) → Target := by
  obtain ⟨cut,L,H,hH,h⟩ := WideArcs.target_of_perturbed_middle_and_fiber_gaps
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut,L,H,hH,?_⟩
  intro γ hγ hγ' hband hsmall hlarge
  apply h γ hγ hγ' (middle cut) _ hband hsmall hlarge
  intro η hη
  filter_upwards [middle_small cut η hη,eventually_ge_atTop (1 : ℕ)] with X hb hX m hm
  have hw := (mem_filter.mp (mem_filter.mp (show m ∈ WideArcs.smallPart cut L H X from hm)).1).1
  have hw' := GoldbachCenterWindows.mem_centralWindow.mp hw
  exact hb m (by omega) (mem_Icc.mp (mem_filter.mp hw).1).2

noncomputable def signedBand (cut : GoldbachMajorCutoff) (L : ℝ) (H X W : ℕ) (P : Polynomial ℤ) : ℝ :=
  (∑ m ∈ (WideArcs.smallPart cut L H X).filter (PolynomialBands.NearValue P W),
    (WideArcs.coefficient (WideArcs.middle cut X) X m-middle cut X m)).re

private theorem dense_small_band_deficit :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ (d : ℕ) (b J : ℝ), 0 ≤ b → b < 1/5 → 0 ≤ J → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        ∀ (W : ℕ) (P : Polynomial ℤ), (W : ℝ) ≤ J*(X : ℝ)^b → 2 ≤ P.natDegree → P.natDegree ≤ d →
        let S := (WideArcs.smallPart cut L H X).filter (PolynomialBands.NearValue P W)
        ε*Real.sqrt X ≤ (S.card : ℝ) → signedBand cut L H X W P ≤ -(c*(X : ℝ)*S.card) := by
  obtain ⟨cut,L,H,c,hH,hc,hfloor⟩ := digital_actual_major_floor_explicit
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut,L,H,c/2,hH,half_pos hc,?_⟩
  intro d b J hb hb' hJ ε hε
  let γ := (2*b+(2/5 : ℝ))/2
  have hbγ : 2*b < γ := by dsimp [γ]; linarith only [hb']
  have hγ : 0 ≤ γ := by linarith only [hb,hbγ]
  have hγ' : γ < 2/5 := by dsimp [γ]; linarith only [hb']
  obtain ⟨a,K,ha,_,hh⟩ := WideArcs.few_gaps_and_floor (show 0 < c/4 by positivity) hγ hγ'
  have hs := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^a) ha
    (Eventually.of_forall fun _ => le_rfl) (ε/2) (half_pos hε)
  filter_upwards [hfloor,hh,hs,PolynomialBands.band_gap_dispersion d hb (by linarith only [hb']) hbγ J hJ,
    middle_small cut (c/4) (by positivity),eventually_ge_atTop (2^200 : ℕ)]
    with X hf hbound hsmall hg herr hX W P hW hp hpd S hsize
  have hx0 : 0 < X := (by positivity : 0 < (2^200 : ℕ)).trans_le hX
  have hx : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hx0)
  have hsub : S ⊆ WideArcs.smallPart cut L H X := filter_subset _ _
  have htask (m : ℕ) (hm : m ∈ S) : m ∈ WideArcs.centralTask X := (mem_filter.mp (hsub hm)).1
  have hw (m : ℕ) (hm : m ∈ S) := (mem_filter.mp (htask m hm)).1
  have hB (m : ℕ) (hm : m ∈ S) : m ≤ 4*X := (mem_Icc.mp (mem_filter.mp (hw m hm)).1).2
  have hbad (m : ℕ) (hm : m ∈ S) : ordinaryException m := (mem_filter.mp (htask m hm)).2.2
  have hgap := hg P W S hp hpd hW hB (fun _ hn => (mem_filter.mp hn).2)
  have hwide : (∑ m ∈ S, WideArcs.coefficient (WideArcs.arcs X) X m).re ≤ c/4*(X : ℝ)*S.card := by
    apply (Complex.re_le_norm _).trans
    by_contra! hlarge
    have hcount := hbound S S Subset.rfl hbad hlarge.le hgap
    rw [← Real.sqrt_eq_rpow] at hsmall
    have hstrict : ε/2*Real.sqrt X < ε*Real.sqrt X := mul_lt_mul_of_pos_right (half_lt_self hε) hx
    exact hstrict.not_ge (hsize.trans (hcount.trans hsmall))
  have hmajor : c*(X : ℝ)*S.card ≤ (∑ m ∈ S, majorCoefficient X m).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _m ∈ S, c*(X : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum (fun m hm => hf m (hw m hm) (hbad m hm).1 (mem_filter.mp (hsub hm)).2)
  have herror : ‖∑ m ∈ S, middle cut X m‖ ≤ c/4*(X : ℝ)*S.card := calc
    _ ≤ ∑ m ∈ S, ‖middle cut X m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ S, c/4*(X : ℝ) := sum_le_sum fun m hm => by
      have hw' := (GoldbachCenterWindows.mem_centralWindow.mp (hw m hm)).1
      exact herr m (by omega) (hB m hm)
    _ = _ := by simp [nsmul_eq_mul]; ring
  have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans herror)).1
  simp_rw [WideArcs.coefficient_split (cut := cut) (show 2^200 ≤ 4*X by omega)] at hwide
  rw [sum_add_distrib,Complex.add_re] at hwide
  change (∑ m ∈ S, (WideArcs.coefficient (WideArcs.middle cut X) X m-middle cut X m)).re ≤ _
  rw [sum_sub_distrib,Complex.sub_re]
  linarith only [hwide,hmajor,hreal]

/-- A square-root-sized population in a wide polynomial band on the receipt
block forces a negative prime-minus-principal sum on one of its three specified
windows. No independent sparsity or gap assumption is required in this range. -/
theorem dyadic_band_signed_obstruction :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ (d : ℕ) (b J : ℝ), 0 ≤ b → b < 1/5 → 0 ≤ J → ∀ ε : ℝ, 0 < ε → ∀ᶠ Z : ℕ in atTop,
        ∀ (W : ℕ) (P : Polynomial ℤ), (W : ℝ) ≤ J*(Z : ℝ)^b → 2 ≤ P.natDegree → P.natDegree ≤ d →
        ε*Real.sqrt Z ≤ (countPart Z (PolynomialBands.NearValue P W) : ℝ) →
        ∃ x ∈ ({Z/3,4*Z/9,16*Z/27} : Finset ℕ),
          signedBand cut L H x W P ≤ -(c*ε*(x : ℝ)*Real.sqrt x) := by
  obtain ⟨cut,L,H,c,hH,hc,hneg⟩ := dense_small_band_deficit
  let _ : GoldbachMajorCutoff := cut
  refine ⟨cut,L,H,c/6,hH,by positivity,?_⟩
  intro d b J hb hb' hJ ε hε
  let J' := J*(4 : ℝ)^b
  have hJ' : 0 ≤ J' := by dsimp [J']; positivity
  have hε' : 0 < ε/6 := by positivity
  obtain ⟨u,K,_,hu,_,hprog⟩ := PolynomialBands.high_modulus_band cut L hH d hb
    (by linarith only [hb'] : b < 81/400) (by linarith only [hb']) (by norm_num) J' hJ'
  have hsmall := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^u) hu
    (Eventually.of_forall fun _ => le_rfl) (ε/6) hε'
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hneg d b J' hb hb' hJ' (ε/6) hε').and (hprog.and hsmall))
  refine eventually_atTop.2 ⟨max 100 (3*N+1),?_⟩
  intro Z hZ W P hW hp hpd hcount
  let S := (regionFinset Z).filter (PolynomialBands.NearValue P W)
  let T (x : ℕ) := (WideArcs.centralTask x).filter (PolynomialBands.NearValue P W)
  have hcov : S ⊆ T (Z/3) ∪ T (4*Z/9) ∪ T (16*Z/27) := by
    intro n hn
    obtain ⟨hr,hp⟩ := mem_filter.mp (show n ∈ S from hn)
    have hw := GoldbachCenterWindows.centralWindows_cover Z (le_of_max_le_left hZ) (region_in_dyadic Z hr)
    obtain ⟨_,hbad,hthree⟩ := mem_filter.mp hr
    have ht : inTaskResidues n ∧ ordinaryException n := ⟨⟨hbad.1,hthree⟩,ordinary_of_region hr⟩
    simpa only [T,WideArcs.centralTask,mem_union,mem_filter,ht,hp,and_true] using hw
  obtain ⟨x,hwin,hNx,hxZ,hsize⟩ := dense_cover_window hZ S T hcov
  have hZx : Z ≤ 4*x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hwin
    rcases hwin with rfl | rfl | rfl <;> omega
  have hW' : (W : ℝ) ≤ J'*(x : ℝ)^b := calc
    _ ≤ J*(Z : ℝ)^b := hW
    _ ≤ J*(4*(x : ℝ))^b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hZx) hb) hJ
    _ = _ := by dsimp [J']; rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg x)]; ring
  obtain ⟨hcore,hlarge,hsm⟩ := hN x hNx
  let A := (WideArcs.smallPart cut L H x).filter (PolynomialBands.NearValue P W)
  let V := (range (4*x+1)).filter (fun n => PolynomialBands.NearValue P W n ∧ (x : ℝ)^(81/400 : ℝ) <
    (WideArcs.commonModulus cut L H x n : ℝ))
  have hT : T x ⊆ A ∪ V := by
    intro n hn
    obtain ⟨ht,hp⟩ := mem_filter.mp hn
    rcases le_or_gt (WideArcs.commonModulus cut L H x n : ℝ) ((x : ℝ)^(81/400 : ℝ)) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,h⟩,hp⟩)
    · have hlim := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h⟩)
  have htcard : ((T x).card : ℝ) ≤ (A.card : ℝ)+V.card := by exact_mod_cast (card_le_card hT).trans (card_union_le _ _)
  have hv : (V.card : ℝ) ≤ ε/6*Real.sqrt x := (hlarge W P hW' hp hpd).trans (by rwa [← Real.sqrt_eq_rpow] at hsm)
  have hs : (S.card : ℝ) ≤ 3*((T x).card : ℝ) := by exact_mod_cast hsize
  have hxs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hxZ : (x : ℝ) ≤ Z)) hε.le
  change ε*Real.sqrt Z ≤ (S.card : ℝ) at hcount
  have hAc : ε/6*Real.sqrt x ≤ (A.card : ℝ) := by linarith only [hxs,hcount,hs,htcard,hv]
  refine ⟨x,hwin,(hcore W P hW' hp hpd hAc).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hAc (by positivity : 0 ≤ c*(x : ℝ))
  linarith only [hh]

end PrincipalMiddle

namespace WideCharacters

open GoldbachSmoothing GoldbachTwistedMellin GoldbachNarrowMajor GoldbachSmoothWindow
open GoldbachPrincipalSeries GoldbachMajorEnergy GoldbachWeightedMajorResidual
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private noncomputable abbrev weightAt (X k : ℕ) : ℂ := (scaledWeight (X : ℝ) (k : ℝ) : ℂ)

private noncomputable def primeRow {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ k ∈ Ioc X (2*X-1), weightAt X k*((GoldbachGRHWindow.primeLog k*phase (2*Real.pi*β) k)*χ (k : ZMod q))

/-- Pole term minus all zeros in the finite explicit formula on this character. -/
noncomputable def row {q : ℕ} [NeZero q] (X : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  principalFlag χ*weightedTransform X (2*X-1) (2*Real.pi*β) (weightAt X) 1 -
    zeroTermOn X χ (fun _ _ => True) β

abbrev Rows := (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → ℝ → ℂ

/-- Synthesize the local rational window from its character rows. -/
noncomputable def synthesize (F : Rows) (q a : ℕ) (β : ℝ) : ℂ :=
  if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    ∑ χ : DirichletCharacter ℂ q, additiveWeight (a : ZMod q) χ*F q χ β
  else 0

private noncomputable abbrev fullRows (X : ℕ) : Rows := fun _ _ χ => row X χ
noncomputable abbrev amplitude (X : ℕ) := synthesize (fullRows X)

private abbrev localPrime (X q a : ℕ) (β : ℝ) := primeSeries X ((a : ℝ)/q+β)
private abbrev domain (X P q : ℕ) := Set.Icc (-adaptiveArcRadius P X q) (adaptiveArcRadius P X q)
private noncomputable abbrev localPhase (m q a : ℕ) (β : ℝ) := wave (-(m : ℝ)*((a : ℝ)/q+β))

/-- The coefficient on all windows with denominator at most P. The function
F supplies their local amplitude, with beta measured from the window center. -/
noncomputable def windowSum (F : ℕ → ℕ → ℝ → ℂ) (X P m : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    ∫ β in domain X P q, (F q a β)^2 * localPhase m q a β

noncomputable def linearEnergy (F : ℕ → ℕ → ℝ → ℂ) (X P : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    ∫ β in domain X P q, ‖F q a β‖^2

private theorem prime_cont (X q a : ℕ) : Continuous (localPrime X q a) := by
  unfold localPrime primeSeries GoldbachPolynomialMinor205.series wave; fun_prop

private theorem synthesis_cont {F : Rows} (hF : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), Continuous (F q χ))
    (q a : ℕ) : Continuous (synthesize F q a) := by
  change Continuous (fun β => synthesize F q a β)
  by_cases hq : q = 0
  · subst q; simp [synthesize,continuous_const]
  let _ : NeZero q := ⟨hq⟩
  simp only [synthesize,dite_eq_left hq]
  exact continuous_finsetSum _ fun χ _ => (hF q χ).const_mul _

private theorem row_cont {X q : ℕ} [NeZero q] (hX : 2 ≤ X) (χ : DirichletCharacter ℂ q) : Continuous (row X χ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have ht : Continuous (fun β : ℝ => weightedTransform X (2*X-1) (2*Real.pi*β) (weightAt X) 1) := by
    have heq : (fun β : ℝ => weightedTransform X (2*X-1) (2*Real.pi*β) (weightAt X) 1) =
        (fun β : ℝ => GoldbachZeroStrip.weightedTaperTransform X (2*X-1) (fun k => scaledWeight (X : ℝ) k) (2*Real.pi*β) 1) :=
      funext fun β => weightedTransform_eq_weightedTaper hX _ _
    rw [heq]
    exact (GoldbachCorrectionBands.continuous_zero_taper (a := X) (b := 2*X-1) (by omega) (by omega)
      (fun k => scaledWeight (X : ℝ) k) 1).comp (by fun_prop : Continuous (fun β : ℝ => 2*Real.pi*β))
  exact (ht.const_mul _).sub (continuous_zeroTermOn hX χ _)

private theorem localPrime_rows {q X : ℕ} [NeZero q] (hX : 0 < X) (hq : q ≤ X) (a : ℕ) (β : ℝ) :
    localPrime X q a β = ∑ χ : DirichletCharacter ℂ q, additiveWeight (a : ZMod q) χ*primeRow X χ β := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let I := Ioc X (2*X-1)
  let w (k : ℕ) := weightAt X k*(GoldbachGRHWindow.primeLog k*phase (2*Real.pi*β) k)
  have heq : localPrime X q a β = ∑ k ∈ I, w k*ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q)) := by
    rw [localPrime,primeSeries_eq_block hX]
    apply sum_congr rfl
    intro k _
    calc
      _ = weightAt X k*(GoldbachGRHWindow.primeLog k*(phase (2*Real.pi*β) k *
        ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q)))) := by rw [rational_phase]; rfl
      _ = _ := by dsimp [w]; ring
  have hnon : ∑ k ∈ I.filter (fun k : ℕ => ¬IsUnit (k : ZMod q)), w k*ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q)) = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨hi,hu⟩ := mem_filter.mp hk
    have hnot : ¬ k.Prime := by
      intro hp
      apply hu
      exact (ZMod.isUnit_iff_coprime k q).mpr (hp.coprime_iff_not_dvd.mpr fun hd =>
        (mem_Ioc.mp hi).1.not_ge ((Nat.le_of_dvd (NeZero.pos q) hd).trans hq))
    simp [w,GoldbachGRHWindow.primeLog,hnot]
  rw [heq,sum_character_transfer,hnon,add_zero]
  simp only [primeRow,w,I,mul_assoc]

private theorem weight_norm (X k : ℕ) : ‖weightAt X k‖ ≤ 1 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨hl,hu⟩ := weight_range ((k : ℝ)/X)
  simpa only [weightAt,scaledWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl] using hu

private theorem weighted_prime_powers {q X : ℕ} (hX : 1 ≤ X) (χ : DirichletCharacter ℂ q) (β : ℝ) :
    ‖primeRow X χ β - ∑ k ∈ Ioc X (2*X-1), weightAt X k*(twistedCoefficient χ k*phase (2*Real.pi*β) k)‖ ≤
      2*Real.sqrt (2*X : ℕ)*Real.log (2*X : ℕ) := by
  unfold primeRow
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let f (k : ℕ) := if k.Prime then 0 else ArithmeticFunction.vonMangoldt k
  have hmass : ∑ k ∈ range (2*X+1), f k = Chebyshev.psi (2*X : ℕ)-Chebyshev.theta (2*X : ℕ) := by
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,
      ← sum_sub_distrib,Nat.range_succ_eq_Icc_zero]
    apply sum_congr rfl
    intro k _
    by_cases hp : k.Prime <;> simp [f,hp,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Ioc X (2*X-1), f k := by
      apply sum_le_sum
      intro k _
      rw [← mul_sub,norm_mul]
      apply (mul_le_mul_of_nonneg_right (weight_norm X k) (norm_nonneg _)).trans
      rw [one_mul]
      by_cases hk : k.Prime
      · simp [f,GoldbachGRHWindow.primeLog,twistedCoefficient,hk,ArithmeticFunction.vonMangoldt_apply_prime hk,
          mul_comm,mul_left_comm,mul_assoc]
      · simp only [f,GoldbachGRHWindow.primeLog,ite_eq_right hk,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,
          twistedCoefficient,Pi.mul_apply,norm_mul,norm_phase,mul_one,Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
    _ ≤ ∑ k ∈ range (2*X+1), f k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk; exact mem_range.mpr (by have hh := (mem_Ioc.mp hk).2; omega)
      · intro k _ _; dsimp [f]; split_ifs <;> positivity
    _ ≤ _ := by rw [hmass]; exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ 2*X by omega))

private theorem detuning {X P q : ℕ} (hX : 0 < X) (hq : 1 ≤ q) {β : ℝ} (hβ : β ∈ domain X P q) :
    4*(X : ℝ)*|2*Real.pi*β| ≤ 8*((P : ℝ)/q) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hβ' := abs_le.mpr hβ
  have hβx : |β| * (4*(X : ℝ)) ≤ (P : ℝ)/q := by
    change |β| ≤ (P : ℝ)/((q : ℝ)*((4*X : ℕ) : ℝ)) at hβ'
    push_cast at hβ'
    apply (le_div_iff₀ hq0).mpr
    have h := (le_div_iff₀ (by positivity : 0 < (q : ℝ)*(4*(X : ℝ)))).mp hβ'
    linarith only [h]
  rw [mul_comm (4*(X : ℝ)),abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2*Real.pi),mul_assoc]
  exact mul_le_mul (by linarith only [Real.pi_lt_four]) hβx (by positivity) (by norm_num)

private theorem angles {X P q : ℕ} (hX : 0 < X) (hq : 1 ≤ q) (hqP : q ≤ P) (hPX : 2*P ≤ X)
    {β : ℝ} (hβ : β ∈ domain X P q) : |2*Real.pi*β| ≤ 1 ∧
      Real.sqrt (1+4*|2*Real.pi*β| * (X : ℝ)) ≤ 3*Real.sqrt ((P : ℝ)/q) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans_le hqr
  have hratio : 1 ≤ (P : ℝ)/q := (one_le_div hq0).mpr (by exact_mod_cast hqP)
  have hrad := detuning hX hq hβ
  have hp : 2*(P : ℝ) ≤ X := by exact_mod_cast hPX
  have hpl : (P : ℝ)/q ≤ P := div_le_self (Nat.cast_nonneg P) hqr
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_right (a := 4*(X : ℝ)) _ (by positivity)
    linarith only [hrad,hpl,hp]
  · have hinside : 1+4*|2*Real.pi*β| * (X : ℝ) ≤ 9*((P : ℝ)/q) := by linarith only [hrad,hratio]
    exact (Real.sqrt_le_sqrt hinside).trans_eq (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ)≤9)]; norm_num)

set_option maxHeartbeats 650000 in
/-- At denominator q the remainder contains sqrt(P/q), not sqrt(P). -/
private theorem row_bound {η : ℝ} (hη : 0 < η) : ∃ A : ℝ, 0 < A ∧ ∀ {X P q : ℕ} [NeZero q],
    2 ≤ X → q ≤ P → 2*P ≤ X → ∀ χ : DirichletCharacter ℂ q, ∀ β ∈ domain X P q,
    ‖primeRow X χ β-row X χ β‖ ≤ A*(X : ℝ)^(1/2+η : ℝ)*Real.sqrt ((P : ℝ)/q) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let d := min (η/4) (1/8 : ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨C,hC,hex⟩ := weighted_explicit_formula hd (min_le_right _ _)
  obtain ⟨V,hV,hvar⟩ := DigitalSlicesMinor.variation_uniform
  obtain ⟨K,hK,hlog⟩ := quartic_log_scale (by positivity : 0 < η/2)
  refine ⟨(4+1200*V*C)*K,by positivity,?_⟩
  intro X P q inst hX hqP hPX χ β hβ
  have hX1 : 1 ≤ X := by omega
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx := zero_lt_one.trans_le hx1
  let x : ℝ := X
  let L := logScale x
  let R := Real.sqrt ((P : ℝ)/q)
  have hqr : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hR : 1 ≤ R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((one_le_div hqr).mpr (by exact_mod_cast hqP))
  have hL : 1 ≤ L := logScale_one hx1
  have hL0 := zero_le_one.trans hL
  have hR0 := zero_le_one.trans hR
  have hqX : (q : ℝ) ≤ X := by exact_mod_cast (show q ≤ X by omega)
  obtain ⟨hlq,hlh⟩ := log_window_scale (q := q) hx1 le_rfl hqX
  have hlogq : 0 ≤ logBudget q (X : ℝ) := by
    unfold logBudget logHeight
    have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    exact add_nonneg zero_le_one (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [abs_nonneg (heightCut (X : ℝ))])))
  obtain ⟨hangle,hdetune⟩ := angles (by omega : 0 < X) (NeZero.pos q) hqP hPX hβ
  have hfac : 1+Real.sqrt (1+4*|2*Real.pi*β| * (X : ℝ))+Real.log (heightCut (X : ℝ)) ≤ 12*L*R := by
    have h₁ : 1 ≤ L*R := one_le_mul_of_one_le_of_one_le hL hR
    have h₂ : R ≤ L*R := le_mul_of_one_le_left hR0 hL
    have h₃ : L ≤ L*R := le_mul_of_one_le_right hL0 hR
    linarith only [h₁,h₂,h₃,hdetune,hlh]
  have ht := hex q χ X (2*X-1) (X : ℝ) (2*Real.pi*β) (weightAt X) hx1 le_rfl (by omega)
    (by exact_mod_cast (show 2*X-1+1 ≤ 2*X by omega)) hangle
  let main := fun k : ℕ => weightAt X k*(twistedCoefficient χ k*phase (2*Real.pi*β) k)
  have hzero : ‖(∑ k ∈ Ioc X (2*X-1), main k)-row X χ β‖ ≤
      V*(C*x^(1/2+2*d : ℝ)*(10*L)^2*(12*L*R)) := by
    have hb : 0 ≤ 1+Real.sqrt (1+4*|2*Real.pi*β| * (X : ℝ))+Real.log (heightCut (X : ℝ)) := by
      have hl := Real.log_nonneg (show 1 ≤ heightCut (X : ℝ) from (by linarith : 1 ≤ 1+4*(X : ℝ)).trans (heightCut_ge hx1))
      positivity
    let B := C*x^(1/2+2*d : ℝ)*(logBudget q x)^2
    let G := 1+Real.sqrt (1+4*|2*Real.pi*β| * x)+Real.log (heightCut x)
    have hf : ‖(∑ k ∈ Ioc X (2*X-1), main k)-row X χ β‖ ≤ abelVariation X (2*X-1) (weightAt X)*(B*G) := by
      simpa [row,zeroTermOn,main,weightAt,B,G,x] using ht
    have hCpow : 0 ≤ C*x^(1/2+2*d : ℝ) := by positivity
    have hB : B ≤ C*x^(1/2+2*d : ℝ)*(10*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogq hlq 2) hCpow
    have hB0 : 0 ≤ B := mul_nonneg hCpow (sq_nonneg _)
    exact hf.trans (mul_le_mul (hvar X (by omega)) (mul_le_mul hB hfac hb (mul_nonneg hCpow (sq_nonneg _)))
      (mul_nonneg hB0 hb) hV.le)
  let E := x^(1/2+2*d : ℝ)*L^3*R
  have hxpow : x^(1/2 : ℝ) ≤ x^(1/2+2*d : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hd])
  have hL3 : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have hremove : ‖primeRow X χ β-∑ k ∈ Ioc X (2*X-1), main k‖ ≤ 4*E := by
    apply (weighted_prime_powers hX1 χ β).trans
    have hLlog : Real.log (2*X : ℕ) ≤ L := by change _ ≤ 1+Real.log (2*x); push_cast; dsimp [x]; linarith
    have hs : Real.sqrt (2*X : ℕ) ≤ 2*x^(1/2 : ℝ) := by
      push_cast; rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) (by positivity)
    have hh := mul_le_mul hs (hLlog.trans hL3) (Real.log_natCast_nonneg _) (by positivity)
    have hbig : x^(1/2 : ℝ)*L^3 ≤ E := (mul_le_mul_of_nonneg_right hxpow (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hR)
    linarith only [hh,hbig]
  have hDelta : 2*d ≤ η/2 := by have hh := min_le_left (η/4) (1/8 : ℝ); dsimp [d]; linarith only [hh]
  have hE : E ≤ K*x^(1/2+η : ℝ)*R := calc
    _ ≤ x^(1/2+2*d : ℝ)*(K*x^(η/2))*R := by
      apply mul_le_mul_of_nonneg_right _ hR0
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL (by decide : 3 ≤ 4)).trans (hlog x hx1)) (by positivity)
    _ = K*x^((1/2+2*d : ℝ)+η/2)*R := by rw [Real.rpow_add hx (1/2+2*d) (η/2)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hDelta])) hK.le) hR0
  calc
    _ ≤ ‖primeRow X χ β-∑ k ∈ Ioc X (2*X-1), main k‖ + ‖(∑ k ∈ Ioc X (2*X-1), main k)-row X χ β‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4*E + V*(C*x^(1/2+2*d : ℝ)*(10*L)^2*(12*L*R)) := add_le_add hremove hzero
    _ = (4+1200*V*C)*E := by dsimp [E]; ring
    _ ≤ (4+1200*V*C)*(K*x^(1/2+η : ℝ)*R) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by dsimp [x,R]; ring

private theorem sum_reduced {q : ℕ} [NeZero q] {G : Type*} [AddCommMonoid G] (f : ℕ → G) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a = ∑ u : (ZMod q)ˣ, f (u : ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _; exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h; apply Units.ext; simpa only [ZMod.natCast_zmod_val] using congrArg (fun k : ℕ => (k : ZMod q)) h
  · intro k hk
    obtain ⟨h,hc⟩ := mem_filter.mp hk
    let hu := (ZMod.isUnit_iff_coprime k q).mpr hc
    exact ⟨hu.unit,mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (mem_range.mp h)]⟩
  · intro _ _; rfl

private noncomputable abbrev rowError (F : Rows) (X q a : ℕ) (β : ℝ) := localPrime X q a β-synthesize F q a β

private theorem numerator_energy (F : Rows) {q X : ℕ} [NeZero q] (hx : 0 < X) (hqX : q ≤ X) {B β : ℝ}
    (hb : ∀ χ : DirichletCharacter ℂ q, ‖primeRow X χ β-F q χ β‖ ≤ B) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖rowError F X q a β‖^2 ≤ (q : ℝ)*B^2 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let f (χ : DirichletCharacter ℂ q) := primeRow X χ β-F q χ β
  have hres (u : (ZMod q)ˣ) : rowError F X q (u : ZMod q).val β = ∑ χ, f χ*additiveWeight (u : ZMod q) χ := by
    rw [rowError,localPrime_rows hx hqX,synthesize,dite_eq_left (NeZero.ne q),← sum_sub_distrib,ZMod.natCast_zmod_val]
    exact sum_congr rfl fun χ _ => by dsimp [f]; ring
  rw [sum_reduced (fun a => ‖rowError F X q a β‖^2)]
  simp_rw [hres]
  refine (reduced_fraction_energy_le f).trans ?_
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, ((q : ℝ)/q.totient)*B^2 := by
      apply sum_le_sum
      intro χ _
      have hc : (χ.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      exact mul_le_mul (div_le_div_of_nonneg_right hc hφ.le) (pow_le_pow_left₀ (norm_nonneg _) (hb χ) 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,hcard]; field_simp

private theorem energy_from_rows (F : Rows) {X P : ℕ} (hX : 2 ≤ X) (hPX : 2*P ≤ X) {η C : ℝ}
    (hF : ∀ q a : ℕ, Continuous (synthesize F q a))
    (hrow : ∀ (q : ℕ) [NeZero q], q ≤ P → ∀ χ : DirichletCharacter ℂ q, ∀ β ∈ domain X P q,
      ‖primeRow X χ β-F q χ β‖ ≤ C*(X : ℝ)^(1/2+η : ℝ)*Real.sqrt ((P : ℝ)/q)) :
    linearEnergy (rowError F X) X P ≤ (C^2/2)*(X : ℝ)^(2*η)*(P : ℝ)^2*(1+Real.log P) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let U := C^2*(X : ℝ)^(1+2*η)*(P : ℝ)
  let K := C^2/2*(X : ℝ)^(2*η)*(P : ℝ)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq (q : ℕ) (hq : q ∈ Icc 1 P) :
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in domain X P q, ‖rowError F X q a β‖^2 ≤ K*(q : ℝ)⁻¹ := by
    obtain ⟨hq1,hqP⟩ := mem_Icc.mp hq
    let _ : NeZero q := ⟨(show 0 < q from hq1).ne'⟩
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    let R := adaptiveArcRadius P X q
    have hR : 0 ≤ R := by dsimp [R,adaptiveArcRadius]; positivity
    have hcont (a : ℕ) : Continuous (fun β => ‖rowError F X q a β‖^2) :=
      ((prime_cont X q a).sub (hF q a)).norm.pow 2
    have hf (β : ℝ) (hβ : β ∈ domain X P q) :
        ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖rowError F X q a β‖^2 ≤ U := by
      apply (numerator_energy F (X := X) (by omega) (by omega) (fun χ => hrow q hqP χ β hβ)).trans_eq
      dsimp [U]
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (P : ℝ)/q),← Real.rpow_mul_natCast hx.le,
        show (1/2+η : ℝ)*(2 : ℕ)=1+2*η by push_cast; ring]
      field_simp
    rw [← MeasureTheory.integral_finsetSum _ (fun a _ => (hcont a).integrableOn_Icc)]
    calc
      _ ≤ ∫ _ in domain X P q, U := setIntegral_mono_on (continuous_finsetSum _ (fun a _ => hcont a)).integrableOn_Icc
        continuous_const.integrableOn_Icc measurableSet_Icc hf
      _ = _ := by
        rw [setIntegral_const,Real.volume_real_Icc,sub_neg_eq_add,max_eq_left (by positivity)]
        change (R+R)*U = _
        dsimp [R,adaptiveArcRadius,U,K]; push_cast
        rw [Real.rpow_add hx 1 (2*η),Real.rpow_one]; field_simp; ring
  change (∑ q ∈ Icc 1 P, _) ≤ K*(1+Real.log P)
  calc
    _ ≤ ∑ q ∈ Icc 1 P, K*(q : ℝ)⁻¹ := sum_le_sum hq
    _ = K*GoldbachConductorRegroup.reciprocalSum P := by rw [← mul_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (GoldbachConductorRegroup.reciprocalSum_le P) hK

/-- Denominator-sensitive integration: after summing the reduced numerators,
each window costs a constant times P²/q, up to an arbitrarily small power of X. -/
theorem residual_energy {η : ℝ} (hη : 0 < η) : ∃ A : ℝ, 0 < A ∧ ∀ {X P : ℕ},
    2 ≤ X → 1 ≤ P → 2*P ≤ X → linearEnergy (rowError (fullRows X) X) X P ≤
      A*(X : ℝ)^(2*η)*(P : ℝ)^2*(1+Real.log P) := by
  obtain ⟨C,hC,hrow⟩ := row_bound hη
  refine ⟨C^2/2,by positivity,?_⟩
  intro X P hX _ hPX
  exact energy_from_rows (fullRows X) hX hPX (synthesis_cont (fun _ _ χ => row_cont hX χ))
    (fun _ _ hqP χ β hβ => hrow hX hqP hPX χ β hβ)

private theorem prime_energy {X P : ℕ} (hP : 1 ≤ P) (hsep : 2*P^2 < 4*X) :
    linearEnergy (localPrime X) X P ≤ Real.log 4*((4*X : ℕ) : ℝ)*Real.log (4*X : ℕ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let n := 4*X
  let F (t : ℝ) := ‖primeSeries X t‖^2
  have hc : Continuous F := (DigitalSlicesMinor.primeSeries_continuous X).norm.pow 2
  have hper : Function.Periodic (primeSeries X) 1 := finiteModel_periodic _ _
  have h := integral_torus_major_arcs (n := n) (P := P) hP hsep (Complex.continuous_ofReal.comp hc)
    (f := fun t : ℝ => (F t : ℂ)) (fun t => by dsimp [F]; rw [hper t])
  simp only [integral_complex_ofReal,intervalIntegral.integral_ofReal,← Complex.ofReal_sum] at h
  have hh := Complex.ofReal_injective h
  have hr (q a : ℕ) : (∫ β in (-adaptiveArcRadius P X q)..(adaptiveArcRadius P X q), F (β+(a : ℝ)/q)) =
      ∫ β in domain X P q, ‖localPrime X q a β‖^2 := by
    have hR : 0 ≤ adaptiveArcRadius P X q := by unfold adaptiveArcRadius; positivity
    rw [intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc]
    simp only [F,domain,localPrime,add_comm]
  change (∫ t in GoldbachNarrowMajor.arcs n P ∩ Set.Icc 0 1, F t) =
    ∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ∫ β in (-adaptiveArcRadius P X q)..(adaptiveArcRadius P X q), F (β+(a : ℝ)/q) at hh
  simp_rw [hr] at hh
  change (∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), _) ≤ _
  rw [← hh]
  calc
    _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, F t := setIntegral_mono_set hc.integrableOn_Icc
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall Set.inter_subset_right)
    _ = ∫ t in (0 : ℝ)..1, F t := by rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    _ ≤ _ := DigitalSlicesMinor.primeSeries_l2 X

private theorem actual_windows {X P : ℕ} (hP : 1 ≤ P) (hsep : 2*P^2 < 4*X) (m : ℕ) :
    WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m = windowSum (localPrime X) X P m := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hm : MeasurableSet (GoldbachNarrowMajor.arcs (4*X) P) := GoldbachEstermann.measurable_block_arcs P (4*X)
  rw [WideArcs.coefficient,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator hm,Set.inter_comm]
  have hper : Function.Periodic (integrand X m) 1 := phase_square_periodic (finiteModel_periodic (primeWeight X) (4*X)) m
  rw [integral_torus_major_arcs hP hsep (WideArcs.continuous_integrand X m) hper]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro a _
  have hR : 0 ≤ adaptiveArcRadius P X q := by unfold adaptiveArcRadius; positivity
  rw [intervalIntegral.integral_of_le (by change -adaptiveArcRadius P X q ≤ adaptiveArcRadius P X q; linarith),
    ← integral_Icc_eq_integral_Ioc]
  simp only [GoldbachWeightedException.integrand,localPrime,localPhase,domain,adaptiveArcRadius,add_comm]

private theorem quadratic_comparison (F : Rows) (hF : ∀ q a : ℕ, Continuous (synthesize F q a)) {X P : ℕ} (hP : 1 ≤ P) (hsep : 2*P^2 < 4*X)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m - windowSum (synthesize F) X P m‖ ≤
      δ*linearEnergy (localPrime X) X P + (1+δ⁻¹)*linearEnergy (rowError F X) X P := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hf (q a : ℕ) :
      ‖(∫ β in domain X P q, (localPrime X q a β)^2*localPhase m q a β)-
        ∫ β in domain X P q, (synthesize F q a β)^2*localPhase m q a β‖ ≤
        δ*(∫ β in domain X P q, ‖localPrime X q a β‖^2) + (1+δ⁻¹)*(∫ β in domain X P q, ‖rowError F X q a β‖^2) := by
    have hc : Continuous (localPhase m q a) := by unfold localPhase wave; fun_prop
    have hprime := prime_cont X q a
    have hspec := hF q a
    have h := GoldbachNarrowMajor.major_coefficient_error (volume.restrict (domain X P q))
      (synthesize F q a) (localPrime X q a) (localPhase m q a) hδ
      (fun β => (Complex.norm_exp_ofReal_mul_I _).le)
      (((hspec.pow 2).mul hc).integrableOn_Icc) (((hprime.pow 2).mul hc).integrableOn_Icc)
      ((hprime.norm.pow 2).integrableOn_Icc) (((hspec.sub hprime).norm.pow 2).integrableOn_Icc)
    rw [norm_sub_rev]
    simpa only [rowError,norm_sub_rev (synthesize F q a _) (localPrime X q a _)] using h
  rw [actual_windows hP hsep,windowSum,windowSum,← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Icc 1 P, ‖(∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in domain X P q, (localPrime X q a β)^2*localPhase m q a β)-
        ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in domain X P q,
          (synthesize F q a β)^2*localPhase m q a β‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        (δ*(∫ β in domain X P q, ‖localPrime X q a β‖^2)+(1+δ⁻¹)*(∫ β in domain X P q, ‖rowError F X q a β‖^2)) := by
      apply sum_le_sum
      intro q _
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun a _ => hf q a))
    _ = _ := by simp only [linearEnergy,sum_add_distrib,← mul_sum]

private theorem comparison_of_energy {η A : ℝ} (hη : 0 < η) (hA : 0 < A) : ∃ K : ℝ, 0 < K ∧
    ∀ {X P : ℕ}, 2 ≤ X → 1 ≤ P → 2*P ≤ X → 2*P^2 < 4*X → ∀ (F : Rows),
    (∀ q a : ℕ, Continuous (synthesize F q a)) →
    linearEnergy (rowError F X) X P ≤ A*(X : ℝ)^(η/2)*(P : ℝ)^2*(1+Real.log P) → ∀ m : ℕ,
    ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m-windowSum (synthesize F) X P m‖ ≤
      K*(P : ℝ)*(X : ℝ)^(1/2+η : ℝ) := by
  let u := η/2
  have hu : 0 < u := by dsimp [u]; positivity
  let L := 1+(4 : ℝ)^u/u
  let B := 4*Real.log 4*L
  let C := A*L
  have hL : 0 < L := by dsimp [L]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := mul_pos hA hL
  refine ⟨B+3*C,by positivity,?_⟩
  intro X P hX hP hPX hsep F hF hE m
  let x : ℝ := X
  let s := Real.sqrt x
  let p : ℝ := P
  let δ := p/s
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hp : 0 < p := by dsimp [p]; exact_mod_cast hP
  have hδ : 0 < δ := div_pos hp hs
  have hss : s^2=x := Real.sq_sqrt hx.le
  have hp2 : p ≤ 2*s := by
    have hh : 2*p^2 < 4*x := by dsimp [p,x]; exact_mod_cast hsep
    nlinarith only [hh,hss,hs,hp,sq_nonneg (p-2*s)]
  have hlog : 1+Real.log (4*x) ≤ L*x^u := by
    dsimp [L]; rw [add_mul,one_mul]
    have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ 4*x by positivity) hu
    rw [Real.mul_rpow (by norm_num) hx.le] at h
    exact add_le_add (Real.one_le_rpow hx1 hu.le) (h.trans_eq (by ring))
  have hlog4 : Real.log (4*x) ≤ L*x^u := by linarith only [hlog]
  have hlogP : 1+Real.log p ≤ L*x^u := (add_le_add le_rfl
    (Real.log_le_log hp (by dsimp [p,x]; exact_mod_cast (show P ≤ 4*X by omega)))).trans hlog
  have hprime : linearEnergy (localPrime X) X P ≤ B*x*x^u := calc
    _ ≤ Real.log 4*(4*x)*Real.log (4*x) := by simpa [x] using prime_energy (X := X) hP hsep
    _ ≤ Real.log 4*(4*x)*(L*x^u) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
    _ = _ := by dsimp [B]; ring
  have hlin : linearEnergy (rowError F X) X P ≤ C*x^η*p^2 := calc
    _ ≤ A*x^u*p^2*(1+Real.log p) := hE
    _ ≤ A*x^u*p^2*(L*x^u) := mul_le_mul_of_nonneg_left hlogP (by positivity)
    _ = C*(x^u*x^u)*p^2 := by dsimp [C]; ring
    _ = _ := by rw [← Real.rpow_add hx,show u+u=η by dsimp [u]; ring]
  have hδx : δ*x = p*s := by change p/s*x = _; rw [← hss]; field_simp
  have hδp : (1+δ⁻¹)*p^2 = (p+s)*p := by dsimp [δ]; field_simp
  have h₁ : δ*linearEnergy (localPrime X) X P ≤ B*(p*s)*x^η := calc
    _ ≤ δ*(B*x*x^u) := mul_le_mul_of_nonneg_left hprime hδ.le
    _ = B*(δ*x)*x^u := by ring
    _ ≤ _ := by rw [hδx]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
      (by dsimp [u]; linarith only [hη])) (by positivity)
  have h₂ : (1+δ⁻¹)*linearEnergy (rowError F X) X P ≤ 3*C*(p*s)*x^η := calc
    _ ≤ (1+δ⁻¹)*(C*x^η*p^2) := mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (p+s)*p*(C*x^η) := by rw [← hδp]; ring
    _ ≤ (2*s+s)*p*(C*x^η) := by gcongr
    _ = _ := by ring
  refine (quadratic_comparison F hF hP hsep m hδ).trans ((add_le_add h₁ h₂).trans_eq ?_)
  change _ = (B+3*C)*p*x^(1/2+η : ℝ)
  rw [Real.rpow_add hx (1/2) η,← Real.sqrt_eq_rpow]; dsimp [s]; ring

/-- Uniform approximation of every target coefficient, with the actual denominator
cutoff as a factor. Thus every fixed power cutoff below the square root gives a
sublinear error. No hypothesis on the distribution of Dirichlet zeros is used. -/
theorem window_error {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧ ∀ {X P : ℕ},
    2 ≤ X → 1 ≤ P → 2*P ≤ X → 2*P^2 < 4*X → ∀ m : ℕ,
    ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m-windowSum (amplitude X) X P m‖ ≤
      K*(P : ℝ)*(X : ℝ)^(1/2+η : ℝ) := by
  obtain ⟨A,hA,herr⟩ := residual_energy (by positivity : 0 < η/4)
  obtain ⟨K,hK,h⟩ := comparison_of_energy hη hA
  refine ⟨K,hK,?_⟩
  intro X P hX hP hPX hsep m
  exact h hX hP hPX hsep (fullRows X) (synthesis_cont (fun _ _ χ => row_cont hX χ))
    (by simpa only [show 2*(η/4)=η/2 by ring] using herr hX hP hPX) m

open GoldbachSmoothMellin GoldbachZeroStrip GoldbachCorrectionBands

noncomputable def height (κ : ℝ) (X P q : ℕ) : ℝ := max (8*((P : ℝ)/q)) ((X : ℝ)^κ)

private noncomputable def smooth (X : ℕ) (z : ℂ) (β : ℝ) :=
  smoothTransform X (2*(X : ℝ)) (2*Real.pi*β) (scaledWeight X) z

/-- The zeros retained at denominator q. The height is fixed throughout its window. -/
noncomputable def kept (κ : ℝ) (X P q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Finset ℂ :=
  (exceptionalZeros χ (heightCut (X : ℝ))).filter (fun z => |z.im| < height κ X P q)

abbrev ZeroFamily := (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ

noncomputable def rowOn (Z : ZeroFamily) (X : ℕ) : Rows := fun q _ χ β =>
  principalFlag χ*smooth X 1 β - ∑ z ∈ Z q χ, (analyticOrderNatAt (regularizedL χ) z : ℂ)*smooth X z β

noncomputable abbrev localized (κ : ℝ) (X P : ℕ) : Rows := rowOn (kept κ X P) X

private theorem smooth_cont {X : ℕ} (hX : 0 < X) (z : ℂ) : Continuous (smooth X z) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hx : (0 : ℝ)<X := by exact_mod_cast hX
  have hw : Continuous (scaledWeight (X : ℝ)) := (weight_smooth (n := 1)).continuous.comp (continuous_id.div_const _)
  exact (continuous_mellin_band (Complex.continuous_ofReal.comp hw) hx
    (by linarith : (X : ℝ) ≤ 2*X) z).comp (by fun_prop : Continuous (fun β : ℝ => 2*Real.pi*β))

private theorem rowOn_cont (Z : ZeroFamily) {X : ℕ} (hx : 0 < X) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (rowOn Z X q χ) := ((smooth_cont hx 1).const_mul _).sub
      (continuous_finsetSum _ fun z _ => (smooth_cont hx z).const_mul _)

/-- Stationary ordinates may grow like P/q. Outside that range a smooth transform
has arbitrary power decay. At ordinates above X the exact taper's quadratic decay
is used instead, so approximation errors are not summed over the full height cut. -/
private theorem localization_error {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ K : ℝ, 0 < K ∧
    ∀ {X P q : ℕ} [NeZero q], 32 ≤ X → q ≤ P → 8*P ≤ X →
      ∀ χ : DirichletCharacter ℂ q, ∀ β ∈ domain X P q,
        ‖row X χ β-localized κ X P q χ β‖ ≤ K*(1+Real.log X) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨d,hd⟩ := exists_nat_ge (2/κ)
  have hkd : 2 ≤ κ*(d : ℝ) := by linarith only [(div_le_iff₀ hκ).mp hd]
  obtain ⟨A,hA,hsmooth⟩ := GoldbachSmoothMellinPower.smooth_model_power_bound d
  obtain ⟨D,hD,happrox⟩ := GoldbachCorrectionBands.exact_taper_smooth_bound
  obtain ⟨Q,hQ,hquad⟩ := GoldbachModelTail.exact_taper_quadratic_bound
  obtain ⟨C,hC,hcnt⟩ := GoldbachCorrectionCounts.uniform_exception_counts
  refine ⟨1+2*D+(4*A+4*D+8*Q)*C,by positivity,?_⟩
  intro X P q inst hX hqP hPX χ β hβ
  let x : ℝ := X
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let H := height κ X P q
  have hHX : H ≤ x := max_le (by
    have h := mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg P) hqr) (by norm_num : (0 : ℝ) ≤ 8)
    exact h.trans (by dsimp [x]; exact_mod_cast hPX)) (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hκ1)
  have hH : 1 ≤ H := (Real.one_le_rpow hx1 hκ.le).trans (le_max_right _ _)
  have hstation : 4*x*|2*Real.pi*β| ≤ H := (detuning (by omega) (NeZero.pos q) hβ).trans (le_max_left _ _)
  let Z := exceptionalZeros χ (heightCut x)
  let c (z : ℂ) : ℂ := analyticOrderNatAt (regularizedL χ) z
  let T (z : ℂ) := weightedTransform X (2*X-1) (2*Real.pi*β) (weightAt X) z
  let M (z : ℂ) := smooth X z β
  let B := C*(1+Real.log x)
  have hL : 1 ≤ 1+Real.log x := by linarith only [Real.log_nonneg hx1]
  have hB : 0 ≤ B := mul_nonneg hC.le (zero_le_one.trans hL)
  have hxx : 1 ≤ 2*x := by linarith only [hx1]
  have hz (z : ℂ) (hz : z ∈ Z) : 0 < z.re ∧ z.re ≤ 1 := by
    obtain ⟨hl,_,hzero⟩ := (mem_exceptionalZeros χ (heightCut x) z).mp hz
    exact ⟨by linarith only [hl],le_of_not_gt (fun hr => regularizedL_ne_zero_right χ hr hzero)⟩
  have hpow {z : ℂ} (hz : z.re ≤ 1) : (2*x)^z.re ≤ 2*x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hxx hz
  have hT (z : ℂ) : T z = weightedTaperTransform X (2*X-1) (fun k => scaledWeight x k) (2*Real.pi*β) z :=
    weightedTransform_eq_weightedTaper (by omega) _ _
  have hdiff (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) : ‖T z-M z‖ ≤ 2*D/x := by
    rw [hT]
    exact (happrox X hX _ z hz0).trans ((mul_le_mul_of_nonneg_right (hpow hz1) (by positivity)).trans_eq (by dsimp [x]; field_simp))
  have hmed (z : ℂ) (hz' : z ∈ Z) (ht : H ≤ |z.im|) : ‖M z‖ ≤ 2*A/x := by
    have ht0 : 0 < |z.im| := zero_lt_one.trans_le (hH.trans ht)
    have hden : x^2 ≤ |z.im|^d := calc
      _ ≤ x^(κ*(d : ℝ)) := by simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hx1 hkd
      _ = (x^κ)^d := Real.rpow_mul_natCast hx.le κ d
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans ht) d
    have h := hsmooth hx (hz z hz').1 ht0 (hstation.trans ht)
    refine h.trans ((mul_le_mul (hpow (hz z hz').2) (div_le_div_of_nonneg_left hA (sq_pos_of_pos hx) hden)
      (by positivity) (by positivity)).trans_eq (by field_simp))
  have hfar (z : ℂ) (hz' : z ∈ Z) (ht : x ≤ |z.im|) : ‖T z‖ ≤ (2*Q*x)/|z.im|^2 := by
    rw [hT]
    refine (hquad X hX (hz z hz').1 (hx.trans_le ht) ((hstation.trans hHX).trans ht)).trans ?_
    exact (mul_le_mul_of_nonneg_right (hpow (hz z hz').2) (by positivity)).trans_eq (by ring)
  obtain ⟨hunit,_,hmass⟩ := hcnt X (by omega) q (by omega) χ
  have hheight : x ≤ heightCut x := (by linarith only [hx] : x ≤ 1+4*x).trans (heightCut_ge hx1)
  let medium := Z.filter (fun z => H ≤ |z.im| ∧ |z.im| < x)
  let inner := Z.filter (fun z => |z.im| < x)
  have hsumMass (U : Finset ℂ) (hu : U ⊆ inner) : ∑ z ∈ U, ‖c z‖ ≤ B*(x+1) :=
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)).trans (hmass x hx.le hheight)
  have hsum (U : Finset ℂ) (G : ℂ → ℂ) {V : ℝ} (hV : 0 ≤ V) (hu : U ⊆ inner)
      (hg : ∀ z ∈ U, ‖G z‖ ≤ 2*V/x) : ‖∑ z ∈ U, c z*G z‖ ≤ 4*V*B := calc
    _ ≤ ∑ z ∈ U, ‖c z‖*(2*V/x) := (norm_sum_le _ _).trans (sum_le_sum fun z h => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg z h) (norm_nonneg _))
    _ ≤ (B*(x+1))*(2*V/x) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hsumMass U hu) (by positivity)
    _ ≤ (B*(2*x))*(2*V/x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hx1]) hB) (by positivity)
    _ = _ := by field_simp; ring
  have hm := hsum medium M hA (fun z h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)
    (fun z h => hmed z (mem_filter.mp h).1 (mem_filter.mp h).2.1)
  have hi := hsum inner (fun z => T z-M z) hD Subset.rfl (fun z h =>
    hdiff z (hz z (mem_filter.mp h).1).1.le (hz z (mem_filter.mp h).1).2)
  have hh := weighted_absolute_tail_sup Z Complex.im c T hx1 hB (by positivity : 0 ≤ 2*Q*x)
    (p := 2) (Or.inl rfl) hunit hfar
  have hh' : ‖∑ z ∈ Z.filter (fun z => x ≤ |z.im|), c z*T z‖ ≤ 8*Q*B :=
    hh.trans_eq (by norm_num; field_simp; ring)
  have hpf : ‖principalFlag χ‖ ≤ 1 := by unfold principalFlag; split_ifs <;> simp
  have hmain : ‖principalFlag χ*(T 1-M 1)‖ ≤ 2*D := by
    rw [norm_mul]
    exact (mul_le_mul hpf (hdiff 1 (by norm_num) (by norm_num)) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact div_le_self (by positivity) hx1)
  have hsplit := split_taper_correction Z Complex.im c T M hHX
  let msum := ∑ z ∈ medium, c z*M z
  let isum := ∑ z ∈ inner, c z*(T z-M z)
  let hsum' := ∑ z ∈ Z.filter (fun z => x ≤ |z.im|), c z*T z
  have heq : row X χ β-localized κ X P q χ β = principalFlag χ*(T 1-M 1) - ((msum+isum)+hsum') := by
    simp only [row,zeroTermOn,Finset.filter_true,localized,rowOn,kept]
    change principalFlag χ*T 1 - (∑ z ∈ Z,c z*T z) - (principalFlag χ*M 1 - ∑ z ∈ Z.filter (fun z => |z.im| < H),c z*M z) = _
    rw [hsplit]; dsimp [msum,isum,hsum',medium,inner]; ring
  rw [heq]
  calc
    _ ≤ ‖principalFlag χ*(T 1-M 1)‖ + ((‖msum‖+‖isum‖)+‖hsum'‖) := (norm_sub_le _ _).trans
      (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
    _ ≤ 2*D+((4*A*B+4*D*B)+8*Q*B) := add_le_add hmain (add_le_add (add_le_add hm hi) hh')
    _ ≤ _ := by dsimp [B,x]; nlinarith only [mul_nonneg hD (sub_nonneg.mpr hL),hL]

/-- Nonstationary zeros can be deleted before the numerator average, at an
additional cost logarithmic in the scale in each character row. -/
private theorem localized_row_bound {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X P q : ℕ} [NeZero q], 32 ≤ X → q ≤ P → 8*P ≤ X →
    ∀ χ : DirichletCharacter ℂ q, ∀ β ∈ domain X P q,
      ‖primeRow X χ β-localized κ X P q χ β‖ ≤ C*(X : ℝ)^(1/2+η : ℝ)*Real.sqrt ((P : ℝ)/q) := by
  obtain ⟨A,hA,ha⟩ := row_bound hη
  obtain ⟨D,hD,hd⟩ := localization_error hκ hκ1
  refine ⟨A+3*D,by positivity,?_⟩
  intro X P q inst hX hqP hPX χ β hβ
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let x : ℝ := X
  let R := Real.sqrt ((P : ℝ)/q)
  have hR : 1 ≤ R := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      ((one_le_div (by exact_mod_cast NeZero.pos q : (0 : ℝ)<q)).mpr (by exact_mod_cast hqP))
  have hpow : x^(1/2 : ℝ) ≤ x^(1/2+η : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
  have hx := zero_lt_one.trans_le hx1
  have hl : 1+Real.log x ≤ 3*(x^(1/2+η : ℝ)*R) := by
    have hlog := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1/2)
    have h1 := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1/2)
    have hmul := le_mul_of_one_le_right (Real.rpow_nonneg hx.le (1/2+η)) hR
    linarith only [h1,hlog,hpow,hmul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (row X χ β) _).trans ?_
  calc
    _ ≤ A*x^(1/2+η : ℝ)*R + D*(1+Real.log x) := add_le_add (ha (by omega) hqP (by omega) χ β hβ) (hd hX hqP hPX χ β hβ)
    _ ≤ A*x^(1/2+η : ℝ)*R + D*(3*(x^(1/2+η : ℝ)*R)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hD.le)
    _ = _ := by dsimp [x,R]; ring

/-- Conductor selection for each surviving two-character term. -/
def compatible (q m : ℕ) (χ ψ : DirichletCharacter ℂ q) : Prop :=
  (q/χ.conductor).Coprime χ.conductor ∧ (q/ψ.conductor).Coprime ψ.conductor ∧
    (χ*ψ).conductor ∣ q / q.gcd m

private theorem coprime_of_weight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : additiveWeight 1 χ ≠ 0) : (q/χ.conductor).Coprime χ.conductor := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let θ := χ⁻¹
  let _ : NeZero θ.conductor := ⟨fun h => NeZero.ne q (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp h)⟩
  by_contra hbad
  have hbad' : ¬(q/θ.conductor).Coprime θ.conductor := by simpa only [θ,DirichletCharacter.conductor_inv] using hbad
  have h := Conjectures.Goldbach.TwistedGoldbachSingularSeries.gaussSum_lift_eq_zero_of_not_coprime_quotient
    θ.primitiveCharacter_isPrimitive θ.conductor_dvd_level hbad'
  rw [θ.changeLevel_primitiveCharacter] at h
  apply hn
  rw [additiveWeight_one_eq_gauss]; change gaussSum θ ZMod.stdAddChar/(q.totient : ℂ)=0; rw [h,zero_div]

/-- A nonzero Gauss sum with additive frequency -m forces the product character
to factor through q/gcd(q,m), rather than through the full modulus q. -/
theorem compatible_of_nonzero {q : ℕ} [NeZero q] (m : ℕ) (χ ψ : DirichletCharacter ℂ q)
    (hne : unitPair χ ψ (m : ZMod q) ≠ 0) : compatible q m χ ψ := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  rw [unitPair_eq_gauss] at hne
  obtain ⟨hp,hg⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨hc,hs⟩ := mul_ne_zero_iff.mp hp
  refine ⟨coprime_of_weight χ hc,coprime_of_weight ψ hs,?_⟩
  let g := q.gcd m
  let k := q/g
  have hd : g ∣ q := Nat.gcd_dvd_left q m
  have hmul : q ∣ m*k := by
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right q m
    refine ⟨v,?_⟩
    calc m*k = (g*k)*v := by rw [show m=g*v from hv]; ring
         _ = q*v := by rw [show g*k=q from Nat.mul_div_cancel' hd]
  have hz : (m : ZMod q)*(k : ZMod q) = 0 := by rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hmul
  have hshift : ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift (-(m : ZMod q))).mulShift (k : ZMod q) = 1 := by
    rw [AddChar.mulShift_mulShift,neg_mul,hz,neg_zero,AddChar.mulShift_zero]
  exact (χ*ψ).conductor_dvd_of_mem_conductorSet (factorsThrough_of_gaussSum_ne_zero _ (Nat.div_dvd_of_dvd hd) hshift hg)

/-- At a fixed first character there are at most phi(q/gcd(q,m)) possible
partners. If q divides m this leaves only its inverse. -/
theorem partner_count {q : ℕ} [NeZero q] (m : ℕ) (χ : DirichletCharacter ℂ q) :
    (univ.filter (fun ψ : DirichletCharacter ℂ q => compatible q m χ ψ)).card ≤ (q/q.gcd m).totient := by
  let k := q/q.gcd m
  let D := univ.filter (fun ψ : DirichletCharacter ℂ q => compatible q m χ ψ)
  have hq : 0 < q := NeZero.pos q
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
  let _ : NeZero k := ⟨hk.ne'⟩
  have hd : k ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hF (ψ : ↥D) : (χ*ψ.val).FactorsThrough k := (χ*ψ.val).factorsThrough_conductor.mono _
    (mem_filter.mp ψ.property).2.2.2 hd
  let f (ψ : ↥D) : DirichletCharacter ℂ k := (hF ψ).χ₀
  have hinj : Function.Injective f := by
    intro ψ θ he
    apply Subtype.ext
    exact mul_left_cancel (((hF ψ).eq_changeLevel).trans ((congrArg (DirichletCharacter.changeLevel hd) he).trans (hF θ).eq_changeLevel.symm))
  calc
    _ = Fintype.card (↥D) := (Fintype.card_coe D).symm
    _ ≤ Fintype.card (DirichletCharacter ℂ k) := Fintype.card_le_of_injective f hinj
    _ = _ := by rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ k

/-- The finite expression contains only the selected zeros and compatible
character pairs. The archimedean profiles carry the signs of the explicit formula. -/
noncomputable def fiber (κ : ℝ) (X P m q : ℕ) : ℂ :=
  if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    ∑ χ : DirichletCharacter ℂ q, ∑ ψ ∈ univ.filter (fun ψ => compatible q m χ ψ),
      unitPair χ ψ (m : ZMod q)*pairIntegral (adaptiveArcRadius P X q) m (localized κ X P q) χ ψ
  else 0

noncomputable def spectrum (κ : ℝ) (X P m : ℕ) : ℂ := ∑ q ∈ Icc 1 P, fiber κ X P m q

private theorem windowSum_eq_spectrum {X : ℕ} (hX : 0 < X) (κ : ℝ) (P m : ℕ) :
    windowSum (synthesize (localized κ X P)) X P m = spectrum κ X P m := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  apply sum_congr rfl
  intro q hq
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  let w (a : ℕ) (χ : DirichletCharacter ℂ q) := additiveWeight (a : ZMod q) χ
  let Z := (range q).filter (fun a => a.Coprime q)
  have harith (χ ψ : DirichletCharacter ℂ q) : pairCoefficient Z (fun a : ℕ => (a : ℝ)/q) m w χ ψ =
      unitPair χ ψ (m : ZMod q) := by
    unfold pairCoefficient
    simp_rw [wave_rational_center]
    rw [sum_reduced]
    unfold unitPair
    simp only [w,ZMod.natCast_zmod_val,neg_mul]
  have he := signed_window_expansion Z (univ : Finset (DirichletCharacter ℂ q)) (fun a : ℕ => (a : ℝ)/q) m
    (adaptiveArcRadius P X q) w (localized κ X P q) (fun χ _ => rowOn_cont (kept κ X P) hX q χ)
  simp only [synthesize,fiber,dite_eq_left (NeZero.ne q),domain,localPhase]
  refine he.trans ?_
  simp_rw [harith]
  apply sum_congr rfl
  intro χ _
  symm
  exact sum_filter_of_ne (fun ψ _ h => compatible_of_nonzero m χ ψ (mul_ne_zero_iff.mp h).1)

/-- Uniform approximation by the height-localized character-pair spectrum,
including numerator cancellation, throughout every separated window system. -/
theorem spectrum_error {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X P : ℕ}, 32 ≤ X → 1 ≤ P → 8*P ≤ X → 2*P^2 < 4*X → ∀ m : ℕ,
    ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m-spectrum κ X P m‖ ≤
      K*(P : ℝ)*(X : ℝ)^(1/2+η : ℝ) := by
  obtain ⟨A,hA,hrow⟩ := localized_row_bound hκ hκ1 (by positivity : (0 : ℝ)<η/4)
  obtain ⟨K,hK,h⟩ := comparison_of_energy hη (by positivity : 0 < A^2/2)
  refine ⟨K,hK,?_⟩
  intro X P hX hP hPX hsep m
  let F := localized κ X P
  have hF : ∀ q a : ℕ, Continuous (synthesize F q a) := synthesis_cont (fun q _ χ => rowOn_cont (kept κ X P) (by omega) q χ)
  rw [← windowSum_eq_spectrum (by omega)]
  apply h (by omega) hP (by omega) hsep F hF _ m
  simpa only [show 2*(η/4)=η/2 by ring] using energy_from_rows F (by omega : 2 ≤ X) (by omega : 2*P ≤ X) hF
    (fun q _ hqP χ β hβ => hrow hX hqP hPX χ β hβ)

/-- In a conductor fiber q dividing Hm the number of partners per character
is bounded by phi(H), independently of q. -/
theorem fiber_partner_count {q H : ℕ} [NeZero q] (hH : 0 < H) (m : ℕ) (χ : DirichletCharacter ℂ q)
    (h : q ∣ H*m) : (univ.filter (fun ψ : DirichletCharacter ℂ q => compatible q m χ ψ)).card ≤ H.totient := by
  let g := q.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
  have hq : g*(q/g)=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd : q/g ∣ H*(m/g) := Nat.dvd_of_mul_dvd_mul_left hg (by rw [hq,mul_left_comm g H,hm]; exact h)
  have hk : q/g ∣ H := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right hd
  exact (partner_count m χ).trans (Nat.le_of_dvd (Nat.totient_pos.mpr hH) (Nat.totient_dvd_of_dvd hk))

theorem inverse_only {q m : ℕ} [NeZero q] (hm : q ∣ m) (χ ψ : DirichletCharacter ℂ q)
    (h : unitPair χ ψ (m : ZMod q) ≠ 0) : ψ = χ⁻¹ := by
  have hd := (compatible_of_nonzero m χ ψ h).2.2
  rw [Nat.gcd_eq_left hm,Nat.div_self (NeZero.pos q)] at hd
  have hp := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ*ψ)).mpr (Nat.dvd_one.mp hd)
  exact (mul_left_cancel (a := χ) (hp.trans (mul_inv_cancel χ).symm))

/-- A spectral term uses the smooth density at the pole or at an actual retained zero. -/
private noncomputable def profile (X q : ℕ) [NeZero q] : Mode q → ℝ → ℂ
  | none => smooth X 1
  | some ⟨χ,z⟩ => fun β => -(analyticOrderNatAt (regularizedL χ) z : ℂ)*smooth X z β

private noncomputable def modes (Z : ZeroFamily) (q : ℕ) [NeZero q] : Finset (Mode q) :=
  ((univ : Finset (DirichletCharacter ℂ q)).sigma (Z q)).insertNone

private theorem amplitude_modes {q : ℕ} [NeZero q] (Z : ZeroFamily) (X a : ℕ) (β : ℝ) :
    synthesize (rowOn Z X) q a β = ∑ i ∈ modes Z q,
      additiveWeight (a : ZMod q) (modeCharacter q i)*profile X q i β := by
  rw [synthesize,dite_eq_left (NeZero.ne q),modes,sum_insertNone,sum_sigma]
  simp only [rowOn,mul_sub,sum_sub_distrib,mul_sum,profile,modeCharacter,principalFlag]
  simp_rw [ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro χ _
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun z _ => by ring

private noncomputable def active (Z : ZeroFamily) (q m : ℕ) [NeZero q] : Finset (Mode q × Mode q) :=
  ((modes Z q) ×ˢ (modes Z q)).filter (fun z => compatible q m (modeCharacter q z.1) (modeCharacter q z.2))

/-- All terms contain at least one zero; the double pole is removed exactly,
not estimated by taking absolute values in the character expansion. -/
noncomputable def nonpoleOn (Z : ZeroFamily) (X P m : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 P, if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    ∑ z ∈ (active Z q m).erase (none,none),
      unitPair (modeCharacter q z.1) (modeCharacter q z.2) (m : ZMod q)*
        pairIntegral (adaptiveArcRadius P X q) m (profile X q) z.1 z.2
  else 0

theorem window_decomposition {X : ℕ} (hX : 0 < X) (Z : ZeroFamily) (P m : ℕ) :
    windowSum (synthesize (rowOn Z X)) X P m = PrincipalMiddle.model X P m + nonpoleOn Z X P m := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  rw [windowSum,PrincipalMiddle.model,nonpoleOn,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  let w (a : ℕ) (i : Mode q) := additiveWeight (a : ZMod q) (modeCharacter q i)
  let I := modes Z q
  let f (z : Mode q × Mode q) := unitPair (modeCharacter q z.1) (modeCharacter q z.2) (m : ZMod q)*
    pairIntegral (adaptiveArcRadius P X q) m (profile X q) z.1 z.2
  let A := active Z q m
  have hc (i : Mode q) : Continuous (profile X q i) := by
    rcases i with _ | ⟨χ,z⟩
    · exact smooth_cont hX 1
    · exact (smooth_cont hX z).const_mul _
  have hcomplete := signed_window_expansion ((range q).filter (fun a => a.Coprime q)) I
    (fun a : ℕ => (a : ℝ)/q) m (adaptiveArcRadius P X q) w (profile X q) (fun i _ => hc i)
  have hwgt : w = rationalWeight q := by funext a i; exact (rationalWeight_eq_additiveWeight a i).symm
  have harith (i j : Mode q) := rational_pair_eq_unitPair (q := q) m i j
  have hA : ∑ z ∈ A, f z = ∑ z ∈ I ×ˢ I, f z := sum_filter_of_ne (fun z _ hn =>
    compatible_of_nonzero m _ _ (mul_ne_zero_iff.mp hn).1)
  have hnone : (none,none) ∈ A := by
    have hi : (none : Mode q) ∈ I := by simp [I,modes]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,hi⟩,?_⟩
    change compatible q m 1 1
    simp [compatible,DirichletCharacter.conductor_one]
  have hpole : f (none,none) = globalPairCoefficient m q none none *
      pairIntegral (adaptiveArcRadius P X q) m (smoothGlobalProfile X) none none := by
    simp only [f,modeCharacter,unitPair_eq_peer_coefficient,globalPairCoefficient,dite_eq_left (NeZero.ne q),
      globalLevel,one_dvd,and_self,ite_true,globalLift,inv_one]
    congr 1
    unfold pairIntegral
    simp only [profile,smoothGlobalProfile,spectralCoefficient,spectralPoint,ite_true,one_mul,smooth]
  simp only [dite_eq_left (NeZero.ne q)]
  simp_rw [amplitude_modes]
  refine hcomplete.trans ?_
  rw [hwgt]; simp_rw [harith]
  change (∑ i ∈ I, ∑ j ∈ I, f (i,j)) = _
  rw [← sum_product,← hA,← add_sum_erase A f hnone,hpole]

noncomputable abbrev nonpole (κ : ℝ) (X P m : ℕ) := nonpoleOn (kept κ X P) X P m

theorem spectrum_decomposition {X : ℕ} (hX : 0 < X) (κ : ℝ) (P m : ℕ) :
    spectrum κ X P m = PrincipalMiddle.model X P m + nonpole κ X P m :=
  (windowSum_eq_spectrum hX κ P m).symm.trans (window_decomposition hX (kept κ X P) P m)

/-- The ceiling and disjointness conditions needed to apply both cutoffs. -/
private theorem geometry (cut : GoldbachMajorCutoff) : ∀ᶠ X : ℕ in atTop,
    let P := WideArcs.denominatorCutoff X
    32 ≤ X ∧ 1 ≤ @cutoff cut X ∧ @cutoff cut X ≤ P ∧ 8*P ≤ X ∧ 2*P^2 < 4*X ∧
      (P : ℝ) ≤ (2*(4 : ℝ)^(2/5 : ℝ))*(X : ℝ)^(2/5 : ℝ) := by
  let _ : GoldbachMajorCutoff := cut
  let C := 2*(4 : ℝ)^(2/5 : ℝ)
  have hQ : ∀ᶠ X : ℕ in atTop, (WideArcs.denominatorCutoff X : ℝ) ≤ C*(X : ℝ)^(2/5 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    let n := 4*X
    have hx : 1 ≤ (n : ℝ) := by dsimp [n]; exact_mod_cast (show 1 ≤ 4*X by omega)
    have hpow := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 2/5)
    calc
      _ ≤ (n : ℝ)^(2/5 : ℝ)+1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) (2/5 : ℝ))).le
      _ ≤ 2*(n : ℝ)^(2/5 : ℝ) := by linarith only [hpow]
      _ = _ := by dsimp [n,C]; push_cast; rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]; ring
  have hsmall := small_of_power_bound (by norm_num : (2/5 : ℝ) < 1/2) hQ 1 zero_lt_one
  filter_upwards [hQ,hsmall,eventually_ge_atTop (2^200 : ℕ)] with X hQR hsmall hX
  let P := WideArcs.denominatorCutoff X
  have hx : 64 ≤ X := (by norm_num : 64 ≤ 2^(200 : ℕ)).trans hX
  obtain ⟨hp,_,hpmax,_,_⟩ := chosen_cutoff_bounds (X := X) (by omega)
  have hn : (1 : ℝ) ≤ ((4*X : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hPQ : cutoff X ≤ P := by exact_mod_cast hpmax.trans ((Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (41/200 : ℝ) ≤ 2/5)).trans (Nat.le_ceil _))
  rw [one_mul,← Real.sqrt_eq_rpow] at hsmall
  have hs : 8 ≤ Real.sqrt (X : ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg X)).mpr (by exact_mod_cast hx)
  have hPX : 8*P ≤ X := by
    have h := mul_le_mul (show (8 : ℝ) ≤ Real.sqrt X from hs) hsmall (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at h
    exact_mod_cast h
  have hsq : P^2 ≤ X := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall 2
    rw [Real.sq_sqrt (Nat.cast_nonneg X)] at h; exact_mod_cast h
  have hsep : 2*P^2 < 4*X := by omega
  exact ⟨by omega,hp,hPQ,hPX,hsep,hQR⟩

/-- Every summand contains a zero, is height-localized, and obeys the target-dependent conductor rule. -/
noncomputable def middleModel (κ : ℝ) (cut : GoldbachMajorCutoff) (X m : ℕ) : ℂ :=
  nonpole κ X (WideArcs.denominatorCutoff X) m - nonpole κ X (@cutoff cut X) m

/-- Uniformly in the target, the genuine middle-arc coefficient after subtraction
of the pole model equals an explicit finite sum up to O(X^(9/10+η)). -/
theorem middle_model_error (cut : GoldbachMajorCutoff) {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ,
      ‖(WideArcs.coefficient (WideArcs.middle cut X) X m-PrincipalMiddle.middle cut X m)-middleModel κ cut X m‖ ≤
        K*(X : ℝ)^(9/10+η : ℝ) := by
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨D,hD,h⟩ := spectrum_error hκ hκ1 hη
  let C := 2*(4 : ℝ)^(2/5 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2*(D*C),by positivity,?_⟩
  filter_upwards [geometry cut,eventually_ge_atTop (2^200 : ℕ)] with X hg hX m
  let P := WideArcs.denominatorCutoff X
  obtain ⟨h32,hp,hpP,hPX,hsep,hpmax⟩ := hg
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hb (Q : ℕ) (hQ : 1 ≤ Q) (hle : Q ≤ P) :
      ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) Q) X m - spectrum κ X Q m‖ ≤ D*C*(X : ℝ)^(9/10+η : ℝ) := by
    have hs := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)).trans_lt hsep
    have hc := h h32 hQ ((Nat.mul_le_mul_left 8 hle).trans hPX) hs m
    have hQr : (Q : ℝ) ≤ C*(X : ℝ)^(2/5 : ℝ) := (by exact_mod_cast hle : (Q : ℝ) ≤ P).trans hpmax
    calc
      _ ≤ D*(Q : ℝ)*(X : ℝ)^(1/2+η : ℝ) := hc
      _ ≤ D*(C*(X : ℝ)^(2/5 : ℝ))*(X : ℝ)^(1/2+η : ℝ) := by gcongr
      _ = _ := by rw [show 9/10+η=(2/5 : ℝ)+(1/2+η) by ring, Real.rpow_add hx (2/5) (1/2+η)]; ring
  have hw := hb P (hp.trans hpP) le_rfl
  have hn := hb (cutoff X) hp hpP
  have hdiff : WideArcs.coefficient (WideArcs.middle cut X) X m =
      WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m -
      WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) (cutoff X)) X m := by
    rw [show WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) (cutoff X)) X m = majorCoefficient X m from
      (major_eq_indicator X m).symm,show GoldbachNarrowMajor.arcs (4*X) P = WideArcs.arcs X by rfl,
      WideArcs.coefficient_split (cut := cut) (by omega)]; ring
  unfold PrincipalMiddle.middle middleModel
  rw [hdiff,show WideArcs.denominatorCutoff X = P by rfl]
  have hid := spectrum_decomposition (X := X) (by omega : 0 < X) κ
  calc
    _ = ‖(WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m-spectrum κ X P m)-
        (WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) (cutoff X)) X m-spectrum κ X (cutoff X) m)‖ := by
      rw [hid,hid]; congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hw hn).trans_eq (by ring))

/-- A one-sided estimate on the explicit finite spectrum, together with the
two gap tests, suffices for the frozen statement. There is no approximation
to assume for the actual prime coefficient in this reduction. -/
theorem target_of_finite_spectrum {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ (cut : GoldbachMajorCutoff) (L : ℝ) (H : ℕ), 0 < H ∧ ∀ γ : ℝ, 0 ≤ γ → γ < 2/5 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, -(ε*(X : ℝ)*Real.sqrt X) ≤
        (∑ m ∈ WideArcs.smallPart cut L H X, middleModel κ cut X m).re) →
      (∀ᶠ X : ℕ in atTop, ((Gaps.popular (WideArcs.smallPart cut L H X) ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, (X : ℝ)^(81/400 : ℝ) < q →
        ((Gaps.popular (WideArcs.modulusFiber cut L H X q) (δ*q)).card : ℝ) ≤ δ*q) → Target := by
  obtain ⟨cut,L,H,hH,h⟩ := WideArcs.target_of_perturbed_middle_and_fiber_gaps
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨K,_,hb⟩ := middle_model_error cut hκ hκ1 (by norm_num : (0 : ℝ)<1/40)
  refine ⟨cut,L,H,hH,?_⟩
  intro γ hγ hγ' hspec hg hf
  let F (X m : ℕ) := WideArcs.coefficient (WideArcs.middle cut X) X m-middleModel κ cut X m
  apply h γ hγ hγ' F _ _ hg hf
  · intro ε hε
    have hsmall := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^(9/10+1/40 : ℝ))
      (by norm_num : (9/10+1/40 : ℝ)<1) (Eventually.of_forall fun _ => le_rfl) (ε/2) (half_pos hε)
    filter_upwards [hb,hsmall,PrincipalMiddle.middle_small cut (ε/2) (half_pos hε),eventually_ge_atTop (1 : ℕ)]
      with X hb hs hp hX m hm
    have hw := (mem_filter.mp (mem_filter.mp (show m ∈ WideArcs.smallPart cut L H X from hm)).1).1
    have hl := (GoldbachCenterWindows.mem_centralWindow.mp hw).1
    have hM := hp m (by omega) (mem_Icc.mp (mem_filter.mp hw).1).2
    rw [Real.rpow_one] at hs
    have he : F X m = ((WideArcs.coefficient (WideArcs.middle cut X) X m-PrincipalMiddle.middle cut X m)-
        middleModel κ cut X m)+PrincipalMiddle.middle cut X m := by dsimp [F]; ring
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add ((hb m).trans hs) hM).trans_eq (by ring))
  · simpa only [F,sub_sub_cancel] using hspec

namespace ConductorStrip

/-- A unit-interval multiplicity bound costs only one harmonic sum after
weighting by the reciprocal ordinate, on both sides of zero. -/
private theorem harmonic_mass (S : Finset ℂ) (c : ℂ → ℂ) (X : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ z ∈ S, |z.im| ≤ (X : ℝ))
    (hunit : ∀ t : ℝ, ∑ z ∈ S.filter (fun z => t ≤ z.im ∧ z.im ≤ t+1), ‖c z‖ ≤ B) :
    ∑ z ∈ S, ‖c z‖^2/(1+|z.im|) ≤ 2*B^2*(1+Real.log (X+1 : ℕ)) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let bin (z : ℂ) : ℕ := ⌊|z.im|⌋₊+1
  let shell (k : ℕ) := S.filter (fun z => bin z=k)
  have hmap (z : ℂ) (hz : z ∈ S) : bin z ∈ Icc 1 (X+1) :=
    mem_Icc.mpr ⟨by dsimp [bin]; omega,Nat.add_le_add_right (Nat.floor_le_of_le (hx z hz)) 1⟩
  have hc (z : ℂ) (hz : z ∈ S) : ‖c z‖ ≤ B :=
    (single_le_sum (s := S.filter (fun w : ℂ => z.im ≤ w.im ∧ w.im ≤ z.im+1))
      (f := fun w => ‖c w‖) (fun _ _ => norm_nonneg _) (mem_filter.mpr ⟨hz,le_rfl,by linarith⟩)).trans (hunit z.im)
  have hbnd {k : ℕ} {z : ℂ} (hz : z ∈ shell k) : (k : ℝ)-1 ≤ |z.im| ∧ |z.im| < k := by
    rw [← (mem_filter.mp hz).2]; dsimp [bin]; push_cast
    exact ⟨by linarith only [Nat.floor_le (abs_nonneg z.im)],Nat.lt_floor_add_one _⟩
  have hmass (k : ℕ) : ∑ z ∈ shell k, ‖c z‖ ≤ 2*B := by
    let pos := (shell k).filter (fun z => 0 ≤ z.im)
    let neg := (shell k).filter (fun z => ¬0 ≤ z.im)
    have hpos : pos ⊆ S.filter (fun z : ℂ => (k : ℝ)-1 ≤ z.im ∧ z.im ≤ ((k : ℝ)-1)+1) := by
      intro z hz; obtain ⟨hs,hz'⟩ := mem_filter.mp hz
      have h := hbnd hs; rw [abs_of_nonneg hz'] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,h.1,by linarith only [h.2]⟩
    have hneg : neg ⊆ S.filter (fun z : ℂ => -(k : ℝ) ≤ z.im ∧ z.im ≤ -(k : ℝ)+1) := by
      intro z hz; obtain ⟨hs,hz'⟩ := mem_filter.mp hz
      have h := hbnd hs; rw [abs_of_neg (lt_of_not_ge hz')] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by linarith only [h.2],by linarith only [h.1]⟩
    have h₁ := (sum_le_sum_of_subset_of_nonneg hpos (fun z _ _ => norm_nonneg (c z))).trans (hunit ((k : ℝ)-1))
    have h₂ := (sum_le_sum_of_subset_of_nonneg hneg (fun z _ _ => norm_nonneg (c z))).trans (hunit (-(k : ℝ)))
    have h := sum_filter_add_sum_filter_not (shell k) (fun z => 0 ≤ z.im) (fun z => ‖c z‖)
    change (∑ z ∈ pos, ‖c z‖)+(∑ z ∈ neg, ‖c z‖) = _ at h
    linarith only [h,h₁,h₂]
  have hlocal (k : ℕ) (hk : k ∈ Icc 1 (X+1)) :
      (∑ z ∈ shell k, ‖c z‖^2/(1+|z.im|)) ≤ 2*B^2*(k : ℝ)⁻¹ := by
    have hk0 : (0 : ℝ)<k := by exact_mod_cast (mem_Icc.mp hk).1
    calc
      _ ≤ ∑ z ∈ shell k, ‖c z‖*(B*(k : ℝ)⁻¹) := by
        apply sum_le_sum
        intro z hz
        rw [div_eq_mul_inv,sq,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul (hc z (mem_filter.mp hz).1) (inv_anti₀ hk0 (by linarith only [(hbnd hz).1])) (by positivity) hB
      _ ≤ (2*B)*(B*(k : ℝ)⁻¹) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hmass k) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ k ∈ Icc 1 (X+1), ∑ z ∈ shell k, ‖c z‖^2/(1+|z.im|) := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ Icc 1 (X+1), 2*B^2*(k : ℝ)⁻¹ := sum_le_sum hlocal
    _ = (2*B^2)*GoldbachConductorRegroup.reciprocalSum (X+1) := by rw [← mul_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (GoldbachConductorRegroup.reciprocalSum_le _) (by positivity)

/-- Use the primitive conductor, not the modulus to which the character is lifted. -/
def significant (δ : ℝ) (X r : ℕ) (z : ℂ) : Prop :=
  (X : ℝ)^(1-δ) < (r : ℝ)^2*(1+|z.im|)*(X : ℝ)^(2*z.re-1)

private noncomputable def discarded (κ δ : ℝ) (X P q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Finset ℂ :=
  (kept κ X P q χ).filter (fun z => ¬significant δ X χ.conductor z)

private noncomputable def low (κ δ : ℝ) (X P : ℕ) : Rows := fun q _ χ β =>
  ∑ z ∈ discarded κ δ X P q χ, (analyticOrderNatAt (regularizedL χ) z : ℂ)*smooth X z β

private theorem low_cont (κ δ : ℝ) {X : ℕ} (hx : 0 < X) (P q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (low κ δ X P q χ) := continuous_finsetSum _ (fun z _ => (smooth_cont hx z).const_mul _)

private theorem turns_to_radians (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, f (2*Real.pi*t)) ≤ ∫ t in Set.Icc (-(2*Real.pi*R)) (2*Real.pi*R), f t := by
  let c := 2*Real.pi
  have hc : 1 ≤ c := by dsimp [c]; linarith only [Real.pi_gt_three]
  have hcp := zero_lt_one.trans_le hc
  have hh : c* -R = -(c*R) := by ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hR),
    intervalIntegral.integral_comp_mul_left f hcp.ne',hh,intervalIntegral.integral_of_le (neg_le_self (mul_nonneg hcp.le hR)),
    ← integral_Icc_eq_integral_Ioc]
  exact mul_le_of_le_one_left (integral_nonneg hf) (inv_le_one_of_one_le₀ hc)

/-- Estimate a discarded row by its Mellin Gram bound and the reciprocal
ordinate mass. All constants are uniform in the (possibly imprimitive) row. -/
private theorem low_row_energy (κ δ : ℝ) (hκ : κ ≤ 1) : ∃ A : ℝ, 0 < A ∧
    ∀ {X P q : ℕ} [NeZero q], 32 ≤ X → q ≤ P → 8*P ≤ X → ∀ χ : DirichletCharacter ℂ q,
    (∫ β in domain X P q, ‖low κ δ X P q χ β‖^2) ≤
      A*(1+Real.log (X+2 : ℕ))^4*(X : ℝ)^(1-δ)/(χ.conductor : ℝ)^2 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨G,hG,hgram⟩ := smooth_mellin_weighted_energy
  obtain ⟨C,hC,hcount⟩ := GoldbachCorrectionCounts.uniform_exception_counts
  refine ⟨1+2*G*C^3,by positivity,?_⟩
  intro X P q inst hX hqP hPX χ
  let x : ℝ := X
  let L := 1+Real.log (X+2 : ℕ)
  let B := C*L
  let r : ℝ := χ.conductor
  have hr : 0 < r := by dsimp [r]; exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg (X+2)]
  have hB : 0 ≤ B := mul_nonneg hC.le hL.le
  let S := discarded κ δ X P q χ
  let Z := exceptionalZeros χ (heightCut x)
  let ord (z : ℂ) : ℂ := analyticOrderNatAt (regularizedL χ) z
  have hdata {z : ℂ} (hz : z ∈ S) : z ∈ Z ∧ |z.im| < height κ X P q ∧ ¬significant δ X χ.conductor z := by
    obtain ⟨hk,hd⟩ := mem_filter.mp hz
    exact ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2,hd⟩
  have hHX : height κ X P q ≤ x := max_le (by
    exact (mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg P) (by exact_mod_cast NeZero.pos q)) (by norm_num : (0 : ℝ) ≤ 8)).trans
      (by dsimp [x]; exact_mod_cast hPX)) (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hκ)
  have hlog : 1+Real.log x ≤ L := add_le_add le_rfl (Real.log_le_log hx (by dsimp [x]; exact_mod_cast (show X ≤ X+2 by omega)))
  obtain ⟨hunit,hrow,_⟩ := hcount X (by omega) q (by omega) χ
  have hcnt : C*(1+Real.log x) ≤ B := mul_le_mul_of_nonneg_left hlog hC.le
  have hsub (p : ℂ → Prop) [DecidablePred p] : S.filter p ⊆ Z.filter p :=
    filter_subset_filter _ (fun _ h => (hdata h).1)
  have hmass := harmonic_mass S ord X hB (fun z hz => (hdata hz).2.1.le.trans hHX) (fun t =>
    ((sum_le_sum_of_subset_of_nonneg (hsub (fun z => t ≤ z.im ∧ z.im ≤ t+1)) (fun z _ _ => norm_nonneg (ord z))).trans (hunit t)).trans hcnt)
  let ZB := x^(1-δ)/r^2
  have hzB : 0 ≤ ZB := by dsimp [ZB]; positivity
  have hsecs : ∑ z ∈ S, ‖ord z‖^2*x^(2*z.re-1) ≤ ZB*(2*B^2*L) := by
    have hp (z : ℂ) (hz : z ∈ S) : x^(2*z.re-1) ≤ ZB/(1+|z.im|) := by
      have hh := le_of_not_gt (hdata hz).2.2
      apply (le_div_iff₀ (by positivity)).mpr
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      exact (show x^(2*z.re-1)*(1+|z.im|)*r^2 = r^2*(1+|z.im|)*x^(2*z.re-1) by ring).le.trans hh
    calc
      _ ≤ ∑ z ∈ S, ZB*(‖ord z‖^2/(1+|z.im|)) := sum_le_sum (fun z hz =>
        (mul_le_mul_of_nonneg_left (hp z hz) (sq_nonneg _)).trans_eq (by ring))
      _ = ZB*(∑ z ∈ S, ‖ord z‖^2/(1+|z.im|)) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.log_le_log (by positivity) (by exact_mod_cast (show X+1 ≤ X+2 by omega)))) (by positivity))) hzB
  let R := adaptiveArcRadius P X q
  let f (b : ℝ) := ‖∑ z ∈ S, ord z*smoothTransform x (2*x) b (scaledWeight x) z‖^2
  have hg : (∫ β in Set.Icc (-(2*Real.pi*R)) (2*Real.pi*R), f β) ≤
      G*B*(∑ z ∈ S, ‖ord z‖^2*x^(2*z.re-1)) := by
    apply hgram S id ord hx1 hB
    · intro z hz; obtain ⟨hl,_,hh⟩ := (mem_exceptionalZeros χ (heightCut x) z).mp (hdata hz).1
      exact ⟨by change 0 ≤ z.re; linarith only [hl],le_of_not_gt (fun hu => regularizedL_ne_zero_right χ hu hh)⟩
    · intro t
      exact (show (((S.filter (fun z => t ≤ -z.im/(2*Real.pi) ∧ -z.im/(2*Real.pi) ≤ t+1)).card : ℝ)) ≤ _ by
        exact_mod_cast card_le_card (hsub (fun z => t ≤ -z.im/(2*Real.pi) ∧ -z.im/(2*Real.pi) ≤ t+1))).trans ((hrow t).trans hcnt)
  have hangle := turns_to_radians f (fun _ => sq_nonneg _) (R := R) (by dsimp [R,adaptiveArcRadius]; positivity)
  calc
    _ ≤ _ := hangle.trans hg
    _ ≤ G*B*(ZB*(2*B^2*L)) := mul_le_mul_of_nonneg_left hsecs (by positivity)
    _ = (2*G*C^3)*L^4*x^(1-δ)/r^2 := by dsimp [B,ZB]; ring
    _ ≤ _ := by
      change _ ≤ (1+2*G*C^3)*L^4*x^(1-δ)/r^2
      gcongr; linarith

noncomputable def selected (κ δ : ℝ) (X P : ℕ) : ZeroFamily := fun q _ χ =>
  (kept κ X P q χ).filter (significant δ X χ.conductor)

/-- Integrate the numerator orthogonality before combining moduli. This retains
the primitive conductor weight of each row rather than replacing it by q. -/
private theorem integrated_rows (F : Rows) (hF : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), Continuous (F q χ))
    {q : ℕ} [NeZero q] (X P : ℕ) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in domain X P q, ‖synthesize F q a β‖^2 ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ)/q.totient*(∫ β in domain X P q, ‖F q χ β‖^2) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hpt (β : ℝ) : ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖synthesize F q a β‖^2 ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ)/q.totient*‖F q χ β‖^2 := by
    rw [sum_reduced (fun a => ‖synthesize F q a β‖^2)]
    simpa only [synthesize,dite_eq_left (NeZero.ne q),ZMod.natCast_zmod_val,mul_comm (additiveWeight _ _)] using
      reduced_fraction_energy_le (fun χ => F q χ β)
  have hc (χ : DirichletCharacter ℂ q) : Continuous (fun β => (χ.conductor : ℝ)/q.totient*‖F q χ β‖^2) :=
    continuous_const.mul ((hF q χ).norm.pow 2)
  have hsc (a : ℕ) : Continuous (fun β => ‖synthesize F q a β‖^2) := (synthesis_cont hF q a).norm.pow 2
  have hi (a : ℕ) : Integrable (fun β => ‖synthesize F q a β‖^2) (volume.restrict (domain X P q)) :=
    (hsc a).integrableOn_Icc (μ := volume) (a := -adaptiveArcRadius P X q) (b := adaptiveArcRadius P X q)
  rw [← MeasureTheory.integral_finsetSum (μ := volume.restrict (domain X P q))
    (f := fun a β => ‖synthesize F q a β‖^2) _ (fun a _ => hi a)]
  calc
    _ ≤ ∫ β in domain X P q, ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ)/q.totient*‖F q χ β‖^2 :=
      setIntegral_mono_on (continuous_finsetSum _ (fun a _ => hsc a)).integrableOn_Icc
        (continuous_finsetSum _ (fun χ _ => hc χ)).integrableOn_Icc measurableSet_Icc (fun β _ => hpt β)
    _ = _ := by rw [MeasureTheory.integral_finsetSum _ (fun χ _ => (hc χ).integrableOn_Icc)]; simp only [integral_const_mul]

private theorem regroup {q : ℕ} [NeZero q] {U : ℝ} (hU : 0 ≤ U) :
    (∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ)/q.totient*(U/(χ.conductor : ℝ)^2)) ≤
      ∑ r ∈ q.divisors, (r : ℝ)/q.totient*(U*(r : ℝ)⁻¹) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  rw [GoldbachConductorRegroup.sum_by_conductor q (fun r _ => (r : ℝ)/q.totient*(U/(r : ℝ)^2))]
  apply sum_le_sum
  intro r hr
  have hr0 := Nat.pos_of_mem_divisors hr
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  let _ : NeZero r := ⟨hr0.ne'⟩
  have hcard : ((univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)).card ≤ r := by
    have hh : Fintype.card (DirichletCharacter ℂ r) = r.totient := by rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
    exact (card_filter_le _ _).trans ((card_univ.trans hh).le.trans (Nat.totient_le _))
  simp only [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (_ : ℝ) ≤ (r : ℝ))
    (by positivity : 0 ≤ (r : ℝ)/q.totient*(U/(r : ℝ)^2))).trans_eq
    (by field_simp)

/-- The entire omitted conductor strip has small energy, including every lift of
a primitive character. Only logarithmic factors enter when the lifts are summed. -/
theorem discarded_energy (κ δ : ℝ) (hκ : κ ≤ 1) : ∃ A : ℝ, 0 < A ∧ ∀ {X P : ℕ},
    32 ≤ X → 1 ≤ P → 8*P ≤ X → linearEnergy (synthesize (low κ δ X P)) X P ≤
      A*(1+Real.log (X+2 : ℕ))^7*(X : ℝ)^(1-δ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨D,hD,h⟩ := low_row_energy κ δ hκ
  refine ⟨4*D,by positivity,?_⟩
  intro X P hX hP hPX
  let L := 1+Real.log (X+2 : ℕ)
  let K := D*L^4*(X : ℝ)^(1-δ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg (X+2)]
  have hsum (q : ℕ) (hq : q ∈ Icc 1 P) :
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in domain X P q, ‖synthesize (low κ δ X P) q a β‖^2 ≤
        ∑ r ∈ q.divisors, (r : ℝ)/q.totient*(K*(r : ℝ)⁻¹) := by
    obtain ⟨hq1,hqP⟩ := mem_Icc.mp hq
    let _ : NeZero q := ⟨(show 0 < q from hq1).ne'⟩
    refine (integrated_rows (low κ δ X P) (fun q _ χ => low_cont κ δ (by omega) P q χ) X P).trans ?_
    exact (sum_le_sum (fun χ _ => mul_le_mul_of_nonneg_left (h hX hqP hPX χ) (by positivity))).trans (regroup hK)
  have hr0 : 0 ≤ GoldbachConductorRegroup.reciprocalSum P := sum_nonneg fun k _ => by positivity
  have hlog : Real.log (P+2 : ℕ) ≤ L := (Real.log_le_log (by positivity) (Nat.cast_le.mpr (show P+2 ≤ X+2 by omega) : ((P+2 : ℕ) : ℝ) ≤ ((X+2 : ℕ) : ℝ))).trans
    (by dsimp [L]; linarith)
  have hr1 : GoldbachConductorRegroup.reciprocalSum P ≤ L := (GoldbachConductorRegroup.reciprocalSum_le P).trans
    (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast (show P ≤ X+2 by omega))))
  calc
    _ ≤ ∑ q ∈ Icc 1 P, ∑ r ∈ q.divisors, (r : ℝ)/q.totient*(K*(r : ℝ)⁻¹) := sum_le_sum hsum
    _ ≤ (4*Real.log (P+2 : ℕ)*GoldbachConductorRegroup.reciprocalSum P)*(∑ r ∈ Icc 1 P, K*(r : ℝ)⁻¹) :=
      GoldbachConductorRegroup.sum_divisor_weight_le _ _ (fun _ => by positivity)
    _ = (4*Real.log (P+2 : ℕ)*GoldbachConductorRegroup.reciprocalSum P)*(K*GoldbachConductorRegroup.reciprocalSum P) := by rw [← mul_sum]; rfl
    _ ≤ (4*L*L)*(K*L) := by gcongr
    _ = _ := by dsimp [K,L]; ring

private theorem energy_add (F G : ℕ → ℕ → ℝ → ℂ) (X P : ℕ)
    (hF : ∀ q a, Continuous (F q a)) (hG : ∀ q a, Continuous (G q a)) :
    linearEnergy (fun q a β => F q a β-G q a β) X P ≤ 2*(linearEnergy F X P+linearEnergy G X P) := by
  let dom := domain X P
  have h (q a : ℕ) : (∫ β in dom q, ‖F q a β-G q a β‖^2) ≤
      2*((∫ β in dom q, ‖F q a β‖^2)+(∫ β in dom q, ‖G q a β‖^2)) := calc
    _ ≤ ∫ β in dom q, 2*(‖F q a β‖^2+‖G q a β‖^2) := setIntegral_mono_on
      (((hF q a).sub (hG q a)).norm.pow 2).integrableOn_Icc
      (continuous_const.mul (((hF q a).norm.pow 2).add ((hG q a).norm.pow 2))).integrableOn_Icc measurableSet_Icc
      (fun β _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith only [sq_nonneg (‖F q a β‖-‖G q a β‖)]))
    _ = _ := by
      have hf : Continuous (fun β => ‖F q a β‖^2) := (hF q a).norm.pow 2
      have hg : Continuous (fun β => ‖G q a β‖^2) := (hG q a).norm.pow 2
      rw [integral_const_mul,integral_add (μ := volume.restrict (dom q)) (f := fun β => ‖F q a β‖^2)
        (g := fun β => ‖G q a β‖^2) (hf.integrableOn_Icc (μ := volume) (a := -adaptiveArcRadius P X q) (b := adaptiveArcRadius P X q))
        (hg.integrableOn_Icc (μ := volume) (a := -adaptiveArcRadius P X q) (b := adaptiveArcRadius P X q))]
  calc
    _ ≤ ∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        2*((∫ β in dom q, ‖F q a β‖^2)+(∫ β in dom q, ‖G q a β‖^2)) :=
      sum_le_sum (fun q _ => sum_le_sum (fun a _ => h q a))
    _ = _ := by simp only [linearEnergy,dom,← mul_sum,sum_add_distrib]

private theorem synthesis_split (κ δ : ℝ) (X P q a : ℕ) (β : ℝ) :
    synthesize (rowOn (selected κ δ X P) X) q a β =
      synthesize (localized κ X P) q a β+synthesize (low κ δ X P) q a β := by
  by_cases hq : q = 0
  · subst q; simp [synthesize]
  let _ : NeZero q := ⟨hq⟩
  simp only [synthesize,dite_eq_left hq,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro χ _
  congr 1
  have h := sum_filter_add_sum_filter_not (kept κ X P q χ) (significant δ X χ.conductor)
    (fun z => (analyticOrderNatAt (regularizedL χ) z : ℂ)*smooth X z β)
  change _ - _ = (_ - _) + _
  simp only [selected,low,discarded]
  rw [← h]; abel

private theorem shifted_log_bound {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ}, 1 ≤ X →
    (1+Real.log (4*X : ℕ))^7 ≤ C*(X : ℝ)^s := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨C,hC,h⟩ := GoldbachSpectralGeometry.log_power_le_small_power 7 hs
  refine ⟨C*(4 : ℝ)^s,by positivity,?_⟩
  intro X hx
  have hh := h ((4*X : ℕ) : ℝ) (by exact_mod_cast (show 1 ≤ 4*X by omega))
  exact hh.trans_eq (by push_cast; rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]; ring)

noncomputable def correction (κ δ : ℝ) (X P m : ℕ) := nonpoleOn (selected κ δ X P) X P m

private theorem selected_energy {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) :
    ∃ s B : ℝ, 0 < s ∧ 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 1 ≤ P → P ≤ WideArcs.denominatorCutoff X →
      linearEnergy (rowError (rowOn (selected κ δ X P) X) X) X P ≤ B*(X : ℝ)^(1-2*s) := by
  let s := min (1/40 : ℝ) (δ/4)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1/40 := min_le_left _ _
  have hsδ : s ≤ δ/4 := min_le_right _ _
  obtain ⟨A,hA,hrow⟩ := localized_row_bound hκ hκ1 hs
  obtain ⟨D,hD,hstrip⟩ := discarded_energy κ δ hκ1
  obtain ⟨C,hC,hlog⟩ := shifted_log_bound (half_pos hs)
  let M := 2*(4 : ℝ)^(2/5 : ℝ)
  let F := A^2/2*M^2*C
  let B := 2*(F+D*C)
  have hF : 0 < F := by dsimp [F,M]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨s,B,hs,hB,?_⟩
  filter_upwards [geometry initialMajorCutoff] with X hg P hP hPQ
  obtain ⟨h32,_,_,hQX,_,hQQ⟩ := hg
  let x : ℝ := X
  let p : ℝ := P
  let J := 1+Real.log (4*X : ℕ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hp : 0 < p := by dsimp [p]; exact_mod_cast hP
  have hPX : 8*P ≤ X := (Nat.mul_le_mul_left _ hPQ).trans hQX
  have hpcap : p ≤ M*x^(2/5 : ℝ) := (by exact_mod_cast hPQ : (P : ℝ) ≤ WideArcs.denominatorCutoff X).trans hQQ
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [Real.log_natCast_nonneg (4*X)]
  have hJ7 : J^7 ≤ C*x^(s/2) := hlog (by omega)
  have hJ1 := (le_self_pow₀ hJ (by decide : 7 ≠ 0)).trans hJ7
  have hJP : 1+Real.log p ≤ C*x^(s/2) := (add_le_add le_rfl
    (Real.log_le_log hp (by dsimp [p]; exact_mod_cast (show P ≤ 4*X by omega)))).trans hJ1
  let L := localized κ X P
  let U := rowOn (selected κ δ X P) X
  let E := low κ δ X P
  have hcL : ∀ q a : ℕ, Continuous (synthesize L q a) := synthesis_cont (fun q _ χ => rowOn_cont _ (by omega) q χ)
  have hcE : ∀ q a : ℕ, Continuous (synthesize E q a) := synthesis_cont (fun q _ χ => low_cont _ _ (by omega) _ q χ)
  have hEL : linearEnergy (rowError L X) X P ≤ F*x^(1-2*s) := calc
    _ ≤ (A^2/2)*x^(2*s)*p^2*(1+Real.log p) := energy_from_rows L (by omega) (by omega) hcL
      (fun q _ hq χ β hβ => hrow h32 hq hPX χ β hβ)
    _ ≤ (A^2/2)*x^(2*s)*(M*x^(2/5 : ℝ))^2*(C*x^(s/2)) := by gcongr
    _ = F*(x^(2*s)*(x^(2/5 : ℝ))^2*x^(s/2)) := by dsimp only [F]; ring
    _ = F*x^((2*s+(2/5 : ℝ)*(2 : ℕ))+s/2) := by
      rw [← Real.rpow_mul_natCast hx.le (2/5) 2,← Real.rpow_add hx,← Real.rpow_add hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hs1])) hF.le
  have hEE : linearEnergy (synthesize E) X P ≤ (D*C)*x^(1-2*s) := calc
    _ ≤ D*(1+Real.log (X+2 : ℕ))^7*x^(1-δ) := hstrip h32 hP hPX
    _ ≤ D*J^7*x^(1-δ) := by
      have hle : 1+Real.log (X+2 : ℕ) ≤ J := add_le_add le_rfl
        (Real.log_le_log (by positivity) (by exact_mod_cast (show X+2 ≤ 4*X by omega)))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by linarith only [Real.log_natCast_nonneg (X+2)]) hle 7) hD.le) (by positivity)
    _ ≤ D*(C*x^(s/2))*x^(1-δ) := by gcongr
    _ = (D*C)*x^(s/2+(1-δ)) := by rw [Real.rpow_add hx (s/2) (1-δ)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hsδ,hs])) (by positivity)
  have herr : linearEnergy (rowError U X) X P ≤ B*x^(1-2*s) := by
    have heq : rowError U X = fun q a β => rowError L X q a β - synthesize E q a β := by
      funext q a β; change _ - synthesize (rowOn (selected κ δ X P) X) q a β = _
      rw [synthesis_split]; dsimp [L,E,rowError]; ring
    rw [heq]
    exact (energy_add _ _ X P (fun q a => (prime_cont X q a).sub (hcL q a)) hcE).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hEL hEE) (by norm_num : (0 : ℝ)≤2)).trans_eq (by dsimp [B]; ring))
  exact herr

/-- The retained terms contain a zero in the conductor-height strip. The
coefficient error is power-saving uniformly throughout the widened system,
including its nested cutoffs and all target frequencies. -/
theorem window_error {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 1 ≤ P → P ≤ WideArcs.denominatorCutoff X → ∀ m : ℕ,
      ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m -
        (PrincipalMiddle.model X P m + correction κ δ X P m)‖ ≤ K*(X : ℝ)^(1-τ) := by
  obtain ⟨s,B,hs,hB,hE⟩ := selected_energy hκ hκ1 hδ
  obtain ⟨C,hC,hlog⟩ := shifted_log_bound (half_pos hs)
  let T := 4*Real.log 4*C
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨s/2,T+2*B,half_pos hs,by positivity,?_⟩
  filter_upwards [geometry initialMajorCutoff,hE] with X hg hE P hP hPQ m
  obtain ⟨h32,_,_,_,hsep,_⟩ := hg
  let x : ℝ := X
  let J := 1+Real.log (4*X : ℕ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hPsep : 2*P^2 < 4*X := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPQ 2)).trans_lt hsep
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [Real.log_natCast_nonneg (4*X)]
  have hJ1 := (le_self_pow₀ hJ (by decide : 7 ≠ 0)).trans (hlog (by omega : 1 ≤ X))
  let U := rowOn (selected κ δ X P) X
  have hcU : ∀ q a : ℕ, Continuous (synthesize U q a) := synthesis_cont (fun q _ χ => rowOn_cont _ (by omega) q χ)
  have herr := hE P hP hPQ
  have hprime : linearEnergy (localPrime X) X P ≤ T*x^(1+s/2) := calc
    _ ≤ Real.log 4*(4*x)*Real.log (4*X : ℕ) := by simpa [x] using prime_energy hP hPsep
    _ ≤ Real.log 4*(4*x)*(C*x^(s/2)) := mul_le_mul_of_nonneg_left
      ((show Real.log (4*X : ℕ) ≤ J by dsimp [J]; linarith).trans hJ1) (by positivity)
    _ = _ := by dsimp [T]; rw [Real.rpow_add hx 1 (s/2),Real.rpow_one]; ring
  let Δ := x^(-s)
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos hx _
  have hΔi : 1+Δ⁻¹ ≤ 2*x^s := by
    dsimp [Δ]; rw [Real.rpow_neg hx.le,inv_inv]; linarith only [Real.one_le_rpow hx1 hs.le]
  rw [correction,← window_decomposition (X := X) (by omega : 0 < X) (selected κ δ X P) P m]
  refine (quadratic_comparison U hcU hP hPsep m hΔ).trans ?_
  calc
    _ ≤ Δ*(T*x^(1+s/2)) + (2*x^s)*(B*x^(1-2*s)) := add_le_add
      (mul_le_mul_of_nonneg_left hprime hΔ.le)
      (mul_le_mul hΔi herr (show 0 ≤ linearEnergy (rowError U X) X P from by
        apply sum_nonneg; intro q _; apply sum_nonneg; intro a _; exact integral_nonneg fun _ => sq_nonneg _) (by positivity))
    _ = T*x^(1-s/2)+(2*B)*x^(1-s) := by
      have h1 : Δ*x^(1+s/2) = x^(1-s/2) := by dsimp [Δ]; rw [← Real.rpow_add hx]; congr 1; ring
      have h2 : x^s*x^(1-2*s) = x^(1-s) := by rw [← Real.rpow_add hx]; congr 1; ring
      rw [← h1,← h2]; ring
    _ ≤ T*x^(1-s/2)+(2*B)*x^(1-s/2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hs])) (by positivity))
    _ = _ := by ring

/-- The full ordinary main term is independent of the rational cutoff. -/
noncomputable def mainTerm (X m : ℕ) : ℂ := globalPairSeries m none none*fullGlobalPair X m none none

private theorem pole_approximation {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧ ∀ {X P m : ℕ},
    1 ≤ X → 0 < m → m ≤ 4*X → (X : ℝ)^(1/5 : ℝ) ≤ P →
    ‖PrincipalMiddle.model X P m-mainTerm X m‖ ≤ K*(X : ℝ)^(24/25+η : ℝ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨A,hA,htail⟩ := PrincipalMiddle.coefficient_tail hη
  obtain ⟨D,hD,hcut⟩ := PrincipalMiddle.norm_sub_core hη
  refine ⟨D+A,add_pos hD hA,?_⟩
  intro X P m hX hm hmX hP
  let x : ℝ := X
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hX
  let T := x^(4/25 : ℝ)
  let V := Icc 1 ⌊T⌋₊
  let a (d : ℕ) := globalPairCoefficient m d none none
  let F := fullGlobalPair X m none none
  have hT : 0 < T := Real.rpow_pos_of_pos hx _
  have hmode : (none : GlobalMode) ∈ globalModesAt X := by simp [globalModesAt]
  have hmass : modeMass X none = 1 := by simp [modeMass,modeOrder,modeGap]
  have hF : ‖F‖ ≤ x := by simpa only [F,hmass,mul_one,x] using norm_fullGlobalPair_le_mass (m := m) hX hmode hmode
  have hsn := summable_norm_globalPairCoefficient hmode hmode hm
  have ht : (∑' d : ℕ, if T < (d : ℝ) then ‖a d‖ else 0) ≤ A*x^η*T^(-(1/4 : ℝ)) := by
    apply Real.tsum_le_of_sum_le
    · intro d; change 0 ≤ if T < (d : ℝ) then ‖a d‖ else 0; split_ifs <;> positivity
    · intro S; rw [← sum_filter]; exact htail hm hmX T hT S
  have hsum : ‖(∑ d ∈ V, a d)-(∑' d : ℕ, a d)‖ ≤ A*x^η*T^(-(1/4 : ℝ)) := by
    rw [← hsn.of_norm.sum_add_tsum_compl (s := V),sub_add_cancel_left,norm_neg]
    refine (norm_tsum_le_tsum_norm (hsn.subtype _)).trans ?_
    rw [tsum_subtype ((↑V : Set ℕ)ᶜ) (fun d : ℕ => ‖a d‖)]
    refine (tsum_congr (g := fun d : ℕ => if T < (d : ℝ) then ‖a d‖ else 0) ?_).le.trans ht
    intro d
    by_cases hd : d=0
    · subst d; simp [a,globalPairCoefficient_zero,hT.le.not_gt]
    have h1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    have hmem : d ∈ V ↔ (d : ℝ) ≤ T := by simp only [V,mem_Icc,h1,true_and,Nat.le_floor_iff hT.le]
    simp only [Set.indicator_apply,Set.mem_compl_iff,mem_coe,hmem,not_le]
  have hrest : ‖PrincipalMiddle.core X m-mainTerm X m‖ ≤ A*x^(24/25+η : ℝ) := by
    change ‖(∑ d ∈ V, a d)*F-(∑' d : ℕ, a d)*F‖ ≤ _
    rw [← sub_mul,norm_mul]
    refine (mul_le_mul hsum hF (norm_nonneg _) (by positivity)).trans_eq ?_
    have hpow : T^(-(1/4 : ℝ))*x = x^(24/25 : ℝ) := by
      dsimp only [T]; rw [← Real.rpow_mul hx.le,← Real.rpow_add_one hx.ne']; norm_num
    rw [mul_assoc,hpow,Real.rpow_add hx (24/25) η]; ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (PrincipalMiddle.core X m) _).trans
    ((add_le_add (hcut hX hm hmX hP) hrest).trans_eq (by dsimp [x]; ring))

private theorem main_floor : ∃ c : ℝ, 0 < c ∧ ∀ {X m : ℕ}, 1 ≤ X → m ∈ GoldbachCenterWindows.centralWindow X →
    Even m → c*(X : ℝ) ≤ (mainTerm X m).re := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨s,hs,hseries⟩ := globalOrdinarySingularSeries_pos_uniform
  refine ⟨s/4,by positivity,?_⟩
  intro X m hX hw he
  obtain ⟨hl,hu⟩ := GoldbachCenterWindows.mem_centralWindow.mp hw
  have hm : 0 < m := by omega
  have lreal : 5*(X : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hl
  have ureal : 2*(m : ℝ) ≤ 7*(X : ℝ) := by exact_mod_cast hu
  have hleft : (5/2 : ℝ)*X ≤ m := by linarith only [lreal]
  have hright : (m : ℝ) ≤ (7/2 : ℝ)*X := by linarith only [ureal]
  have hF := fullGlobalPair_pole_floor hX hleft hright
  have hR : (globalPairSeries m none none).re = globalOrdinarySingularSeries m := (globalOrdinarySingularSeries_eq m).symm
  rw [fullGlobalPair_none_none hX,Complex.ofReal_re] at hF
  rw [mainTerm,fullGlobalPair_none_none hX,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hR]
  exact (by ring : s/4*(X : ℝ)=s*((X : ℝ)/4)).le.trans (mul_le_mul (hseries m hm he).le hF (by positivity) (hs.trans (hseries m hm he)).le)

/-- At the outer cutoff the actual prime coefficient is the positive ordinary
main term plus the explicitly selected zero pairs, with uniform sublinear error. -/
theorem complete_wide_approximation {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 4*X →
      ‖WideArcs.coefficient (WideArcs.arcs X) X m - (mainTerm X m+correction κ δ X (WideArcs.denominatorCutoff X) m)‖ ≤ ε*(X : ℝ) := by
  obtain ⟨τ,K,hτ,_,hstrip⟩ := window_error hκ hκ1 hδ
  obtain ⟨D,_,hpole⟩ := pole_approximation (by norm_num : (0 : ℝ)<1/100)
  have h₁ := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^(1-τ))
    (by linarith only [hτ] : 1-τ < 1) (Eventually.of_forall fun _ => le_rfl) (ε/2) (half_pos hε)
  have h₂ := small_of_power_bound (f := fun X : ℕ => D*(X : ℝ)^(24/25+1/100 : ℝ))
    (by norm_num : (24/25+1/100 : ℝ)<1) (Eventually.of_forall fun _ => le_rfl) (ε/2) (half_pos hε)
  filter_upwards [hstrip,h₁,h₂,eventually_ge_atTop (1 : ℕ)] with X hb hs₁ hs₂ hX m hm hmX
  let P := WideArcs.denominatorCutoff X
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hn : (1 : ℝ) ≤ ((4*X : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hcut : (X : ℝ)^(1/5 : ℝ) ≤ (P : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show X ≤ 4*X by omega) : (X : ℝ) ≤ ((4*X : ℕ) : ℝ)) (by norm_num : (0 : ℝ)≤1/5)).trans
      ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/5 : ℝ) ≤ 2/5)).trans (Nat.le_ceil _))
  have hP : 1 ≤ P := by exact_mod_cast (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/5)).trans hcut
  rw [Real.rpow_one] at hs₁ hs₂
  let N := correction κ δ X P m
  calc
    _ ≤ ‖WideArcs.coefficient (WideArcs.arcs X) X m-(PrincipalMiddle.model X P m+N)‖ +
        ‖(PrincipalMiddle.model X P m+N)-(mainTerm X m+N)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε/2*X + ε/2*X := by
      rw [add_sub_add_right_eq_sub]; exact add_le_add ((hb P hP le_rfl m).trans hs₁) ((hpole hX hm hmX hcut).trans hs₂)
    _ = _ := by ring

/-- There is no conductor exclusion in this floor: a power-saving error has
already been paid and the remaining term is the selected, nonprincipal spectral sum. -/
private theorem global_wide_floor {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
      c*(X : ℝ)+(correction κ δ X (WideArcs.denominatorCutoff X) m).re ≤ (WideArcs.coefficient (WideArcs.arcs X) X m).re := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨c,hc,h⟩ := main_floor
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [complete_wide_approximation hκ hκ1 hδ (c/2) (half_pos hc),eventually_ge_atTop (1 : ℕ)] with X hb hX m hm he
  obtain ⟨hl,hu⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have herr := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hb m (by omega) (by omega)))).1
  rw [Complex.sub_re,Complex.add_re] at herr
  linarith only [herr,h hX hm he]

/-- Only one signed spectral test and one gap test on the entire central task
set are needed. In particular no square-root estimate on an intermediate modulus
band and no separate correlation assumption in its fibers enters this reduction. -/
theorem target_of_selected_sum_and_gaps {κ δ γ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ)
    (hγ : 0 ≤ γ) (hγ' : γ < 2/5)
    (hneg : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, -(ε*(X : ℝ)*Real.sqrt X) ≤
      (∑ m ∈ WideArcs.centralTask X, correction κ δ X (WideArcs.denominatorCutoff X) m).re)
    (hgap : ∀ᶠ X : ℕ in atTop, ((Gaps.popular (WideArcs.centralTask X) ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) : Target := by
  obtain ⟨c,hc,hf⟩ := global_wide_floor hκ hκ1 hδ
  obtain ⟨a,K,ha,_,hb⟩ := WideArcs.few_gaps_and_floor (half_pos hc) hγ hγ'
  apply WideArcs.target_of_central_decay
  intro ε hε
  have hsmall := small_of_power_bound (f := fun X : ℕ => K*(X : ℝ)^a) ha
    (Eventually.of_forall fun _ => le_rfl) ε hε
  filter_upwards [hf,hb,hneg (c/2*ε) (by positivity),hgap,hsmall] with X hf hb hs hg hk
  let S := WideArcs.centralTask X
  by_contra! hlarge
  have hsum : c*(X : ℝ)*S.card + (∑ m ∈ S, correction κ δ X (WideArcs.denominatorCutoff X) m).re ≤
      (∑ m ∈ S, WideArcs.coefficient (WideArcs.arcs X) X m).re := by
    simp only [Complex.re_sum]
    rw [show c*(X : ℝ)*S.card = ∑ _m ∈ S, c*(X : ℝ) by simp [nsmul_eq_mul]; ring,← sum_add_distrib]
    exact sum_le_sum fun m hm => hf m (mem_filter.mp hm).1 (mem_filter.mp hm).2.2.1
  have hscale := mul_le_mul_of_nonneg_left hlarge.le (by positivity : 0 ≤ c/2*(X : ℝ))
  have hfloor : c/2*(X : ℝ)*S.card ≤ (∑ m ∈ S, WideArcs.coefficient (WideArcs.arcs X) X m).re := by
    change ε*Real.sqrt X < (S.card : ℝ) at hlarge
    change -(c/2*ε*(X : ℝ)*Real.sqrt X) ≤ (∑ m ∈ S, correction κ δ X (WideArcs.denominatorCutoff X) m).re at hs
    change c/2*(X : ℝ)*(ε*Real.sqrt X) ≤ c/2*(X : ℝ)*(S.card : ℝ) at hscale
    linarith only [hscale,hs,hsum]
  have hh := hb S S Subset.rfl (fun m hm => (mem_filter.mp hm).2.2) (hfloor.trans (Complex.re_le_norm _)) hg
  rw [← Real.sqrt_eq_rpow] at hk
  exact hlarge.not_ge (hh.trans hk)

namespace DensityRange

open GoldbachFarZeroEnergy GoldbachLowZeroEnergy GoldbachLowZeroGapEnergy

noncomputable def resolution (X : ℕ) := (X : ℝ)^(497/1000 : ℝ)

private noncomputable def mass (X r : ℕ) : ℝ := if (r : ℝ)^2 ≤ resolution X then
  primitiveFiberEnergy X r (selectedFarExceptionalZeros (X : ℝ) (fun d => resolution X/(d : ℝ)^2)) else 0

private theorem fiber_nonneg (X r : ℕ) (F : (d : ℕ) → DirichletCharacter ℂ d → Finset ℂ) :
    0 ≤ primitiveFiberEnergy (X : ℝ) r F := by
  unfold primitiveFiberEnergy; split <;> positivity

private theorem mass_nonneg (X r : ℕ) : 0 ≤ mass X r := by
  unfold mass; split <;> first | exact fiber_nonneg _ _ _ | exact le_rfl

/-- Sum the available zero-density estimate over dyadic primitive conductor
shells. The height varies inversely with the conductor squared. The number of
shells costs one logarithm, independently of the rational cutoff P. -/
theorem primitive_mass : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, P ≤ X →
    (∑ r ∈ Icc 1 P, mass X r) ≤ C*(X : ℝ)/(1+Real.log X)^21 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨A,hA,hdensity⟩ := selected_far_exceptional_primitive_energy_le
  let K := 1+(Real.log 2)⁻¹
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*A,by positivity,?_⟩
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hdensity
  filter_upwards [hn,eventually_ge_atTop (4 : ℕ)] with X hden hX P hPX
  let x : ℝ := X
  let Y := resolution X
  let L := 1+Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hy : 0 < Y := Real.rpow_pos_of_pos hx _
  have hyx : Y ≤ x := by
    change x^(497/1000 : ℝ) ≤ x
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (497/1000 : ℝ) ≤ 1)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_nonneg hx1]
  let Q := Icc 1 P
  let bins := range (Nat.log 2 X+1)
  have hmap (r : ℕ) (hr : r ∈ Q) : Nat.log 2 r ∈ bins := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_Icc.mp hr).2.trans hPX)))
  have hbin (j : ℕ) : (∑ r ∈ Q.filter (fun r => Nat.log 2 r=j), mass X r) ≤ A*x/L^22 := by
    let R := 2^j
    have hR : 0 < R := by dsimp [R]; positivity
    have hRr : (0 : ℝ)<R := by exact_mod_cast hR
    have hgeom (r : ℕ) (hr : r ∈ Q.filter (fun r => Nat.log 2 r=j)) : 0 < r ∧ R ≤ r ∧ r < 2*R := by
      obtain ⟨hu,he⟩ := mem_filter.mp hr
      have hr1 : 0 < r := (mem_Icc.mp hu).1
      dsimp only [R]
      exact ⟨hr1,by simpa only [he] using Nat.pow_log_le_self 2 hr1.ne',
        by simpa only [he,pow_succ',Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) r⟩
    by_cases hY : (R : ℝ)^2 ≤ Y
    · let T := Y/(R : ℝ)^2
      have hT : 0 ≤ T := by dsimp [T]; positivity
      have hQx : 2*(R : ℝ) ≤ x := by
        have hx4 : (4 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
        have hs : (R : ℝ)^2 ≤ x := hY.trans hyx
        nlinarith only [hs,hx4,sq_nonneg ((R : ℝ)-2)]
      have hscale : ((2*R : ℕ) : ℝ)^2*(T+1) ≤ 1024*Y := by
        have hcancel : (R : ℝ)^2*T=Y := by dsimp [T]; field_simp
        push_cast; nlinarith only [hcancel,hY,hy]
      let F := selectedFarExceptionalZeros x (fun _ => T)
      have hloc := hden (2*R) (by omega) (by push_cast; exact hQx) hT hscale (fun _ => T) (fun _ _ => le_rfl)
      refine (sum_le_sum (g := fun r => primitiveFiberEnergy x r F) (fun r hr => ?_)).trans
        ((sum_le_sum_of_subset_of_nonneg (fun r hr => mem_Icc.mpr ⟨(hgeom r hr).1,(hgeom r hr).2.2.le⟩)
          (fun r _ _ => fiber_nonneg X r F)).trans hloc)
      have hgr := hgeom r hr
      let _ : NeZero r := ⟨hgr.1.ne'⟩
      dsimp only [mass]; split_ifs with hc
      · rw [primitiveFiberEnergy,primitiveFiberEnergy,dite_eq_right (NeZero.ne r),dite_eq_right (NeZero.ne r)]
        apply sum_le_sum
        intro χ _
        apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.le _))
        intro z hz
        obtain ⟨hZ,hheight,hre⟩ := selectedFarExceptionalZeros_mem.mp hz
        exact selectedFarExceptionalZeros_mem.mpr ⟨hZ,hheight.trans_le (div_le_div_of_nonneg_left hy.le
          (sq_pos_of_pos hRr) (pow_le_pow_left₀ hRr.le (by exact_mod_cast hgr.2.1) 2)),hre⟩
      · exact fiber_nonneg X r F
    · have heq : (∑ r ∈ Q.filter (fun r => Nat.log 2 r=j), mass X r) = 0 := by
        apply sum_eq_zero
        intro r hr
        have h := pow_le_pow_left₀ hRr.le (by exact_mod_cast (hgeom r hr).2.1 : (R : ℝ) ≤ r) 2
        exact ite_eq_right (fun h' => hY (h.trans h'))
      rw [heq]; positivity
  have hnlog : (bins.card : ℝ) ≤ K*L := by
    have hlog : (Nat.log 2 X : ℝ) ≤ Real.log x/Real.log 2 := Real.natLog_le_logb X 2
    have hL0 := Real.log_nonneg hx1
    have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hl2.le
    rw [div_eq_mul_inv] at hlog
    dsimp [bins,K,L]; rw [card_range,Nat.cast_add,Nat.cast_one]; nlinarith only [hlog,hL0,hlog2]
  calc
    _ = ∑ j ∈ bins, ∑ r ∈ Q.filter (fun r => Nat.log 2 r=j), mass X r := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ (bins.card : ℝ)*(A*x/L^22) := (sum_le_sum (fun j _ => hbin j)).trans_eq (by simp [nsmul_eq_mul])
    _ ≤ (K*L)*(A*x/L^22) := mul_le_mul_of_nonneg_right hnlog (by positivity)
    _ = _ := by change _ = K*A*x/L^21; field_simp

/-- The hybrid range in which unconditional density controls all zeros away
from the near-one strip. The condition uses the primitive conductor r. -/
def inDensityRange (X r : ℕ) (z : ℂ) : Prop :=
  (r : ℝ)^2*(1+|z.im|) ≤ resolution X ∧ z.re ≤ 1-farGap X

noncomputable def remaining (κ δ : ℝ) (X P : ℕ) : ZeroFamily := fun q _ χ =>
  (selected κ δ X P q χ).filter (fun z => ¬inDensityRange X χ.conductor z)

private noncomputable def removed (κ δ : ℝ) (X P : ℕ) : ZeroFamily := fun q _ χ =>
  (selected κ δ X P q χ).filter (inDensityRange X χ.conductor)

private noncomputable def removedRows (κ δ : ℝ) (X P : ℕ) : Rows := fun q _ χ β =>
  ∑ z ∈ removed κ δ X P q χ, (analyticOrderNatAt (regularizedL χ) z : ℂ)*smooth X z β

private noncomputable def primitiveMass (X r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ :=
  if h : r ≠ 0 then
    let _ : NeZero r := ⟨h⟩
    if (r : ℝ)^2 ≤ resolution X then
      ∑ z ∈ selectedFarExceptionalZeros (X : ℝ) (fun k => resolution X/(k : ℝ)^2) r χ,
        (analyticOrderNatAt (regularizedL χ) z : ℝ)^2*(X : ℝ)^(2*z.re-1)
    else 0
  else 0

private theorem primitive_sum {r : ℕ} [NeZero r] (X : ℕ) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive), primitiveMass X r χ = mass X r := by
  by_cases h : (r : ℝ)^2 ≤ resolution X
  · simp only [primitiveMass,mass,dite_eq_left (NeZero.ne r),ite_eq_left h,primitiveFiberEnergy,dite_eq_right (NeZero.ne r)]
    rfl
  · simp [primitiveMass,mass,NeZero.ne r,h]

/-- The same L-zero of an induced row and its primitive source contributes
with the same analytic multiplicity. Enlarge the discarded set only after
transferring the multiplicities. -/
private theorem removed_gram {κ δ : ℝ} {X P q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ z ∈ removed κ δ X P q χ, (analyticOrderNatAt (regularizedL χ) z : ℝ)^2*(X : ℝ)^(2*z.re-1) ≤
      primitiveMass X χ.conductor χ.primitiveCharacter := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  let r := χ.conductor
  let _ : NeZero r := ⟨χ.conductor_ne_zero⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hr : (0 : ℝ)<r := by dsimp [r]; exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  let D := removed κ δ X P q χ
  have hdata (z : ℂ) (hz : z ∈ D) : z ∈ exceptionalZeros χ (heightCut (X : ℝ)) ∧ inDensityRange X r z :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1,(mem_filter.mp hz).2⟩
  have hmass : 0 ≤ primitiveMass X r χ.primitiveCharacter := by
    dsimp [primitiveMass]; split_ifs <;> positivity
  rcases D.eq_empty_or_nonempty with hd | ⟨z₀,h₀⟩
  · change (∑ z ∈ D, _) ≤ _; rw [hd,sum_empty]; exact hmass
  have hrY : (r : ℝ)^2 ≤ resolution X := (le_mul_of_one_le_right (sq_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg z₀.im))).trans (hdata z₀ h₀).2.1
  let V := selectedFarExceptionalZeros (X : ℝ) (fun k => resolution X/(k : ℝ)^2) r χ.primitiveCharacter
  have hsub : D ⊆ V := by
    intro z hz
    obtain ⟨hZ,hcap,hre⟩ := hdata z hz
    rw [exceptionalZeros_primitive χ (heightCut (X : ℝ))] at hZ
    apply selectedFarExceptionalZeros_mem.mpr ⟨hZ,?_,hre⟩
    apply (lt_div_iff₀ (sq_pos_of_pos hr)).mpr
    have hlt := mul_lt_mul_of_pos_left (by linarith : |z.im| < 1+|z.im|) (sq_pos_of_pos hr)
    exact (mul_comm _ _).le.trans_lt (hlt.trans_le hcap)
  change (∑ z ∈ D, _) ≤ primitiveMass X r χ.primitiveCharacter
  rw [primitiveMass,dite_eq_left (NeZero.ne r),ite_eq_left hrY]
  refine (sum_congr rfl (g := fun z => (analyticOrderNatAt (regularizedL χ.primitiveCharacter) z : ℝ)^2*(X : ℝ)^(2*z.re-1)) ?_).le.trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by positivity))
  intro z hz
  have hreal := ((mem_exceptionalZeros χ (heightCut (X : ℝ)) z).mp (hdata z hz).1).1
  rw [GoldbachConductorZeros.regularized_primitive_order χ (by linarith only [hreal] : 0 < z.re)]

private theorem removed_row_energy : ∃ A : ℝ, 0 < A ∧ ∀ {X P q : ℕ} [NeZero q], 1 ≤ X → q ≤ X →
    ∀ (κ δ : ℝ) (χ : DirichletCharacter ℂ q),
    (∫ β in domain X P q, ‖removedRows κ δ X P q χ β‖^2) ≤
      A*(1+Real.log X)*primitiveMass X χ.conductor χ.primitiveCharacter := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨G,hG,hgram⟩ := smooth_mellin_weighted_energy
  obtain ⟨C,hC,hcnt⟩ := GoldbachCorrectionCounts.uniform_exception_counts
  refine ⟨(1+G)*C,by positivity,?_⟩
  intro X P q inst hX hq κ δ χ
  let x : ℝ := X
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  let S := removed κ δ X P q χ
  let B := C*(1+Real.log x)
  let c (z : ℂ) : ℂ := analyticOrderNatAt (regularizedL χ) z
  let R := adaptiveArcRadius P X q
  let f (b : ℝ) := ‖∑ z ∈ S, c z*smoothTransform x (2*x) b (scaledWeight x) z‖^2
  have hB : 0 ≤ B := by dsimp [B]; positivity [Real.log_nonneg hx1]
  have hsub : S ⊆ exceptionalZeros χ (heightCut x) := fun z hz => (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  obtain ⟨_,hrow,_⟩ := hcnt X hX q hq χ
  have h := hgram S id c (R := 2*Real.pi*R) hx1 hB (by
    intro z hz
    obtain ⟨hl,_,he⟩ := (mem_exceptionalZeros χ (heightCut x) z).mp (hsub hz)
    exact ⟨by change 0 ≤ z.re; linarith only [hl],le_of_not_gt (fun hu => regularizedL_ne_zero_right χ hu he)⟩) (by
    intro t; apply le_trans _ (hrow t); exact_mod_cast card_le_card (filter_subset_filter _ hsub))
  have hθ := turns_to_radians f (fun _ => sq_nonneg _) (R := R) (by dsimp [R,adaptiveArcRadius]; positivity)
  have hsum : ∑ z ∈ S, ‖c z‖^2*x^(2*z.re-1) ≤ primitiveMass X χ.conductor χ.primitiveCharacter := by
    simpa only [c,Complex.norm_natCast] using removed_gram (κ := κ) (δ := δ) (X := X) (P := P) χ
  have hmass : 0 ≤ primitiveMass X χ.conductor χ.primitiveCharacter :=
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans hsum
  calc
    _ ≤ _ := hθ.trans h
    _ ≤ (G*B)*primitiveMass X χ.conductor χ.primitiveCharacter := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by dsimp [B,x]; apply mul_le_mul_of_nonneg_right _ hmass; nlinarith only [hB]

/-- Discard the density-controlled modes of all rows at once. Summing their
lifts and applying the Gram estimate costs only three further logarithms. -/
theorem removed_energy : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 1 ≤ P → P ≤ X →
    ∀ κ δ : ℝ, linearEnergy (synthesize (removedRows κ δ X P)) X P ≤ A*(X : ℝ)/(1+Real.log X)^18 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨D,hD,h⟩ := removed_row_energy
  obtain ⟨C,hC,hM⟩ := primitive_mass
  refine ⟨12*D*C,by positivity,?_⟩
  filter_upwards [hM,eventually_ge_atTop (2 : ℕ)] with X hm hX P hP hPX κ δ
  let x : ℝ := X
  let L := 1+Real.log x
  let F := removedRows κ δ X P
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_nonneg hx1]
  have hsum (q : ℕ) (hq : q ∈ Icc 1 P) :
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in domain X P q, ‖synthesize F q a β‖^2 ≤
        ∑ r ∈ q.divisors, (r : ℝ)/q.totient*(D*L*mass X r) := by
    obtain ⟨hq1,hqP⟩ := mem_Icc.mp hq
    let _ : NeZero q := ⟨(show 0 < q from hq1).ne'⟩
    have hc (q' : ℕ) [NeZero q'] (ψ : DirichletCharacter ℂ q') : Continuous (F q' ψ) :=
      continuous_finsetSum _ fun z _ => (smooth_cont (by omega : 0 < X) z).const_mul _
    refine (integrated_rows F hc X P).trans ?_
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ)/q.totient * (D*L*primitiveMass X χ.conductor χ.primitiveCharacter) :=
        sum_le_sum (fun χ _ => mul_le_mul_of_nonneg_left (h (by omega) (hqP.trans hPX) κ δ χ) (by positivity))
      _ = ∑ r ∈ q.divisors, ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive),
            (r : ℝ)/q.totient*(D*L*primitiveMass X r ψ) :=
        GoldbachConductorRegroup.sum_by_conductor q (fun r ψ => (r : ℝ)/q.totient*(D*L*primitiveMass X r ψ))
      _ = _ := by
        apply sum_congr rfl
        intro r hr
        let _ : NeZero r := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
        rw [← primitive_sum X (r := r),mul_sum,mul_sum]
  have hRec : GoldbachConductorRegroup.reciprocalSum P ≤ L := (GoldbachConductorRegroup.reciprocalSum_le P).trans
    (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hP) (by dsimp [x]; exact_mod_cast hPX)))
  have hr0 : 0 ≤ GoldbachConductorRegroup.reciprocalSum P := sum_nonneg fun _ _ => by positivity
  have hlog : Real.log (P+2 : ℕ) ≤ 3*L := by
    have hle : Real.log (P+2 : ℕ) ≤ Real.log (3*x) := Real.log_le_log (by positivity) (by dsimp [x]; exact_mod_cast (show P+2 ≤ 3*X by omega))
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx1).ne'] at hle
    dsimp [L]; linarith only [hle,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),Real.log_nonneg hx1]
  have htot : 0 ≤ ∑ r ∈ Icc 1 P, D*L*mass X r := sum_nonneg fun r _ => mul_nonneg (by positivity) (mass_nonneg X r)
  calc
    _ ≤ ∑ q ∈ Icc 1 P, ∑ r ∈ q.divisors, (r : ℝ)/q.totient*(D*L*mass X r) := sum_le_sum hsum
    _ ≤ (4*Real.log (P+2 : ℕ)*GoldbachConductorRegroup.reciprocalSum P)*(∑ r ∈ Icc 1 P, D*L*mass X r) :=
      GoldbachConductorRegroup.sum_divisor_weight_le _ _ (fun r => mul_nonneg (by positivity) (mass_nonneg X r))
    _ ≤ (4*(3*L)*L)*(D*L*(C*x/L^21)) := by
      apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hRec hr0 (by positivity)) _ htot (by positivity)
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hm P hPX) (by positivity)
    _ = _ := by change _ = 12*D*C*x/L^18; field_simp; ring

noncomputable def correction (κ δ : ℝ) (X P m : ℕ) := nonpoleOn (remaining κ δ X P) X P m

private theorem split_rows (κ δ : ℝ) (X P q a : ℕ) (β : ℝ) :
    synthesize (rowOn (remaining κ δ X P) X) q a β =
      synthesize (rowOn (selected κ δ X P) X) q a β+synthesize (removedRows κ δ X P) q a β := by
  by_cases hq : q = 0
  · subst q; simp [synthesize]
  let _ : NeZero q := ⟨hq⟩
  simp only [synthesize,dite_eq_left hq,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro χ _
  congr 1
  have h := sum_filter_add_sum_filter_not (selected κ δ X P q χ) (inDensityRange X χ.conductor)
    (fun z => (analyticOrderNatAt (regularizedL χ) z : ℂ)*smooth X z β)
  simp only [rowOn,remaining,removedRows,removed]
  rw [← h]; abel

/-- Uniform logarithmic saving after deleting the density-controlled modes as
well as the shallow conductor strip and the nonstationary ordinates. -/
theorem window_error {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 1 ≤ P → P ≤ WideArcs.denominatorCutoff X → ∀ m : ℕ,
    ‖WideArcs.coefficient (GoldbachNarrowMajor.arcs (4*X) P) X m-(PrincipalMiddle.model X P m+correction κ δ X P m)‖ ≤
      K*(X : ℝ)/(1+Real.log X)^7 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨s,B,hs,hB,hE⟩ := selected_energy hκ hκ1 hδ
  obtain ⟨D,hD,hDens⟩ := removed_energy
  obtain ⟨C,hC,hlog⟩ := GoldbachSpectralGeometry.log_power_le_small_power 18 (by positivity : (0 : ℝ) < 2*s)
  let A := 2*(B*C+D)
  let U := 4*Real.log 4*(1+Real.log 4)
  have hA : 0 < A := by dsimp [A]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U+2*A,by positivity,?_⟩
  filter_upwards [geometry initialMajorCutoff,hE,hDens] with X hg he hd P hP hPQ m
  obtain ⟨h32,_,_,hQX,hsep,_⟩ := hg
  let x : ℝ := X
  let L := 1+Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hx1]
  have hl := zero_lt_one.trans_le hL
  have hPX : P ≤ X := hPQ.trans (by omega)
  have hPsep : 2*P^2 < 4*X := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPQ 2)).trans_lt hsep
  let M := rowOn (remaining κ δ X P) X
  let F := rowOn (selected κ δ X P) X
  let E := removedRows κ δ X P
  have hcF : ∀ q a : ℕ, Continuous (synthesize F q a) := synthesis_cont (fun q _ χ => rowOn_cont _ (by omega) q χ)
  have hcM : ∀ q a : ℕ, Continuous (synthesize M q a) := synthesis_cont (fun q _ χ => rowOn_cont _ (by omega) q χ)
  have hcE : ∀ q a : ℕ, Continuous (synthesize E q a) := by
    apply synthesis_cont; intro q inst χ
    exact continuous_finsetSum _ fun z _ => (smooth_cont (by omega : 0 < X) z).const_mul _
  have hF : linearEnergy (rowError F X) X P ≤ (B*C)*x/L^18 := by
    refine (he P hP hPQ).trans ((le_div_iff₀ (pow_pos hl _)).mpr ?_)
    calc
      _ ≤ B*x^(1-2*s)*(C*x^(2*s)) := mul_le_mul_of_nonneg_left (hlog x hx1) (by positivity)
      _ = B*C*(x^(1-2*s)*x^(2*s)) := by ring
      _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have hres : linearEnergy (rowError M X) X P ≤ A*x/L^18 := by
    have hsplit : rowError M X = fun q a β => rowError F X q a β-synthesize E q a β := by
      funext q a β; change _-synthesize (rowOn (remaining κ δ X P) X) q a β = _
      rw [split_rows]; dsimp [rowError,F,E]; ring
    rw [hsplit]
    exact (energy_add _ _ X P (fun q a => (prime_cont X q a).sub (hcF q a)) hcE).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hF (hd P hP hPX κ δ)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
        (by change 2*(B*C*x/L^18+D*x/L^18) = A*x/L^18; dsimp [A]; ring))
  have hprime : linearEnergy (localPrime X) X P ≤ U*x*L := by
    refine (prime_energy hP hPsep).trans ?_
    have hlog4 : Real.log (4*x) ≤ (1+Real.log 4)*L := by
      rw [Real.log_mul (by norm_num) hx.ne']; dsimp [L]
      nlinarith only [mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ)≤4)) (Real.log_nonneg hx1)]
    calc
      _ = Real.log 4*(4*x)*Real.log (4*x) := by dsimp [x]; push_cast; rfl
      _ ≤ Real.log 4*(4*x)*((1+Real.log 4)*L) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = _ := by dsimp [U]; ring
  let Δ := (L^8)⁻¹
  have hΔ : 0 < Δ := inv_pos.mpr (pow_pos hl _)
  have hΔi : 1+Δ⁻¹ ≤ 2*L^8 := by dsimp [Δ]; rw [inv_inv]; linarith only [one_le_pow₀ hL (n := 8)]
  have hE0 : 0 ≤ linearEnergy (rowError M X) X P := by
    apply sum_nonneg; intro q _; apply sum_nonneg; intro a _; exact integral_nonneg fun _ => sq_nonneg _
  rw [correction,← window_decomposition (X := X) (by omega : 0 < X) (remaining κ δ X P) P m]
  refine (quadratic_comparison M hcM hP hPsep m hΔ).trans ?_
  calc
    _ ≤ Δ*(U*x*L)+(2*L^8)*(A*x/L^18) := add_le_add (mul_le_mul_of_nonneg_left hprime hΔ.le)
      (mul_le_mul hΔi hres hE0 (by positivity))
    _ = U*x/L^7+2*A*x/L^10 := by dsimp [Δ]; field_simp
    _ ≤ U*x/L^7+2*A*x/L^7 := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (pow_pos hl _)
      (pow_le_pow_right₀ hL (by decide : 7 ≤ 10)))
    _ = _ := by change _ = (U+2*A)*x/L^7; ring

/-- The relative error in the density-filtered model tends to zero. -/
private theorem wide_error {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 4*X →
    ‖WideArcs.coefficient (WideArcs.arcs X) X m-(mainTerm X m+correction κ δ X (WideArcs.denominatorCutoff X) m)‖
      ≤ ε*(X : ℝ) := by
  obtain ⟨K,hK,h⟩ := window_error hκ hκ1 hδ
  obtain ⟨D,_,hcore⟩ := pole_approximation (by norm_num : (0 : ℝ)<1/100)
  have hsmall := small_of_power_bound (f := fun X : ℕ => D*(X : ℝ)^(24/25+1/100 : ℝ))
    (by norm_num : (24/25+1/100 : ℝ) < 1) (Eventually.of_forall fun _ => le_rfl) (ε/2) (half_pos hε)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,hsmall,hlog.eventually_ge_atTop (2*K/ε),eventually_ge_atTop (1 : ℕ)] with X hb hcoreSmall hL hX m hm hmX
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  let P := WideArcs.denominatorCutoff X
  have hwide : (X : ℝ)^(1/5 : ℝ) ≤ (P : ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/5 : ℝ) ≤ 2/5)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show X ≤ 4*X by omega) : (X : ℝ) ≤ ((4*X : ℕ) : ℝ))
        (by norm_num : (0 : ℝ) ≤ 2/5))).trans (Nat.le_ceil _)
  have hP : 1 ≤ P := by exact_mod_cast (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/5)).trans hwide
  let L := 1+Real.log (X : ℝ)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hx]
  have hL7 : 2*K/ε ≤ L^7 := (show 2*K/ε ≤ L by dsimp [L]; change 2*K/ε ≤ Real.log (X : ℝ) at hL; linarith only [hL]).trans
    (le_self_pow₀ hL1 (by decide))
  have hfrac : K/L^7 ≤ ε/2 := by
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hL1) _)).mpr
    linarith only [(div_le_iff₀ hε).mp hL7]
  have h₁ : K*(X : ℝ)/L^7 ≤ ε/2*X := (by ring : K*(X : ℝ)/L^7 = K/L^7*X).le.trans
    (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
  rw [Real.rpow_one] at hcoreSmall
  let N := correction κ δ X P m
  calc
    _ ≤ ‖WideArcs.coefficient (WideArcs.arcs X) X m-(PrincipalMiddle.model X P m+N)‖ +
        ‖(PrincipalMiddle.model X P m+N)-(mainTerm X m+N)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε/2*X+ε/2*X := by rw [add_sub_add_right_eq_sub]; exact add_le_add ((hb P hP le_rfl m).trans h₁) ((hcore hX hm hmX hwide).trans hcoreSmall)
    _ = _ := by ring

namespace EscapingZeros

open Complex GoldbachZeroFree
open scoped ComplexConjugate

/- The logarithmic-derivative inequalities here adapt the nonreal-zero argument
in the verified Apache-2.0 module Conjectures.Cuts.Task24493166608cc9fd082eccfc.
For conjugation we use the primitive row identity already in FixedModulusZeroClassSquare. -/

section
noncomputable local instance : GoldbachMajorCutoff := initialMajorCutoff
private theorem line_pole_formula {q : ℕ} [NeZero q] (h t : ℝ) :
  (principalFlag (1:DirichletCharacter ℂ q)/(GoldbachZeroFree.line (1+h) t-1)).re = h/(h^2+t^2) := by
 simp only [principalFlag,ite_true]
 rw [show (GoldbachZeroFree.line (1+h) t-1)=GoldbachZeroFree.line h t by apply Complex.ext <;> simp [GoldbachZeroFree.line],Complex.div_re]
 simp [GoldbachZeroFree.line,Complex.normSq_apply,pow_two]
private theorem scaled_pole_bound {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {h : ℝ} (hh : 0<h) (t : ℝ) :
  h*(principalFlag ψ/(GoldbachZeroFree.line (1+h) t-1)).re ≤ 1 := by
 classical
 by_cases hψ : ψ=1
 ·subst ψ; rw [line_pole_formula,mul_div_assoc',div_le_one (by positivity : 0<h^2+t^2)]; nlinarith [sq_nonneg t]
 ·simp only [principalFlag,ite_eq_right hψ,zero_div,Complex.zero_re,mul_zero,zero_le_one]
private theorem scaled_pole_away {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {h t : ℝ}
  (hh : 0<h) (ht : h ≤ |t|) :
  h*(principalFlag ψ/(GoldbachZeroFree.line (1+h) (2*t)-1)).re ≤ 1/2 := by
 classical
 by_cases hψ : ψ=1
 ·subst ψ; rw [line_pole_formula,←mul_div_assoc,div_le_iff₀ (by positivity : 0<h^2+(2*t)^2)]
  have hs := pow_le_pow_left₀ hh.le ht 2; rw [sq_abs] at hs; nlinarith only [hs,sq_nonneg h]
 ·simp [principalFlag,hψ]
private theorem near_line_pair {t b h : ℝ} (hh : 0<h) (hh' : h≤1/100) (hb : b<1)
  (hgap : 1-b≤h/100) :
  ‖GoldbachZeroFree.line b t - GoldbachZeroFree.line 2 t‖ ≤ 3/2 ∧
  24/25 ≤ h*((1:ℂ)/(GoldbachZeroFree.line (1+h) t-GoldbachZeroFree.line b t)).re ∧
  (|t|≤h → ‖GoldbachZeroFree.line b (-t)-GoldbachZeroFree.line 2 t‖≤3/2 ∧
   1/6≤h*((1:ℂ)/(GoldbachZeroFree.line (1+h) t-GoldbachZeroFree.line b (-t))).re) := by
 have hreal : 0<1+h-b := by linarith
 have hrange : 0<2-b := by linarith
 have hline (s : ℝ) : ‖GoldbachZeroFree.line b s - GoldbachZeroFree.line 2 t‖≤|b-2|+|s-t| := by
  rw [show GoldbachZeroFree.line b s - GoldbachZeroFree.line 2 t = ((b-2:ℝ):ℂ)+((s-t:ℝ):ℂ)*Complex.I by
   apply Complex.ext <;> simp [GoldbachZeroFree.line,Complex.mul_re,Complex.mul_im]]
  simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using norm_add_le ((b-2:ℝ):ℂ) (((s-t:ℝ):ℂ)*Complex.I)
 constructor
 ·apply (hline _).trans; rw [abs_of_nonpos (by linarith : b-2≤0),sub_self,abs_zero,add_zero]; linarith
 constructor
 ·rw [re_recip_sub]
  change 24/25≤h*((1+h-b)/((1+h-b)^2+(t-t)^2))
  rw [sub_self,zero_pow (by decide : 2≠0),add_zero,show (1+h-b)/(1+h-b)^2=(1+h-b)⁻¹ by field_simp]
  rw [←div_eq_mul_inv,le_div_iff₀ hreal]; linarith
 ·intro ht
  constructor
  ·apply (hline _).trans; rw [abs_of_nonpos (by linarith : b-2≤0),show -t-t=-(2*t) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
   linarith
  ·rw [re_recip_sub]
   change 1/6≤h*((1+h-b)/((1+h-b)^2+(t- -t)^2))
   rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0<(1+h-b)^2+(t- -t)^2)]
   have hsq := pow_le_pow_left₀ hreal.le (show 1+h-b≤(101/100)*h by linarith) 2
   have ht' := pow_le_pow_left₀ (abs_nonneg t) ht 2
   rw [sq_abs] at ht'
   nlinarith only [hsq,ht',mul_nonneg (sub_nonneg.mpr hb.le) hh.le,sq_nonneg h]
private theorem nonprincipal_gap :
  ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
   ∀ z : ℂ, z.re<1 → (χ^2≠1 ∨ z.im≠0) → regularizedL χ z=0 → c/logHeight q z.im ≤ 1-z.re := by
 classical
 obtain ⟨A,hA,hzero⟩ := neg_logDeriv_upper_with_zeros
 let a := 1/(1000*(A+1))
 have ha : 0<a := by dsimp [a]; positivity
 have has : a≤1/100 := by dsimp [a]; rw [div_le_iff₀ (by positivity : 0<1000*(A+1))]; linarith
 refine ⟨a/100,by positivity,?_⟩
 intro q _ χ hχ z hb hexcept sz
 let t := z.im
 let H := logHeight q t
 let h := a/H
 let s := 1+h
 have hH : 1≤H := Goldbach.logHeight_ge_one q t
 have hHp := zero_lt_one.trans_le hH
 have hh : 0<h := div_pos ha hHp
 have hsmall : h≤1/100 := (div_le_self ha.le hH).trans has
 have hh' : h≤1 := by linarith
 have hhH : h*H=a := by dsimp [h]; field_simp
 have hAH : h*(A*H)≤1/1000 := by
  rw [show h*(A*H)=A*a by rw [←hhH]; ring]
  dsimp [a]; rw [one_div,mul_inv_le_iff₀ (by positivity : 0<1000*(A+1))]; linarith
 by_contra! hbad
 have hbg : 1-z.re≤h/100 := by
  have he : (a/100)/logHeight q z.im=h/100 := by dsimp [h,H,t]; ring
  rw [he] at hbad; exact hbad.le
 obtain ⟨hclose,hself,hconj⟩ := near_line_pair (t:=t) hh hsmall hb hbg
 have hz : z=GoldbachZeroFree.line z.re t := by apply Complex.ext <;> rfl
 have hzn : ‖z-GoldbachZeroFree.line 2 t‖≤3/2 := by simpa only [←hz] using hclose
 have hzs : 24/25≤h*((1:ℂ)/(GoldbachZeroFree.line s t-z)).re := by simpa only [←hz,s] using hself
 let f₀ := (-logDeriv (1:DirichletCharacter ℂ q).LFunction (GoldbachZeroFree.line s 0)).re
 let f₁ := (-logDeriv χ.LFunction (GoldbachZeroFree.line s t)).re
 let f₂ := (-logDeriv (χ^2).LFunction (GoldbachZeroFree.line s (2*t))).re
 have hp₀ := hzero q 1 (δ:=h) (t:=0) hh hh' ∅ (by simp)
 have hlog₀ := logHeight_zero_le (q:=q) t
 have hf₀ : h*f₀≤h*(A*H)+1 := by
  simp only [Finset.sum_empty,sub_zero] at hp₀
  have h1 := mul_le_mul_of_nonneg_left hp₀ hh.le
  have h2 := mul_le_mul_of_nonneg_left hlog₀ (mul_nonneg hh.le hA.le)
  have h3 := scaled_pole_bound (1:DirichletCharacter ℂ q) hh 0
  dsimp only [f₀,s,H]; nlinarith only [h1,h2,h3]
 have hf₁ : h*f₁≤h*(A*H)-24/25 := by
  have h1 := hzero q χ (δ:=h) (t:=t) hh hh' {z}
   (fun u hu => by obtain rfl := Finset.mem_singleton.mp hu; exact ⟨sz,hzn⟩)
  simp only [principalFlag,ite_eq_right hχ,zero_div,Complex.zero_re,add_zero,Finset.sum_singleton] at h1
  dsimp only [f₁,s,H]; nlinarith only [mul_le_mul_of_nonneg_left h1 hh.le,hzs]
 have hlog₂ := logHeight_two_mul_le (q:=q) t
 have htwo := hzero q (χ^2) (δ:=h) (t:=2*t) hh hh' ∅ (by simp)
 simp only [Finset.sum_empty,sub_zero] at htwo
 have h₂' : h*f₂ ≤ 2*(h*(A*H))+h*(principalFlag (χ^2)/(GoldbachZeroFree.line s (2*t)-1)).re := by
  dsimp only [f₂,H,s]; nlinarith only [mul_le_mul_of_nonneg_left htwo hh.le,
   mul_le_mul_of_nonneg_left hlog₂ (mul_nonneg hh.le hA.le)]
 have htrig := logDerivative_three_nonneg χ (σ:=s) (by dsimp [s]; linarith) t
 change 0≤3*f₀+4*f₁+f₂ at htrig
 have hhtrig := mul_nonneg hh.le htrig
 by_cases hχ₂ : χ^2=1
 ·by_cases hbig : h ≤ |t|
  ·have h2 := scaled_pole_away (χ^2) hh hbig
   nlinarith only [hhtrig,hf₀,hf₁,h₂',h2,hAH]
  ·obtain ⟨hzc,hzcs⟩ := hconj (le_of_not_ge hbig)
   have hinv : χ⁻¹=χ := calc
    _ = χ⁻¹*χ^2 := by rw [hχ₂,mul_one]
    _ = _ := by group
   have ht := hexcept.resolve_left (fun hn => hn hχ₂)
   have heq : conj z=GoldbachZeroFree.line z.re (-t) := by apply Complex.ext <;> simp [GoldbachZeroFree.line,t]
   have hzr : regularizedL χ (GoldbachZeroFree.line z.re (-t))=0 := by
    have hline (u : ℝ) : GoldbachTwistedMellin.line z.re u = GoldbachZeroFree.line z.re u := by
      apply Complex.ext <;> simp [GoldbachTwistedMellin.line,GoldbachZeroFree.line,Complex.mul_re,Complex.mul_im]
    have hh := GoldbachPintzWeightedFormula.regularizedL_inv_conj_line_zero χ hχ (σ := z.re) (t := t)
      (by rwa [hline,← hz])
    rw [hinv,hline] at hh; exact hh
   have hne : z≠conj z := by intro he; have := congrArg Complex.im he; simp at this; exact ht (by linarith)
   have hv (u : ℂ) (hu : u∈({z,conj z}:Finset ℂ)) : regularizedL χ u=0 ∧ ‖u-GoldbachZeroFree.line 2 t‖≤3/2 := by
    rcases Finset.mem_insert.mp hu with rfl|h
    ·exact ⟨sz,hzn⟩
    ·obtain rfl := Finset.mem_singleton.mp h
     exact ⟨heq.symm ▸ hzr,by rwa [heq]⟩
   have h1 := hzero q χ (δ:=h) (t:=t) hh hh' _ hv
   simp only [principalFlag,ite_eq_right hχ,zero_div,Complex.zero_re,add_zero,
    Finset.sum_insert (by simpa using hne : z∉({conj z}:Finset ℂ)),Finset.sum_singleton] at h1
   rw [←heq] at hzcs
   have h2 := scaled_pole_bound (χ^2) hh (2*t)
   change f₁ ≤ A*H-(((1:ℂ)/(GoldbachZeroFree.line s t-z)).re+((1:ℂ)/(GoldbachZeroFree.line s t-conj z)).re) at h1
   nlinarith only [hhtrig,hf₀,h₂',h2,hAH,hzs,hzcs,mul_le_mul_of_nonneg_left h1 hh.le]
 ·have he : principalFlag (χ^2)=0 := by simp only [principalFlag,ite_eq_right hχ₂]
  rw [he,zero_div,Complex.zero_re,mul_zero,add_zero] at h₂'
  nlinarith only [hhtrig,hf₀,hf₁,h₂',hAH]
end

/-- A logarithmic zero-free gap, uniform over primitive characters. The real
quadratic case is supplied by the verified Landau--Siegel exclusion; the pole
and the pole of the square are treated separately in the trigonometric argument. -/
theorem primitive_gap : ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → ∀ z : ℂ, regularizedL χ z = 0 → c/logHeight r z.im ≤ 1-z.re := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨A,hA,hn⟩ := nonprincipal_gap
  obtain ⟨B,hB,hp⟩ := principal_logarithmic_zero_free
  obtain ⟨D,hD,hr⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  let c := min A (min B D)
  have hc : 0 < c := lt_min hA (lt_min hB hD)
  refine ⟨c,hc,?_⟩
  intro r inst χ hprim z hzero
  have hheight := zero_lt_one.trans_le (Goldbach.logHeight_ge_one r z.im)
  have hz : z.re < 1 := lt_of_not_ge (fun h => regularizedL_ne_zero_ge_one χ h hzero)
  by_cases hχ : χ=1
  · have hlev : r = 1 := hprim.symm.trans (hχ ▸ DirichletCharacter.conductor_one (R := ℂ))
    subst r; subst χ
    have hd : B/logHeight 1 z.im ≤ 1-z.re := le_of_not_gt (fun h => hp z (by linarith only [h]) hzero)
    exact (div_le_div_of_nonneg_right ((min_le_right A _).trans (min_le_left B D)) hheight.le).trans hd
  by_cases hcase : χ^2≠1 ∨ z.im≠0
  · exact (div_le_div_of_nonneg_right (min_le_left A _) hheight.le).trans (hn r χ hχ z hz hcase hzero)
  obtain ⟨hquad,hreal⟩ := not_or.mp hcase
  have hi : z.im = 0 := not_not.mp hreal
  have heq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hzL : χ.LFunction (z.re : ℂ) = 0 := by simpa [heq,regularizedL,hχ] using hzero
  have hd : D/Real.log ((r : ℝ)+2) ≤ 1-z.re := by
    by_contra! h
    exact hr r χ z.re (not_not.mp hquad) (by linarith only [h]) hz hzL
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hlog : Real.log ((r : ℝ)+2) ≤ logHeight r z.im := by
    unfold logHeight; rw [hi,abs_zero,add_zero]
    exact Real.log_le_log (by positivity) (by linarith only [hr1])
  have hl : 0 < Real.log ((r : ℝ)+2) := Real.log_pos (by linarith only [hr1])
  exact ((div_le_div_of_nonneg_right ((min_le_right A _).trans (min_le_right B D)) hheight.le).trans
    (div_le_div_of_nonneg_left hD.le hl hlog)).trans hd

/-- No surviving zero, even in an imprimitive row, can have simultaneously
small primitive conductor and ordinate. Their logarithmic height must exceed a
constant times log X / log log X. -/
theorem escaping_height : ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (κ δ : ℝ) (P q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ z ∈ remaining κ δ X P q χ,
    b*Real.log X/Real.log (Real.log X) < logHeight χ.conductor z.im := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨c,hc,hfree⟩ := primitive_gap
  let b := min (1/5 : ℝ) (c/3000)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  refine ⟨b,hb,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2 : ℕ)] with X hlarge hX κ δ P q inst χ z hz
  let x : ℝ := X
  let r := χ.conductor
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hr : (1 : ℝ) ≤ r := by dsimp [r]; exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0<X by omega)
  have hlog : 0 < Real.log x := (Real.exp_pos _).trans_le hlarge
  have hll : 1 ≤ Real.log (Real.log x) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hlarge
  have hll0 := zero_lt_one.trans_le hll
  obtain ⟨hs,hnot⟩ := mem_filter.mp hz
  have hmem := (mem_filter.mp (mem_filter.mp hs).1).1
  change z ∈ exceptionalZeros χ (heightCut x) at hmem
  rw [exceptionalZeros_primitive χ (heightCut x)] at hmem
  have hd := hfree r χ.primitiveCharacter χ.primitiveCharacter_isPrimitive z ((mem_exceptionalZeros _ _ _).mp hmem).2.2
  have hgp : 0 < logHeight r z.im := zero_lt_one.trans_le (Goldbach.logHeight_ge_one _ _)
  by_cases hcomp : (r : ℝ)^2*(1+|z.im|) ≤ resolution X
  · have hnear : 1-farGap x < z.re := lt_of_not_ge (fun h => hnot ⟨hcomp,h⟩)
    have hlt : c/logHeight r z.im < 3000*Real.log (Real.log x)/Real.log x := hd.trans_lt (by change _ < farGap x; linarith only [hnear])
    have hcross := (div_lt_div_iff₀ hgp hlog).mp hlt
    apply (div_lt_iff₀ hll0).mpr
    have hnum := mul_le_mul_of_nonneg_right (min_le_right (1/5 : ℝ) (c/3000)) hlog.le
    change b*Real.log x < logHeight r z.im*Real.log (Real.log x)
    dsimp only [b]; linarith only [hcross,hnum]
  · have hgt := lt_of_not_ge hcomp
    let t := |z.im|
    have ht0 : 0 ≤ t := abs_nonneg _
    have hlocal : (1+t : ℝ) ≤ (2*(2+t))^2 := by nlinarith only [sq_nonneg t,ht0]
    have ht' : resolution X < (2*(r : ℝ)*(2+t))^2 := hgt.trans_le
      ((mul_le_mul_of_nonneg_left hlocal (sq_nonneg (r : ℝ))).trans_eq (by ring))
    have hgt' := Real.log_lt_log (Real.rpow_pos_of_pos hx (497/1000 : ℝ)) ht'
    change Real.log (x^(497/1000 : ℝ)) < Real.log ((2*(r : ℝ)*(2+t))^2) at hgt'
    rw [Real.log_rpow hx,Real.log_pow] at hgt'
    change 497/1000*Real.log x < (2 : ℝ)*logHeight r z.im at hgt'
    have hbd : b*Real.log x ≤ (1/5)*Real.log x := mul_le_mul_of_nonneg_right (min_le_left _ _) hlog.le
    exact (div_le_self (mul_nonneg hb.le hlog.le) hll).trans_lt (by linarith only [hbd,hgt',hlog])

private theorem farGap_small (b : ℝ) (hb : 0 < b) : ∀ᶠ X : ℕ in atTop, farGap X ≤ b := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := Real.isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ)< b/3000)
  filter_upwards [ht.eventually h,ht.eventually_ge_atTop 1] with X hX h1
  change 1 ≤ Real.log (X : ℝ) at h1
  have hl : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le h1
  change ‖Real.log (Real.log (X : ℝ))‖ ≤ b/3000*‖Real.log (X : ℝ)‖ at hX
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),Real.norm_of_nonneg hl.le] at hX
  exact (div_le_iff₀ hl).mpr (by linarith only [hX])

open GoldbachTypeII GoldbachPintzScales GoldbachPintzFamily GoldbachPrincipalPintz

/-- The entire near-one family (before any conductor selection for a given
target) has only polylogarithmically many primitive zero occurrences, including
multiplicity. The conductor-one term is counted separately and only once. -/
theorem near_one_mass : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (∑ i ∈ familyZeroTags X (1-farGap X) ((X : ℝ)/2), (order i : ℝ)) +
    (∑ z ∈ (exceptionalZeros (1 : DirichletCharacter ℂ 1) (heightCut (X : ℝ))).filter
      (fun z => 1-farGap X ≤ z.re ∧ |z.im| ≤ (X : ℝ)/2),
      (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤ C*(Real.log X)^(21210 : ℝ) := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  obtain ⟨A,hA,hnp⟩ := nonprincipal_logfree_density
  obtain ⟨B,H₀,hB,hpr⟩ := principal_logfree_density_near (by norm_num : (0 : ℝ) < 6000)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ht.eventually hpr,ht.eventually farGap_eventually,farGap_small loss (by norm_num [loss]),
    ht.eventually_ge_atTop (2*H₀),hlog.eventually_ge_atTop 2,eventually_ge_atTop (4 : ℕ)] with X hprX hfg hfl hX₀ hl hX
  let x : ℝ := X
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ X by omega)
  have hx1 : 1 ≤ x := by linarith only [hx2]
  have hx := zero_lt_one.trans_le hx1
  have hlx : 0 < Real.log x := by change 2 ≤ Real.log x at hl; linarith only [hl]
  have hll : 0 < Real.log (Real.log x) := Real.log_pos (by change 2 ≤ Real.log x at hl; linarith only [hl])
  let u := (1+1/100 : ℝ)*farGap x
  have hu : 0 ≤ u := mul_nonneg (by norm_num) hfg.1
  have hT : 0 ≤ x/2 := by positivity
  have hTX : x/2+1 ≤ x := by linarith only [hx2]
  have hbase : x^3*(x/2+1)^4 ≤ x^7 := by
    calc
      _ ≤ x^3*x^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTX 4) (by positivity)
      _ = _ := by ring
  have hid : (x^7)^u = (Real.log x)^(21210 : ℝ) := by
    rw [← Real.rpow_natCast_mul hx.le 7,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hlx]
    congr 1
    dsimp [u,farGap]; field_simp; ring
  let D := familyZeroTags X (1-farGap x) (x/2)
  have hD := hnp X (by omega) hfg.1 hfl hT D Subset.rfl
  let Z := (exceptionalZeros (1 : DirichletCharacter ℂ 1) (heightCut x)).filter
    (fun z => 1-farGap x ≤ z.re ∧ |z.im| ≤ x/2)
  have hZ := hprX hfg.1 hfl (by linarith only [hx2] : 1 ≤ x/2) (by change 2*H₀ ≤ x at hX₀; linarith only [hX₀]) hTX Z (by
    intro z hz
    obtain ⟨hm,hre,him⟩ := mem_filter.mp hz
    have hg := ((mem_exceptionalZeros _ _ _).mp hm).2.2
    refine ⟨hre,him,hg,?_⟩
    change 1-3000*Real.log (Real.log x)/Real.log x ≤ z.re at hre
    change 1-z.re < 6000*Real.log (Real.log x)/Real.log x
    rw [mul_div_assoc] at hre ⊢
    have hpos : 0 < Real.log (Real.log x)/Real.log x := div_pos hll hlx
    linarith only [hre,hpos])
  have hbase' : (x/2+1)^4 ≤ x^7 := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx1 (n := 3))).trans hbase
  change (∑ i ∈ D, (order i : ℝ))+(∑ z ∈ Z, _) ≤ (A+B)*(Real.log x)^(21210 : ℝ)
  rw [← hid,add_mul]
  exact add_le_add (hD.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hu) hA.le))
    (hZ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase' hu) hB.le))

end EscapingZeros

end DensityRange

end ConductorStrip

namespace CriticalLine

/-- The half-plane form used by the platform's Dirichlet GRH theorem. -/
abbrev HalfPlane := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  1/2 < z.re → (χ ≠ 1 ∨ z ≠ 1) → χ.LFunction z ≠ 0

/-- Regularization at the principal pole is essential when removing every
exceptional zero, including those in imprimitive rows. -/
theorem exceptional_empty (hf : HalfPlane) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    exceptionalZeros χ T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hr,_,hzero⟩ := (mem_exceptionalZeros _ _ _).mp hz
  by_cases hz1 : z=1
  · subst z; exact Goldbach.regularizedL_ne_zero_at_one χ hzero
  have hn := hf q χ z hr (Or.inr hz1)
  by_cases hχ : χ=1
  · subst χ
    exact (mul_ne_zero (sub_ne_zero.mpr hz1) hn) (by simpa only [regularizedL,ite_true,
      DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1] using hzero)
  · exact hn (by simpa only [regularizedL,ite_eq_right hχ] using hzero)

/-- In the widened signed model only the double pole survives. -/
theorem correction_zero (hf : HalfPlane) (κ δ : ℝ) (X P m : ℕ) : ConductorStrip.correction κ δ X P m = 0 := by
  let Z := ConductorStrip.selected κ δ X P
  have hz (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Z q χ = ∅ := by
    simp only [Z,ConductorStrip.selected,kept,exceptional_empty hf,filter_empty]
  have hmode (q : ℕ) [NeZero q] (i : Mode q) (hi : i ∈ modes Z q) : i=none := by
    rcases i with _|⟨χ,z⟩
    · rfl
    · have hm := (mem_insertNone.mp hi) _ (Option.mem_def.mpr rfl)
      exact False.elim (notMem_empty _ (hz q χ ▸ (mem_sigma.mp hm).2))
  unfold ConductorStrip.correction nonpoleOn
  apply sum_eq_zero
  intro q hq
  have hq0 : q ≠ 0 := (show 0 < q from (mem_Icc.mp hq).1).ne'
  let _ : NeZero q := ⟨hq0⟩
  rw [dite_eq_left hq0]
  apply sum_eq_zero
  intro ij hij
  obtain ⟨hne,ha⟩ := mem_erase.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp ha).1
  exact False.elim (hne (Prod.ext (hmode q _ hi) (hmode q _ hj)))

/-- Uniform positivity of the widened major arcs at every even central total. -/
theorem wide_floor (hf : HalfPlane) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m → c*(X : ℝ) ≤ (WideArcs.coefficient (WideArcs.arcs X) X m).re := by
  obtain ⟨c,hc,h⟩ := ConductorStrip.global_wide_floor (κ := 1) (δ := 1) (by norm_num) le_rfl (by norm_num)
  refine ⟨c,hc,?_⟩
  simpa only [correction_zero hf,Complex.zero_re,add_zero] using h

/-- The one-sided spectral requirement in the original reduction is discharged
exactly. The gap condition concerns the actual task exceptions. -/
theorem target_of_gaps (hf : HalfPlane) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 2/5)
    (hg : ∀ᶠ X : ℕ in atTop, ((Gaps.popular (WideArcs.centralTask X) ((X : ℝ)^γ)).card : ℝ) ≤ (X : ℝ)^γ) : Target := by
  apply ConductorStrip.target_of_selected_sum_and_gaps (κ := 1) (δ := 1) (by norm_num) le_rfl (by norm_num) hγ hγ' _ hg
  intro ε hε
  exact Eventually.of_forall fun X => by
    simp only [correction_zero hf,sum_const_zero,Complex.zero_re]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg X)) (Real.sqrt_nonneg _))

end CriticalLine

end WideCharacters

namespace EndpointEnergy
open Finset Filter MeasureTheory AddCircle GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer
open scoped Topology Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The critical-strip form of Dirichlet GRH used in the primitive Mellin estimate. -/
abbrev ZerosOnLine := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

private def L (x : ℝ) := 2 + Real.log ((3+4*Real.pi)*x)

private theorem log_bounds {x : ℝ} (hx : 1 ≤ x) : 1 ≤ L x ∧ Real.log x + 2 ≤ L x := by
  have hf : 1 ≤ 3+4*Real.pi := by linarith [Real.pi_pos]
  have h := Real.log_le_log (zero_lt_one.trans_le hx) (le_mul_of_one_le_left (by linarith : 0 ≤ x) hf)
  dsimp [L]; constructor <;> linarith [Real.log_nonneg hx]

/-- Keep the logarithm in the verified primitive Laplace-transform estimate when passing
through character orthogonality. The uniform constant is independent of the scale. -/
private theorem rational_error (hgrh : ZerosOnLine) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (i : ℕ × ℕ) (b : ℝ), 256 ≤ X → 0 < i.1 → i.2.Coprime i.1 →
      (i.1 : ℝ) ≤ Real.sqrt X → |b| ≤ (2/Real.sqrt X)/i.1 →
      ‖positiveFrequencySeries (mangoldtWeight X) ((b+arcCenter i : ℝ) : AddCircle (1 : ℝ)) -
        majorProfile X i.1 b‖ ≤ C*X^(3/4 : ℝ)*L X := by
  obtain ⟨C,hC,hprim⟩ := primitive_smoothedTwist_bound
  let K := Real.sqrt (1+4*Real.pi)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2/Real.log 2+C*K,by positivity,?_⟩
  rintro X ⟨q,a⟩ b hX hq hcop hqs hb
  let _ : NeZero q := ⟨hq.ne'⟩
  let z : ℂ := ((X⁻¹ : ℝ) : ℂ)-2*(Real.pi : ℂ)*(b : ℂ)*Complex.I
  let T := ‖z‖/z.re
  let U := ‖z‖^(-(1/2) : ℝ)*T
  let P := X^(1/4 : ℝ)
  have hx1 : 1 ≤ X := by linarith
  have hx := zero_lt_one.trans_le hx1
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hroot : 16 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hx.le).2 (by norm_num; linarith)
  have hrX : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hx1)
  have hz : z.re = X⁻¹ := by simp [z,Complex.mul_re,Complex.mul_im]
  have hzr : 0 < z.re := hz ▸ inv_pos.mpr hx
  have hzn : ‖z‖ ≤ 1 := by
    have hβ : |b| ≤ 1/8 := hb.trans ((div_le_self (by positivity) hq1).trans
      ((div_le_iff₀ (Real.sqrt_pos.mpr hx)).mpr (by linarith only [hroot])))
    have hi : X⁻¹ ≤ 1/256 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hX
    have hn : ‖z‖ ≤ X⁻¹+2*Real.pi*|b| := by
      apply (norm_sub_le _ _).trans_eq
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos Real.pi_pos]
    nlinarith only [hn,hi,mul_le_mul_of_nonneg_left hβ (show 0 ≤ 2*Real.pi by positivity),Real.pi_lt_d2]
  have hT : 1 ≤ T := (one_le_div hzr).mpr (Complex.re_le_norm z)
  have hU : 0 ≤ U := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
  have hL : 0 < L X := zero_lt_one.trans_le (log_bounds hx1).1
  have hm := mellin_scale_on_dirichlet_arc hx1 hq hqs hb
  change Real.sqrt q * U ≤ K*X^(3/4 : ℝ) ∧ (q : ℝ)*(2+T) ≤ (3+4*Real.pi)*Real.sqrt X at hm
  let w := arcDampedWeight z
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have hp (d : ℕ) [NeZero d] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive) :
      ‖sequenceTwist χ w-(@ite ℂ (χ=1) (FunLike.toDecidableEq χ 1) z⁻¹ 0)‖ ≤ C*U*L X := by
    have he : sequenceTwist χ w = smoothedTwist χ z := by
      simp only [sequenceTwist,smoothedTwist,w,arcDampedWeight,mul_assoc]
    rw [he]
    apply (hprim d χ hχ (hgrh d χ) z hzr hzn).trans
    have hdq : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
    have hh := (mul_le_mul_of_nonneg_right hdq (by linarith : 0 ≤ 2+T)).trans
      (hm.2.trans (mul_le_mul_of_nonneg_left hrX (by positivity)))
    have hl := Real.log_le_log (mul_pos (by exact_mod_cast NeZero.pos d) (by linarith : 0 < 2+T)) hh
    exact mul_le_mul_of_nonneg_left (by dsimp [L]; linarith only [hl]) (mul_nonneg hC.le hU)
  have hs := additive_from_primitive q (rationalAdditivePhase q a) (norm_rationalAdditivePhase q a)
    hx1 w hw z⁻¹ (C*U*L X) (by positivity) hp
  have hP : 1 ≤ P := Real.one_le_rpow hx1 (by norm_num)
  have hφ := Real.sqrt_le_sqrt (show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q)
  have hPq : Real.sqrt q ≤ P := (Real.sqrt_le_sqrt hqs).trans_eq (by
    dsimp [P]; simp_rw [Real.sqrt_eq_rpow]; rw [← Real.rpow_mul hx.le]; norm_num)
  have hbad : badMass q X ≤ Real.sqrt X/Real.log 2 * L X := by
    apply (badMass_bound q hx1).trans
    apply mul_le_mul (div_le_div_of_nonneg_right ((Real.log_le_self hqr.le).trans hqs) htwo.le)
      (by linarith only [(log_bounds hx1).2]) (by linarith [Real.log_nonneg hx1]) (by positivity)
  have hbad0 : 0 ≤ badMass q X := tsum_nonneg fun n => by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]
  have hpower : P * Real.sqrt X = X^(3/4 : ℝ) := by
    dsimp [P]; rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]; norm_num
  have hsmall : (1+Real.sqrt q.totient)*badMass q X ≤ (2/Real.log 2)*X^(3/4 : ℝ)*L X := by
    have hsize : 1+Real.sqrt q.totient ≤ 2*P := by linarith only [hP,hφ.trans hPq]
    apply (mul_le_mul hsize hbad hbad0 (by positivity)).trans_eq
    rw [← hpower]; ring
  have hbig := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hφ hU).trans hm.1) hC.le) hL.le
  dsimp only at hs ⊢
  rw [rationalAdditive_principal q a hcop] at hs
  rw [local_mangoldt_sum,majorProfile,div_eq_mul_inv _ (((X⁻¹ : ℝ) : ℂ)-2*(Real.pi : ℂ)*(b : ℂ)*Complex.I)]
  change ‖(∑' n : ℕ, rationalAdditivePhase q a n*w n)-_‖ ≤ _
  apply hs.trans
  linarith only [hsmall,hbig]

private theorem totient_log {x : ℝ} {q : ℕ} (hx : 1 ≤ x) (hq : 0 < q) (hqx : (q : ℝ) ≤ x) :
    (q : ℝ)/q.totient ≤ 4*L x := by
  have hq2 : 0 < (q : ℝ)+2 := by positivity
  have hconst : 3 ≤ 3+4*Real.pi := by linarith [Real.pi_pos]
  have hh : (q : ℝ)+2 ≤ (3+4*Real.pi)*x := (show (q : ℝ)+2 ≤ 3*x by linarith).trans
    (mul_le_mul_of_nonneg_right hconst (by linarith))
  have h := DeepThreeQuarters.totient_ratio_le_four_log q hq
  push_cast at h
  dsimp only [L]; linarith only [h,Real.log_le_log hq2 hh]

private theorem model_mass {X : ℝ} {Q : ℕ} (hx : 1 ≤ X) (hq : 0 < Q) (hQ : (Q : ℝ) ≤ X)
    (hsep : 2*(Q : ℝ)*Q < X) :
    (∫ t, ‖arcModel X Q Q (majorProfile X) t‖^2 ∂haarAddCircle) ≤ 4*Real.pi*X*(L X)^2 := by
  let _ : GoldbachMajorCutoff := initialMajorCutoff
  have hx0 := zero_lt_one.trans_le hx
  have hL : 0 < L X := zero_lt_one.trans_le (log_bounds hx).1
  rw [arcModel_energy X Q Q _ (majorProfile_continuous hx0) hx0 (Nat.cast_nonneg _) hsep,sum_arcIndices]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (Real.pi*X)*(q.totient : ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hqIn
      have hq0 : 0 < q := (mem_Icc.mp hqIn).1
      have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
      have hc : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
        simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
      simp only [sum_const,nsmul_eq_mul,hc]
      have h := majorProfile_interval_energy hx0 hq0 (h:=arcWidth X Q q)
        (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hx0.le))
      apply (mul_le_mul_of_nonneg_left h hφ.le).trans_eq
      field_simp
    _ ≤ ∑ q ∈ Icc 1 Q, ((Real.pi*X)*(4*L X))*(q : ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hqIn
      have hm := mem_Icc.mp hqIn
      have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hm.1
      have hh := totient_log hx hm.1 ((Nat.cast_le.mpr hm.2).trans hQ)
      have hφ : (q.totient : ℝ)⁻¹ ≤ (4*L X)/(q : ℝ) := (le_div_iff₀ hqr).mpr (by
        simpa only [div_eq_mul_inv,mul_comm] using hh)
      apply (mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ Real.pi*X)).trans_eq
      ring
    _ = ((Real.pi*X)*(4*L X))*GoldbachConductorRegroup.reciprocalSum Q := by
      rw [← mul_sum]; rfl
    _ ≤ ((Real.pi*X)*(4*L X))*L X := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (GoldbachConductorRegroup.reciprocalSum_le Q).trans
      linarith only [Real.log_le_log (Nat.cast_pos.mpr hq) hQ,(log_bounds hx).2]
    _ = _ := by ring

private abbrev actual (X : ℝ) := positiveFrequencySeries (mangoldtWeight X)
private abbrev model (X : ℝ) (Q : ℕ) := arcModel X Q Q (majorProfile X)

/-- The same Dirichlet cutoffs give a uniform error and two quadratic masses with
explicit logarithmic costs at the critical exponents. -/
private theorem arc_estimates (hgrh : ZerosOnLine) (P₀ : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ, P₀ ≤ Q ∧ (X : ℝ) ≤ (Q : ℝ)^4 ∧ 2*(Q : ℝ)*Q < X ∧
      (∀ t, ‖actual X t-model X Q t‖ ≤ C*(X : ℝ)^(3/4 : ℝ)*L X) ∧
      (∫ t, ‖actual X t‖^2 ∂haarAddCircle) + (∫ t, ‖model X Q t‖^2 ∂haarAddCircle)
        ≤ (2+4*Real.pi)*(X : ℝ)*(L X)^2 := by
  obtain ⟨C,hC,hloc⟩ := rational_error hgrh
  obtain ⟨X₀,_,hcut⟩ := exists_arc_cutoffs P₀
  refine ⟨C+4,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max 256 X₀)] with X hX
  let x : ℝ := X
  have h256 : 256 ≤ x := (le_max_left ..).trans hX
  have hx1 : 1 ≤ x := by linarith
  have hx := zero_lt_one.trans_le hx1
  have hL : 0 < L x := zero_lt_one.trans_le (log_bounds hx1).1
  obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ := hcut x ((le_max_right ..).trans hX)
  have hsx := Real.sqrt_le_self_iff.mpr (Or.inr hx1)
  have hQx := ((Nat.cast_le.mpr hQM).trans hMs).trans hsx
  refine ⟨Q,hPQ,hpow,hs,?_,?_⟩
  · have h := global_error_of_rational_approximations (actual x) (majorProfile x) hx (Nat.cast_nonneg Q) hs
      (hQ.trans_le hQM) hQM hdir hwidth (A:=C*x^(3/4 : ℝ)*L x) (B:=4*L x*x^(3/4 : ℝ)) (by positivity)
      (fun i hi b hb => by
        obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
        exact hloc x i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
      (fun i hi b _ hminor => by
        obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
        apply (minor_profile_le_ratio hx hq hQ hminor).trans
        exact mul_le_mul (totient_log hx1 hq (((Nat.cast_le.mpr hqM).trans hMs).trans hsx)) hsize
          (div_nonneg hx.le (Nat.cast_nonneg _)) (by positivity))
    intro t; exact (h t).trans_eq (by ring)
  · have hF := mangoldt_series_energy hx1
    have hV := model_mass hx1 hQ hQx hs
    have hl : 0 ≤ Real.log x+2 := by linarith [Real.log_nonneg hx1]
    have hr := mul_le_mul (pow_le_pow_left₀ hl (log_bounds hx1).2 2) (show x+1 ≤ 2*x by linarith)
      (show 0 ≤ x+1 by positivity) (sq_nonneg (L x))
    exact (add_le_add (hF.trans hr) hV).trans_eq (by ring)

private abbrev coeff (F : AddCircle (1 : ℝ) → ℂ) (n : ℕ) := fourierCoeff (fun t => (F t)^2) (n : ℤ)

/-- At a missing even total the real part of the model minus the Mangoldt
coefficient is positive on the entire upper half of the interval. -/
private theorem deficit : ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
    P₀ ≤ Q → (N : ℝ) ≤ (Q : ℝ)^4 → 2*(Q : ℝ)*Q < N → ∀ n : ℕ,
    (N : ℝ)/2 ≤ n → n ≤ N → Bad n → c*N ≤ (coeff (model N Q) n - coeff (actual N) n).re := by
  obtain ⟨A,hA,hErr⟩ := majorArcCoefficient_error (by norm_num : 0 < (1/16 : ℝ))
  obtain ⟨P₀,hPos⟩ := truncated_singular_positive
  let c := Real.exp (-1)/16
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N₁,hprime⟩ := exceptional_mangoldt_eventually c hc
  have ht := (tendsto_rpow_atTop (show 0 < (1/16 : ℝ) by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨c,hc,max 1 P₀,?_⟩
  filter_upwards [ht.eventually_ge_atTop (2*A/c),eventually_ge_atTop (max 1 (2*N₁))] with N hlarge hN Q hQ hsize hsep n hn hnN hbad
  let x : ℝ := N
  let v := x^(1/16 : ℝ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ N by omega)
  have hx := zero_lt_one.trans_le hx1
  have hq : 0 < Q := by omega
  have hqr : 0 < (Q : ℝ) := Nat.cast_pos.mpr hq
  have hnr : 0 < n := lt_of_lt_of_le (by decide : 0 < 4) hbad.1
  have hnX : (n : ℝ) ≤ x := Nat.cast_le.mpr hnN
  have hN₁ : N₁ ≤ n := by
    have hh : N ≤ 2*n := by exact_mod_cast (show (N : ℝ) ≤ 2*(n : ℝ) by linarith only [hn])
    omega
  have hq4 : n ≤ Q^4 := by exact_mod_cast hnX.trans hsize
  have hr := Real.rpow_le_rpow hx.le hsize (by norm_num : 0 ≤ (1/8 : ℝ))
  have hroot : v^2 ≤ Real.sqrt Q := by
    dsimp [v]; rw [← Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast_mul hqr.le] at hr
    norm_num at hr ⊢; exact hr
  have hscale : 2*A ≤ c*v := by
    change 2*A/c ≤ v at hlarge
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hlarge
  have hnum : 2*(A*(n : ℝ)^(1/16 : ℝ)) ≤ c*Real.sqrt Q := calc
    _ ≤ (c*v)*v := by
      rw [← mul_assoc]; exact mul_le_mul hscale (Real.rpow_le_rpow (Nat.cast_nonneg _) hnX (by norm_num)) (by positivity) (by dsimp [v]; positivity)
    _ ≤ _ := by rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left hroot hc.le
  have herr : 2*x/Real.sqrt Q*(A*(n : ℝ)^(1/16 : ℝ)) ≤ c*x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (Real.sqrt_pos.mpr hqr)]
    linarith only [mul_le_mul_of_nonneg_left hnum hx.le]
  have hsing := hPos Q (by omega) n hnr hq4 hbad.2.1
  have hlow : Real.exp (-1) ≤ Real.exp (-(n : ℝ)/x) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hx).mpr (by linarith only [hnX]))
  have hmain : 4*c*x ≤ truncatedSingular n Q*((n : ℝ)*Real.exp (-(n : ℝ)/x)) := by
    apply le_trans _ (mul_le_mul hsing (mul_le_mul hn hlow (Real.exp_pos _).le (Nat.cast_nonneg _))
      (by positivity) (by linarith only [hsing]))
    dsimp [c]; ring_nf; exact le_rfl
  have he := (Complex.abs_re_le_norm _).trans ((hErr hx hq hnr).trans herr)
  have he' := neg_le_of_abs_le he
  simp only [Complex.sub_re,Complex.ofReal_re] at he'
  have hE : exceptional n := ⟨hbad.1,Nat.even_iff.mp hbad.2.1,zero_pairs_of_bad hbad⟩
  have hnon : 0 ≤ mangoldtConvolution n := sum_nonneg fun _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hwt : Real.exp (-(n : ℝ)/x) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hreal := (mul_le_of_le_one_left hnon hwt).trans ((hprime n hN₁ hE).trans (mul_le_mul_of_nonneg_left hnX hc.le))
  change c*x ≤ (coeff (model x Q) n - coeff (actual x) n).re
  rw [Complex.sub_re,coeff,model,arcModel_coeff_eq_majorArcCoefficient Q n hx hsep (majorProfile_continuous hx),coeff,actual,mangoldt_series_coefficient hx1 n,Complex.ofReal_re]
  change c*x ≤ (majorArcCoefficient x Q n).re - Real.exp (-(n : ℝ)/x)*mangoldtConvolution n
  linarith only [hmain,he',hreal,mul_nonneg hc.le hx.le]

private def mask (S : Finset ℕ) (t : AddCircle (1 : ℝ)) : ℂ := ∑ n ∈ S, fourier (-(n : ℤ)) t

private theorem mask_fourth (S : Finset ℕ) :
    (∫ t, ‖mask S t‖^4 ∂haarAddCircle) = (S.addEnergy S : ℝ) := by
  rw [integral_haarAddCircle,inv_one,one_smul]
  have h := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun t => ‖mask S t‖^4)
  rw [← h,zero_add]
  apply Eq.trans _ (fourth_eq_energy S)
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun z : ℂ => ‖z‖^4)
  unfold mask
  apply sum_congr rfl
  intro n _
  rw [fourier_coe_apply]
  unfold GoldbachPolynomialMinor205.wave
  apply congrArg Complex.exp
  push_cast
  ring

/-- Split at a level of the exceptional Fourier polynomial while retaining
one supremum for the difference and only quadratic masses for the summands. -/
private theorem split_point {w d s U W : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hds : d ≤ s) (hdu : d ≤ U) (hW : 0 < W) : w*(d*s) ≤ W*s^2 + U^2/W^3*w^4 := by
  by_cases hh : w ≤ W
  · have h := mul_le_mul hh (mul_le_mul_of_nonneg_right hds hs) (mul_nonneg hd hs) hW.le
    nlinarith only [h,mul_nonneg (div_nonneg (sq_nonneg U) (pow_nonneg hW.le 3)) (pow_nonneg hw 4)]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdu hw) (mul_nonneg hs hW.le)
  have h₂ := mul_nonneg (mul_nonneg hw (hd.trans hdu)) (mul_nonneg hs hW.le)
  calc
    _ ≤ (W^2*s^2+U^2*w^2)/W := (le_div_iff₀ hW).mpr (by nlinarith only [h₁,h₂,sq_nonneg (W*s-U*w)])
    _ = W*s^2 + (U^2*w^2)/W := by field_simp
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hW (pow_pos hW 3)]
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le (le_of_not_ge hh) 2)
        (mul_nonneg (mul_nonneg (sq_nonneg U) (sq_nonneg w)) hW.le)]

private def squareDiff (F V : AddCircle (1 : ℝ) → ℂ) (t : AddCircle (1 : ℝ)) := (V t)^2-(F t)^2

private theorem square_integrable {f : AddCircle (1 : ℝ) → ℂ} (h : MemLp f 2 haarAddCircle) :
    Integrable (fun t => (f t)^2) haarAddCircle := by
  simpa only [pow_two,Pi.mul_apply] using (memLp_one_iff_integrable.mp (h.fun_mul h : MemLp (fun t => f t*f t) 1 haarAddCircle))

private theorem summed_coeff (S : Finset ℕ) (F V : AddCircle (1 : ℝ) → ℂ)
    (hF : MemLp F 2 haarAddCircle) (hV : MemLp V 2 haarAddCircle) :
    (∑ n ∈ S, (coeff V n - coeff F n)) = ∫ t, mask S t*squareDiff F V t ∂haarAddCircle := by
  let D := squareDiff F V
  have hvi := square_integrable hV
  have hfi := square_integrable hF
  have hD : Integrable D haarAddCircle := hvi.sub hfi
  have each (n : ℕ) : Integrable (fun t => fourier (-(n : ℤ)) t * D t) haarAddCircle := hD.fourier_smul _
  have hid (n : ℕ) : coeff V n - coeff F n = ∫ t, fourier (-(n : ℤ)) t * D t ∂haarAddCircle := by
    simp only [coeff,fourierCoeff,smul_eq_mul,D,squareDiff,mul_sub]
    exact (integral_sub (hvi.fourier_smul _) (hfi.fourier_smul _)).symm
  simp only [hid,mask,sum_mul,integral_finsetSum S (fun n _ => each n),D]

private theorem sum_coeff_fourth (S : Finset ℕ) (F V : AddCircle (1 : ℝ) → ℂ)
    (hF : MemLp F 2 haarAddCircle) (hV : MemLp V 2 haarAddCircle) {A U : ℝ}
    (hA : 0 < A) (herr : ∀ t, ‖F t-V t‖ ≤ U)
    (hmass : 2*((∫ t, ‖F t‖^2 ∂haarAddCircle)+(∫ t, ‖V t‖^2 ∂haarAddCircle)) ≤ A) :
    ‖∑ n ∈ S, (coeff V n - coeff F n)‖^4 ≤ 16*A^3*U^2*(S.addEnergy S : ℝ) := by
  let D := squareDiff F V
  have hD : Integrable D haarAddCircle := (square_integrable hV).sub (square_integrable hF)
  have hInt : Integrable (fun t => mask S t*D t) haarAddCircle := by
    simp only [mask,sum_mul]
    exact integrable_finsetSum S (fun n _ => hD.fourier_smul (-(n : ℤ)))
  have hK : Continuous (mask S) := by unfold mask; fun_prop
  have hK4 : Integrable (fun t => ‖mask S t‖^4) haarAddCircle :=
    (hK.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := fun t => ‖F t‖^2+‖V t‖^2
  have hB : Integrable B haarAddCircle := hF.norm.integrable_sq.add hV.norm.integrable_sq
  have hmass' : 2*(∫ t, B t ∂haarAddCircle) ≤ A := by
    simpa only [B,integral_add hF.norm.integrable_sq hV.norm.integrable_sq] using hmass
  rw [summed_coeff S F V hF hV]
  change ‖∫ t, mask S t*D t ∂haarAddCircle‖^4 ≤ _
  rcases (norm_nonneg (∫ t, mask S t*D t ∂haarAddCircle)).eq_or_lt with hzero | hpos
  · rw [← hzero,zero_pow (by decide : 4 ≠ 0)]; positivity
  apply fourth_from_split hpos hA
  intro W hW
  have hb := hB.const_mul (2*W)
  have hk := hK4.const_mul (U^2/W^3)
  have hpt (t : AddCircle (1 : ℝ)) : ‖mask S t*D t‖ ≤ (2*W)*B t+(U^2/W^3)*‖mask S t‖^4 := by
    let s := ‖F t‖+‖V t‖
    have hs : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs' : s^2 ≤ 2*B t := by dsimp [s,B]; nlinarith only [sq_nonneg (‖F t‖-‖V t‖)]
    have hadd : ‖V t+F t‖ ≤ s := (norm_add_le ..).trans_eq (add_comm ..)
    have hh := split_point (norm_nonneg (mask S t)) (norm_nonneg (F t-V t)) hs (norm_sub_le ..) (herr t) hW
    dsimp only [D,squareDiff]
    rw [norm_mul,sq_sub_sq,norm_mul,norm_sub_rev (V t),mul_comm ‖V t+F t‖]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (norm_nonneg _)) (norm_nonneg _)).trans
    linarith only [hh,mul_le_mul_of_nonneg_left hs' hW.le]
  have hmono := integral_mono hInt.norm (hb.add hk) hpt
  simp only [Pi.add_apply] at hmono
  have hsum := (norm_integral_le_integral_norm (μ := haarAddCircle) (fun t => mask S t*D t)).trans hmono
  have hfirst := integral_const_mul (μ := haarAddCircle) (2*W) B
  have hsecond := (integral_const_mul (μ := haarAddCircle) (U^2/W^3) (fun t => ‖mask S t‖^4)).trans
    (congrArg (fun e : ℝ => U^2/W^3*e) (mask_fourth S))
  have hmain : (2*W)*(∫ t, B t ∂haarAddCircle) ≤ W*A := by
    rw [mul_comm (2 : ℝ) W,mul_assoc]
    exact mul_le_mul_of_nonneg_left hmass' hW.le
  exact (hsum.trans_eq (integral_add hb hk)).trans
    ((congrArg₂ (·+·) hfirst hsecond).le.trans (add_le_add_left hmain _))

/-- At the upper square-root endpoint the loss for every subset is eight logarithms.
The same constant works for all finite subsets at each sufficiently large scale. -/
private theorem upper_half_fourth (hgrh : ZerosOnLine) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ n ∈ S, (N : ℝ)/2 ≤ n ∧ n ≤ N ∧ Bad n) →
      (S.card : ℝ)^4 ≤ K*Real.sqrt N*(L N)^8*(S.addEnergy S : ℝ) := by
  obtain ⟨c,hc,P₀,hfloor⟩ := deficit
  obtain ⟨C,hC,harc⟩ := arc_estimates hgrh P₀
  let B := 2*(2+4*Real.pi)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨16*B^3*C^2/c^4,by positivity,?_⟩
  filter_upwards [harc,hfloor,eventually_ge_atTop (1 : ℕ)] with N hs hf hN S hS
  obtain ⟨Q,hQ,hsize,hsep,hsup,hmass⟩ := hs
  let x : ℝ := N
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx := zero_lt_one.trans_le hx1
  have hL := zero_lt_one.trans_le (log_bounds hx1).1
  have hF : MemLp (actual x) 2 haarAddCircle := (series_continuous (mangoldtWeight_summable hx1)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hV : MemLp (model x Q) 2 haarAddCircle := arcModel_memLp x Q Q _ (majorProfile_continuous hx) _
  have hmass' : 2*((∫ t, ‖actual x t‖^2 ∂haarAddCircle)+(∫ t, ‖model x Q t‖^2 ∂haarAddCircle)) ≤ B*x*(L x)^2 := by
    dsimp only [B]; linarith only [hmass]
  have hfour := sum_coeff_fourth S (actual x) (model x Q) hF hV (U := C*x^(3/4 : ℝ)*L x)
    (by positivity : 0 < B*x*(L x)^2) hsup hmass'
  have hlower : c*x*S.card ≤ ‖∑ n ∈ S, (coeff (model x Q) n - coeff (actual x) n)‖ := calc
    _ = ∑ _n ∈ S, c*x := by simp [mul_comm]
    _ ≤ ∑ n ∈ S, (coeff (model x Q) n - coeff (actual x) n).re := sum_le_sum fun n hn =>
      hf Q hQ hsize hsep n (hS n hn).1 (hS n hn).2.1 (hS n hn).2.2
    _ = (∑ n ∈ S, (coeff (model x Q) n - coeff (actual x) n)).re := by rw [Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _
  have hsqr : (x^(3/4 : ℝ))^2 = x*Real.sqrt x := by
    rw [← Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow,← Real.rpow_one_add' hx.le (by norm_num : (1 : ℝ)+1/2 ≠ 0)]
    norm_num
  have hpow := (pow_le_pow_left₀ (by positivity : 0 ≤ c*x*(S.card : ℝ)) hlower 4).trans hfour
  apply le_of_mul_le_mul_left (a := (c*x)^4) _ (by positivity)
  change (c*x)^4*(S.card : ℝ)^4 ≤ (c*x)^4*(16*B^3*C^2/c^4*Real.sqrt x*(L x)^8*(S.addEnergy S : ℝ))
  rw [← mul_pow]
  apply hpow.trans_eq
  simp only [mul_pow,hsqr]
  field_simp

/-- Uniform energy restriction for every subset of the frozen dyadic block.
Here the logarithmic factor is expressed directly in terms of the task scale. -/
theorem dyadic_fourth (hgrh : ZerosOnLine) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ S ⊆ regionFinset X, (S.card : ℝ)^4 ≤ K*Real.sqrt X*(1+Real.log X)^8*(S.addEnergy S : ℝ) := by
  obtain ⟨B,hB,hh⟩ := upper_half_fourth hgrh
  let A := 2 + Real.log ((3+4*Real.pi)*2)
  have hA : 1 ≤ A := by dsimp [A]; linarith [Real.log_nonneg (show 1 ≤ (3+4*Real.pi)*2 by linarith [Real.pi_pos])]
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨B*Real.sqrt 2*A^8,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop (max 1 N)] with X hX S hS
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  have hl := hN (2*X) (by omega) S (fun n hn => by
    obtain ⟨hi,hb,_⟩ := mem_filter.mp (show n ∈ regionFinset X from hS hn)
    obtain ⟨hlo,hup⟩ := mem_Ioc.mp hi
    refine ⟨?_,hup,hb⟩
    have hle : (X : ℝ) ≤ n := by exact_mod_cast hlo.le
    push_cast; linarith only [hle])
  have hlog := Real.log_nonneg hx1
  have hℓ : L (2*(X : ℝ)) ≤ A*(1+Real.log X) := by
    dsimp [L,A]
    rw [← mul_assoc,Real.log_mul (by positivity : (3+4*Real.pi)*2 ≠ 0) hx.ne']
    rw [← add_assoc]
    change A+Real.log X ≤ A*(1+Real.log X)
    nlinarith only [mul_le_mul_of_nonneg_right hA hlog]
  push_cast at hl
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hl
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (log_bounds (show 1 ≤ 2*(X : ℝ) by linarith)).1) hℓ 8)
    (by positivity : 0 ≤ B*(Real.sqrt 2*Real.sqrt X))) (Nat.cast_nonneg (S.addEnergy S)))
  rw [mul_pow]; ring_nf; exact le_rfl

/-- In particular the task's exceptional count has an explicit polylogarithmic
loss from the square root, with the constant fixed before taking the limit. -/
theorem dyadic_count (hgrh : ZerosOnLine) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ((region X).ncard : ℝ) ≤ K*Real.sqrt X*(1+Real.log X)^8 := by
  obtain ⟨K,hK,h⟩ := dyadic_fourth hgrh
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with X hX
  rw [region_count]
  exact Gaps.card_of_fourth (by positivity) (hX _ Subset.rfl)

end EndpointEnergy

end
end SparseEnergy
end Conjectures.Cuts.DyadicExceptions7f13

/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
The finite Balog–Szemerédi–Gowers argument below is from roos-j/lean-trilinearht,
TrilinearHT/Auto/Prerequisites/BalogSzemerediGowers.lean,
revision 7b4209609e6a7fb9d9935973ee8541495f943660. It uses Mathlib only.
-/
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.SmallDoubling
open scoped BigOperators Pointwise NNReal

/-- Neighborhood in the first part of a finite bipartite relation. -/
noncomputable def bipartiteNeighborhood {α β : Type*} [Fintype α]
    (E : α → β → Prop) (b : β) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => E a b)

/-- The ordinary counting cardinality of the bipartite edge set. -/
noncomputable def bipartiteEdgeCount {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset (α × β)).filter (fun p => E p.1 p.2)).card

/-- The number of common neighbors of an ordered pair of first-part vertices. -/
noncomputable def bipartiteCodegree {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a a' : α) : ℕ := by
  classical
  exact ((Finset.univ : Finset β).filter (fun b => E a b ∧ E a' b)).card

theorem bipartiteCodegree_symm {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a a' : α) : bipartiteCodegree E a a' = bipartiteCodegree E a' a := by
  classical
  unfold bipartiteCodegree
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- Counting edges by their second-part endpoint gives the neighborhood first moment. -/
theorem bipartite_sum_neighborhood_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    ∑ b, (bipartiteNeighborhood E b).card = bipartiteEdgeCount E := by
  classical
  simp only [bipartiteNeighborhood, bipartiteEdgeCount, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Finite Cauchy-Schwarz gives the lower second moment used by dependent random choice. -/
theorem bipartite_edge_sq_le_neighborhood_sq {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    (bipartiteEdgeCount E : ℝ) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun _ => (1 : ℝ)) (fun b => ((bipartiteNeighborhood E b).card : ℝ))
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum, bipartite_sum_neighborhood_card] using h

/-- Source second moment without division, valid also when the part-size bound is zero. -/
theorem bipartite_second_moment_lower {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hη : 0 ≤ η)
    (hβ : Fintype.card β ≤ n) (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    η ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) *
      ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
  have h := bipartite_edge_sq_le_neighborhood_sq E
  have hsq := pow_le_pow_left₀ (mul_nonneg hη (sq_nonneg _)) hedges 2
  have hc : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hβ
  calc
    _ = (η * (n : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (bipartiteEdgeCount E : ℝ) ^ 2 := hsq
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _)))

/-! ### Bad-pair averaging -/

/-- Ordered pairs in a finite set whose common-neighbor count is below a threshold. -/
noncomputable def bipartiteBadPairs {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : Finset (α × α) := by
  classical
  exact (Y ×ˢ Y).filter (fun p => (bipartiteCodegree E p.1 p.2 : ℝ) < τ)

/-- Bad partners of a specified vertex, with ordered-pair convention. -/
noncomputable def bipartiteBadPartners {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (a : α) : Finset α := by
  classical
  exact Y.filter (fun a' => (bipartiteCodegree E a a' : ℝ) < τ)

theorem bipartiteBadPairs_card_eq_sum {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) :
    (bipartiteBadPairs E τ Y).card = ∑ a ∈ Y, (bipartiteBadPartners E τ Y a).card := by
  classical
  simp only [bipartiteBadPairs, bipartiteBadPartners, Finset.card_filter, Finset.sum_product]

open scoped Classical in
theorem bipartiteBadPairs_neighborhood_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (b : β) :
    (bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card =
      ∑ a, ∑ a', if (bipartiteCodegree E a a' : ℝ) < τ then
        (if E a b ∧ E a' b then 1 else 0) else 0 := by
  classical
  simp only [bipartiteBadPairs, bipartiteNeighborhood, Finset.card_filter,
    Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : E a b
  · simp only [ha, ite_true, true_and]
    apply Finset.sum_congr rfl
    intro a' _
    by_cases ha' : E a' b <;>
      by_cases hbad : (bipartiteCodegree E a a' : ℝ) < τ <;> simp [ha', hbad]
  · simp [ha]

/-- A bad ordered pair belongs to exactly its codegree many neighborhoods. -/
theorem bipartite_bad_pairs_double_count {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (τ : ℝ) :
    ∑ b, (bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card =
      ∑ a, ∑ a', if (bipartiteCodegree E a a' : ℝ) < τ then
        bipartiteCodegree E a a' else 0 := by
  classical
  simp_rw [bipartiteBadPairs_neighborhood_card]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  by_cases hbad : (bipartiteCodegree E a a' : ℝ) < τ
  · simp only [hbad, ite_true]
    simp only [bipartiteCodegree, Finset.card_filter]
  · simp [hbad]

/-- The total bad-pair count is at most the codegree threshold times the
number of ordered pairs in the first part. -/
theorem bipartite_bad_pairs_sum_le {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ b, ((bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ 2 * τ := by
  classical
  calc
    _ = ∑ a, ∑ a', ((if (bipartiteCodegree E a a' : ℝ) < τ then
        bipartiteCodegree E a a' else 0 : ℕ) : ℝ) := by
      exact_mod_cast bipartite_bad_pairs_double_count E τ
    _ ≤ ∑ _a : α, ∑ _a' : α, τ := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro a' _
      split_ifs with hbad
      · exact hbad.le
      · simpa only [Nat.cast_zero] using hτ
    _ = _ := by simp; ring

/-- Blueprint `lem:four-paths`, lines 670-674: select an actual neighborhood
whose squared size minus one hundred times its bad ordered pairs is at least
half the density-squared scale. The zero-size case is handled separately by
the final graph theorem, so the sampling step has a positive size bound. -/
theorem bipartite_dense_neighborhood {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ b : β, η ^ 2 * (n : ℝ) ^ 2 / 2 ≤
      ((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := bipartite_second_moment_lower E hη.le hβ hedges
  have hmoment : η ^ 2 * (n : ℝ) ^ 3 ≤
      ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hnr).mp
    nlinarith only [hm]
  have hbad := bipartite_bad_pairs_sum_le E
    (τ := η ^ 2 * n / 100000) (by positivity)
  have hαr : (Fintype.card α : ℝ) ≤ n := by exact_mod_cast hα
  have hβr : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hβ
  have hbad' : ∑ b, ((bipartiteBadPairs E (η ^ 2 * n / 100000)
      (bipartiteNeighborhood E b)).card : ℝ) ≤ η ^ 2 * (n : ℝ) ^ 3 / 100000 := by
    apply hbad.trans
    calc
      _ ≤ (n : ℝ) ^ 2 * (η ^ 2 * n / 100000) := by gcongr
      _ = _ := by ring
  have hepos : 0 < bipartiteEdgeCount E := by
    have h : (0 : ℝ) < bipartiteEdgeCount E :=
      (mul_pos hη (sq_pos_of_pos hnr)).trans_le hedges
    exact_mod_cast h
  have hnonempty : (Finset.univ : Finset β).Nonempty := by
    apply Finset.nonempty_of_sum_ne_zero
      (f := fun b => (bipartiteNeighborhood E b).card)
    rw [bipartite_sum_neighborhood_card]
    exact hepos.ne'
  have hsum : (Fintype.card β : ℝ) * (η ^ 2 * (n : ℝ) ^ 2 / 2) ≤
      ∑ b, (((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hβr (by positivity)).trans
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith only [mul_nonneg (sq_nonneg η) (pow_nonneg hnr.le 3), hnr, hm, hbad']
  have hs : (∑ _b : β, η ^ 2 * (n : ℝ) ^ 2 / 2) ≤
      ∑ b, (((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ)) := by simpa using hsum
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le hnonempty hs
  exact ⟨b, hb⟩

/-! ### Deleting vertices with many bad partners -/

/-- Retain exactly the vertices with at most one quarter of the neighborhood
as bad partners, as in the source deletion step. -/
noncomputable def bipartiteRetained {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : Finset α := by
  classical
  exact Y.filter (fun a => ((bipartiteBadPartners E τ Y a).card : ℝ) ≤ Y.card / 4)

theorem mem_bipartiteRetained {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (a : α) :
    a ∈ bipartiteRetained E τ Y ↔ a ∈ Y ∧
      ((bipartiteBadPartners E τ Y a).card : ℝ) ≤ Y.card / 4 := by
  classical
  simp [bipartiteRetained]

theorem bipartiteRetained_subset {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : bipartiteRetained E τ Y ⊆ Y := by
  intro a ha
  exact ((mem_bipartiteRetained E τ Y a).mp ha).1

open Classical in
/-- Source deletion count: fewer than `|Y|/25` vertices are deleted when
fewer than `|Y|^2/100` ordered pairs are bad. -/
theorem bipartite_deleted_card_lt {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α)
    (hbad : 100 * ((bipartiteBadPairs E τ Y).card : ℝ) < (Y.card : ℝ) ^ 2) :
    ((Y \ bipartiteRetained E τ Y).card : ℝ) < (Y.card : ℝ) / 25 := by
  classical
  have hY : (0 : ℝ) < Y.card := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) Y.card,
      Nat.cast_nonneg (α := ℝ) (bipartiteBadPairs E τ Y).card, hbad]
  have hd : ((Y \ bipartiteRetained E τ Y).card : ℝ) * (Y.card : ℝ) / 4 ≤
      ((bipartiteBadPairs E τ Y).card : ℝ) := by
    calc
      _ = ∑ _a ∈ Y \ bipartiteRetained E τ Y, (Y.card : ℝ) / 4 := by simp; ring
      _ ≤ ∑ a ∈ Y \ bipartiteRetained E τ Y, ((bipartiteBadPartners E τ Y a).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        rcases Finset.mem_sdiff.mp ha with ⟨haY, haN⟩
        exact (lt_of_not_ge (fun h => haN ((mem_bipartiteRetained E τ Y a).mpr
          ⟨haY, h⟩))).le
      _ ≤ ∑ a ∈ Y, ((bipartiteBadPartners E τ Y a).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast (bipartiteBadPairs_card_eq_sum E τ Y).symm
  apply (mul_lt_mul_iff_right₀ hY).mp
  nlinarith only [hd, hbad]

/-- At least twenty-four twenty-fifths of the neighborhood remains. -/
theorem bipartiteRetained_card_lower {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α)
    (hbad : 100 * ((bipartiteBadPairs E τ Y).card : ℝ) < (Y.card : ℝ) ^ 2) :
    24 * (Y.card : ℝ) / 25 < (bipartiteRetained E τ Y).card := by
  classical
  have hd := bipartite_deleted_card_lt E τ Y hbad
  have he : ((Y \ bipartiteRetained E τ Y).card : ℝ) +
      (bipartiteRetained E τ Y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (bipartiteRetained_subset E τ Y)
  linarith only [hd, he]

/-- Blueprint `lem:four-paths`, line 675: the selected neighborhood is large,
and the actual retained set has size at least `eta*n/4`. Every retained vertex
has at most a quarter of the original neighborhood as bad partners. -/
theorem bipartite_dense_retained_neighborhood {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ b : β, η * n / 2 ≤ ((bipartiteNeighborhood E b).card : ℝ) ∧
      η * n / 4 ≤ ((bipartiteRetained E (η ^ 2 * n / 100000)
        (bipartiteNeighborhood E b)).card : ℝ) ∧
      ∀ a ∈ bipartiteRetained E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b),
        ((bipartiteBadPartners E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b) a).card : ℝ) ≤ (bipartiteNeighborhood E b).card / 4 := by
  obtain ⟨b, hb⟩ := bipartite_dense_neighborhood E hn hη hα hβ hedges
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hbad0 := Nat.cast_nonneg (α := ℝ)
    (bipartiteBadPairs E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b)).card
  have hY : η * n / 2 ≤ ((bipartiteNeighborhood E b).card : ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    nlinarith only [sq_nonneg (η * (n : ℝ)), hb]
  have hbad : 100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
      (bipartiteNeighborhood E b)).card : ℝ) < ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
    have hp : 0 < η ^ 2 * (n : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hret := bipartiteRetained_card_lower E (η ^ 2 * n / 100000)
    (bipartiteNeighborhood E b) hbad
  refine ⟨b, hY, ?_, ?_⟩
  · have hx : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le hnr.le
    linarith
  · intro a ha
    exact ((mem_bipartiteRetained E _ _ a).mp ha).2

/-! ### Common middle vertices and four-step paths -/

/-- The common good partners of two retained endpoints inside the original neighborhood. -/
noncomputable def bipartiteCommonGood {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (x y : α) : Finset α := by
  classical
  exact Y \ (bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y)

theorem mem_bipartiteCommonGood {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (x y u : α) :
    u ∈ bipartiteCommonGood E τ Y x y ↔ u ∈ Y ∧
      τ ≤ (bipartiteCodegree E x u : ℝ) ∧ τ ≤ (bipartiteCodegree E y u : ℝ) := by
  classical
  simp only [bipartiteCommonGood, bipartiteBadPartners, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hbad⟩
    exact ⟨hu, le_of_not_gt (fun h => hbad (Or.inl ⟨hu, h⟩)),
      le_of_not_gt (fun h => hbad (Or.inr ⟨hu, h⟩))⟩
  · rintro ⟨hu, hx, hy⟩
    exact ⟨hu, fun h => h.elim (fun h => (not_lt_of_ge hx) h.2)
      (fun h => (not_lt_of_ge hy) h.2)⟩

/-- At least half the original neighborhood is a good partner of both retained endpoints. -/
theorem bipartiteCommonGood_card_lower {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) {x y : α}
    (hx : x ∈ bipartiteRetained E τ Y) (hy : y ∈ bipartiteRetained E τ Y) :
    (Y.card : ℝ) / 2 ≤ (bipartiteCommonGood E τ Y x y).card := by
  classical
  have hsub : bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y ⊆ Y := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu <;>
      exact (Finset.mem_filter.mp hu).1
  have he : ((bipartiteCommonGood E τ Y x y).card : ℝ) +
      (bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hc : ((bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y).card : ℝ) ≤
      (bipartiteBadPartners E τ Y x).card + (bipartiteBadPartners E τ Y y).card := by
    exact_mod_cast Finset.card_union_le (bipartiteBadPartners E τ Y x)
      (bipartiteBadPartners E τ Y y)
  have hxb := ((mem_bipartiteRetained E τ Y x).mp hx).2
  have hyb := ((mem_bipartiteRetained E τ Y y).mp hy).2
  linarith only [he, hc, hxb, hyb]

/-- Actual four-step paths with fixed endpoints. The three interior vertices
are freely chosen; repeated vertices are permitted. -/
noncomputable def bipartiteFourPaths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) : Finset (β × α × β) := by
  classical
  exact Finset.univ.filter (fun p =>
    E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2)

theorem mem_bipartiteFourPaths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) (p : β × α × β) :
    p ∈ bipartiteFourPaths E x y ↔ E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2 := by
  classical
  simp [bipartiteFourPaths]

/-- Counting paths by their middle vertex gives the product of the two codegrees. -/
theorem bipartiteFourPaths_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) :
    (bipartiteFourPaths E x y).card =
      ∑ u, bipartiteCodegree E x u * bipartiteCodegree E u y := by
  classical
  simp only [bipartiteFourPaths, bipartiteCodegree, Finset.card_filter,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases h1 : E x b <;> by_cases h2 : E u b <;>
    by_cases h3 : E u c <;> by_cases h4 : E y c <;> simp [h1, h2, h3, h4]

/-- Each common good middle vertex contributes at least the square of the
codegree threshold many distinct paths. -/
theorem bipartiteFourPaths_card_lower {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {τ : ℝ} (hτ : 0 ≤ τ) (Y : Finset α) {x y : α}
    (hx : x ∈ bipartiteRetained E τ Y) (hy : y ∈ bipartiteRetained E τ Y) :
    (Y.card : ℝ) / 2 * τ ^ 2 ≤ (bipartiteFourPaths E x y).card := by
  classical
  apply (mul_le_mul_of_nonneg_right (bipartiteCommonGood_card_lower E τ Y hx hy)
    (sq_nonneg τ)).trans
  calc
    _ = ∑ _u ∈ bipartiteCommonGood E τ Y x y, τ ^ 2 := by simp
    _ ≤ ∑ u ∈ bipartiteCommonGood E τ Y x y,
        (bipartiteCodegree E x u : ℝ) * (bipartiteCodegree E u y : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      have hgood := (mem_bipartiteCommonGood E τ Y x y u).mp hu
      rw [pow_two, bipartiteCodegree_symm E u y]
      exact mul_le_mul hgood.2.1 hgood.2.2 hτ (Nat.cast_nonneg _)
    _ ≤ ∑ u, (bipartiteCodegree E x u : ℝ) * (bipartiteCodegree E u y : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by exact_mod_cast (bipartiteFourPaths_card E x y).symm

/-- The quantitative path count at the exact source codegree threshold. -/
theorem bipartite_retained_four_paths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (_hη : 0 ≤ η) (Y : Finset α)
    (hY : η * n / 2 ≤ (Y.card : ℝ)) {x y : α}
    (hx : x ∈ bipartiteRetained E (η ^ 2 * n / 100000) Y)
    (hy : y ∈ bipartiteRetained E (η ^ 2 * n / 100000) Y) :
    η ^ 5 * (n : ℝ) ^ 3 / 40000000000 ≤ (bipartiteFourPaths E x y).card := by
  have h := bipartiteFourPaths_card_lower E
    (τ := η ^ 2 * n / 100000) (by positivity) Y hx hy
  calc
    _ = (η * n / 2) / 2 * (η ^ 2 * n / 100000) ^ 2 := by ring
    _ ≤ (Y.card : ℝ) / 2 * (η ^ 2 * n / 100000) ^ 2 := by gcongr
    _ ≤ _ := h

/-! ### Dense four-path theorem and proper colors -/

/-- Blueprint `lem:four-paths`, lines 668-679. Both bounds use the same
universal constant `1/40000000000`; paths may repeat vertices. -/
theorem bipartite_dense_four_paths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ S : Finset α, η * n / 40000000000 ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        η ^ 5 * (n : ℝ) ^ 3 / 40000000000 ≤ (bipartiteFourPaths E x y).card := by
  by_cases hn : n = 0
  · subst n
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨b, hY, hS, _⟩ := bipartite_dense_retained_neighborhood E
    (Nat.pos_of_ne_zero hn) hη hα hβ hedges
  refine ⟨bipartiteRetained E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b), ?_, ?_⟩
  · have hpos : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    linarith only [hS]
  · intro x hx y hy
    exact bipartite_retained_four_paths E hη.le _ hY hx hy

/-- Properness means that an incident color determines the opposite endpoint
at a vertex in either part of a bipartite graph. -/
def ProperBipartiteColoring {α β γ : Type*} (E : α → β → Prop)
    (color : α → β → γ) : Prop :=
  (∀ a b b', E a b → E a b' → color a b = color a b' → b = b') ∧
  (∀ a a' b, E a b → E a' b → color a b = color a' b → a = a')

/-- The ordered colors along a four-step path, including the final endpoint. -/
def bipartitePathColors {α β γ : Type*} (color : α → β → γ)
    (x y : α) (p : β × α × β) : γ × γ × γ × γ :=
  (color x p.1, color p.2.1 p.1, color p.2.1 p.2.2, color y p.2.2)

/-- Blueprint `lem:four-paths`, lines 679-680: a start vertex and four ordered
colors recover all three interior vertices and the final endpoint. -/
theorem bipartite_proper_color_recovery {α β γ : Type*}
    (E : α → β → Prop) (color : α → β → γ) (hproper : ProperBipartiteColoring E color)
    {x y y' : α} {p q : β × α × β}
    (hp : E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2)
    (hq : E x q.1 ∧ E q.2.1 q.1 ∧ E q.2.1 q.2.2 ∧ E y' q.2.2)
    (hc : bipartitePathColors color x y p = bipartitePathColors color x y' q) :
    p = q ∧ y = y' := by
  rcases p with ⟨b, u, c⟩
  rcases q with ⟨b', u', c'⟩
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg (fun z : γ × γ × γ × γ => z.2.1) hc
  have h3 := congrArg (fun z : γ × γ × γ × γ => z.2.2.1) hc
  have h4 := congrArg (fun z : γ × γ × γ × γ => z.2.2.2) hc
  have hb : b = b' := hproper.1 x b b' hp.1 hq.1 h1
  subst b'
  have hu : u = u' := hproper.2 u u' b hp.2.1 hq.2.1 h2
  subst u'
  have hcc : c = c' := hproper.1 u c c' hp.2.2.1 hq.2.2.1 h3
  subst c'
  exact ⟨rfl, hproper.2 y y' c hp.2.2.2 hq.2.2.2 h4⟩

theorem bipartitePathColors_injOn {α β γ : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (color : α → β → γ) (hproper : ProperBipartiteColoring E color)
    (x y : α) : Set.InjOn (bipartitePathColors color x y) (bipartiteFourPaths E x y) := by
  intro p hp q hq hc
  exact (bipartite_proper_color_recovery E color hproper
    ((mem_bipartiteFourPaths E x y p).mp hp)
    ((mem_bipartiteFourPaths E x y q).mp hq) hc).1

/-! ### Popular sums and the energy graph -/

/-- Number of ordered representations of a group element as a sum of two
elements of the given finite set. -/
def sumRepresentationCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card

theorem sumRepresentationCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) : sumRepresentationCount A s ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq he
    apply Prod.ext he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact add_left_cancel (he ▸ hp'.trans hq'.symm)

theorem sum_sumRepresentationCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∑ s ∈ A + A, sumRepresentationCount A s = A.card ^ 2 := by
  unfold sumRepresentationCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_eq_self.mpr]
  · simp [pow_two]
  · intro p hp
    exact Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2

theorem addEnergy_eq_sum_representation_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : Finset.addEnergy A A = ∑ s ∈ A + A, sumRepresentationCount A s ^ 2 :=
  Finset.addEnergy_eq_sum_sq' A A

/-- Popular sums at a real threshold; restricting to the sumset makes this
finite even when the ambient abelian group is infinite. -/
noncomputable def popularSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) : Finset G := by
  classical
  exact (A + A).filter (fun s => t ≤ (sumRepresentationCount A s : ℝ))

theorem mem_popularSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (s : G) :
    s ∈ popularSums A t ↔ s ∈ A + A ∧ t ≤ (sumRepresentationCount A s : ℝ) := by
  classical
  simp [popularSums]

theorem popularSums_mass_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    ∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ) ≤ (A.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast sum_sumRepresentationCount A

theorem popularSums_card_mul_threshold_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) : (popularSums A t).card * t ≤ (A.card : ℝ) ^ 2 := by
  calc
    _ = ∑ _s ∈ popularSums A t, t := by simp
    _ ≤ ∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      exact ((mem_popularSums A t s).mp hs).2
    _ ≤ _ := popularSums_mass_le A t

/-- Splitting at the popularity threshold bounds the energy by the popular
mass times `|A|`, plus the threshold times the total representation mass. -/
theorem addEnergy_le_popular_mass {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    (Finset.addEnergy A A : ℝ) ≤
      A.card * (∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ)) +
        t * (A.card : ℝ) ^ 2 := by
  classical
  have he : (Finset.addEnergy A A : ℝ) =
      ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_representation_sq A
  have hm : ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_sumRepresentationCount A
  rw [he, popularSums, Finset.sum_filter]
  rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hr : 0 ≤ (sumRepresentationCount A s : ℝ) := Nat.cast_nonneg _
  have hrn : (sumRepresentationCount A s : ℝ) ≤ A.card := by
    exact_mod_cast sumRepresentationCount_le A s
  split_ifs with hs
  · nlinarith only [mul_nonneg ht hr, hrn]
  · have hrt := (not_le.mp hs).le
    nlinarith

/-- Blueprint `lem:BSG`, lines 685-692: at threshold `|A|/(2K)`, the popular
sumset has at most `2K|A|` elements. -/
theorem popularSums_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K) :
    ((popularSums A ((A.card : ℝ) / (2 * K))).card : ℝ) ≤ 2 * K * A.card := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := popularSums_card_mul_threshold_le A ((A.card : ℝ) / (2 * K))
  have ht : 0 < (A.card : ℝ) / (2 * K) := by positivity
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    _ ≤ (A.card : ℝ) ^ 2 := h
    _ = _ := by field_simp

/-- The energy hypothesis forces at least `|A|^2/(2K)` popular ordered pairs. -/
theorem popularSums_mass_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    (A.card : ℝ) ^ 2 / (2 * K) ≤
      ∑ s ∈ popularSums A ((A.card : ℝ) / (2 * K)), (sumRepresentationCount A s : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := addEnergy_le_popular_mass A (t := (A.card : ℝ) / (2 * K)) (by positivity)
  apply (mul_le_mul_iff_right₀ hn).mp
  have hid : (A.card : ℝ) * ((A.card : ℝ) ^ 2 / (2 * K)) +
      (A.card : ℝ) / (2 * K) * (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ 3 / K := by ring
  linarith

/-- Graph on two copies of `A`, colored by sums belonging to the popular set. -/
def popularSumGraph {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (a b : A) : Prop := (a : G) + (b : G) ∈ popularSums A t

theorem popularSumGraph_edge_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    bipartiteEdgeCount (popularSumGraph A t) =
      ∑ s ∈ popularSums A t, sumRepresentationCount A s := by
  classical
  unfold sumRepresentationCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  unfold bipartiteEdgeCount
  apply Finset.card_bij (fun p _ => ((p.1 : G), (p.2 : G)))
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpD⟩
    rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
    refine ⟨(⟨p.1, ha⟩, ⟨p.2, hb⟩), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD⟩

theorem popularSumGraph_proper {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    ProperBipartiteColoring (popularSumGraph A t) (fun a b : A => (a : G) + (b : G)) := by
  constructor
  · intro a b b' _ _ h
    exact Subtype.ext (add_left_cancel h)
  · intro a a' b _ _ h
    exact Subtype.ext (add_right_cancel h)

/-- Blueprint `lem:BSG`, lines 685-692: the popular-sum graph has density
at least `1/(2K)`, and addition gives a proper edge coloring. -/
theorem popularSumGraph_dense {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    (1 / (2 * K)) * (A.card : ℝ) ^ 2 ≤
      bipartiteEdgeCount (popularSumGraph A ((A.card : ℝ) / (2 * K))) := by
  have h := popularSums_mass_lower A hA hK henergy
  have he : (bipartiteEdgeCount (popularSumGraph A ((A.card : ℝ) / (2 * K))) : ℝ) =
      ∑ s ∈ popularSums A ((A.card : ℝ) / (2 * K)), (sumRepresentationCount A s : ℝ) := by
    exact_mod_cast popularSumGraph_edge_count A ((A.card : ℝ) / (2 * K))
  rw [he]
  convert h using 1; ring

/-! ### Encoding paths for distinct differences -/

/-- Alternating four sum colors recovers the difference of the endpoints. -/
theorem sumPathColors_alternating {G : Type*} [AddCommGroup G]
    {A : Finset G} (x y : A) (p : A × A × A) :
    let c := bipartitePathColors (fun a b : A => (a : G) + (b : G)) x y p
    c.1 - c.2.1 + c.2.2.1 - c.2.2.2 = (x : G) - (y : G) := by
  dsimp [bipartitePathColors]
  abel

/-- Blueprint `lem:BSG`, lines 693-697. For one chosen endpoint pair per
difference, all four-step paths inject into ordered quadruples of popular
sums. Consequently the difference count times any uniform path lower bound
is at most the fourth power of the number of popular sums. -/
theorem popularSumGraph_difference_card_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (S : Finset A) (L : ℝ)
    (hpaths : ∀ x ∈ S, ∀ y ∈ S, L ≤ (bipartiteFourPaths (popularSumGraph A t) x y).card) :
    (((S.image (fun a : A => (a : G))) - (S.image (fun a : A => (a : G)))).card : ℝ) * L ≤
      ((popularSums A t).card : ℝ) ^ 4 := by
  classical
  let T : Finset G := S.image (fun a : A => (a : G))
  let Δ : Finset G := T - T
  have hend : ∀ d : Δ, ∃ x ∈ S, ∃ y ∈ S, (x : G) - (y : G) = (d : G) := by
    intro d
    rcases Finset.mem_sub.mp d.property with ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, hab⟩
  choose x hx y hy hxy using hend
  let P : Finset (Σ _d : Δ, A × A × A) :=
    Finset.univ.sigma (fun d => bipartiteFourPaths (popularSumGraph A t) (x d) (y d))
  let colors : (Σ _d : Δ, A × A × A) → G × G × G × G := fun p =>
    bipartitePathColors (fun a b : A => (a : G) + (b : G)) (x p.1) (y p.1) p.2
  have hmap : Set.MapsTo colors P
      ((popularSums A t ×ˢ popularSums A t ×ˢ popularSums A t ×ˢ popularSums A t) :
        Finset (G × G × G × G)) := by
    intro p hp
    have hedges := (mem_bipartiteFourPaths _ _ _ _).mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨hedges.1, Finset.mem_product.mpr
      ⟨hedges.2.1, Finset.mem_product.mpr ⟨hedges.2.2.1, hedges.2.2.2⟩⟩⟩
  have hinj : Set.InjOn colors P := by
    rintro ⟨d, p⟩ hp ⟨d', q⟩ hq hc
    have halt := congrArg (fun c : G × G × G × G => c.1 - c.2.1 + c.2.2.1 - c.2.2.2) hc
    have hd : d = d' := by
      apply Subtype.ext
      rw [← hxy d, ← hxy d']
      simpa only [colors, sumPathColors_alternating] using halt
    subst d'
    have hp' := (Finset.mem_sigma.mp hp).2
    have hq' := (Finset.mem_sigma.mp hq).2
    have heq := bipartitePathColors_injOn (popularSumGraph A t)
      (fun a b : A => (a : G) + (b : G)) (popularSumGraph_proper A t) (x d) (y d) hp' hq' hc
    exact congrArg (Sigma.mk d) heq
  have hcard := Finset.card_le_card_of_injOn colors hmap hinj
  have hlower : (Δ.card : ℝ) * L ≤ (P.card : ℝ) := by
    calc
      _ = ∑ _d : Δ, L := by simp
      _ ≤ ∑ d : Δ, ((bipartiteFourPaths (popularSumGraph A t) (x d) (y d)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        exact hpaths (x d) (hx d) (y d) (hy d)
      _ = _ := by simp only [P, Finset.card_sigma, Nat.cast_sum]
  change (Δ.card : ℝ) * L ≤ _
  apply hlower.trans
  have hu : (P.card : ℝ) ≤
      ((popularSums A t).card : ℝ) * ((popularSums A t).card *
        ((popularSums A t).card * (popularSums A t).card)) := by
    exact_mod_cast (by simpa only [Finset.card_product] using hcard)
  convert hu using 1; ring

/-! ### Energy to a small difference set -/

/-- Blueprint `lem:BSG`, lines 683-698: if a nonempty finite subset of an
abelian group has additive energy at least `|A|^3/K`, it has a subset of
size at least `|A|/(80000000000 K)` whose difference set has size at most
`10^25 K^10` times its own size. The two numerical constants are universal. -/
theorem balog_szemeredi_gowers {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    ∃ S : Finset G, S ⊆ A ∧ (A.card : ℝ) / (80000000000 * K) ≤ S.card ∧
      ((S - S).card : ℝ) ≤ (10 : ℝ) ^ 25 * K ^ 10 * S.card := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let t : ℝ := (A.card : ℝ) / (2 * K)
  let η : ℝ := 1 / (2 * K)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨S, hS, hpaths⟩ := bipartite_dense_four_paths (popularSumGraph A t) hη
    (n := A.card) (by simp) (by simp) (popularSumGraph_dense A hA hKpos henergy)
  let T : Finset G := S.image (fun a : A => (a : G))
  have hcardT : T.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : T ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    exact b.property
  have hsize : (A.card : ℝ) / (80000000000 * K) ≤ T.card := by
    rw [hcardT]
    convert hS using 1; dsimp [η]; ring
  refine ⟨T, hsub, hsize, ?_⟩
  let L : ℝ := η ^ 5 * (A.card : ℝ) ^ 3 / 40000000000
  have hL : 0 < L := by dsimp [L]; positivity
  have hcount : ((T - T).card : ℝ) * L ≤ ((popularSums A t).card : ℝ) ^ 4 :=
    popularSumGraph_difference_card_bound A t S L hpaths
  have hD : ((popularSums A t).card : ℝ) ≤ 2 * K * A.card := popularSums_card_le A hA hKpos
  have hD4 : ((popularSums A t).card : ℝ) ^ 4 ≤ (2 * K * A.card) ^ 4 := by
    gcongr
  have hfirst : ((T - T).card : ℝ) ≤ 20480000000000 * K ^ 9 * A.card := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      _ ≤ ((popularSums A t).card : ℝ) ^ 4 := hcount
      _ ≤ (2 * K * A.card) ^ 4 := hD4
      _ = _ := by dsimp [L, η]; field_simp; ring
  have hnT : (A.card : ℝ) ≤ 80000000000 * K * T.card := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 80000000000 * K by positivity)).mp hsize
    nlinarith only [h]
  calc
    ((T - T).card : ℝ) ≤ 20480000000000 * K ^ 9 * A.card := hfirst
    _ ≤ 20480000000000 * K ^ 9 * (80000000000 * K * T.card) := by
      exact mul_le_mul_of_nonneg_left hnT (by positivity)
    _ = 1638400000000000000000000 * K ^ 10 * T.card := by ring
    _ ≤ (10 : ℝ) ^ 25 * K ^ 10 * T.card := by
      gcongr
      norm_num

end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.SmallDoubling

namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy
open Finset Filter
open scoped Pointwise Classical Topology
noncomputable section

private def integers (S : Finset ℕ) : Finset ℤ := S.map ⟨Int.ofNat,Int.ofNat_injective⟩

private theorem energy_to_integers (S : Finset ℕ) : S.addEnergy S ≤ (integers S).addEnergy (integers S) := by
  rw [addEnergy_eq_card_filter,addEnergy_eq_card_filter]
  let f : (ℕ × ℕ) × ℕ × ℕ → (ℤ × ℤ) × ℤ × ℤ := fun z => (((z.1.1 : ℤ),z.1.2),(z.2.1,z.2.2))
  apply card_le_card_of_injOn f
  · rintro ⟨⟨a,b⟩,c,d⟩ hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hab,hcd⟩ := mem_product.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have hin (j : ℕ) (hj : j ∈ S) : (j : ℤ) ∈ integers S := mem_map.mpr ⟨j,hj,rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hin a ha,hin b hb⟩,mem_product.mpr ⟨hin c hc,hin d hd⟩⟩,?_⟩
    change a+b=c+d at he
    change (a : ℤ)+b=c+d
    exact_mod_cast he
  · rintro ⟨⟨a,b⟩,c,d⟩ _ ⟨⟨a',b'⟩,c',d'⟩ _ he
    dsimp only [f] at he
    simpa only [Prod.mk.injEq,Int.natCast_inj] using he

/-- At square-root density the actual exceptional set contains a large subset
with polynomially bounded logarithmic doubling. Both bounds are uniform over
all dyadic subsets, including those selected after the scale is known. -/
theorem small_difference_subset (hgrh : ZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ S ⊆ regionFinset X, ε*Real.sqrt X ≤ S.card →
      ∃ V : Finset ℤ, (∀ v ∈ V, ∃ n ∈ S, (n : ℤ)=v) ∧
        (S.card : ℝ) ≤ C*(1+Real.log X)^8*V.card ∧
        ((V-V).card : ℝ) ≤ C*(1+Real.log X)^80*V.card := by
  obtain ⟨B,hB,hh⟩ := dyadic_fourth hgrh
  let D := max 1 (B/ε)
  have hD1 : 1 ≤ D := le_max_left ..
  have hD := zero_lt_one.trans_le hD1
  let C := max (80000000000*D) ((10 : ℝ)^25*D^10)
  have hC : 0 < C := (show 0 < 80000000000*D by positivity).trans_le (le_max_left ..)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1 : ℕ)] with X hX h1 S hS hmany
  let l := 1+Real.log X
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast h1
  have hx := zero_lt_one.trans_le hx1
  have hl : 1 ≤ l := by dsimp [l]; linarith [Real.log_nonneg hx1]
  let K := D*l^8
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hl)
  have hK := zero_lt_one.trans_le hK1
  have hsc : 0 < (S.card : ℝ) := (mul_pos hε (Real.sqrt_pos.mpr hx)).trans_le hmany
  let A := integers S
  have cardA : A.card = S.card := card_map _
  have hA : A.Nonempty := card_pos.mp (cardA ▸ (by exact_mod_cast hsc))
  have hbd : B*Real.sqrt X ≤ D*(S.card : ℝ) := by
    have hcoeff := (div_le_iff₀ hε).mp (le_max_right 1 (B/ε))
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)).trans
      ((mul_assoc D ε (Real.sqrt X)) ▸ mul_le_mul_of_nonneg_left hmany hD.le)
  have henergy : (A.card : ℝ)^3/K ≤ (A.addEnergy A : ℝ) := by
    rw [cardA,div_le_iff₀ hK]
    apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ hsc
    have he := (hX S hS).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ l^8)) (Nat.cast_nonneg (S.addEnergy S)))
    have hcast : (S.addEnergy S : ℝ) ≤ (A.addEnergy A : ℝ) := by exact_mod_cast energy_to_integers S
    apply le_trans (b := (D*S.card)*l^8*(S.addEnergy S : ℝ))
    · simpa only [show (S.card : ℝ)*(S.card : ℝ)^3=(S.card : ℝ)^4 by ring] using he
    · apply (mul_le_mul_of_nonneg_left hcast (by positivity : 0 ≤ (D*S.card)*l^8)).trans_eq
      dsimp [K]; ring
  obtain ⟨V,hV,hcard,hdiff⟩ := SmallDoubling.balog_szemeredi_gowers A hA hK1 henergy
  refine ⟨V,fun v hv => mem_map.mp (hV hv),?_,?_⟩
  · rw [cardA] at hcard
    have hbound := (div_le_iff₀ (by positivity : 0 < 80000000000*K)).mp hcard
    change (S.card : ℝ) ≤ C*l^8*V.card
    apply hbound.trans
    calc
      _ = (80000000000*D)*l^8*V.card := by dsimp [K]; ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  · have he : (10 : ℝ)^25*K^10 = ((10 : ℝ)^25*D^10)*l^80 := by
      dsimp [K]; rw [mul_pow,← pow_mul]; ring
    rw [he] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (by positivity : 0 ≤ l^80)) (Nat.cast_nonneg _))

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy

section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
open Complex Filter MeasureTheory Set GoldbachCubicRiesz GoldbachTwistedMellin
open scoped Topology
noncomputable section

private abbrev HalfPlane := WideCharacters.CriticalLine.HalfPlane

private theorem regularized_ne (hf : HalfPlane) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1/2 < z.re) : regularizedL χ z ≠ 0 := by
  by_cases h1 : z=1
  · subst z; exact regularizedL_ne_zero_at_one χ
  have hL := hf q χ z hz (Or.inr h1)
  by_cases hχ : χ=1
  · subst χ
    simpa only [regularizedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h1] using mul_ne_zero (sub_ne_zero.mpr h1) hL
  · simpa only [regularizedL,ite_eq_right hχ] using hL

/-- Bounds the logarithmic derivative on the whole moving strip to the right
of the critical line, including all translates of its vertical coordinate. -/
private theorem log_control (hf : HalfPlane) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) {d σ : ℝ}, 0 < d → 1/2+d ≤ σ → σ ≤ 2 → ∀ t : ℝ,
    ‖logDeriv (regularizedL χ) (line σ t)‖ ≤ C*logHeight q t*(1+d⁻¹) := by
  obtain ⟨C,hC,h⟩ := uniform_dirichlet_log_control
  refine ⟨C,hC,?_⟩
  intro q _ χ d σ hd hσ hσ' t
  apply h q χ σ t d ⟨by linarith,hσ'⟩ hd
  intro z _ hzero
  have hr : z.re ≤ 1/2 := le_of_not_gt (fun hh => regularized_ne hf χ hh hzero)
  apply le_trans _ (Complex.re_le_norm _)
  change d ≤ (line σ t-z).re
  rw [sub_re,re_line]; linarith only [hσ,hr]

private theorem height_shift (q : ℕ) [NeZero q] (t u : ℝ) :
    logHeight q (t+u) ≤ logHeight q t*(1+|u|) := by
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hpos : 0 < (2 : ℝ)*(q : ℝ)*(2+|t+u|) := by positivity
  have hb : 2+|t+u| ≤ (2+|t|)*(1+|u|) := by
    nlinarith only [abs_add_le t u,abs_nonneg u,mul_nonneg (abs_nonneg t) (abs_nonneg u)]
  have hc := Real.log_le_log hpos (show 2*(q : ℝ)*(2+|t+u|) ≤ (2*(q : ℝ)*(2+|t|))*(1+|u|) by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(q : ℝ)))
  rw [Real.log_mul (x := 2*(q : ℝ)*(2+|t|)) (y := 1+|u|) (by positivity) (by positivity)] at hc
  change logHeight q (t+u) ≤ logHeight q t + Real.log (1+|u|) at hc
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|u|)
  nlinarith only [hc,hlog,mul_le_mul_of_nonneg_right (Goldbach.logHeight_ge_one q t) (abs_nonneg u)]

private theorem cubic_decay {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖symbol s‖ ≤ 128/(1+|s.im|)^3 := by
  have lower (w : ℂ) (hw : 1/2 ≤ w.re) : 1+|w.im| ≤ 4*‖w‖ := by
    linarith only [hw,Complex.re_le_norm w,Complex.abs_im_le_norm w,norm_nonneg w]
  let a := 1+|s.im|
  have ha : 0 < a := by dsimp [a]; positivity
  have h₀ : a ≤ 4*‖s‖ := lower s hs
  have h₁ : a ≤ 4*‖s+1‖ := by simpa only [add_im,one_im,add_zero] using lower (s+1) (by simp [add_re]; linarith)
  have h₂ : a ≤ 4*‖s+2‖ := by simpa [a] using lower (s+2) (by norm_num [add_re];linarith)
  have hA : 0 < ‖s‖*‖s+1‖*‖s+2‖ := mul_pos (mul_pos (by linarith only [h₀,ha]) (by linarith only [h₁,ha])) (by linarith only [h₂,ha])
  simp only [symbol,norm_div,norm_mul,Complex.norm_ofNat]
  apply (div_le_div_iff₀ hA (pow_pos ha 3)).mpr
  have hmul := mul_le_mul (mul_le_mul h₀ h₁ ha.le (by positivity)) h₂ ha.le (by positivity)
  change 2*a^3 ≤ _
  nlinarith only [hmul]

private def kernelAt (Y : ℝ) (s : ℂ) := (Y : ℂ)^s*symbol s

private theorem norm_kernel {Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖kernelAt Y s‖ ≤ Y^s.re*(128/(1+|s.im|)^3) := by
  rw [kernelAt,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hY]
  exact mul_le_mul_of_nonneg_left (cubic_decay hs) (Real.rpow_nonneg hY.le _)

private theorem kernel_analytic {Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (kernelAt Y) s := by
  have ha : s ≠ 0 := fun he => hs.ne' (by rw [he,zero_re])
  have hb : s+1 ≠ 0 := by intro h; have hh := congrArg Complex.re h; simp at hh; linarith
  have hc : s+2 ≠ 0 := by intro h; have hh := congrArg Complex.re h; norm_num at hh; linarith
  have hpow : AnalyticAt ℂ (fun z : ℂ => (Y : ℂ)^z) s := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne')]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have h₁ : AnalyticAt ℂ (fun z : ℂ => z+1) s := analyticAt_id.add analyticAt_const
  have h₂ : AnalyticAt ℂ (fun z : ℂ => z+2) s := analyticAt_id.add analyticAt_const
  have hden : AnalyticAt ℂ (fun z : ℂ => z*(z+1)*(z+2)) s := (analyticAt_id.mul h₁).mul h₂
  have hsym : AnalyticAt ℂ symbol s := (analyticAt_const (v := (2 : ℂ))).div hden (mul_ne_zero (mul_ne_zero ha hb) hc)
  exact hpow.mul hsym

private def shifted (χ : DirichletCharacter ℂ q) [NeZero q] (Y τ : ℝ) (w : ℂ) : ℂ :=
  contourLog χ (w+(τ : ℂ)*I)*kernelAt Y w

private theorem shifted_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {Y C d σ : ℝ}
    (hY : 0 < Y) (hC : 0 < C) (hd : 0 < d) (hσ : 1/2+d ≤ σ) (hσ' : σ ≤ 2)
    (hlog : ∀ s : ℝ, 1/2+d ≤ s → s ≤ 2 → ∀ v : ℝ,
      ‖logDeriv (regularizedL χ) (line s v)‖ ≤ C*logHeight q v*(1+d⁻¹))
    (τ u : ℝ) (hpole : 1/4 ≤ ‖line σ (τ+u)-1‖) :
    ‖shifted χ Y τ (line σ u)‖ ≤ 128*(C+4)*logHeight q τ*(1+d⁻¹)*Y^σ/(1+u^2) := by
  let a := 1+|u|
  let H := logHeight q τ
  let D := 1+d⁻¹
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have ha := zero_lt_one.trans_le ha1
  have hH : 1 ≤ H := Goldbach.logHeight_ge_one _ _
  have hD : 1 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr hd.le)
  have hHD : 1 ≤ H*a*D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH ha1) hD
  have hflag : ‖principalFlag χ‖ ≤ 1 := by by_cases h : χ=1 <;> simp [principalFlag,h]
  have hden : 0 < ‖line σ (τ+u)-1‖ := (by norm_num : (0 : ℝ) < 1/4).trans_le hpole
  have hflag' : ‖principalFlag χ/(line σ (τ+u)-1)‖ ≤ 4 := by
    rw [norm_div,div_le_iff₀ hden]; linarith only [hpole,hflag]
  have h1 := (hlog σ hσ hσ' (τ+u)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (height_shift q τ u) hC.le) (zero_le_one.trans hD))
  have hsum : ‖contourLog χ (line σ (τ+u))‖ ≤ (C+4)*H*a*D := by
    apply (norm_add_le ..).trans
    rw [norm_neg]
    change ‖logDeriv (regularizedL χ) (line σ (τ+u))‖ ≤ C*(H*a)*D at h1
    linarith only [h1,hflag',hHD]
  have hk := norm_kernel hY (s := line σ u) (by rw [re_line]; linarith)
  simp only [re_line,im_line] at hk
  have hline : line σ u+(τ : ℂ)*I = line σ (τ+u) := by unfold line; push_cast; ring
  rw [shifted,hline,norm_mul]
  apply (mul_le_mul hsum hk (norm_nonneg _) (by positivity [zero_le_one.trans hH,zero_le_one.trans hD])).trans
  change (C+4)*H*a*D*(Y^σ*(128/a^3)) ≤ 128*(C+4)*H*D*Y^σ/(1+u^2)
  have hg : 1+u^2 ≤ a^2 := by dsimp [a]; nlinarith only [abs_nonneg u,sq_abs u]
  calc
    _ = (128*(C+4)*H*D*Y^σ)/a^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity [zero_le_one.trans hH,zero_le_one.trans hD]) (by positivity) hg

private theorem log_analytic (hf : HalfPlane) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1/2 < z.re) : AnalyticAt ℂ (logDeriv (regularizedL χ)) z := by
  have ha := analytic_regularizedL χ z (mem_univ _)
  exact ha.deriv.div ha (regularized_ne hf χ hz)

private theorem contour_analytic (hf : HalfPlane) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1/2 < z.re) (hne : z ≠ 1) : AnalyticAt ℂ (contourLog χ) z := by
  have hl := log_analytic hf χ hz
  have hden : AnalyticAt ℂ (fun z : ℂ => z-1) z := analyticAt_id.sub analyticAt_const
  have hp : AnalyticAt ℂ (fun z : ℂ => principalFlag χ/(z-1)) z :=
    (analyticAt_const (v := principalFlag χ)).div hden (sub_ne_zero.mpr hne)
  change AnalyticAt ℂ (fun w : ℂ => -logDeriv (regularizedL χ) w+principalFlag χ/(w-1)) z
  exact hl.neg.add hp

private def sumAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y τ : ℝ) :=
  cutoffSum (LSeries.term (GoldbachSmoothing.twistedCoefficient χ) ((τ : ℂ)*I)) Y

private theorem inv_scale {Y : ℝ} (hY : 0 < Y) (w : ℂ) : ((1/Y : ℝ) : ℂ)^(-w) = (Y : ℂ)^w := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hY).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
    ← Complex.ofReal_log (one_div_pos.mpr hY).le, ← Complex.ofReal_log hY.le,
    Real.log_div one_ne_zero hY.ne',Real.log_one,zero_sub,Complex.ofReal_neg]
  congr 1; ring

private theorem sum_right (cut : GoldbachMajorCutoff) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (τ : ℝ) :
    sumAt χ Y τ = (1/(2*Real.pi) : ℝ) • ∫ u : ℝ, shifted χ Y τ (line 2 u) := by
  let _ : GoldbachMajorCutoff := cut
  let a := GoldbachSmoothing.twistedCoefficient χ
  let ρ : ℂ := (τ : ℂ)*I
  have hρ : ρ.re=0 := by simp [ρ]
  have hab : LSeriesSummable a (ρ+((2 : ℝ) : ℂ)) := χ.LSeriesSummable_twist_vonMangoldt (by simp [hρ])
  apply (shifted_cutoff_mellinInv (σ:=2) (by norm_num) hY a ρ hab).symm.trans
  unfold mellinInv
  apply congrArg (fun z : ℂ => (1/(2*Real.pi) : ℝ) • z)
  apply integral_congr_ae
  filter_upwards [] with u
  let w := line 2 u
  have hr : ρ+w = line 2 (τ+u) := by dsimp [ρ,w,line]; push_cast; ring
  have he : LSeries a (ρ+w) = contourLog χ (w+ρ) := by
    rw [add_comm w ρ,hr,contour_right]
    exact GoldbachSmoothing.LSeries_twistedCoefficient_eq χ (by simp)
  change ((1/Y : ℝ) : ℂ)^(-w) * (LSeries a (ρ+w)*symbol w) = shifted χ Y τ w
  rw [inv_scale hY,he]; unfold shifted kernelAt; dsimp only [ρ]; ring

private def pole (τ : ℝ) : ℂ := 1-(τ : ℂ)*I

private theorem pole_re (τ : ℝ) : (pole τ).re=1 := by simp [pole]

private def regularPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y τ : ℝ) (w : ℂ) : ℂ :=
  -logDeriv (regularizedL χ) (w+(τ : ℂ)*I)*kernelAt Y w + principalFlag χ*dslope (kernelAt Y) (pole τ) w

private theorem regular_analytic (hf : HalfPlane) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (τ : ℝ) {w : ℂ} (hw : 1/2 < w.re) :
    AnalyticAt ℂ (regularPart χ Y τ) w := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z+(τ : ℂ)*I) w := analyticAt_id.add analyticAt_const
  have hl : AnalyticAt ℂ (fun z : ℂ => logDeriv (regularizedL χ) (z+(τ : ℂ)*I)) w :=
    (log_analytic hf χ (z := w+(τ : ℂ)*I) (by simpa using hw)).comp (f := fun z : ℂ => z+(τ : ℂ)*I) ha
  have hk := kernel_analytic hY (lt_trans (by norm_num : (0 : ℝ) < 1/2) hw)
  unfold regularPart
  exact (hl.neg.mul hk).add ((analyticAt_const (v := principalFlag χ)).mul (hk.dslope (pole τ)))

private theorem split_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y τ : ℝ) {w : ℂ} (hw : w ≠ pole τ) :
    shifted χ Y τ w = regularPart χ Y τ w+(principalFlag χ*kernelAt Y (pole τ))/(w-pole τ) := by
  rw [shifted,regularPart,contourLog,dslope_of_ne _ hw,slope_def_field]
  rw [show w+(τ : ℂ)*I-1=w-pole τ by unfold pole; ring]; ring

private theorem shifted_real_line {q : ℕ} [NeZero q] (hf : HalfPlane) (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) {σ : ℝ} (hσ : 1/2 < σ) (hne : σ ≠ 1) (τ : ℝ) :
    Continuous (fun u : ℝ => shifted χ Y τ (line σ u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hre : (line σ u+(τ : ℂ)*I).re=σ := by simp
  have hz : line σ u+(τ : ℂ)*I ≠ 1 := fun he => hne (by rw [←hre,he,one_re])
  have ha : AnalyticAt ℂ (fun z : ℂ => z+(τ : ℂ)*I) (line σ u) := analyticAt_id.add analyticAt_const
  have hc : AnalyticAt ℂ (fun z : ℂ => contourLog χ (z+(τ : ℂ)*I)) (line σ u) :=
    (contour_analytic hf χ (by rw [hre]; exact hσ) hz).comp (f := fun z : ℂ => z+(τ : ℂ)*I) ha
  have hk := kernel_analytic hY (s := line σ u) (by rw [re_line]; linarith)
  unfold shifted
  exact (hc.mul hk).continuousAt.comp (f := line σ) ((continuous_line σ).continuousAt)

/-- A contour shift uniform in both the modulus and the Mellin frequency.
The residue at the translated pole is kept even for induced characters. -/
private theorem shift_estimate (hf : HalfPlane) (cut : GoldbachMajorCutoff) : ∃ K : ℝ, 0 < K ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y d : ℝ}, 1 ≤ Y → 0 < d → d ≤ 1/4 → ∀ τ : ℝ,
    let σ := 1/2+d
    ‖sumAt χ Y τ-principalFlag χ*kernelAt Y (pole τ)‖ ≤
      K*logHeight q τ*(1+d⁻¹)*Y^σ := by
  let _ : GoldbachMajorCutoff := cut
  obtain ⟨C,hC,hlog⟩ := log_control hf
  refine ⟨128*(C+4),by positivity,?_⟩
  intro q _ χ Y d hY hd hd' τ σ
  have hY₀ := zero_lt_one.trans_le hY
  have hσ : 1/2 < σ := by dsimp [σ]; linarith
  have hσ₁ : σ ≤ 3/4 := by dsimp [σ]; linarith
  let B := 128*(C+4)*logHeight q τ*(1+d⁻¹)
  have hH : 0 < logHeight q τ := zero_lt_one.trans_le (Goldbach.logHeight_ge_one _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound {x : ℝ} (hlo : σ ≤ x) (hhi : x ≤ 2) (u : ℝ) (hp : 1/4 ≤ ‖line x (τ+u)-1‖) :
      ‖shifted χ Y τ (line x u)‖ ≤ (B*Y^x)/(1+u^2) :=
    shifted_bound χ hY₀ hC hd hlo hhi (fun s hs hs' v => hlog q χ hd hs hs' v) τ u hp
  have hpvert {x u : ℝ} (hx : 1/4 ≤ |x-1|) : 1/4 ≤ ‖line x (τ+u)-1‖ := by
    exact hx.trans (by simpa only [sub_re,re_line,one_re] using Complex.abs_re_le_norm (line x (τ+u)-1))
  have hl : Integrable (fun u : ℝ => shifted χ Y τ (line σ u)) := by
    apply (integrable_inv_one_add_sq.const_mul (B*Y^σ)).mono' ((shifted_real_line hf χ hY₀ hσ (by linarith) τ).aestronglyMeasurable)
    filter_upwards [] with u
    rw [←div_eq_mul_inv]
    exact hbound le_rfl (by linarith) u (hpvert (by rw [abs_of_nonpos (by linarith)]; linarith))
  have hr : Integrable (fun u : ℝ => shifted χ Y τ (line 2 u)) := by
    apply (integrable_inv_one_add_sq.const_mul (B*Y^2)).mono' ((shifted_real_line hf χ hY₀ (by norm_num) (by norm_num) τ).aestronglyMeasurable)
    filter_upwards [] with u
    rw [←div_eq_mul_inv,←Real.rpow_two Y]
    exact hbound (by linarith) le_rfl u (hpvert (by norm_num))
  have hh (x : ℝ) (hx : x ∈ Icc σ 2) (u : ℝ) (hu : 2+|τ| ≤ |u|) :
      ‖shifted χ Y τ (line x u)‖ ≤ B*Y^2/(1+u^2) := by
    have htri : |u| ≤ |τ+u|+|τ| := by simpa only [add_neg_cancel_comm,add_sub_cancel_left,abs_neg] using abs_add_le (τ+u) (-τ)
    have hp : 1/4 ≤ ‖line x (τ+u)-1‖ := by
      apply le_trans _ (Complex.abs_im_le_norm _)
      simp only [sub_im,one_im,sub_zero,im_line]; linarith
    apply (hbound hx.1 hx.2 u hp).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hY hx.2).trans_eq (Real.rpow_two _)) hB.le
  let r := principalFlag χ * kernelAt Y (pole τ)
  have he := vertical_integral_eq_of_simplePole (f := shifted χ Y τ) (g := regularPart χ Y τ)
    (a := σ) (b := 2) (p := pole τ) (r := r) (by rw [pole_re]; linarith) (by rw [pole_re]; norm_num)
    (mul_nonneg hB.le (sq_nonneg Y)) (fun z hz => (regular_analytic hf χ hY₀ τ (hσ.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz _ _ => (regular_analytic hf χ hY₀ τ (hσ.trans hz)).differentiableAt)
    (fun z _ _ hz => split_pole χ Y τ hz) hl hr hh
  change (∫ u : ℝ, shifted χ Y τ (line 2 u)) = (∫ u : ℝ, shifted χ Y τ (line σ u))+2*(Real.pi : ℂ)*r at he
  rw [sum_right cut χ hY₀ τ,he]
  change ‖(1/(2*Real.pi) : ℝ) • ((∫ u : ℝ, shifted χ Y τ (line σ u))+2*(Real.pi : ℂ)*r)-r‖ ≤ B*Y^σ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.real_smul]
  push_cast
  rw [show (1/(2*(Real.pi : ℂ)))*((∫ u : ℝ, shifted χ Y τ (line σ u))+2*(Real.pi : ℂ)*r)-r =
    (1/(2*(Real.pi : ℂ)))*(∫ u : ℝ, shifted χ Y τ (line σ u)) by field_simp; abel]
  have hInt : ‖∫ u : ℝ, shifted χ Y τ (line σ u)‖ ≤ (B*Y^σ)*Real.pi := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_univ_inv_one_add_sq,← integral_const_mul]
    apply integral_mono_ae hl.norm (integrable_inv_one_add_sq.const_mul (B*Y^σ))
    filter_upwards [] with u
    rw [←div_eq_mul_inv]
    exact hbound le_rfl (by linarith) u (hpvert (by rw [abs_of_nonpos (by linarith)]; linarith))
  rw [norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  apply (mul_le_mul_of_nonneg_left hInt (by positivity)).trans
  have hpos : 0 ≤ B*Y^σ := mul_nonneg hB.le (Real.rpow_nonneg hY₀.le _)
  calc
    _ = (B*Y^σ)/2 := by field_simp
    _ ≤ _ := by linarith only [hpos]

/-- The cubic cutoff saves a full square root at every Mellin frequency.
The modulus and the frequency occur only in the logarithmic height. -/
theorem cubic_twist_bound (hf : WideCharacters.CriticalLine.HalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y : ℝ}, 1 ≤ Y → ∀ τ : ℝ,
    ‖cutoffSum (LSeries.term (GoldbachSmoothing.twistedCoefficient χ) ((τ : ℂ)*I)) Y -
      principalFlag χ*((Y : ℂ)^(1-(τ : ℂ)*I)*symbol (1-(τ : ℂ)*I))‖ ≤
      C*Real.sqrt Y*(5+Real.log Y)*logHeight q τ := by
  obtain ⟨K,hK,h⟩ := shift_estimate hf initialMajorCutoff
  refine ⟨K*Real.exp 1,by positivity,?_⟩
  intro q _ χ Y hY τ
  let d := (4+Real.log Y)⁻¹
  have hl := Real.log_nonneg hY
  have hx₀ := zero_lt_one.trans_le hY
  have hden : 0 < 4+Real.log Y := by linarith
  have hd : 0 < d := inv_pos.mpr hden
  have hd' : d ≤ 1/4 := by dsimp [d]; rw [inv_eq_one_div]; gcongr; linarith only [hl]
  have hgain : Y^d ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx₀,Real.exp_le_exp,show Real.log Y*d=Real.log Y/(4+Real.log Y) by rfl,
      div_le_one hden]; linarith
  have hh := h q χ hY hd hd' τ
  have hD : 1+d⁻¹=5+Real.log Y := by dsimp [d]; rw [inv_inv]; ring
  simp only [hD,Real.rpow_add hx₀,← Real.sqrt_eq_rpow] at hh
  apply hh.trans
  calc
    _ ≤ K*logHeight q τ*(5+Real.log Y)*(Real.sqrt Y*Real.exp 1) := by
      have hH := zero_lt_one.trans_le (Goldbach.logHeight_ge_one q τ)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain (Real.sqrt_nonneg Y)) (by positivity)
    _ = _ := by ring

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
end

section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
open Finset Filter MeasureTheory Set FourierTransform GoldbachCubicRiesz
open scoped Topology SchwartzMap FourierTransform ContDiff
noncomputable section

/- The box Plancherel calculation is adapted from the verified module
Conjectures.Goldbach.ShortProgressionsMeanTheta (Apache-2.0). Its source
SHA-256 is 206252c4ace0bb7793a9466b9a9c40fee81e694dbff63910555370770706e8df. -/
private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

/-- Identify the ordinary Fourier integral with the L² transform by testing
against compactly supported smooth functions. Box functions need not be smooth. -/
private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

private theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h

private def phase (t y : ℝ) : ℂ := Complex.exp (((-t*y : ℝ) : ℂ)*Complex.I)

private def boxKernel (T t : ℝ) : ℂ := ∫ u : ℝ in 0..1/T, phase t (-u)

private def boxes (s : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ) (T y : ℝ) : ℂ :=
  ∑ n ∈ s, (Set.Ioc (a n-1/T) (a n)).indicator (fun _ : ℝ => c n) y

private theorem boxes_transform (s : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    𝓕 (boxes s a c T) (t/(2*Real.pi)) =
      boxKernel T t * (∑ n ∈ s, phase t (a n) * c n) := by
  have hfreq (y : ℝ) : -2 * Real.pi * y * (t/(2*Real.pi)) = -t*y := by
    field_simp
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hfreq, smul_eq_mul]
  change (∫ y, phase t y * boxes s a c T y) = _
  let W (n : ℕ) := Set.Ioc (a n-1/T) (a n)
  have hfun (y : ℝ) : phase t y * boxes s a c T y =
      ∑ n ∈ s, (W n).indicator (fun v => phase t v * c n) y := by
    unfold boxes
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : y ∈ W n <;> simp [W] at h ⊢ <;> simp_all [Set.indicator]
  have hc (n : ℕ) : Continuous (fun v => phase t v * c n) := by unfold phase; fun_prop
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun n _ => (integrable_indicator_iff measurableSet_Ioc).2
    (hc n).integrableOn_Ioc), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_indicator measurableSet_Ioc]
  change (∫ y in Set.Ioc (a n-1/T) (a n), phase t y * c n) = _
  rw [← intervalIntegral.integral_of_le (by linarith [one_div_pos.mpr hT])]
  have sh := intervalIntegral.integral_comp_sub_left (fun v => phase t v * c n)
    (a := 0) (b := 1/T) (a n)
  rw [sub_zero] at sh
  rw [← sh, boxKernel, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro u _
  have hs : phase t (a n-u) = phase t (-u) * phase t (a n) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only
  rw [hs, mul_assoc]

/-- The sharp log-window multiplier supplies the high-frequency 1/|t| gain. -/
theorem boxKernel_upper {T t : ℝ} (hT : 0 < T) (ht : t ≠ 0) :
    ‖boxKernel T t‖ ≤ min (1/T) (2/|t|) := by
  let z : ℂ := (t : ℂ)*Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have he (u : ℝ) : phase t (-u) = Complex.exp (z*u) := by
    unfold phase z
    congr 1
    push_cast
    ring
  have hu (u : ℝ) : ‖Complex.exp (z*u)‖ = 1 := by
    simp [z, Complex.norm_exp]
  unfold boxKernel
  simp_rw [he]
  apply le_min
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 1/T) (C := 1) (f := fun u : ℝ => Complex.exp (z*u))
        (fun u _ => (hu u).le)
    simpa [abs_of_pos hT] using hb
  · rw [integral_exp_mul_complex hz, norm_div]
    have hden : ‖z‖ = |t| := by simp [z]
    rw [hden]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [hu,hu]; norm_num)

theorem boxKernel_decay {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖boxKernel T t‖ ≤ 3/(T+|t|) := by
  by_cases ht : t = 0
  · subst t
    have h0 : boxKernel T 0 = ((1/T : ℝ) : ℂ) := by simp [boxKernel,phase]
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT), abs_zero, add_zero]
    gcongr; norm_num
  · have hk := boxKernel_upper hT ht
    have h₁ := (le_div_iff₀ hT).1 (hk.trans (min_le_left ..))
    have h₂ := (le_div_iff₀ (abs_pos.mpr ht)).1 (hk.trans (min_le_right ..))
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hT (abs_nonneg t))).2
    linarith [mul_add ‖boxKernel T t‖ T |t|]


open Complex

private def logDensity (Y v : ℝ) : ℂ := Real.exp v • kernel ((1/Y)*Real.exp v)

private theorem density_integrable (cut : GoldbachMajorCutoff) {Y : ℝ} (hY : 0 < Y) : Integrable (logDensity Y) := by
  let _ : GoldbachMajorCutoff := cut
  have hc : Continuous (logDensity Y) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact Real.continuous_exp.continuousAt.smul ((kernel_continuousAt (mul_pos (one_div_pos.mpr hY) (Real.exp_pos v))).comp (f := fun x : ℝ => (1/Y)*Real.exp x) (by fun_prop : ContinuousAt (fun x : ℝ => (1/Y)*Real.exp x) v))
  apply ((integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_Iic (Real.log Y))).mono' hc.aestronglyMeasurable
  filter_upwards [] with v
  have harg := mul_pos (one_div_pos.mpr hY) (Real.exp_pos v)
  rw [logDensity,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos v),kernel_eq harg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  by_cases hv : v ≤ Real.log Y
  · rw [indicator_of_mem (show v ∈ Iic (Real.log Y) from hv)]
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    exact pow_le_one₀ (le_max_right ..) (max_le (by linarith only [harg]) zero_le_one)
  · have he := Real.exp_lt_exp.mpr (lt_of_not_ge hv)
    rw [Real.exp_log hY] at he
    have hge : 1 ≤ (1/Y)*Real.exp v := by rw [one_div,←div_eq_inv_mul,le_div_iff₀ hY]; linarith
    rw [indicator_of_notMem hv,max_eq_right (sub_nonpos.mpr hge)]; norm_num

private theorem density_fourier (cut : GoldbachMajorCutoff) {Y : ℝ} (hY : 0 < Y) (τ : ℝ) :
    𝓕 (logDensity Y) (τ/(2*Real.pi)) = (Y : ℂ)^(1-(τ : ℂ)*I)*symbol (1-(τ : ℂ)*I) := by
  let _ : GoldbachMajorCutoff := cut
  let z : ℂ := 1-(τ : ℂ)*I
  have hz : 0 < z.re := by simp [z]
  have he (v : ℝ) : Complex.exp (((-2*Real.pi*v*(τ/(2*Real.pi)) : ℝ) : ℂ)*I) = ((Real.exp v : ℝ) : ℂ)^(z-1) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),←Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp]
    have ht : -2*Real.pi*v*(τ/(2*Real.pi)) = -τ*v := by field_simp
    rw [ht]; congr 1; dsimp [z]; push_cast; ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ v : ℝ, Real.exp v • (((Real.exp v : ℝ) : ℂ)^(z-1) • kernel ((1/Y)*Real.exp v)) := by
      apply integral_congr_ae; filter_upwards [] with v; rw [he,logDensity]; exact smul_comm _ _ _
    _ = mellin (fun x : ℝ => kernel ((1/Y)*x)) z := integral_comp_exp (fun x : ℝ => (x : ℂ)^(z-1) • kernel ((1/Y)*x))
    _ = _ := by
      rw [mellin_comp_mul_left _ _ (one_div_pos.mpr hY),(hasMellin_kernel hz).2,smul_eq_mul]
      congr 1
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hY).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),← Complex.ofReal_log (one_div_pos.mpr hY).le,
        ← Complex.ofReal_log hY.le,Real.log_div one_ne_zero hY.ne',Real.log_one,zero_sub,Complex.ofReal_neg,neg_mul_neg,z]

private def indicatorBox (T : ℝ) : ℝ → ℂ := (Ioc (-(1/T)) 0).indicator fun _ => 1

private theorem indicatorBox_int (T : ℝ) : Integrable (indicatorBox T) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc

private theorem indicatorBox_fourier {T : ℝ} (hT : 0 < T) (τ : ℝ) :
    𝓕 (indicatorBox T) (τ/(2*Real.pi)) = boxKernel T τ := by
  have he := boxes_transform {0} (fun _ => 0) (fun _ => 1) hT τ
  have hid : boxes {0} (fun _ => 0) (fun _ => 1) T = indicatorBox T := by funext x; simp only [boxes,Finset.sum_singleton,zero_sub,indicatorBox]
  rw [hid] at he
  simpa only [Finset.sum_singleton,phase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using he

private def mainWindow (Y T : ℝ) : ℝ → ℂ := convolution (logDensity Y) (indicatorBox T) (ContinuousLinearMap.mul ℂ ℂ) volume

private theorem mainWindow_integrable (cut : GoldbachMajorCutoff) {Y : ℝ} (hY : 0 < Y) (T : ℝ) : Integrable (mainWindow Y T) :=
  (density_integrable cut hY).integrable_convolution _ (indicatorBox_int T)

private theorem mainWindow_memLp (cut : GoldbachMajorCutoff) {Y : ℝ} (hY : 0 < Y) (T : ℝ) : MemLp (mainWindow Y T) 2 := by
  have hi := mainWindow_integrable cut hY T
  let D := ∫ v : ℝ, ‖logDensity Y v‖
  have hb (v : ℝ) : ‖mainWindow Y T v‖ ≤ D := by
    apply (norm_integral_le_of_norm_le (density_integrable cut hY).norm)
    filter_upwards [] with u
    change ‖logDensity Y u * indicatorBox T (v-u)‖ ≤ ‖logDensity Y u‖
    rw [norm_mul]; apply mul_le_of_le_one_right (norm_nonneg _)
    by_cases h : v-u ∈ Ioc (-(1/T)) 0
    · simp only [indicatorBox,indicator_of_mem h,norm_one,le_refl]
    · simp only [indicatorBox,indicator_of_notMem h,norm_zero,zero_le_one]
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  apply (hi.norm.const_mul D).mono' (by fun_prop)
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _)

private theorem mainWindow_fourier (cut : GoldbachMajorCutoff) {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T) (τ : ℝ) :
    𝓕 (mainWindow Y T) (τ/(2*Real.pi)) = boxKernel T τ * ((Y : ℂ)^(1-(τ : ℂ)*I)*symbol (1-(τ : ℂ)*I)) := by
  rw [mainWindow,Real.fourier_mul_convolution_eq (density_integrable cut hY) (indicatorBox_int T),indicatorBox_fourier hT,density_fourier cut hY,mul_comm]

private def weightAt {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℝ) (n : ℕ) :=
  GoldbachSmoothing.twistedCoefficient χ n * (1-(n : ℂ)/(Y : ℂ))^2

private def sumWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (Y T : ℝ) :=
  boxes (Finset.Ioc 0 ⌊Y⌋₊) (fun n => Real.log n) (weightAt χ Y) T

private theorem sumWindow_int {q : ℕ} (χ : DirichletCharacter ℂ q) (Y T : ℝ) : Integrable (sumWindow χ Y T) := by
  unfold sumWindow boxes
  apply integrable_finsetSum
  intro n _
  exact (integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc

private theorem sumWindow_memLp {q : ℕ} (χ : DirichletCharacter ℂ q) (Y T : ℝ) : MemLp (sumWindow χ Y T) 2 := by
  unfold sumWindow boxes
  apply memLp_finsetSum
  intro n _
  exact memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (weightAt χ Y n) (.inr measure_Ioc_lt_top.ne)

private theorem sumWindow_fourier {q : ℕ} (χ : DirichletCharacter ℂ q) {Y T : ℝ} (hT : 0 < T) (τ : ℝ) :
    𝓕 (sumWindow χ Y T) (τ/(2*Real.pi)) =
    boxKernel T τ * cutoffSum (LSeries.term (GoldbachSmoothing.twistedCoefficient χ) ((τ : ℂ)*I)) Y := by
  rw [sumWindow,boxes_transform _ _ _ hT,cutoffSum]
  apply congrArg (fun z : ℂ => boxKernel T τ*z)
  apply sum_congr rfl
  intro n hn
  have hpos := (Finset.mem_Ioc.mp hn).1
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hp : phase τ (Real.log n) = ((n : ℂ)^((τ : ℂ)*I))⁻¹ := by
    rw [←Complex.cpow_neg,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpos.ne'),phase]
    rw [show Complex.log (n : ℂ)=((Real.log n : ℝ) : ℂ) from (Complex.ofReal_log hnR.le).symm]
    congr 1; push_cast; ring
  rw [hp,LSeries.term_of_ne_zero hpos.ne',weightAt,div_eq_mul_inv]; ring

/-- The discrepancy for one multiplicative log-window, with its smooth
principal-character mean from Mellin inversion. -/
noncomputable def characterWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (Y T : ℝ) : ℝ → ℂ :=
  sumWindow χ Y T - principalFlag χ • mainWindow Y T

private theorem window_plancherel (cut : GoldbachMajorCutoff) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T) :
    (2*Real.pi)*(∫ v : ℝ, ‖characterWindow χ Y T v‖^2) = ∫ τ : ℝ, ‖boxKernel T τ *
      (cutoffSum (LSeries.term (GoldbachSmoothing.twistedCoefficient χ) ((τ : ℂ)*I)) Y -
      principalFlag χ*((Y : ℂ)^(1-(τ : ℂ)*I)*symbol (1-(τ : ℂ)*I)))‖^2 := by
  let P := sumWindow χ Y T
  let M := mainWindow Y T
  let F := characterWindow χ Y T
  have hp : Integrable P := sumWindow_int χ Y T
  have hm : Integrable M := mainWindow_integrable cut hY T
  have hf : Integrable F := hp.sub (hm.smul (principalFlag χ))
  have h₂ : MemLp F 2 := (sumWindow_memLp χ Y T).sub ((mainWindow_memLp cut hY T).const_smul (principalFlag χ))
  have ht (t : ℝ) : 𝓕 F t = 𝓕 P t-principalFlag χ * 𝓕 M t := by
    rw [Real.fourier_eq,Real.fourier_eq,Real.fourier_eq]
    change (∫ v : ℝ, 𝐞 (-inner ℝ v t) • (P v-principalFlag χ • M v)) = _
    have heq (v : ℝ) : 𝐞 (-inner ℝ v t) • (P v-principalFlag χ • M v) = 𝐞 (-inner ℝ v t) • P v-principalFlag χ*(𝐞 (-inner ℝ v t) • M v) := by
      simp only [Circle.smul_def,smul_eq_mul]; ring
    simp_rw [heq]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff t).mpr hp) (((Real.fourierIntegral_convergent_iff t).mpr hm).const_mul _),integral_const_mul]
  have htwo : 0 < 2*Real.pi := by positivity
  change (2*Real.pi)*(∫ v : ℝ, ‖F v‖^2) = _
  rw [←(box_plancherel hf h₂).2]
  calc
    _ = ∫ t : ℝ, ‖𝓕 F (t/(2*Real.pi))‖^2 := by
      rw [Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 F ξ‖^2),abs_of_pos htwo,smul_eq_mul]
    _ = _ := by
      apply integral_congr_ae; filter_upwards [] with t
      rw [ht,sumWindow_fourier χ hT,mainWindow_fourier cut hY hT]
      congr 2; ring

private def decay (v : ℝ) := (1+|v|)^(-(3/2) : ℝ)

private theorem decay_integrable : Integrable decay := by
  unfold decay
  simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2) (by simp; norm_num))

private theorem height_dilate (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 < T) (v : ℝ) :
    logHeight q (T*v) ≤ 5*logHeight q T*(1+|v|)^(1/4 : ℝ) := by
  let A := 1+|v|
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (abs_nonneg v)
  have hA := zero_lt_one.trans_le hA₁
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl : 0 < 2*(q : ℝ)*(2+|T*v|) := by positivity
  have hQR : 0 < 2*(q : ℝ)*(2+|T|) := by positivity
  have hscale : 2+|T*v| ≤ (2+|T|)*A := by rw [abs_mul]; dsimp [A]; nlinarith only [abs_nonneg T,abs_nonneg v]
  have hh := Real.log_le_log hl ((mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 2*(q : ℝ))).trans_eq (mul_assoc _ _ _).symm)
  rw [Real.log_mul hQR.ne' hA.ne'] at hh
  change logHeight q (T*v) ≤ logHeight q T + Real.log A at hh
  have hH := Goldbach.logHeight_ge_one q T
  have hpow : 1 ≤ A^(1/4 : ℝ) := Real.one_le_rpow hA₁ (by norm_num)
  have hlog := Real.log_le_rpow_div hA.le (by norm_num : (0 : ℝ) < 1/4)
  change logHeight q (T*v) ≤ 5*logHeight q T*A^(1/4 : ℝ)
  nlinarith only [hh,hlog,le_mul_of_one_le_right (zero_le_one.trans hH) hpow,
    le_mul_of_one_le_left (zero_le_one.trans hpow) hH]

/-- A fixed-modulus Selberg variance bound for the cubic-weighted
multiplicative intervals. The implicit constant is uniform in the character,
the scale, and the inverse logarithmic length of the window. -/
theorem character_window_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y T : ℝ}, 1 ≤ Y → 0 < T →
    (∫ v : ℝ, ‖characterWindow χ Y T v‖^2) ≤ K*Y*(5+Real.log Y)^2*(logHeight q T)^2/T := by
  obtain ⟨C,hC,h⟩ := cubic_twist_bound hf
  let J := ∫ v : ℝ, decay v
  have hJ : 0 ≤ J := integral_nonneg (fun v => Real.rpow_nonneg (by positivity) _)
  refine ⟨225*C^2*(J+1)/(2*Real.pi),by positivity [Real.pi_pos],?_⟩
  intro q _ χ Y T hY hT
  let D := C*Real.sqrt Y*(5+Real.log Y)
  have hl := Real.log_nonneg hY
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH := Goldbach.logHeight_ge_one q T
  let f (t : ℝ) := ‖boxKernel T t * (cutoffSum (LSeries.term (GoldbachSmoothing.twistedCoefficient χ) ((t : ℂ)*I)) Y -
      principalFlag χ*((Y : ℂ)^(1-(t : ℂ)*I)*symbol (1-(t : ℂ)*I)))‖^2
  have hpt (v : ℝ) : f (T*v) ≤ (15*D*logHeight q T/T)^2*decay v := by
    let A := 1+|v|
    have hA : 0 < A := by dsimp [A]; positivity
    have hb := boxKernel_decay (t := T*v) hT
    rw [abs_mul,abs_of_pos hT,show T+T*|v|=T*A by dsimp [A]; ring] at hb
    have herr := (h q χ hY (T*v)).trans (mul_le_mul_of_nonneg_left (height_dilate q hT v) hD)
    have hmul := mul_le_mul hb herr (norm_nonneg _) (by positivity : 0 ≤ 3/(T*A))
    change ‖boxKernel T (T*v) * _‖^2 ≤ _
    rw [norm_mul]
    apply (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmul 2).trans_eq
    change (3/(T*A)*(D*(5*logHeight q T*A^(1/4 : ℝ))))^2 = _
    have hid : (A^(1/4 : ℝ))^2/A^2 = A^(-(3/2) : ℝ) := by
      rw [←Real.rpow_mul_natCast hA.le,←Real.rpow_two A,←Real.rpow_sub hA]; norm_num
    change _ = (15*D*logHeight q T/T)^2*A^(-(3/2) : ℝ)
    rw [←hid]; ring
  have hInt : (∫ v : ℝ, f (T*v)) ≤ (15*D*logHeight q T/T)^2*J := by
    rw [←integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (decay_integrable.const_mul _) (ae_of_all _ hpt)
  have he := window_plancherel cut χ (zero_lt_one.trans_le hY) hT
  change (2*Real.pi)*(∫ v : ℝ, ‖characterWindow χ Y T v‖^2) = ∫ t : ℝ, f t at he
  rw [Measure.integral_comp_mul_left f,abs_of_pos (inv_pos.mpr hT),smul_eq_mul,←he] at hInt
  have hmain : (∫ v : ℝ, ‖characterWindow χ Y T v‖^2) ≤ (15*D*logHeight q T/T)^2*J/(T⁻¹*(2*Real.pi)) :=
    (le_div_iff₀' (mul_pos (inv_pos.mpr hT) (by positivity : 0 < 2*Real.pi))).mpr (by linarith only [hInt])
  apply hmain.trans
  have hden : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [D]
  field_simp
  rw [Real.sq_sqrt (zero_le_one.trans hY)]
  nlinarith only [hY]

open scoped ComplexConjugate Classical

private def pointWeight (Y T v : ℝ) (n : ℕ) : ℂ :=
  (Ioc (Real.log n-1/T) (Real.log n)).indicator
    (fun _ : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ)*(1-(n : ℂ)/(Y : ℂ))^2) v

/-- The cubic-weighted Mangoldt mass of the given unit residue class in
one log-window, minus its share of the smoothed continuous mass. -/
noncomputable def residueWindow {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (Y T v : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊Y⌋₊).filter (fun n : ℕ => (n : ZMod q)=a), pointWeight Y T v n -
    mainWindow Y T v/(q.totient : ℂ)

private theorem sum_units (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ a : (ZMod q)ˣ, χ (a : ZMod q)) = principalFlag χ*(q.totient : ℂ) := by
  classical
  by_cases h : χ=1
  · subst χ; simp [principalFlag,MulChar.one_apply_coe,ZMod.card_units_eq_totient]
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp h
  have he := Equiv.sum_comp (Equiv.mulLeft b) (fun a : (ZMod q)ˣ => χ (a : ZMod q))
  change (∑ a : (ZMod q)ˣ, χ (↑(b*a) : ZMod q)) = ∑ a : (ZMod q)ˣ, χ (a : ZMod q) at he
  simp only [Units.val_mul,map_mul,←Finset.mul_sum] at he
  simpa only [principalFlag,ite_eq_right h,zero_mul] using eq_zero_of_mul_eq_self_left hb he

private theorem window_transform {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y T v : ℝ) :
    (∑ a : (ZMod q)ˣ, χ (a : ZMod q)*residueWindow a Y T v) = characterWindow χ Y T v := by
  classical
  have hu (n : ℕ) : (∑ a : (ZMod q)ˣ, if (n : ZMod q)=a then χ (a : ZMod q)*pointWeight Y T v n else 0) =
      χ (n : ZMod q)*pointWeight Y T v n := by
    by_cases h : IsUnit (n : ZMod q)
    · obtain ⟨u,hu⟩ := h
      rw [←hu]; simp [Units.val_inj]
    · have hn (a : (ZMod q)ˣ) : (n : ZMod q) ≠ a := fun he => h (he ▸ a.isUnit)
      simp only [hn,ite_false,sum_const_zero,χ.map_nonunit h,zero_mul]
  have hP : (∑ a : (ZMod q)ˣ, χ (a : ZMod q)*
      (∑ n ∈ (Finset.Ioc 0 ⌊Y⌋₊).filter (fun n : ℕ => (n : ZMod q)=a), pointWeight Y T v n)) = sumWindow χ Y T v := by
    simp only [Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [sum_comm]; simp_rw [hu]
    apply sum_congr rfl
    intro n _
    by_cases hn : v ∈ Ioc (Real.log n-1/T) (Real.log n)
    · simp only [pointWeight,indicator_of_mem hn,weightAt,GoldbachSmoothing.twistedCoefficient,Pi.mul_apply]; ring
    · simp only [pointWeight,indicator_of_notMem hn,mul_zero]
  have hp : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [residueWindow,mul_sub,sum_sub_distrib,hP,←Finset.sum_mul,sum_units]
  change sumWindow χ Y T v-(principalFlag χ*q.totient)*(mainWindow Y T v/q.totient) =
    sumWindow χ Y T v-principalFlag χ*mainWindow Y T v
  field_simp

private theorem unit_transform_sq {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ (u : ZMod q)*f u‖^2) =
      (q.totient : ℝ)*∑ u : (ZMod q)ˣ, ‖f u‖^2 := by
  classical
  let F (χ : DirichletCharacter ℂ q) := ∑ u : (ZMod q)ˣ, χ (u : ZMod q)*f u
  have hc (χ : DirichletCharacter ℂ q) (v : (ZMod q)ˣ) : conj (χ (v : ZMod q)) = χ ((v : ZMod q)⁻¹) := by
    have hn : χ (v : ZMod q) ≠ 0 := fun he => by simpa only [he,norm_zero,zero_ne_one] using χ.unit_norm_eq_one v
    apply mul_left_cancel₀ hn
    rw [←map_mul,ZMod.inv_coe_unit,Units.mul_inv,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,χ.unit_norm_eq_one]; norm_num
  have orth (u v : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * conj (χ (v : ZMod q))) = if u=v then (q.totient : ℂ) else 0 := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, χ (v : ZMod q)⁻¹*χ (u : ZMod q) :=
        sum_congr rfl fun χ _ => by rw [hc,mul_comm]
      _ = _ := by rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]; simp only [Units.val_inj,eq_comm (a := v) (b := u)]
  have hF (χ : DirichletCharacter ℂ q) : F χ*conj (F χ) =
      ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ, (χ (u : ZMod q)*conj (χ (v : ZMod q)))*(f u*conj (f v)) := by
    simp only [F,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _; ring
  have hboth : (∑ χ, F χ*conj (F χ)) = (q.totient : ℂ)*∑ u, f u*conj (f u) := calc
    _ = ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)*conj (χ (v : ZMod q)))*(f u*conj (f v)) := by
      simp_rw [hF]; rw [sum_comm]
      apply sum_congr rfl; intro u _; rw [sum_comm]; simp only [sum_mul]
    _ = _ := by simp only [orth,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_sum]
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,F] using hboth

/-- The fixed-modulus mean square summed over all reduced residue classes.
Character orthogonality cancels the number of characters exactly. -/
theorem residue_window_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] {Y T : ℝ}, 1 ≤ Y → 0 < T →
    (∫ v : ℝ, ∑ a : (ZMod q)ˣ, ‖residueWindow a Y T v‖^2) ≤ K*Y*(5+Real.log Y)^2*(logHeight q T)^2/T := by
  obtain ⟨K,hK,h⟩ := character_window_variance hf cut
  refine ⟨K,hK,?_⟩
  intro q _ Y T hY hT
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have he (v : ℝ) := unit_transform_sq (fun a : (ZMod q)ˣ => residueWindow a Y T v)
  simp_rw [window_transform] at he
  have hi (χ : DirichletCharacter ℂ q) : Integrable (fun v : ℝ => ‖characterWindow χ Y T v‖^2) :=
    ((sumWindow_memLp χ Y T).sub ((mainWindow_memLp cut (zero_lt_one.trans_le hY) T).const_smul (principalFlag χ))).norm.integrable_sq
  have hc : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  apply le_of_mul_le_mul_left (a := (q.totient : ℝ)) _ hφ
  rw [←integral_const_mul]; simp_rw [←he]; rw [integral_finsetSum _ (fun χ _ => hi χ)]
  apply (sum_le_sum (s:=univ) (fun (χ : DirichletCharacter ℂ q) _ => h q χ hY hT)).trans_eq
  rw [sum_const,Finset.card_univ,hc,nsmul_eq_mul]

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
end

section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
open Finset Filter MeasureTheory Set Complex GoldbachCubicRiesz
open scoped Topology Classical
noncomputable section

private theorem cubic_combination (x : ℂ) {Y : ℝ} (hY : 0 < Y) :
    (1-x/(Y : ℂ))^2-6*(1-x/((2*Y : ℝ) : ℂ))^2+8*(1-x/((4*Y : ℝ) : ℂ))^2=3 := by
  have hn := Complex.ofReal_ne_zero.mpr hY.ne'
  push_cast; field_simp; ring

private theorem model_integral (Y T v : ℝ) : mainWindow Y T v = ∫ u in Ico v (v+1/T), logDensity Y u := by
  rw [mainWindow,convolution_def,←integral_indicator measurableSet_Ico]
  apply integral_congr_ae; filter_upwards [] with u
  change logDensity Y u*indicatorBox T (v-u) = (Ico v (v+1/T)).indicator (logDensity Y) u
  have hs : v-u ∈ Ioc (-(1/T)) 0 ↔ u ∈ Ico v (v+1/T) := by simp only [Set.mem_Ioc,Set.mem_Ico]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  by_cases hu : u ∈ Ico v (v+1/T)
  · rw [indicatorBox,indicator_of_mem (hs.mpr hu),indicator_of_mem hu,mul_one]
  · rw [indicatorBox,indicator_of_notMem (fun h => hu (hs.mp h)),indicator_of_notMem hu,mul_zero]

private theorem density_value {Y u : ℝ} (hY : 0 < Y) (hu : Real.exp u ≤ Y) :
    logDensity Y u = (Real.exp u : ℂ)*(1-(Real.exp u : ℂ)/(Y : ℂ))^2 := by
  have ht : (1/Y)*Real.exp u ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos (one_div_pos.mpr hY) (Real.exp_pos _),by rw [one_div,←div_eq_inv_mul,div_le_one hY]; exact hu⟩
  rw [logDensity,kernel,indicator_of_mem ht,Complex.real_smul]; push_cast; ring

private theorem remove_model_weight (cut : GoldbachMajorCutoff) {Y T v : ℝ} (hY : 0 < Y) (hT : 0 < T)
    (hend : Real.exp (v+1/T) ≤ Y) :
    mainWindow Y T v-6*mainWindow (2*Y) T v+8*mainWindow (4*Y) T v =
      3*((Real.exp (v+1/T)-Real.exp v : ℝ) : ℂ) := by
  let I := Ico v (v+1/T)
  have h₂ : 0 < 2*Y := by positivity
  have h₄ : 0 < 4*Y := by positivity
  have hi {Z : ℝ} (hZ : 0 < Z) : IntegrableOn (logDensity Z) I := (density_integrable cut hZ).integrableOn
  simp only [model_integral]
  change (∫ u in I, logDensity Y u)-6*(∫ u in I, logDensity (2*Y) u)+8*(∫ u in I, logDensity (4*Y) u) = _
  have hsub : Integrable (fun u => logDensity Y u-6*logDensity (2*Y) u) (volume.restrict I) :=
    (hi hY).sub ((hi h₂).const_mul (6 : ℂ))
  rw [←integral_const_mul,←integral_const_mul,←integral_sub (hi hY) ((hi h₂).const_mul (6 : ℂ)),
    ←integral_add hsub ((hi h₄).const_mul (8 : ℂ))]
  calc
    _ = ∫ u in I, (3 : ℂ)*(Real.exp u : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro u hu
      dsimp only
      have hy := (Real.exp_le_exp.mpr hu.2.le).trans hend
      rw [density_value hY hy,density_value h₂ (hy.trans (by linarith)),density_value h₄ (hy.trans (by linarith))]
      have h := cubic_combination (Real.exp u) hY
      linear_combination (Real.exp u : ℂ)*h
    _ = _ := by
      rw [integral_const_mul]
      have hcast : (∫ u in I, (Real.exp u : ℂ))=((∫ u in I, Real.exp u : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := volume.restrict I) (f := Real.exp)
      rw [hcast]; dsimp only [I]
      rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith [one_div_pos.mpr hT] : v≤v+1/T),integral_exp]

private def windowIndices {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (Z : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊Z⌋₊).filter (fun n : ℕ => (n : ZMod q)=a)

private theorem truncate_indices {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {Y T v : ℝ}
    (hend : Real.exp (v+1/T) ≤ Y) :
    ∑ n ∈ windowIndices a Y, pointWeight Y T v n =
      ∑ n ∈ windowIndices a (Real.exp (v+1/T)), pointWeight Y T v n := by
  symm
  apply sum_subset
  · apply Finset.filter_subset_filter; exact Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hend)
  · intro n hn hsmall
    obtain ⟨hn',hna⟩ := Finset.mem_filter.mp hn
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn').1
    have hl : v+1/T < Real.log n := by
      apply (Real.lt_log_iff_exp_lt hn₀).mpr
      by_contra! hle
      exact hsmall (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hn').1,(Nat.le_floor_iff (Real.exp_pos _).le).mpr hle⟩,hna⟩)
    exact indicator_of_notMem (show v ∉ Ioc (Real.log n-1/T) (Real.log n) from fun h => by linarith [h.1]) _

/-- Unweighted Mangoldt discrepancy in the half-open multiplicative interval
[exp(v),exp(v+1/T)) in one reduced residue class. -/
def sharpWindow {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (T v : ℝ) : ℂ :=
  (∑ n ∈ windowIndices a (Real.exp (v+1/T)),
    (Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ)) v) -
    ((Real.exp (v+1/T)-Real.exp v : ℝ) : ℂ)/(q.totient : ℂ)

private theorem deweight (cut : GoldbachMajorCutoff) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {Y T v : ℝ}
    (hY : 0 < Y) (hT : 0 < T) (hend : Real.exp (v+1/T) ≤ Y) :
    3*sharpWindow a T v=residueWindow a Y T v-6*residueWindow a (2*Y) T v+8*residueWindow a (4*Y) T v := by
  let I := windowIndices a (Real.exp (v+1/T))
  let g (n : ℕ) := (Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ)) v
  have hg (n : ℕ) : pointWeight Y T v n - 6*pointWeight (2*Y) T v n + 8*pointWeight (4*Y) T v n = 3*g n := by
    by_cases hn : v ∈ Ioc (Real.log n-1/T) (Real.log n)
    · simp only [pointWeight,g,indicator_of_mem hn]
      linear_combination (ArithmeticFunction.vonMangoldt n : ℂ)*cubic_combination (n : ℂ) hY
    · simp only [pointWeight,g,indicator_of_notMem hn,mul_zero,sub_zero,add_zero]
  have hsum : (∑ n ∈ I, pointWeight Y T v n) - 6*(∑ n ∈ I, pointWeight (2*Y) T v n) + 8*(∑ n ∈ I, pointWeight (4*Y) T v n) = 3*∑ n ∈ I, g n := by
    simp only [Finset.mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun n _ => hg n)
  have he {Z : ℝ} (hZ : Real.exp (v+1/T) ≤ Z) : residueWindow a Z T v = (∑ n ∈ I,pointWeight Z T v n)-mainWindow Z T v/q.totient := by
    change (∑ n ∈ windowIndices a Z, _) - _ = _
    rw [truncate_indices a hZ]
  have hm := remove_model_weight cut hY hT hend
  rw [he hend,he (hend.trans (by linarith : Y ≤ 2*Y)),he (hend.trans (by linarith : Y ≤ 4*Y))]
  change 3*((∑ n ∈ I, g n)-_/(q.totient : ℂ))=_
  linear_combination -hsum+((q.totient : ℂ)⁻¹)*hm

private theorem three_square {x a b c : ℂ} (he : 3*x=a-6*b+8*c) :
    ‖x‖^2 ≤ 27*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have hle : ‖3*x‖ ≤ ‖a‖+‖6*b‖+‖8*c‖ := calc
    _ = ‖a-6*b+8*c‖ := congrArg norm he
    _ ≤ ‖a-6*b‖+‖8*c‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_sub_le a (6*b)) le_rfl
  simp only [norm_mul,Complex.norm_ofNat] at hle
  have hp := pow_le_pow_left₀ (norm_nonneg x) (by linarith only [hle,norm_nonneg a,norm_nonneg b,norm_nonneg c] : ‖x‖ ≤ 3*(‖a‖+‖b‖+‖c‖)) 2
  nlinarith only [hp,sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

private theorem class_integrable (cut : GoldbachMajorCutoff) (q : ℕ) [NeZero q] {Y : ℝ} (hY : 0 < Y) (T : ℝ) :
    Integrable (fun v : ℝ => ∑ a : (ZMod q)ˣ, ‖residueWindow a Y T v‖^2) := by
  have he (v : ℝ) := unit_transform_sq (fun a : (ZMod q)ˣ => residueWindow a Y T v)
  simp_rw [window_transform] at he
  have hi (χ : DirichletCharacter ℂ q) : Integrable (fun v : ℝ => ‖characterWindow χ Y T v‖^2) :=
    ((sumWindow_memLp χ Y T).sub ((mainWindow_memLp cut hY T).const_smul (principalFlag χ))).norm.integrable_sq
  have hφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  apply ((integrable_finsetSum univ (fun χ _ => hi χ)).div_const (q.totient : ℝ)).congr
  filter_upwards [] with v
  rw [he v]; field_simp

/-- A uniform unweighted multiplicative-interval form of the Prachar estimate,
on a dyadic range of starting points in log coordinates. -/
theorem sharp_dyadic_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] {X T : ℝ}, 1 ≤ X → 1 ≤ T →
    (∫ v in Icc (Real.log X) (Real.log (2*X)), ∑ a : (ZMod q)ˣ, ‖sharpWindow a T v‖^2) ≤
      C*X*(5+Real.log (24*X))^2*(logHeight q T)^2/T := by
  obtain ⟨K,hK,h⟩ := residue_window_variance hf cut
  refine ⟨1134*K,by positivity,?_⟩
  intro q _ X T hX hT
  let I := Set.Icc (Real.log X) (Real.log (2*X))
  let E (Y v : ℝ) := ∑ a : (ZMod q)ˣ, ‖residueWindow a Y T v‖^2
  let R := 6*X
  let Q := (5+Real.log (24*X))^2*(logHeight q T)^2/T
  have hx := zero_lt_one.trans_le hX
  have ht := zero_lt_one.trans_le hT
  have hr : 1 ≤ R := by dsimp [R]; linarith only [hX]
  have hi {Y : ℝ} (hY : 1 ≤ Y) : Integrable (E Y) := class_integrable cut q (zero_lt_one.trans_le hY) T
  have h₁ := hi hr
  have h₂ := hi (by linarith : 1 ≤ 2*R)
  have h₄ := hi (by linarith : 1 ≤ 4*R)
  have hsum : Integrable (fun v => E R v+E (2*R) v+E (4*R) v) := (h₁.add h₂).add h₄
  have hpos (Y v : ℝ) : 0 ≤ E Y v := sum_nonneg (fun _ _ => sq_nonneg _)
  have hp (v : ℝ) (hv : v ∈ I) : (∑ a : (ZMod q)ˣ, ‖sharpWindow a T v‖^2) ≤ 27*(E R v+E (2*R) v+E (4*R) v) := by
    have hv' := Real.exp_le_exp.mpr hv.2
    rw [Real.exp_log (by positivity : 0 < 2*X)] at hv'
    have hend : Real.exp (v+1/T) ≤ R := by
      rw [Real.exp_add]
      have h := (Real.exp_le_exp.mpr ((div_le_one ht).mpr hT)).trans Real.exp_one_lt_three.le
      apply (mul_le_mul hv' h (Real.exp_pos _).le (by positivity)).trans_eq
      dsimp [R]; ring
    calc
      _ ≤ ∑ a : (ZMod q)ˣ, 27*(‖residueWindow a R T v‖^2+‖residueWindow a (2*R) T v‖^2+‖residueWindow a (4*R) T v‖^2) :=
        sum_le_sum fun a _ => three_square (deweight cut a (zero_lt_one.trans_le hr) ht hend)
      _ = _ := by simp only [E,←Finset.mul_sum,sum_add_distrib]
  have hbd {Y : ℝ} (hY : 1 ≤ Y) (hu : Y ≤ 24*X) : (∫ v : ℝ, E Y v) ≤ K*Y*Q := by
    apply (h q hY ht).trans
    have hlog := Real.log_le_log (zero_lt_one.trans_le hY) hu
    dsimp [Q]
    calc
      _ ≤ K*Y*(5+Real.log (24*X))^2*(logHeight q T)^2/T := by
        gcongr; linarith only [hlog,Real.log_nonneg hY]
      _ = _ := by ring
  calc
    _ ≤ ∫ v in I, 27*(E R v+E (2*R) v+E (4*R) v) := integral_mono_of_nonneg
      (ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (hsum.const_mul 27).integrableOn ((ae_restrict_mem measurableSet_Icc).mono hp)
    _ ≤ ∫ v : ℝ, 27*(E R v+E (2*R) v+E (4*R) v) := setIntegral_le_integral (hsum.const_mul 27)
      (ae_of_all _ fun v => by positivity [hpos R v,hpos (2*R) v,hpos (4*R) v])
    _ = 27*((∫ v, E R v)+(∫ v, E (2*R) v)+∫ v,E (4*R) v) := by
      have hh : Integrable (fun v => E R v+E (2*R) v) := h₁.add h₂
      rw [integral_const_mul,integral_add hh h₄,integral_add h₁ h₂]
    _ ≤ 27*(K*R*Q+K*(2*R)*Q+K*(4*R)*Q) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine add_le_add (add_le_add (hbd hr ?_) (hbd (by linarith) ?_)) (hbd (by linarith) ?_) <;> dsimp [R] <;> linarith
    _ = _ := by dsimp [R,Q]; ring

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
end

/-! The prime modelling lemma is from Gabriel Dahia, ChangFreimanRuzsa, revision
dfa8b875201637ab9718569c180468a8fabf9eae. The sampling, large spectrum,
and dense Bogolyubov theorems are from Joris Roos, lean-trilinearht, revision
7b4209609e6a7fb9d9935973ee8541495f943660. Both sources use the Apache-2.0 license. -/
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.AdditiveModel
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# Ruzsa's model lemma

A subset `X` of `ZMod q` with small doubling has a subset `X₁` of density `1 / s` in `X` that is
Freiman `s`-isomorphic to a subset of `ZMod m`, for any `m` with `#(s • X - s • X) ≤ m`. When
`#(X + X) ≤ κ * #X`, the Plünnecke–Ruzsa inequality allows `m ≤ κ ^ (2 * s) * #X`, so the density
of the image of `X₁` in `ZMod m` is bounded below in terms of `κ` and `s` alone.

The construction is Ruzsa's. Fix an invertible dilation `l` of `ZMod q`, which uses that `q` is
prime, and consider the integer representative `(l * x).val < q`. Splitting `Set.Ico 0 q` into `s`
intervals `Set.Ico (j * L) ((j + 1) * L)` of length `L = (q + s - 1) / s` and keeping the
interval `j` that contains the most dilated points produces `X₁` and the integer coordinate
`modelInt L j l x = (l * x).val - j * L`, which lies in `Set.Ico 0 L` and whose `s`-fold sums do
not wrap around modulo `q`. Reducing that coordinate modulo `m` is a Freiman `s`-isomorphism when
the dilation is good (`IsGoodDilation`): no nonzero element of `s • X - s • X` is dilated onto a
residue divisible by `m`. A good dilation exists by counting, because there are only
`#(s • X - s • X) ≤ m` elements to avoid and each of them rules out at most `(q - 1) / m`
dilations.

## Main statements

* `exists_subset_card_le_mul_card_isAddFreimanIso`: Ruzsa's model lemma over an arbitrary modulus
  `m` with `#(s • X - s • X) ≤ m`.
* `exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le`: the same statement with the
  Plünnecke–Ruzsa bound `m ≤ κ ^ (2 * s) * #X` for the modulus.
-/


namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

namespace RuzsaModel

variable {q m s L j : ℕ}

/-! ### Good dilations -/

/-- A dilation `l` of `ZMod q` is `m`-good for `D` when no nonzero element of `D` is dilated onto a
residue whose representative is divisible by `m`. -/
def IsGoodDilation (m : ℕ) (D : Finset (ZMod q)) (l : ZMod q) : Prop :=
  ∀ d ∈ D, d ≠ 0 → ¬ m ∣ (l * d).val

lemma IsGoodDilation.subset {D D' : Finset (ZMod q)} {l : ZMod q} (h : IsGoodDilation m D l)
    (hsub : D' ⊆ D) : IsGoodDilation m D' l := fun d hd ↦ h d (hsub hd)

/-- The nonzero residues of `ZMod q` whose canonical representative is divisible by `m`. Each
nonzero element of `D` forbids the dilations landing in this set. -/
def dvdResidues (q m : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun y ↦ y ≠ 0 ∧ m ∣ y.val

lemma mem_dvdResidues [NeZero q] {y : ZMod q} : y ∈ dvdResidues q m ↔ y ≠ 0 ∧ m ∣ y.val := by
  simp [dvdResidues]

/-- There are at most `(q - 1) / m` nonzero residues with representative divisible by `m`. -/
lemma card_dvdResidues_le (q m : ℕ) [NeZero q] : #(dvdResidues q m) ≤ (q - 1) / m := by
  suffices h : #(dvdResidues q m) ≤ #(Icc 1 ((q - 1) / m)) by simpa using h
  apply card_le_card_of_injOn (fun y ↦ y.val / m)
  · intro y hy
    obtain ⟨hy0, hdvd⟩ := mem_dvdResidues.1 hy
    have hval : 0 < y.val := ZMod.val_pos.2 hy0
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨(Nat.one_le_div_iff (Nat.pos_of_dvd_of_pos hdvd hval)).2 (Nat.le_of_dvd hval hdvd),
      Nat.div_le_div_right (by grind [ZMod.val_lt y])⟩
  · intro y hy z hz hyz
    obtain ⟨-, hy⟩ := mem_dvdResidues.1 hy
    obtain ⟨-, hz⟩ := mem_dvdResidues.1 hz
    apply ZMod.val_injective q
    rw [← Nat.div_mul_cancel hy, ← Nat.div_mul_cancel hz]
    exact congrArg (· * m) hyz

/-- The dilations `l` that send some nonzero `d ∈ D` into `dvdResidues q m`. -/
def forbiddenDilations [NeZero q] (m : ℕ) (D : Finset (ZMod q)) : Finset (ZMod q) :=
  (D.erase 0).biUnion fun d ↦ (dvdResidues q m).image (· * d⁻¹)

lemma card_forbiddenDilations_le [NeZero q] (m : ℕ) (D : Finset (ZMod q)) :
    #(forbiddenDilations m D) ≤ #(D.erase 0) * #(dvdResidues q m) := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul _ _ _ fun d _ ↦ card_image_le

/-- If `0 ∈ D` and `#D ≤ m`, fewer than `q - 1` dilations are forbidden. -/
lemma card_forbiddenDilations_lt [NeZero q] (hq : 2 ≤ q) {D : Finset (ZMod q)} (h0 : 0 ∈ D)
    (hD : #D ≤ m) : #(forbiddenDilations m D) < q - 1 := by
  have h := card_forbiddenDilations_le m D
  rw [card_erase_of_mem h0] at h
  rcases Nat.eq_zero_or_pos #(dvdResidues q m) with hK | hK
  · grind
  · have hKm : #(dvdResidues q m) * m ≤ q - 1 :=
      (Nat.mul_le_mul_right m (card_dvdResidues_le q m)).trans (Nat.div_mul_le_self _ _)
    grind [Nat.mul_le_mul_right #(dvdResidues q m) (Nat.sub_le_sub_right hD 1),
      Nat.sub_one_mul m #(dvdResidues q m)]

/-- A nonzero dilation outside `forbiddenDilations m D` is good. -/
lemma isGoodDilation_of_notMem_forbiddenDilations [Fact q.Prime] {D : Finset (ZMod q)}
    {l : ZMod q} (hl : l ≠ 0) (hlD : l ∉ forbiddenDilations m D) : IsGoodDilation m D l := by
  intro d hd hd0 hdvd
  apply hlD
  rw [forbiddenDilations, mem_biUnion]
  refine ⟨d, mem_erase.2 ⟨hd0, hd⟩, mem_image.2 ⟨l * d, ?_, mul_inv_cancel_right₀ hd0 l⟩⟩
  exact mem_dvdResidues.2 ⟨mul_ne_zero hl hd0, hdvd⟩

/-- A set `D` of at most `m` residues, containing `0`, admits a nonzero dilation that maps no
nonzero element of `D` onto a multiple of `m`.

A nonzero `d ∈ D` forbids only the dilations `l` with `l * d ∈ dvdResidues q m`, of which there
are at most `(q - 1) / m`, so at most `(#D - 1) * ((q - 1) / m) < q - 1` dilations are forbidden
altogether. -/
lemma exists_isGoodDilation (hq : q.Prime) {D : Finset (ZMod q)} (h0 : 0 ∈ D) (hD : #D ≤ m) :
    ∃ l : ZMod q, l ≠ 0 ∧ IsGoodDilation m D l := by
  have := Fact.mk hq
  obtain ⟨l, hl, hlD⟩ := exists_mem_notMem_of_card_lt_card
    (s := forbiddenDilations m D) (t := univ.erase 0)
    (by simpa using card_forbiddenDilations_lt hq.two_le h0 hD)
  exact ⟨l, ne_of_mem_erase hl,
    isGoodDilation_of_notMem_forbiddenDilations (ne_of_mem_erase hl) hlD⟩

/-! ### The model map -/

/-- The integer coordinate of the Ruzsa model: the representative of the dilated point, translated
so that the selected interval `Set.Ico (j * L) ((j + 1) * L)` starts at `0`. -/
def modelInt (L j : ℕ) (l x : ZMod q) : ℤ := ((l * x).val : ℤ) - j * L

/-- The Ruzsa model map: the integer coordinate `modelInt`, read in `ZMod m`. -/
def modelMap (m L j : ℕ) (l x : ZMod q) : ZMod m := (modelInt L j l x : ZMod m)

/-- The model coordinate of a point of the interval `j` is nonnegative. -/
lemma modelInt_nonneg {l x : ZMod q} (hx : (l * x).val / L = j) : 0 ≤ modelInt L j l x := by
  subst hx
  grind [modelInt, Nat.div_mul_le_self (l * x).val L]

/-- The model coordinate of a point of the interval `j` is smaller than the length `L`. -/
lemma modelInt_le (hL : 0 < L) {l x : ZMod q} (hx : (l * x).val / L = j) :
    modelInt L j l x ≤ L - 1 := by
  subst hx
  grind [modelInt, Nat.lt_div_mul_add (a := (l * x).val) hL]

/-- Read back in `ZMod q`, the model coordinate is the dilated point translated by `-(j * L)`. -/
lemma intCast_modelInt [NeZero q] (L j : ℕ) (l x : ZMod q) :
    (modelInt L j l x : ZMod q) = l * x - j * L := by
  simp [modelInt]

/-- The sum of the model coordinates of a multiset `σ`, read back in `ZMod q`, is
`l * σ.sum - card σ * (j * L)`. -/
lemma intCast_modelInt_sum [NeZero q] (L j : ℕ) (l : ZMod q) (σ : Multiset (ZMod q)) :
    ((σ.map (modelInt L j l)).sum : ZMod q) = l * σ.sum - Multiset.card σ * (j * L) := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, Int.cast_add,
      intCast_modelInt, ih]
    push_cast
    ring

/-- For two multisets of the same size, the difference of the sums of their model coordinates is
congruent to the dilated difference of their sums modulo `q`. -/
lemma intCast_modelInt_sum_sub [NeZero q] (L j : ℕ) (l : ZMod q) {σ τ : Multiset (ZMod q)}
    (h : Multiset.card σ = Multiset.card τ) :
    (((σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum : ℤ) : ZMod q) =
      l * (σ.sum - τ.sum) := by
  rw [Int.cast_sub, intCast_modelInt_sum, intCast_modelInt_sum, h]
  ring

/-- The model map is the integer coordinate read modulo `m`, so its multiset sums agree. -/
lemma intCast_modelInt_sum_eq_modelMap_sum (m L j : ℕ) (l : ZMod q) (σ : Multiset (ZMod q)) :
    ((σ.map (modelInt L j l)).sum : ZMod m) = (σ.map (modelMap m L j l)).sum := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [modelMap, ih]

/-- The sum of `n` elements of `A` lies in the `n`-fold sumset of `A`. -/
lemma multiset_sum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] {A : Finset G}
    {σ : Multiset G} (hσ : ∀ x ∈ σ, x ∈ A) : σ.sum ∈ Multiset.card σ • A := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    exact add_mem_add (hσ a (Multiset.mem_cons_self a t))
      (ih fun x hx ↦ hσ x (Multiset.mem_cons_of_mem hx))

/-- A good dilation forbids divisibility by `m` of the representative of a dilated nonzero
element, in the form used at the two signs of a difference of model sums. -/
lemma not_dvd_of_isGoodDilation [NeZero q] {D : Finset (ZMod q)} {l d : ZMod q}
    (hgood : IsGoodDilation m D l) (hd : d ∈ D) (hd0 : d ≠ 0) {u : ℤ} (hu0 : 0 < u)
    (huq : u < q) (hcong : (u : ZMod q) = l * d) : ¬ (m : ℤ) ∣ u := by
  intro hdvd
  refine hgood d hd hd0 (Int.natCast_dvd_natCast.1 ?_)
  rw [← hcong, ZMod.val_intCast, Int.emod_eq_of_lt hu0.le huq]
  exact hdvd

/-- The sum of the model coordinates of a multiset of elements of a single interval is
nonnegative. -/
lemma modelInt_sum_nonneg {A : Finset (ZMod q)} {l : ZMod q}
    (hA : ∀ x ∈ A, (l * x).val / L = j) {ρ : Multiset (ZMod q)} (hρ : ∀ x ∈ ρ, x ∈ A) :
    0 ≤ (ρ.map (modelInt L j l)).sum := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact modelInt_nonneg (hA x (hρ x hx))

/-- The sum of the model coordinates of a multiset `ρ` of elements of a single interval is at most
`card ρ * (L - 1)`. -/
lemma modelInt_sum_le {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hA : ∀ x ∈ A, (l * x).val / L = j) {ρ : Multiset (ZMod q)} (hρ : ∀ x ∈ ρ, x ∈ A) :
    (ρ.map (modelInt L j l)).sum ≤ Multiset.card ρ * (L - 1 : ℤ) := by
  refine (Multiset.sum_le_card_nsmul _ (L - 1 : ℤ) ?_).trans_eq (by simp)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact modelInt_le hL (hA x (hρ x hx))

/-- For multisets of `s` elements of a single interval, with `s * L < q + s`, the difference of the
sums of model coordinates has absolute value less than `q`. -/
lemma abs_modelInt_sum_sub_lt {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    {σ τ : Multiset (ZMod q)} (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A)
    (hcσ : Multiset.card σ = s) (hcτ : Multiset.card τ = s) :
    |(σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum| < q := by
  rw [abs_lt]
  constructor <;> grind [modelInt_sum_le hL hA hσ, modelInt_sum_le hL hA hτ,
    modelInt_sum_nonneg hA hσ, modelInt_sum_nonneg hA hτ]

/-- For multisets `σ`, `τ` of `s` elements of a single interval with distinct sums, a positive
difference of the sums of model coordinates is not divisible by `m` when the dilation is good. -/
lemma not_dvd_modelInt_sum_sub_of_pos [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) (hne : σ.sum ≠ τ.sum)
    (hpos : 0 < (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum) :
    ¬ (m : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum := by
  refine not_dvd_of_isGoodDilation hgood (sub_mem_sub (hcσ ▸ multiset_sum_mem_nsmul hσ)
    (hcτ ▸ multiset_sum_mem_nsmul hτ)) (sub_ne_zero.2 hne) hpos ?_
    (intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm))
  exact (le_abs_self _).trans_lt (abs_modelInt_sum_sub_lt hL hLwrap hA hσ hτ hcσ hcτ)

/-- For multisets `σ`, `τ` of `s` elements of `A`, the difference of the two sums of model
coordinates is divisible by `m` if and only if the two multiset sums agree in `ZMod q`.

Both implications use that the difference of the two integer sums has absolute value less than
`q`. It is congruent to `l * (σ.sum - τ.sum)` modulo `q`, hence vanishes when the sums agree.
Conversely, a nonzero difference divisible by `m` would exhibit a nonzero element of
`s • A - s • A` dilated onto a multiple of `m`, which a good dilation forbids. -/
lemma dvd_modelInt_sum_sub_iff [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) :
    (m : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum ↔ σ.sum = τ.sum := by
  constructor
  · intro hdvd
    by_contra hne
    rcases lt_trichotomy ((σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum) 0 with
      hneg | hzero | hpos
    · exact not_dvd_modelInt_sum_sub_of_pos hL hLwrap hA hgood hτ hσ hcτ hcσ (Ne.symm hne)
        (by grind) (dvd_sub_comm.1 hdvd)
    · apply hne
      rw [← sub_eq_zero, ← hl.mul_right_eq_zero,
        ← intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm), hzero, Int.cast_zero]
    · exact not_dvd_modelInt_sum_sub_of_pos hL hLwrap hA hgood hσ hτ hcσ hcτ hne hpos hdvd
  · intro heq
    have hq : (q : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm),
        heq, sub_self, mul_zero]
    simp [Int.eq_zero_of_abs_lt_dvd hq (abs_modelInt_sum_sub_lt hL hLwrap hA hσ hτ hcσ hcτ)]

/-- For multisets `σ`, `τ` of `s` elements of `A`, the sums of their images under the model map
agree if and only if their sums agree. -/
lemma modelMap_sum_eq_iff [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) :
    (σ.map (modelMap m L j l)).sum = (τ.map (modelMap m L j l)).sum ↔ σ.sum = τ.sum := by
  rw [← intCast_modelInt_sum_eq_modelMap_sum, ← intCast_modelInt_sum_eq_modelMap_sum,
    ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_modelInt_sum_sub_iff hl hL hLwrap hA hgood hσ hτ hcσ hcτ

/-- For `0 < s`, the model map is injective on `A`. -/
lemma injOn_modelMap [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l) (hs : 0 < s)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) : Set.InjOn (modelMap m L j l) A := by
  rintro x (hx : x ∈ A) y (hy : y ∈ A) hxy
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simpa using (modelMap_sum_eq_iff hl hL hLwrap hA hgood
    (σ := x ::ₘ Multiset.replicate n y) (τ := y ::ₘ Multiset.replicate n y)
    (by simp [Multiset.mem_replicate, hx, hy]) (by simp [Multiset.mem_replicate, hy])
    (by simp) (by simp)).1 (by simp [hxy])

/-- On a set `A` all of whose dilates land in the same interval of length `L`, and for a good
dilation, reduction of the model coordinate modulo `m` is a Freiman `s`-isomorphism onto its
image. -/
lemma isAddFreimanIso_modelMap [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hs : 0 < s) (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) :
    IsAddFreimanIso s (A : Set (ZMod q)) (A.image (modelMap m L j l) : Set (ZMod m))
      (modelMap m L j l) := by
  refine ⟨?_, fun σ τ hσ hτ hcσ hcτ ↦ modelMap_sum_eq_iff hl hL hLwrap hA hgood hσ hτ hcσ hcτ⟩
  rw [coe_image]
  exact (injOn_modelMap hl hs hL hLwrap hA hgood).bijOn_image

/-- For `0 < s` and `2 ≤ q`, there is an interval length `0 < L` with `q ≤ s * L < q + s`. -/
lemma exists_pos_le_mul_lt_add (hs : 0 < s) (hq : 2 ≤ q) : ∃ L, 0 < L ∧ q ≤ s * L ∧ s * L < q + s :=
  ⟨(q + s - 1) / s, (Nat.one_le_div_iff hs).2 (by grind), by
    grind [Nat.div_add_mod (q + s - 1) s, Nat.mod_lt (q + s - 1) hs], by
    grind [Nat.div_add_mod (q + s - 1) s]⟩

/-- If `s` intervals of length `L` cover `Set.Ico 0 q`, one of them contains at least a proportion
`1 / s` of the dilates of `X`. -/
lemma exists_card_le_mul_card_filter [NeZero q] (hs : 0 < s) (hL : 0 < L) (hcover : q ≤ s * L)
    (X : Finset (ZMod q)) (l : ZMod q) : ∃ j, #X ≤ s * #{x ∈ X | (l * x).val / L = j} := by
  obtain ⟨j, -, hj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun x ↦ (l * x).val / L) (t := range s) (b := (#X : ℚ) / s)
    (fun x _ ↦ mem_range.2 ((Nat.div_lt_iff_lt_mul hL).2 ((ZMod.val_lt _).trans_le hcover)))
    ⟨0, mem_range.2 hs⟩ (by simp [field])
  refine ⟨j, ?_⟩
  rw [mul_comm]
  exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℚ) < s)).1 hj

end RuzsaModel

open RuzsaModel

/-- **Ruzsa's model lemma.** A nonempty `X : Finset (ZMod q)`, `q` prime, has a subset `X₁` of
density at least `1 / s` which is Freiman `s`-isomorphic to a subset of `ZMod m`, for any modulus
`m` with `#(s • X - s • X) ≤ m`.

Only the invertibility of the dilation uses that `q` is prime. -/
lemma exists_subset_card_le_mul_card_isAddFreimanIso {q s m : ℕ} (hq : q.Prime) (hs : 0 < s)
    {X : Finset (ZMod q)} (hX : X.Nonempty) (hm : #(s • X - s • X) ≤ m) :
    ∃ X₁ ⊆ X, #X ≤ s * #X₁ ∧ ∃ φ : ZMod q → ZMod m,
      IsAddFreimanIso s (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ := by
  have := Fact.mk hq
  obtain ⟨l, hl0, hgood⟩ := exists_isGoodDilation hq hX.nsmul.zero_mem_sub hm
  obtain ⟨L, hL, hcover, hwrap⟩ := exists_pos_le_mul_lt_add hs hq.two_le
  obtain ⟨j, hj⟩ := exists_card_le_mul_card_filter hs hL hcover X l
  refine ⟨_, filter_subset _ _, hj, modelMap m L j l,
    isAddFreimanIso_modelMap (isUnit_iff_ne_zero.2 hl0) hs hL hwrap (by simp) (hgood.subset ?_)⟩
  gcongr
  all_goals exact filter_subset _ _

/-- Ruzsa's model lemma with the Plünnecke–Ruzsa bound on the modulus. If `#(X + X) ≤ κ * #X`,
the model group can be taken of size at most `κ ^ (2 * s) * #X`. The image of `X₁` then has
density at least `(s * κ ^ (2 * s))⁻¹` in `ZMod m`, a bound independent of `q`. -/
lemma exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le {q s : ℕ} {κ : ℝ}
    (hq : q.Prime) (hs : 0 < s) {X : Finset (ZMod q)} (hX : X.Nonempty)
    (hXX : #(X + X) ≤ κ * #X) :
    ∃ (m : ℕ) (X₁ : Finset (ZMod q)) (φ : ZMod q → ZMod m),
      0 < m ∧ m ≤ κ ^ (2 * s) * #X ∧ X₁ ⊆ X ∧ #X ≤ s * #X₁ ∧
      IsAddFreimanIso s (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ := by
  obtain ⟨X₁, hX₁, hcard, φ, hφ⟩ :=
    exists_subset_card_le_mul_card_isAddFreimanIso hq hs hX le_rfl
  refine ⟨#(s • X - s • X), X₁, φ, card_pos.2 ⟨0, hX.nsmul.zero_mem_sub⟩, ?_, hX₁, hcard, hφ⟩
  have h := (NNRat.cast_le (K := ℝ)).2 (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X s s)
  push_cast at h
  refine h.trans ?_
  rw [two_mul]
  gcongr
  exact (div_le_iff₀ (Nat.cast_pos.2 hX.card_pos)).2 hXX

end

end ChangFreimanRuzsa
/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/


/-!
# Khintchine inequality and empirical sampling

This file was automatically generated by Codex.

The Khintchine upper moment inequality for finite sums in real or complex
inner product spaces, two independent sign randomizations, and the empirical
sampling estimate for complex functions on arbitrary finite abelian groups.
For exponent p at least two and n positive independent uniform samples, the
expected pth power of the normalized Lp sampling error is at most
(4 sqrt(p/n) times the Lp norm of the function) to the pth power.
All statements and supporting definitions use only Mathlib and this module.
The sampling theorem is extended to the Croot-Sisask almost-period argument
using Markov's inequality, diagonal tuple fibers and translation invariance.
Probability-normalized Fourier inversion and Parseval give the general
trilinear correlation extraction estimate used by the finite inverse theorem.

Verified source: blueprint/formalization_blueprint.tex, lem:finite-fourier,
lines 177-209. The proof uses independent-copy symmetrization, the Khintchine
inequality and finite probability-space norm inequalities. The upper-moment
proof is adapted from ../lean-variationalsw as attributed below.
-/


section

namespace Auto
open Filter Polynomial MeasureTheory
open scoped Topology BigOperators ENNReal ComplexConjugate

/-- Probability-counting expectation written as a finite sum. -/
noncomputable def finiteAverage {G : Type*} [Fintype G] (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x

/-- Probability-normalized convolution, with the source's subtraction convention. -/
noncomputable def finiteConvolution {G : Type*} [Fintype G] [AddGroup G]
    (f g : G → ℂ) (x : G) : ℂ := finiteAverage (fun y => f y * g (x - y))

section Signs
variable {ι : Type*} [DecidableEq ι]

/-! The following sign-moment helpers are adapted from
`../lean-variationalsw/VariationalSW/Auto/KhintchineInequality.lean`
(Copyright 2026 Joris Roos, Apache 2.0; original author Claude).
Only the upper-moment argument is needed here. -/
/-- The Rademacher signed sum `∑_{i ∈ s} ε_i v_i` attached to the sign pattern `u ⊆ s`:
`ε_i = 1` if `i ∈ u` and `ε_i = -1` otherwise. -/
def rademacherSum {G : Type*} [AddCommGroup G] (s u : Finset ι) (v : ι → G) : G :=
  ∑ i ∈ s, if i ∈ u then v i else -v i

/-- The uniform average `2^{-|s|} ∑_{u ⊆ s} F u` over all sign patterns on `s`. -/
noncomputable def rademacherMean (s : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  (2 ^ s.card : ℝ)⁻¹ * ∑ u ∈ s.powerset, F u

/-- Adding a new index `a` with sign `-1`. -/
theorem rademacherSum_insert_of_subset {G : Type*} [AddCommGroup G] {s u : Finset ι} {a : ι}
    (ha : a ∉ s) (hu : u ⊆ s) (v : ι → G) :
    rademacherSum (insert a s) u v = -v a + rademacherSum s u v := by
  have hau : a ∉ u := fun h => ha (hu h)
  unfold rademacherSum
  rw [Finset.sum_insert ha]
  simp [hau]

/-- Adding a new index `a` with sign `+1`. -/
theorem rademacherSum_insert_insert {G : Type*} [AddCommGroup G] {s u : Finset ι} {a : ι}
    (ha : a ∉ s) (v : ι → G) :
    rademacherSum (insert a s) (insert a u) v = v a + rademacherSum s u v := by
  unfold rademacherSum
  rw [Finset.sum_insert ha]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  simp [Finset.mem_insert, hia]

end Signs

/-- Real two-point inequality driving the upper moment bound:
if `w² ≤ 4PA` and `4m ≤ c + 3`, `1 ≤ c`, then
`(P+A+w)^m + (P+A-w)^m ≤ 2 (P + cA)^m`. -/
theorem two_point_pow_aux {P A w c : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) (hw : w ^ 2 ≤ 4 * P * A)
    (hc : 1 ≤ c) (hQ : 0 < P + c * A) :
    ∀ m : ℕ, 4 * (m : ℝ) ≤ c + 3 →
      (P + A + w) ^ m + (P + A - w) ^ m ≤ 2 * (P + c * A) ^ m ∧
        (P + c * A) * (w * ((P + A + w) ^ m - (P + A - w) ^ m)) ≤
          2 * m * w ^ 2 * (P + c * A) ^ m := by
  set Q := P + c * A with hQdef
  set u := P + A with hudef
  have huQ : u ≤ Q := by nlinarith only [hA, hc]
  have hu : 0 ≤ u := by positivity
  intro m
  induction m with
  | zero => intro _; norm_num
  | succ m ih =>
    intro hm
    have hm' : 4 * (m : ℝ) ≤ c + 3 := by push_cast at hm; linarith
    obtain ⟨hF, hG⟩ := ih hm'
    have hQm : 0 ≤ Q ^ m := pow_nonneg hQ.le m
    have hstep1 : (u + w) ^ (m + 1) + (u - w) ^ (m + 1) =
        u * ((u + w) ^ m + (u - w) ^ m) + w * ((u + w) ^ m - (u - w) ^ m) := by ring
    have hstep2 : (u + w) ^ (m + 1) - (u - w) ^ (m + 1) =
        u * ((u + w) ^ m - (u - w) ^ m) + w * ((u + w) ^ m + (u - w) ^ m) := by ring
    have hmc : 4 * (m : ℝ) + 1 ≤ c := by push_cast at hm; linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor
    · -- Q * F_{m+1} ≤ 2 Q^{m+2}
      have key : Q * ((u + w) ^ (m + 1) + (u - w) ^ (m + 1)) ≤ Q * (2 * Q ^ (m + 1)) := by
        rw [hstep1]
        have h1 : Q * (u * ((u + w) ^ m + (u - w) ^ m)) ≤ Q * (u * (2 * Q ^ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hu) hQ.le
        have h2 : u * Q + m * w ^ 2 ≤ Q ^ 2 := by
          have : m * w ^ 2 ≤ m * (4 * P * A) := mul_le_mul_of_nonneg_left hw hm0
          have hPA : 0 ≤ P * A := mul_nonneg hP hA
          have hcc : c ≤ c * c := by nlinarith only [hc]
          have hid : Q ^ 2 - u * Q - m * (4 * P * A) =
              (c - 4 * m - 1) * (P * A) + (c * c - c) * A ^ 2 := by
            rw [hQdef, hudef]; ring
          nlinarith only [mul_le_mul_of_nonneg_left hmc hPA,
              mul_le_mul_of_nonneg_left hcc (sq_nonneg A), hw]
        have : Q * (u * ((u + w) ^ m + (u - w) ^ m)) + Q * (w * ((u + w) ^ m - (u - w) ^ m))
            ≤ Q * (u * (2 * Q ^ m)) + 2 * m * w ^ 2 * Q ^ m := by
          linarith
        calc Q * (u * ((u + w) ^ m + (u - w) ^ m) + w * ((u + w) ^ m - (u - w) ^ m))
            = Q * (u * ((u + w) ^ m + (u - w) ^ m)) + Q * (w * ((u + w) ^ m - (u - w) ^ m)) := by
              ring
          _ ≤ Q * (u * (2 * Q ^ m)) + 2 * m * w ^ 2 * Q ^ m := this
          _ = 2 * Q ^ m * (u * Q + m * w ^ 2) := by ring
          _ ≤ 2 * Q ^ m * (Q ^ 2) := by
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = Q * (2 * Q ^ (m + 1)) := by ring
      exact le_of_mul_le_mul_left key hQ
    · rw [hstep2]
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      have h1 : u * (Q * (w * ((u + w) ^ m - (u - w) ^ m))) ≤ u * (2 * m * w ^ 2 * Q ^ m) :=
        mul_le_mul_of_nonneg_left hG hu
      have h2 : Q * w ^ 2 * ((u + w) ^ m + (u - w) ^ m) ≤ Q * w ^ 2 * (2 * Q ^ m) :=
        mul_le_mul_of_nonneg_left hF (mul_nonneg hQ.le hw2)
      have h3 : u * (2 * m * w ^ 2 * Q ^ m) ≤ Q * (2 * m * w ^ 2 * Q ^ m) :=
        mul_le_mul_of_nonneg_right huQ (by positivity)
      calc Q * (w * (u * ((u + w) ^ m - (u - w) ^ m) + w * ((u + w) ^ m + (u - w) ^ m)))
          = u * (Q * (w * ((u + w) ^ m - (u - w) ^ m))) +
              Q * w ^ 2 * ((u + w) ^ m + (u - w) ^ m) := by ring
        _ ≤ Q * (2 * m * w ^ 2 * Q ^ m) + Q * w ^ 2 * (2 * Q ^ m) := by linarith
        _ = 2 * ((m + 1 : ℕ) : ℝ) * w ^ 2 * Q ^ (m + 1) := by push_cast; ring

section Vectors
variable {ι : Type*} [DecidableEq ι]
variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
include 𝕜

/-- Two-point inequality in an inner product space:
`(‖x+a‖²+μ)^n + (‖x-a‖²+μ)^n ≤ 2 (‖x‖²+μ+c‖a‖²)^n` whenever `1 ≤ c` and `4n ≤ c+3`. -/
theorem two_point_norm_pow (x a : H) {μ c : ℝ} (hμ : 0 ≤ μ) (hc : 1 ≤ c) (n : ℕ)
    (hn : 4 * (n : ℝ) ≤ c + 3) :
    (‖x + a‖ ^ 2 + μ) ^ n + (‖x - a‖ ^ 2 + μ) ^ n ≤ 2 * (‖x‖ ^ 2 + μ + c * ‖a‖ ^ 2) ^ n := by
  have hadd := norm_add_sq (𝕜 := 𝕜) x a
  have hsub := norm_sub_sq (𝕜 := 𝕜) x a
  set t := RCLike.re (inner 𝕜 x a) with ht
  have htle : t ^ 2 ≤ (‖x‖ * ‖a‖) ^ 2 := by
    have h1 : |t| ≤ ‖x‖ * ‖a‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) x a)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hP : 0 ≤ ‖x‖ ^ 2 + μ := by positivity
  have hA : 0 ≤ ‖a‖ ^ 2 := by positivity
  have hw : (2 * t) ^ 2 ≤ 4 * (‖x‖ ^ 2 + μ) * ‖a‖ ^ 2 := by
    have : 0 ≤ μ * ‖a‖ ^ 2 := mul_nonneg hμ hA
    nlinarith only [hμ, htle]
  rcases (show 0 ≤ ‖x‖ ^ 2 + μ + c * ‖a‖ ^ 2 by positivity).lt_or_eq with hQ | hQ
  · have := (two_point_pow_aux hP hA hw hc hQ n hn).1
    have e1 : ‖x + a‖ ^ 2 + μ = ‖x‖ ^ 2 + μ + ‖a‖ ^ 2 + 2 * t := by rw [hadd]; ring
    have e2 : ‖x - a‖ ^ 2 + μ = ‖x‖ ^ 2 + μ + ‖a‖ ^ 2 - 2 * t := by rw [hsub]; ring
    rw [e1, e2]
    exact this
  · have hx : ‖x‖ ^ 2 = 0 := by nlinarith only [sq_nonneg ‖x‖, sq_nonneg ‖a‖, hμ, hc, hQ]
    have ha : ‖a‖ ^ 2 = 0 := by nlinarith only [sq_nonneg ‖x‖, sq_nonneg ‖a‖, hμ, hc, hQ]
    have hμ0 : μ = 0 := by nlinarith only [sq_nonneg ‖x‖, sq_nonneg ‖a‖, hμ, hc, hQ]
    have hx0 : x = 0 := by simpa using hx
    have ha0 : a = 0 := by simpa using ha
    subst hx0 ha0 hμ0
    rcases n with _ | n <;> norm_num

/-- Even-moment bound with a free base point: for `1 ≤ c`, `4n ≤ c+3`, `μ ≥ 0`,
`∑_{u ⊆ s} (‖x + ∑ ε_i v_i‖² + μ)^n ≤ 2^{|s|} (‖x‖² + μ + c ∑ ‖v_i‖²)^n`. -/
theorem sum_powerset_norm_sq_add_pow_le (s : Finset ι) (v : ι → H) {c : ℝ} (hc : 1 ≤ c)
    (n : ℕ) (hn : 4 * (n : ℝ) ≤ c + 3) :
    ∀ (x : H) (μ : ℝ), 0 ≤ μ →
      ∑ u ∈ s.powerset, (‖x + rademacherSum s u v‖ ^ 2 + μ) ^ n ≤
        2 ^ s.card * (‖x‖ ^ 2 + μ + c * ∑ i ∈ s, ‖v i‖ ^ 2) ^ n := by
  induction s using Finset.induction_on with
  | empty => intro x μ _; simp [rademacherSum]
  | @insert a s ha ih =>
    intro x μ hμ
    rw [Finset.sum_powerset_insert ha]
    have e1 : ∀ u ∈ s.powerset, (‖x + rademacherSum (insert a s) u v‖ ^ 2 + μ) ^ n =
        (‖(x - v a) + rademacherSum s u v‖ ^ 2 + μ) ^ n := by
      intro u hu
      rw [rademacherSum_insert_of_subset ha (Finset.mem_powerset.mp hu)]
      rw [sub_eq_add_neg, add_assoc]
    have e2 : ∀ u ∈ s.powerset, (‖x + rademacherSum (insert a s) (insert a u) v‖ ^ 2 + μ) ^ n =
        (‖(x + v a) + rademacherSum s u v‖ ^ 2 + μ) ^ n := by
      intro u _
      rw [rademacherSum_insert_insert ha]
      rw [add_assoc]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    set S := ∑ i ∈ s, ‖v i‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hμ' : 0 ≤ μ + c * S := by nlinarith only [hc, hμ, hS]
    have htp := two_point_norm_pow 𝕜 x (v a) hμ' hc n hn
    calc _ ≤ 2 ^ s.card * (‖x - v a‖ ^ 2 + μ + c * S) ^ n +
          2 ^ s.card * (‖x + v a‖ ^ 2 + μ + c * S) ^ n := add_le_add (ih _ _ hμ) (ih _ _ hμ)
      _ = 2 ^ s.card * ((‖x + v a‖ ^ 2 + (μ + c * S)) ^ n +
          (‖x - v a‖ ^ 2 + (μ + c * S)) ^ n) := by ring
      _ ≤ 2 ^ s.card * (2 * (‖x‖ ^ 2 + (μ + c * S) + c * ‖v a‖ ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left htp (by positivity)
      _ = _ := by
          rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_succ]
          ring

/-- Even moments: `∑_{u ⊆ s} ‖∑ ε_i v_i‖^{2n} ≤ 2^{|s|} (c ∑ ‖v_i‖²)^n` for `1 ≤ c`, `4n ≤ c+3`. -/
theorem sum_powerset_norm_rademacherSum_pow_le (s : Finset ι) (v : ι → H) {c : ℝ}
    (hc : 1 ≤ c) (n : ℕ) (hn : 4 * (n : ℝ) ≤ c + 3) :
    ∑ u ∈ s.powerset, ‖rademacherSum s u v‖ ^ (2 * n) ≤
      2 ^ s.card * (c * ∑ i ∈ s, ‖v i‖ ^ 2) ^ n := by
  have := sum_powerset_norm_sq_add_pow_le 𝕜 s v hc n hn 0 0 le_rfl
  simpa [pow_mul] using this

/-- The explicit upper Khintchine constant `C_p = √(4 ⌈p/2⌉)`. -/
noncomputable def khintchineUpperConst (p : ℝ) : ℝ := Real.sqrt (4 * (⌈p / 2⌉₊ : ℝ))

omit 𝕜 in
/-- Positivity of the upper Khintchine constant. -/
theorem khintchineUpperConst_pos {p : ℝ} (hp : 0 < p) : 0 < khintchineUpperConst p := by
  unfold khintchineUpperConst
  have : (0 : ℝ) < ⌈p / 2⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (half_pos hp)
  positivity

/-- Upper Khintchine inequality, `p`-th power form:
`2^{-|s|} ∑_{u ⊆ s} ‖∑ ε_i v_i‖^p ≤ (C_p (∑ ‖v_i‖²)^{1/2})^p` for `0 < p`. -/
theorem khintchine_upper_rpow (s : Finset ι) (v : ι → H) {p : ℝ} (hp : 0 < p) :
    rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p) ≤
      (khintchineUpperConst p * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ p := by
  set n := ⌈p / 2⌉₊ with hndef
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (half_pos hp)).ne'
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set c : ℝ := 4 * (n : ℝ) with hcdef
  have hc : 1 ≤ c := by linarith only [hn1']
  have hnc : 4 * (n : ℝ) ≤ c + 3 := by linarith
  set S := ∑ i ∈ s, ‖v i‖ ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set N : ℝ := 2 ^ s.card with hNdef
  have hN : 0 < N := by positivity
  have heven := sum_powerset_norm_rademacherSum_pow_le 𝕜 s v hc n hnc
  set q : ℝ := 2 * n / p with hqdef
  have hpn : p ≤ 2 * n := by
    have := Nat.le_ceil (p / 2)
    rw [← hndef] at this
    linarith only [this]
  have hq : 1 ≤ q := by rw [hqdef, le_div_iff₀ hp]; linarith
  have hq0 : 0 < q := by linarith
  have hw : ∑ _u ∈ s.powerset, N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hN.ne'
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow s.powerset (fun _ => N⁻¹)
    (fun u => ‖rademacherSum s u v‖ ^ p) (fun _ _ => (inv_pos.mpr hN).le) hw
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hq
  have hzq : ∀ u : Finset ι,
      (‖rademacherSum s u v‖ ^ p) ^ q = ‖rademacherSum s u v‖ ^ (2 * n) := by
    intro u
    rw [← Real.rpow_mul (norm_nonneg _), hqdef, mul_div_cancel₀ _ hp.ne', ← Real.rpow_natCast]
    push_cast; ring_nf
  simp only [hzq] at hpm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hpm
  have hM : 0 ≤ rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p) := by
    unfold rademacherMean
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hMq : (rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)) ^ q ≤ (c * S) ^ n := by
    unfold rademacherMean
    refine hpm.trans ?_
    rw [inv_mul_le_iff₀ hN]
    exact heven
  have hcS : 0 ≤ c * S := by positivity
  calc rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)
      = ((rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)) ^ q) ^ q⁻¹ :=
        (Real.rpow_rpow_inv hM hq0.ne').symm
    _ ≤ ((c * S) ^ n) ^ q⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM _) hMq (inv_nonneg.mpr hq0.le)
    _ = (khintchineUpperConst p * Real.sqrt S) ^ p := by
        unfold khintchineUpperConst
        rw [← hndef, ← hcdef, ← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hcS, ← Real.rpow_natCast, ← Real.rpow_mul hcS, hqdef]
        congr 1
        field_simp

/-- Upper Khintchine inequality (Blueprint Lemma 2.6 (`lem:khintchine`), upper bound):
for vectors `v_i` in a real or complex inner product space and `0 < p < ∞`,
`(𝔼_ε ‖∑_{i ∈ s} ε_i v_i‖^p)^{1/p} ≤ C_p (∑_{i ∈ s} ‖v_i‖²)^{1/2}`, where the expectation is the
uniform average over the `2^{|s|}` sign patterns and `C_p = khintchineUpperConst p` depends
only on `p`. -/
theorem khintchine_upper (s : Finset ι) (v : ι → H) {p : ℝ} (hp : 0 < p) :
    (rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p)) ^ (1 / p) ≤
      khintchineUpperConst p * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have hC := (khintchineUpperConst_pos hp).le
  have hM : 0 ≤ rademacherMean s (fun u => ‖rademacherSum s u v‖ ^ p) := by
    unfold rademacherMean
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  calc _ ≤ ((khintchineUpperConst p * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hM (khintchine_upper_rpow 𝕜 s v hp) (by positivity)
    _ = _ := by rw [one_div, Real.rpow_rpow_inv (by positivity) hp.ne']

end Vectors

theorem khintchineUpperConst_le {p : ℝ} (hp : 2 ≤ p) :
    khintchineUpperConst p ≤ 2 * Real.sqrt p := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ p / 2 by positivity)
  calc khintchineUpperConst p ≤ Real.sqrt (4 * p) := by
        apply Real.sqrt_le_sqrt
        linarith
    _ = 2 * Real.sqrt p := by rw [Real.sqrt_mul (by norm_num)]; norm_num

/-- The source's dimension-free sign estimate, with the absolute constant `2`. -/
theorem signs_moment_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    (rademacherMean s (fun u => ‖rademacherSum s u a‖ ^ p)) ^ (1 / p) ≤
      2 * Real.sqrt p * Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) :=
  (khintchine_upper ℂ s a (by linarith)).trans
    (mul_le_mul_of_nonneg_right (khintchineUpperConst_le hp) (Real.sqrt_nonneg _))

theorem rademacherMean_mono {ι : Type*} (s : Finset ι)
    {f g : Finset ι → ℝ} (h : ∀ u ∈ s.powerset, f u ≤ g u) :
    rademacherMean s f ≤ rademacherMean s g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-! Finite uniform expectations used in sampling symmetrization. -/

noncomputable def uniformMean {A E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (f : A → E) : E := (Fintype.card A : ℝ)⁻¹ • ∑ a, f a

theorem uniformMean_const {A E : Type*} [Fintype A] [Nonempty A]
    [AddCommMonoid E] [Module ℝ E] (c : E) : uniformMean (fun _ : A => c) = c := by
  simp only [uniformMean, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem uniformMean_add {A E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (f g : A → E) :
    uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp [uniformMean, Finset.sum_add_distrib, smul_add]

theorem uniformMean_sub {A E : Type*} [Fintype A] [AddCommGroup E]
    [Module ℝ E] (f g : A → E) :
    uniformMean (fun a => f a - g a) = uniformMean f - uniformMean g := by
  simp [uniformMean, Finset.sum_sub_distrib, smul_sub]

theorem uniformMean_sum {A I E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (s : Finset I) (f : I → A → E) :
    uniformMean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, uniformMean (f i) := by
  simp only [uniformMean, Finset.smul_sum]
  exact Finset.sum_comm

theorem uniformMean_smul {A E : Type*} [Fintype A] [AddCommMonoid E]
    [Module ℝ E] (c : ℝ) (f : A → E) :
    uniformMean (fun a => c • f a) = c • uniformMean f := by
  simp only [uniformMean, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem uniformMean_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : uniformMean f ≤ uniformMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

theorem uniformMean_nonneg {A : Type*} [Fintype A] {f : A → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ uniformMean f := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => h a))

theorem uniformMean_equiv {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℝ E] (e : A ≃ B) (f : B → E) :
    uniformMean (fun a => f (e a)) = uniformMean f := by
  unfold uniformMean
  rw [Fintype.card_congr e, Equiv.sum_comp e]

theorem uniformMean_prod {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℝ E] (f : A × B → E) :
    uniformMean f = uniformMean (fun a => uniformMean (fun b => f (a, b))) := by
  simp only [uniformMean, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.smul_sum, smul_smul]
  rw [mul_comm]

theorem uniformMean_norm_rpow_le {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖uniformMean f‖ ^ p ≤ uniformMean (fun a => ‖f a‖ ^ p) := by
  have hcard : 0 < (Fintype.card A : ℝ) := by positivity
  have hn : ‖uniformMean f‖ ≤ uniformMean (fun a => ‖f a‖) := by
    unfold uniformMean
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  refine (Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)).trans ?_
  have hw : ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
    simp [← Nat.cast_smul_eq_nsmul ℝ, hcard.ne']
  simpa only [uniformMean, smul_eq_mul, Finset.mul_sum] using
    Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : A => (Fintype.card A : ℝ)⁻¹) (fun a => ‖f a‖)
      (fun _ _ => by positivity) hw (fun _ _ => norm_nonneg _) hp

theorem uniformMean_eval {I A E : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [AddCommMonoid E] [Module ℝ E]
    (i : I) (f : A → E) : uniformMean (fun a : I → A => f (a i)) = uniformMean f := by
  rw [← uniformMean_equiv (Equiv.funSplitAt i A).symm]
  simp only [Equiv.funSplitAt_symm_apply, dite_true]
  rw [uniformMean_prod]
  simp only [uniformMean_const]

/-- Jensen's introduction of an independent copy of the entire sample. -/
theorem sampling_ghost_bound {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (f : A → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    uniformMean (fun a : I → A =>
      ‖∑ i, (f (a i) - uniformMean f)‖ ^ p) ≤
    uniformMean (fun a : I → A => uniformMean (fun b : I → A =>
      ‖∑ i, (f (a i) - f (b i))‖ ^ p)) := by
  apply uniformMean_mono
  intro a
  have heq : uniformMean (fun b : I → A => ∑ i, (f (a i) - f (b i))) =
      ∑ i, (f (a i) - uniformMean f) := by
    rw [uniformMean_sum]
    simp only [uniformMean_sub, uniformMean_const, uniformMean_eval]
  rw [← heq]
  exact uniformMean_norm_rpow_le _ hp

/-- Swapping sample pairs at selected coordinates preserves the uniform distribution. -/
def samplePairSwap {I A : Type*} [DecidableEq I] (u : Finset I) :
    ((I → A) × (I → A)) ≃ ((I → A) × (I → A)) where
  toFun ab := (fun i => if i ∈ u then ab.1 i else ab.2 i,
    fun i => if i ∈ u then ab.2 i else ab.1 i)
  invFun ab := (fun i => if i ∈ u then ab.1 i else ab.2 i,
    fun i => if i ∈ u then ab.2 i else ab.1 i)
  left_inv ab := by ext i <;> dsimp <;> split_ifs <;> rfl
  right_inv ab := by ext i <;> dsimp <;> split_ifs <;> rfl

theorem samplePairSwap_difference {I A : Type*} [Fintype I] [DecidableEq I]
    (u : Finset I) (f : A → ℂ) (ab : (I → A) × (I → A)) :
    (∑ i, (f ((samplePairSwap u ab).1 i) - f ((samplePairSwap u ab).2 i))) =
      rademacherSum Finset.univ u (fun i => f (ab.1 i) - f (ab.2 i)) := by
  apply Finset.sum_congr rfl
  intro i _
  dsimp [samplePairSwap]
  split_ifs <;> simp

theorem uniformMean_rademacherMean_comm {A I : Type*} [Fintype A]
    (s : Finset I) (f : A → Finset I → ℝ) :
    uniformMean (fun a => rademacherMean s (f a)) =
      rademacherMean s (fun u => uniformMean (fun a => f a u)) := by
  simp only [uniformMean, rademacherMean, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem rademacherMean_const {I : Type*} (s : Finset I) (c : ℝ) :
    rademacherMean s (fun _ => c) = c := by
  simp [rademacherMean, Finset.card_powerset]

theorem sampling_sign_symmetrization {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : A → ℂ) (p : ℝ) :
    uniformMean (fun a : I → A => uniformMean (fun b : I → A =>
      ‖∑ i, (f (a i) - f (b i))‖ ^ p)) =
    uniformMean (fun ab : (I → A) × (I → A) =>
      rademacherMean Finset.univ (fun u =>
        ‖rademacherSum Finset.univ u (fun i => f (ab.1 i) - f (ab.2 i))‖ ^ p)) := by
  rw [← uniformMean_prod (fun ab : (I → A) × (I → A) =>
    ‖∑ i, (f (ab.1 i) - f (ab.2 i))‖ ^ p), uniformMean_rademacherMean_comm]
  have heq (u : Finset I) :
      uniformMean (fun ab : (I → A) × (I → A) =>
        ‖rademacherSum Finset.univ u (fun i => f (ab.1 i) - f (ab.2 i))‖ ^ p) =
      uniformMean (fun ab : (I → A) × (I → A) =>
        ‖∑ i, (f (ab.1 i) - f (ab.2 i))‖ ^ p) := by
    simpa only [samplePairSwap_difference] using uniformMean_equiv (samplePairSwap u)
      (fun ab : (I → A) × (I → A) => ‖∑ i, (f (ab.1 i) - f (ab.2 i))‖ ^ p)
  simp only [heq, rademacherMean_const]

theorem signs_moment_le_sum_rpow {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    rademacherMean Finset.univ (fun u => ‖rademacherSum Finset.univ u a‖ ^ p) ≤
      khintchineUpperConst p ^ p * (Fintype.card I : ℝ) ^ (p / 2 - 1) *
        ∑ i, ‖a i‖ ^ p := by
  have hC := (khintchineUpperConst_pos (show 0 < p by linarith)).le
  refine (khintchine_upper_rpow ℂ Finset.univ a (by linarith)).trans ?_
  rw [Real.mul_rpow hC (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Finset.sum_nonneg (fun i _ => sq_nonneg ‖a i‖))]
  have heq : (1 / 2 : ℝ) * p = p / 2 := by ring
  rw [heq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => ‖a i‖ ^ 2) (show 1 ≤ p / 2 by linarith) (fun i _ => sq_nonneg _)
  convert h using 1
  simp only [Finset.card_univ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

theorem norm_sub_rpow_le (a b : ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖a - b‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le a b) (by linarith)).trans ?_
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i : Fin 2 => if i = 0 then ‖a‖ else ‖b‖) hp
    (fun i _ => by split_ifs <;> positivity)
  simpa [Fin.sum_univ_two] using h

theorem uniformMean_comm {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℝ E] (f : A → B → E) :
    uniformMean (fun a => uniformMean (f a)) =
      uniformMean (fun b => uniformMean (fun a => f a b)) := by
  simp only [uniformMean, ← Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, mul_comm]

theorem sample_difference_moment {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (f : A → ℂ) (i : I) {p : ℝ} (hp : 1 ≤ p) :
    uniformMean (fun ab : (I → A) × (I → A) =>
      ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) ≤
        (2 : ℝ) ^ p * uniformMean (fun a => ‖f a‖ ^ p) := by
  refine (uniformMean_mono (fun ab : (I → A) × (I → A) =>
    norm_sub_rpow_le (f (ab.1 i)) (f (ab.2 i)) hp)).trans_eq ?_
  change uniformMean (fun ab : (I → A) × (I → A) =>
    (2 : ℝ) ^ (p - 1) • (‖f (ab.1 i)‖ ^ p + ‖f (ab.2 i)‖ ^ p)) = _
  rw [uniformMean_smul, uniformMean_add]
  rw [uniformMean_prod (fun ab : (I → A) × (I → A) => ‖f (ab.1 i)‖ ^ p),
    uniformMean_prod (fun ab : (I → A) × (I → A) => ‖f (ab.2 i)‖ ^ p)]
  simp only [uniformMean_const, smul_eq_mul]
  rw [uniformMean_eval i (fun a => ‖f a‖ ^ p)]
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

/-- Centered sums of independent uniform samples have square-root sample-size growth. -/
theorem sampling_sum_moment_bound {I A : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype A] [Nonempty A] (f : A → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : I → A => ‖∑ i, (f (a i) - uniformMean f)‖ ^ p) ≤
      (2 * khintchineUpperConst p * Real.sqrt (Fintype.card I)) ^ p *
        uniformMean (fun a => ‖f a‖ ^ p) := by
  let D := khintchineUpperConst p ^ p * (Fintype.card I : ℝ) ^ (p / 2 - 1)
  have hD : 0 ≤ D := by dsimp [D, khintchineUpperConst]; positivity
  have hN : 0 < (Fintype.card I : ℝ) := by positivity
  have hC := (khintchineUpperConst_pos (show 0 < p by linarith)).le
  calc _ ≤ uniformMean (fun a : I → A => uniformMean (fun b : I → A =>
          ‖∑ i, (f (a i) - f (b i))‖ ^ p)) := sampling_ghost_bound f (by linarith)
    _ = _ := sampling_sign_symmetrization f p
    _ ≤ uniformMean (fun ab : (I → A) × (I → A) =>
          D * ∑ i, ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) :=
        uniformMean_mono (fun ab => signs_moment_le_sum_rpow _ hp)
    _ = D * ∑ i, uniformMean (fun ab : (I → A) × (I → A) =>
          ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) := by
        change uniformMean (fun ab : (I → A) × (I → A) =>
          D • ∑ i, ‖f (ab.1 i) - f (ab.2 i)‖ ^ p) = _
        rw [uniformMean_smul, uniformMean_sum, smul_eq_mul]
    _ ≤ D * ∑ _ : I, ((2 : ℝ) ^ p * uniformMean (fun a => ‖f a‖ ^ p)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
          sample_difference_moment f i (by linarith))) hD
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
        rw [Real.mul_rpow (mul_nonneg (by norm_num) hC) (Real.sqrt_nonneg _),
          Real.mul_rpow (by norm_num) hC, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hN.le, Real.rpow_sub hN, Real.rpow_one]
        have he : (1 / 2 : ℝ) * p = p / 2 := by ring
        rw [he]
        field_simp

theorem sampling_mean_moment_bound {I A : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype A] [Nonempty A] (f : A → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : I → A => ‖uniformMean (fun i => f (a i)) - uniformMean f‖ ^ p) ≤
      (4 * Real.sqrt (p / Fintype.card I)) ^ p * uniformMean (fun a => ‖f a‖ ^ p) := by
  have hN : 0 < (Fintype.card I : ℝ) := by positivity
  have hC := (khintchineUpperConst_pos (show 0 < p by linarith)).le
  have heq (a : I → A) : uniformMean (fun i => f (a i)) - uniformMean f =
      (Fintype.card I : ℝ)⁻¹ • ∑ i, (f (a i) - uniformMean f) := by
    calc _ = uniformMean (fun i => f (a i) - uniformMean f) := by
          rw [uniformMean_sub, uniformMean_const]
      _ = _ := rfl
  simp_rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
    Real.mul_rpow (inv_nonneg.mpr hN.le) (norm_nonneg _)]
  change uniformMean (fun a : I → A => (Fintype.card I : ℝ)⁻¹ ^ p •
    ‖∑ i, (f (a i) - uniformMean f)‖ ^ p) ≤ _
  rw [uniformMean_smul, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (sampling_sum_moment_bound f hp)
    (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hN.le) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (uniformMean_nonneg (fun a => by positivity))
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  have hs := Real.sq_sqrt hN.le
  have hs0 : 0 < Real.sqrt (Fintype.card I) := Real.sqrt_pos.mpr hN
  calc (Fintype.card I : ℝ)⁻¹ * (2 * khintchineUpperConst p * Real.sqrt (Fintype.card I))
      = 2 * khintchineUpperConst p / Real.sqrt (Fintype.card I) := by
        field_simp
        nlinarith only [hC, hs]
    _ ≤ 4 * Real.sqrt p / Real.sqrt (Fintype.card I) := by
        apply div_le_div_of_nonneg_right _ hs0.le
        nlinarith [khintchineUpperConst_le hp]
    _ = 4 * Real.sqrt (p / Fintype.card I) := by rw [Real.sqrt_div (by linarith)]; ring

/-- Finite `Lᵖ` norm with probability counting measure. -/
noncomputable def finiteLpNorm {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) : ℝ :=
  uniformMean (fun x => ‖f x‖ ^ p) ^ (1 / p)

theorem finiteLpNorm_rpow {G : Type*} [Fintype G] (f : G → ℂ) {p : ℝ} (hp : 0 < p) :
    finiteLpNorm p f ^ p = uniformMean (fun x => ‖f x‖ ^ p) := by
  unfold finiteLpNorm
  rw [one_div]
  exact Real.rpow_inv_rpow (uniformMean_nonneg (fun x : G =>
    Real.rpow_nonneg (norm_nonneg (f x)) p)) hp.ne'

theorem uniformMean_translate {G E : Type*} [AddGroup G] [Fintype G]
    [AddCommMonoid E] [Module ℝ E] (f : G → E) (a : G) :
    uniformMean (fun x => f (x - a)) = uniformMean f :=
  uniformMean_equiv (Equiv.subRight a) f

/-- Sampling estimate for translates; samples may be drawn uniformly from any finite type. -/
theorem sampling_translate_moment_bound {G A I : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Nonempty I]
    (z : A → G) (f : G → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : I → A => finiteLpNorm p (fun x =>
      uniformMean (fun i => f (x - z (a i))) - uniformMean (fun b => f (x - z b))) ^ p) ≤
      (4 * Real.sqrt (p / Fintype.card I) * finiteLpNorm p f) ^ p := by
  simp only [finiteLpNorm_rpow _ (show 0 < p by linarith)]
  rw [uniformMean_comm]
  refine (uniformMean_mono (fun x =>
    sampling_mean_moment_bound (fun b => f (x - z b)) hp)).trans_eq ?_
  change uniformMean (fun x => (4 * Real.sqrt (p / Fintype.card I)) ^ p •
    uniformMean (fun b => ‖f (x - z b)‖ ^ p)) = _
  rw [uniformMean_smul, uniformMean_comm]
  have ht (b : A) : uniformMean (fun x => ‖f (x - z b)‖ ^ p) =
      uniformMean (fun x => ‖f x‖ ^ p) :=
    uniformMean_translate (fun x => ‖f x‖ ^ p) (z b)
  simp only [ht, uniformMean_const, smul_eq_mul]
  rw [Real.mul_rpow (x := 4 * Real.sqrt (p / Fintype.card I))
      (y := finiteLpNorm p f) (by positivity) (Real.rpow_nonneg
        (uniformMean_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (f x)) p)) _),
    finiteLpNorm_rpow _ (by linarith)]

theorem uniformMean_complex_eq {G : Type*} [Fintype G] (f : G → ℂ) :
    uniformMean f = finiteAverage f := by
  simp [uniformMean, finiteAverage, Complex.real_smul]

/-- The probability-density normalization `1_A / (|A| / |G|)`. -/
noncomputable def finiteSetDensity {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) : ℂ :=
  if x ∈ A then (Fintype.card G : ℂ) / A.card else 0

theorem finiteConvolution_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (x : G) : finiteConvolution f g x = finiteConvolution g f x := by
  unfold finiteConvolution finiteAverage
  congr 1
  simpa only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm] using
    (Equiv.sum_comp (Equiv.subLeft x) (fun y => g y * f (x - y)))

theorem finiteConvolution_setDensity {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (f : G → ℂ) (x : G) :
    finiteConvolution f (finiteSetDensity A) x = uniformMean (fun a : A => f (x - a)) := by
  rw [finiteConvolution_comm]
  simp only [finiteConvolution, finiteAverage, finiteSetDensity, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, ← Finset.mul_sum]
  rw [uniformMean_complex_eq]
  simp only [finiteAverage, Fintype.card_coe]
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  simp only [Finset.univ_inter]
  congr 1
  exact (A.sum_coe_sort (fun a => f (x - a))).symm

/-- Blueprint `lem:finite-fourier`: the sampling inequality with probability counting
norms and convolution, with the absolute constant `4`. -/
theorem sampling_convolution_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (n : ℕ) (hn : 0 < n)
    (f : G → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    uniformMean (fun a : Fin n → A => finiteLpNorm p (fun x =>
      uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x) ^ p) ≤
      (4 * Real.sqrt (p / n) * finiteLpNorm p f) ^ p := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : Nonempty A := by obtain ⟨a, ha⟩ := hA; exact ⟨⟨a, ha⟩⟩
  simp only [finiteConvolution_setDensity]
  simpa only [Fintype.card_fin] using
    sampling_translate_moment_bound (I := Fin n) (fun a : A => (a : G)) f hp

/-! ### Finite probability Lp norm laws for almost periods -/

theorem finiteLpNorm_nonneg {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) :
    0 ≤ finiteLpNorm p f := Real.rpow_nonneg (uniformMean_nonneg (fun _ => by positivity)) _

theorem finiteLpNorm_eq_scaled_sum {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) :
    finiteLpNorm p f = ((Fintype.card G : ℝ)⁻¹) ^ (1 / p) *
      (∑ x, ‖f x‖ ^ p) ^ (1 / p) := by
  unfold finiteLpNorm uniformMean
  rw [smul_eq_mul, Real.mul_rpow (by positivity) (by positivity)]

theorem finiteLpNorm_zero {G : Type*} [Fintype G] {p : ℝ} (hp : 0 < p) :
    finiteLpNorm p (fun _ : G => (0 : ℂ)) = 0 := by
  simp only [finiteLpNorm, uniformMean, norm_zero, Real.zero_rpow hp.ne',
    Finset.sum_const_zero, smul_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

theorem finiteLpNorm_neg {G : Type*} [Fintype G] (p : ℝ) (f : G → ℂ) :
    finiteLpNorm p (fun x => -f x) = finiteLpNorm p f := by
  simp [finiteLpNorm]

/-- Minkowski for the actual probability-counting norm used by the sampling theorem. -/
theorem finiteLpNorm_add_le {G : Type*} [Fintype G] {p : ℝ} (hp : 1 ≤ p)
    (f g : G → ℂ) :
    finiteLpNorm p (fun x => f x + g x) ≤ finiteLpNorm p f + finiteLpNorm p g := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hroot : 0 ≤ 1 / p := by positivity
  rw [finiteLpNorm_eq_scaled_sum, finiteLpNorm_eq_scaled_sum, finiteLpNorm_eq_scaled_sum,
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (∑ x, (‖f x‖ + ‖g x‖) ^ p) ^ (1 / p) := by
      apply Real.rpow_le_rpow (by positivity) _ hroot
      exact Finset.sum_le_sum (fun x _ => Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0)
    _ ≤ _ := Real.Lp_add_le_of_nonneg Finset.univ (f := fun x => ‖f x‖)
      (g := fun x => ‖g x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

theorem finiteLpNorm_translate {G : Type*} [AddGroup G] [Fintype G]
    (p : ℝ) (f : G → ℂ) (a : G) :
    finiteLpNorm p (fun x => f (x - a)) = finiteLpNorm p f := by
  unfold finiteLpNorm
  exact congrArg (fun r : ℝ => r ^ (1 / p))
    (uniformMean_translate (fun x => ‖f x‖ ^ p) a)

theorem finiteLpNorm_translate_add {G : Type*} [AddGroup G] [Fintype G]
    (p : ℝ) (f : G → ℂ) (a : G) :
    finiteLpNorm p (fun x => f (x + a)) = finiteLpNorm p f := by
  simpa only [sub_neg_eq_add] using finiteLpNorm_translate p f (-a)

/-! ### Markov counting and the source sample size -/

open Classical in
/-- A nonnegative finite random variable of mean at most half a threshold
is below that threshold on at least half the sample space. The threshold
may be zero. -/
theorem uniformMean_half_good {A : Type*} [Fintype A] [Nonempty A]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) {R : ℝ} (hR : 0 ≤ R)
    (hmean : uniformMean u ≤ R / 2) :
    (Fintype.card A : ℝ) / 2 ≤ ((Finset.univ.filter (fun a => u a ≤ R)).card : ℝ) := by
  classical
  have hn : (0 : ℝ) < Fintype.card A := by positivity
  have hsum : ∑ a, u a ≤ (Fintype.card A : ℝ) * R / 2 := by
    have h := mul_le_mul_of_nonneg_left hmean hn.le
    unfold uniformMean at h
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h
    nlinarith
  by_contra hg
  let B : Finset A := Finset.univ.filter (fun a => ¬u a ≤ R)
  have hc : ((Finset.univ.filter (fun a => u a ≤ R)).card : ℝ) + (B.card : ℝ) =
      Fintype.card A := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a => u a ≤ R)
  have hb : (Fintype.card A : ℝ) / 2 < B.card := by linarith only [hg, hc]
  have hbpos : 0 < B.card := by exact_mod_cast (show (0 : ℝ) < B.card by linarith)
  obtain ⟨b, hbb⟩ := Finset.card_pos.mp hbpos
  have hstrict : (B.card : ℝ) * R < ∑ a, u a := by
    calc
      _ = ∑ _a ∈ B, R := by simp
      _ < ∑ a ∈ B, u a := Finset.sum_lt_sum
        (fun a ha => (lt_of_not_ge (Finset.mem_filter.mp ha).2).le)
        ⟨b, hbb, lt_of_not_ge (Finset.mem_filter.mp hbb).2⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => hu a)
  have hmul := mul_le_mul_of_nonneg_right hb.le hR
  nlinarith

/-- An explicit universal sample size for the almost-period theorem. -/
noncomputable def almostPeriodSampleSize (p ε : ℝ) : ℕ := ⌈64 * p / ε ^ 2⌉₊

theorem almostPeriodSampleSize_pos {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    0 < almostPeriodSampleSize p ε := by
  unfold almostPeriodSampleSize
  exact Nat.ceil_pos.mpr (by positivity)

/-- At the chosen sample size, the sampling constant is at most `epsilon/2`. -/
theorem almostPeriodSampleSize_factor {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    4 * Real.sqrt (p / almostPeriodSampleSize p ε) ≤ ε / 2 := by
  have hn : (0 : ℝ) < almostPeriodSampleSize p ε := by
    exact_mod_cast almostPeriodSampleSize_pos hp hε
  have hnlow := Nat.le_ceil (64 * p / ε ^ 2)
  change 64 * p / ε ^ 2 ≤ (almostPeriodSampleSize p ε : ℝ) at hnlow
  have hmul := (div_le_iff₀ (sq_pos_of_pos hε)).mp hnlow
  have hratio : p / almostPeriodSampleSize p ε ≤ ε ^ 2 / 64 := by
    apply (div_le_iff₀ hn).mpr
    nlinarith
  have hsq := Real.sq_sqrt (show 0 ≤ p / almostPeriodSampleSize p ε by positivity)
  have hs0 := Real.sqrt_nonneg (p / almostPeriodSampleSize p ε)
  nlinarith only [hε, hratio, hsq]

/-- The actual sample tuples giving the required `Lp` approximation. -/
noncomputable def goodSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) : Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter (fun a => finiteLpNorm p (fun x =>
    uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x) ≤
      ε * finiteLpNorm p f)

theorem mem_goodSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) (a : Fin n → A) :
    a ∈ goodSampleTuples A n f p ε ↔ finiteLpNorm p (fun x =>
      uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x) ≤
        ε * finiteLpNorm p f := by
  classical
  simp [goodSampleTuples]

/-- Blueprint `lem:almostperiods`, lines 777-781: at least half of all
tuples of `ceil(64*p/epsilon^2)` samples are good. -/
theorem goodSampleTuples_card_lower {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    (A.card : ℝ) ^ almostPeriodSampleSize p ε / 2 ≤
      ((goodSampleTuples A (almostPeriodSampleSize p ε) f p ε).card : ℝ) := by
  classical
  let : Nonempty A := by obtain ⟨a, ha⟩ := hA; exact ⟨⟨a, ha⟩⟩
  have hp0 : 0 < p := by linarith
  let n := almostPeriodSampleSize p ε
  let E : (Fin n → A) → ℝ := fun a => finiteLpNorm p (fun x =>
    uniformMean (fun i => f (x - a i)) - finiteConvolution f (finiteSetDensity A) x)
  have hEn (a : Fin n → A) : 0 ≤ E a := finiteLpNorm_nonneg _ _
  have hfn : 0 ≤ finiteLpNorm p f := finiteLpNorm_nonneg _ _
  have htarget : 0 ≤ ε * finiteLpNorm p f := mul_nonneg hε.le hfn
  have hmoment : uniformMean (fun a : Fin n → A => E a ^ p) ≤
      (ε * finiteLpNorm p f) ^ p / 2 := by
    apply (sampling_convolution_bound A hA n (almostPeriodSampleSize_pos hp0 hε) f hp).trans
    calc
      _ ≤ ((1 / 2 : ℝ) * (ε * finiteLpNorm p f)) ^ p := by
        apply Real.rpow_le_rpow (by positivity) _ hp0.le
        have h := mul_le_mul_of_nonneg_right (almostPeriodSampleSize_factor hp0 hε) hfn
        convert h using 1; ring
      _ = (1 / 2 : ℝ) ^ p * (ε * finiteLpNorm p f) ^ p :=
        Real.mul_rpow (by norm_num) htarget
      _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) * (ε * finiteLpNorm p f) ^ p := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg htarget p)
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_one]; ring
  have hgood := uniformMean_half_good (fun a : Fin n → A => E a ^ p)
    (fun a => Real.rpow_nonneg (hEn a) p) (Real.rpow_nonneg htarget p) hmoment
  have hsets : (Finset.univ.filter (fun a : Fin n → A => E a ^ p ≤
      (ε * finiteLpNorm p f) ^ p)) = goodSampleTuples A n f p ε := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_goodSampleTuples]
    exact Real.rpow_le_rpow_iff (hEn a) htarget hp0
  rw [hsets] at hgood
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow] using hgood

/-! ### Diagonal tuple fibers -/

/-- A tuple consists of its differences from the first coordinate and its
first coordinate. This explicitly parametrizes diagonal-subgroup cosets. -/
def diagonalTupleEquiv {G : Type*} [AddCommGroup G] (n : ℕ) :
    (Fin (n + 1) → G) ≃ ((Fin n → G) × G) where
  toFun a := (fun i => a i.succ - a 0, a 0)
  invFun z := Fin.cons z.2 (fun i => z.1 i + z.2)
  left_inv a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv z := by
    apply Prod.ext
    · funext i
      simp
    · simp

/-- The translation parameters whose reconstructed tuples belong to `S`. -/
noncomputable def diagonalTupleFiber {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) (z : Fin n → G) : Finset G := by
  classical
  exact Finset.univ.filter (fun t => Fin.cons t (fun i => z i + t) ∈ S)

theorem mem_diagonalTupleFiber {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) (z : Fin n → G) (t : G) :
    t ∈ diagonalTupleFiber S z ↔ Fin.cons t (fun i => z i + t) ∈ S := by
  classical
  simp [diagonalTupleFiber]

/-- Counting all diagonal fibers counts each tuple exactly once. -/
theorem sum_diagonalTupleFiber_card {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) :
    ∑ z : Fin n → G, (diagonalTupleFiber S z).card = S.card := by
  classical
  calc
    _ = ∑ z : Fin n → G, ∑ t : G,
        if (diagonalTupleEquiv n).symm (z, t) ∈ S then 1 else 0 := by
      simp only [diagonalTupleFiber, Finset.card_filter]
      rfl
    _ = ∑ p : (Fin n → G) × G,
        if (diagonalTupleEquiv n).symm p ∈ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : Fin (n + 1) → G, if a ∈ S then 1 else 0 :=
      Equiv.sum_comp (diagonalTupleEquiv n).symm (fun a => if a ∈ S then (1 : ℕ) else 0)
    _ = _ := by simp <;> rw [Finset.univ_inter]

/-- Among the `|G|^n` diagonal fibers of `(n+1)`-tuples, one has at least
the average number of members of `S`. -/
theorem exists_large_diagonalTupleFiber {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (S : Finset (Fin (n + 1) → G)) :
    ∃ z : Fin n → G, (S.card : ℝ) / (Fintype.card G : ℝ) ^ n ≤
      (diagonalTupleFiber S z).card := by
  classical
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have hs : (∑ _z : Fin n → G, (S.card : ℝ) / (Fintype.card G : ℝ) ^ n) ≤
      ∑ z : Fin n → G, ((diagonalTupleFiber S z).card : ℝ) := by
    have he : (∑ z : Fin n → G, ((diagonalTupleFiber S z).card : ℝ)) = S.card := by
      exact_mod_cast sum_diagonalTupleFiber_card S
    rw [he]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp
    rfl
  obtain ⟨z, _, hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  exact ⟨z, hz⟩

/-- Good tuples regarded as actual group-valued tuples, forgetting membership proofs. -/
noncomputable def goodGroupSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) : Finset (Fin n → G) := by
  classical
  exact (goodSampleTuples A n f p ε).image (fun a i => (a i : G))

theorem goodGroupSampleTuples_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) :
    (goodGroupSampleTuples A n f p ε).card = (goodSampleTuples A n f p ε).card := by
  classical
  apply Finset.card_image_of_injective
  intro a b h
  funext i
  exact Subtype.ext (congrFun h i)

theorem mem_goodGroupSampleTuples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (f : G → ℂ) (p ε : ℝ) (a : Fin n → G) :
    a ∈ goodGroupSampleTuples A n f p ε ↔ (∀ i, a i ∈ A) ∧
      finiteLpNorm p (fun x => uniformMean (fun i => f (x - a i)) -
        finiteConvolution f (finiteSetDensity A) x) ≤ ε * finiteLpNorm p f := by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    exact ⟨fun i => (b i).property, (mem_goodSampleTuples A n f p ε b).mp hb⟩
  · rintro ⟨ha, he⟩
    exact Finset.mem_image.mpr ⟨fun i => ⟨a i, ha i⟩,
      (mem_goodSampleTuples A n f p ε _).mpr he, rfl⟩

/-- Blueprint `lem:almostperiods`, lines 781-783: a diagonal fiber of good
tuples has the required parameter-set density `alpha^(n+1)/2`. -/
theorem good_diagonal_fiber_density {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (f : G → ℂ) (p ε : ℝ) {n : ℕ}
    (hgood : (A.card : ℝ) ^ (n + 1) / 2 ≤
      ((goodSampleTuples A (n + 1) f p ε).card : ℝ)) :
    ∃ z : Fin n → G,
      ((A.card : ℝ) / Fintype.card G) ^ (n + 1) / 2 ≤
        ((diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z).card : ℝ) /
          Fintype.card G := by
  obtain ⟨z, hz⟩ := exists_large_diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε)
  rw [goodGroupSampleTuples_card] at hz
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  refine ⟨z, ?_⟩
  calc
    _ = (((A.card : ℝ) ^ (n + 1) / 2) / (Fintype.card G : ℝ) ^ n) /
        Fintype.card G := by rw [div_pow, pow_succ]; field_simp; rw [pow_succ]; ring
    _ ≤ (((goodSampleTuples A (n + 1) f p ε).card : ℝ) /
        (Fintype.card G : ℝ) ^ n) / Fintype.card G := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_right hz hq.le

/-! ### Translation differences of good samples -/

/-- Empirical averages in one diagonal fiber are exact translates of each other. -/
theorem diagonal_empirical_translate {G : Type*} [AddCommGroup G]
    {n : ℕ} (z : Fin n → G) (t t' : G) (f : G → ℂ) (x : G) :
    uniformMean (fun i : Fin (n + 1) =>
      f ((x + t - t') - (Fin.cons t (fun j => z j + t) : Fin (n + 1) → G) i)) =
    uniformMean (fun i : Fin (n + 1) =>
      f (x - (Fin.cons t' (fun j => z j + t') : Fin (n + 1) → G) i)) := by
  congr 1
  funext i
  congr 1
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    abel
  · simp only [Fin.cons_succ]
    abel

/-- Two good tuples in a common diagonal fiber give the source translation error. -/
theorem diagonal_good_samples_almost_period {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (f : G → ℂ) {p ε : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (z : Fin n → G) {t t' : G}
    (ht : t ∈ diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z)
    (ht' : t' ∈ diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z) :
    finiteLpNorm p (fun x => finiteConvolution f (finiteSetDensity A) (x + t - t') -
      finiteConvolution f (finiteSetDensity A) x) ≤ 2 * ε * finiteLpNorm p f := by
  let h := finiteConvolution f (finiteSetDensity A)
  let E (s : G) (x : G) : ℂ :=
    uniformMean (fun i : Fin (n + 1) =>
      f (x - (Fin.cons s (fun j => z j + s) : Fin (n + 1) → G) i)) - h x
  have hEt : finiteLpNorm p (E t) ≤ ε * finiteLpNorm p f :=
    ((mem_goodGroupSampleTuples A (n + 1) f p ε _).mp
      ((mem_diagonalTupleFiber _ z t).mp ht)).2
  have hEt' : finiteLpNorm p (E t') ≤ ε * finiteLpNorm p f :=
    ((mem_goodGroupSampleTuples A (n + 1) f p ε _).mp
      ((mem_diagonalTupleFiber _ z t').mp ht')).2
  have hid : (fun x => h (x + t - t') - h x) =
      (fun x => -(E t (x + (t - t'))) + E t' x) := by
    funext x
    dsimp [E]
    rw [show x + (t - t') = x + t - t' by abel, diagonal_empirical_translate]
    ring
  change finiteLpNorm p (fun x => h (x + t - t') - h x) ≤ _
  rw [hid]
  calc
    _ ≤ finiteLpNorm p (fun x => -(E t (x + (t - t')))) + finiteLpNorm p (E t') :=
      finiteLpNorm_add_le hp _ _
    _ = finiteLpNorm p (E t) + finiteLpNorm p (E t') := by
      rw [finiteLpNorm_neg, finiteLpNorm_translate_add]
    _ ≤ ε * finiteLpNorm p f + ε * finiteLpNorm p f := add_le_add hEt hEt'
    _ = _ := by ring

/-- Blueprint `lem:almostperiods`, lines 766-783: for every real `p >= 2`
there is a nonempty set of density at least `alpha^n/2`, where
`n = ceil(64*p/epsilon^2)`, whose pairwise differences are `2*epsilon`
almost periods of the actual convolution `f * mu_A`. -/
theorem sampling_almost_periods {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ X : Finset G, X.Nonempty ∧
      ((A.card : ℝ) / Fintype.card G) ^ almostPeriodSampleSize p ε / 2 ≤
        (X.card : ℝ) / Fintype.card G ∧
      ∀ t ∈ X, ∀ t' ∈ X,
        finiteLpNorm p (fun x => finiteConvolution f (finiteSetDensity A) (x + t - t') -
          finiteConvolution f (finiteSetDensity A) x) ≤ 2 * ε * finiteLpNorm p f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (almostPeriodSampleSize_pos hp0 hε))
  have hgood := goodSampleTuples_card_lower A hA f hp hε
  rw [hn] at hgood ⊢
  obtain ⟨z, hz⟩ := good_diagonal_fiber_density A f p ε hgood
  let X := diagonalTupleFiber (goodGroupSampleTuples A (n + 1) f p ε) z
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hlower : 0 < ((A.card : ℝ) / Fintype.card G) ^ (n + 1) / 2 := by positivity
  have hXpos : 0 < X.card := by
    have hsize := (le_div_iff₀ hq).mp hz
    have hpos := (mul_pos hlower hq).trans_le hsize
    exact_mod_cast hpos
  refine ⟨X, Finset.card_pos.mp hXpos, hz, ?_⟩
  intro t ht t' ht'
  exact diagonal_good_samples_almost_period A f (by linarith) z ht ht'

open scoped Pointwise

/-! ### Telescoping over iterated sumsets -/

/-- The translation error is subadditive in its translation parameter. -/
theorem finiteLpNorm_translation_add_le {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℝ} (hp : 1 ≤ p) (f : G → ℂ) (u v : G) :
    finiteLpNorm p (fun x => f (x + (u + v)) - f x) ≤
      finiteLpNorm p (fun x => f (x + u) - f x) +
        finiteLpNorm p (fun x => f (x + v) - f x) := by
  have hid : (fun x => f (x + (u + v)) - f x) =
      (fun x => (f ((x + v) + u) - f (x + v)) + (f (x + v) - f x)) := by
    funext x
    rw [show x + (u + v) = (x + v) + u by abel]
    ring
  rw [hid]
  apply (finiteLpNorm_add_le hp _ _).trans_eq
  congr 1
  exact finiteLpNorm_translate_add p (fun x => f (x + u) - f x) v

/-- A bound on pairwise differences telescopes to every iterated sum-difference set. -/
theorem finiteLpNorm_sumset_difference_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {p : ℝ} (hp : 1 ≤ p) (f : G → ℂ) (X : Finset G) (C : ℝ)
    (hpair : ∀ t ∈ X, ∀ t' ∈ X, finiteLpNorm p (fun x => f (x + (t - t')) - f x) ≤ C) :
    ∀ k : ℕ, ∀ u ∈ k • X - k • X,
      finiteLpNorm p (fun x => f (x + u) - f x) ≤ (k : ℝ) * C := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst u
    simp [finiteLpNorm_zero (lt_of_lt_of_le zero_lt_one hp)]
  | succ k ih =>
    intro u hu
    rw [show (k + 1) • X = k • X + X by rw [add_nsmul, one_nsmul]] at hu
    rcases Finset.mem_sub.mp hu with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_add.mp ha with ⟨a, ha0, t, ht, rfl⟩
    rcases Finset.mem_add.mp hb with ⟨b, hb0, t', ht', rfl⟩
    rw [show (a + t) - (b + t') = (a - b) + (t - t') by abel]
    calc
      _ ≤ finiteLpNorm p (fun x => f (x + (a - b)) - f x) +
          finiteLpNorm p (fun x => f (x + (t - t')) - f x) :=
        finiteLpNorm_translation_add_le hp f _ _
      _ ≤ (k : ℝ) * C + C := add_le_add (ih _ (Finset.sub_mem_sub ha0 hb0)) (hpair t ht t' ht')
      _ = _ := by push_cast; ring

/-- Blueprint `lem:almostperiods`, lines 766-784, including its final
`kX-kX` conclusion. The universal sampling constant is `64`, the density
is at least `alpha^ceil(64*p/epsilon^2)/2`, and the error is `2*k*epsilon`. -/
theorem sampling_almost_periods_iterated {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (f : G → ℂ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ X : Finset G, X.Nonempty ∧
      ((A.card : ℝ) / Fintype.card G) ^ almostPeriodSampleSize p ε / 2 ≤
        (X.card : ℝ) / Fintype.card G ∧
      ∀ k : ℕ, ∀ u ∈ k • X - k • X,
        finiteLpNorm p (fun x => finiteConvolution f (finiteSetDensity A) (x + u) -
          finiteConvolution f (finiteSetDensity A) x) ≤ 2 * k * ε * finiteLpNorm p f := by
  obtain ⟨X, hX, hdensity, hpair⟩ := sampling_almost_periods A hA f hp hε
  refine ⟨X, hX, hdensity, ?_⟩
  intro k u hu
  have h := finiteLpNorm_sumset_difference_bound (by linarith only [hp] : 1 ≤ p)
    (finiteConvolution f (finiteSetDensity A)) X (2 * ε * finiteLpNorm p f)
    (fun t ht t' ht' => by simpa only [add_sub_assoc] using hpair t ht t' ht') k u hu
  convert h using 1; ring

/-! Probability-normalized Fourier analysis on finite cyclic groups. -/

noncomputable def finiteFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (ξ : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft f ξ

theorem finiteFourier_eq_average {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (ξ : ZMod q) :
    finiteFourier f ξ = finiteAverage (fun x => f x * ZMod.stdAddChar (-(ξ * x))) := by
  simp only [finiteFourier, ZMod.dft_apply, smul_eq_mul, finiteAverage, ZMod.card]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm x ξ, mul_comm]

theorem finiteFourier_inversion {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (x : ZMod q) :
    f x = ∑ ξ, finiteFourier f ξ * ZMod.stdAddChar (ξ * x) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_def] at h
  rw [← h]
  simp only [smul_eq_mul, finiteFourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  ring

theorem stdAddChar_conj {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv]

theorem finiteAverage_sum {G I : Type*} [Fintype G] (s : Finset I) (f : I → G → ℂ) :
    finiteAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, finiteAverage (f i) := by
  simp only [← uniformMean_complex_eq, uniformMean_sum]

theorem finiteAverage_mul_const {G : Type*} [Fintype G] (f : G → ℂ) (c : ℂ) :
    finiteAverage (fun x => f x * c) = finiteAverage f * c := by
  simp only [finiteAverage, ← Finset.sum_mul, mul_assoc]

theorem finiteAverage_const_mul {G : Type*} [Fintype G] (c : ℂ) (f : G → ℂ) :
    finiteAverage (fun x => c * f x) = c * finiteAverage f := by
  simp only [finiteAverage, ← Finset.mul_sum]
  ring

theorem finiteAverage_re {G : Type*} [Fintype G] (f : G → ℂ) :
    (finiteAverage f).re = uniformMean (fun x => (f x).re) := by
  rw [← uniformMean_complex_eq]
  simp [uniformMean, Complex.re_sum]

theorem finiteFourier_pairing {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    finiteAverage (fun x => f x * conj (g x)) =
      ∑ ξ, finiteFourier f ξ * conj (finiteFourier g ξ) := by
  have hg (x : ZMod q) : f x * conj (g x) =
      ∑ ξ, (f x * ZMod.stdAddChar (-(ξ * x))) * conj (finiteFourier g ξ) := by
    conv_lhs => rw [finiteFourier_inversion g x]
    simp only [map_sum, map_mul, stdAddChar_conj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    ring
  simp only [hg, finiteAverage_sum, finiteAverage_mul_const, ← finiteFourier_eq_average]

theorem finiteFourier_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    uniformMean (fun x => ‖f x‖ ^ 2) = ∑ ξ, ‖finiteFourier f ξ‖ ^ 2 := by
  have h := congrArg Complex.re (finiteFourier_pairing f f)
  simpa only [finiteAverage_re, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, Complex.re_sum] using h

theorem finiteAverage_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℂ) :
    finiteAverage (fun a => finiteAverage (f a)) =
      finiteAverage (fun b => finiteAverage (fun a => f a b)) := by
  simp only [← uniformMean_complex_eq]
  exact uniformMean_comm f

theorem finiteAverage_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℂ) : finiteAverage (fun a => f (e a)) = finiteAverage f := by
  simpa only [← uniformMean_complex_eq] using uniformMean_equiv e f

theorem finiteFourier_translate {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a ξ : ZMod q) :
    finiteFourier (fun x => f (x - a)) ξ =
      ZMod.stdAddChar (-(ξ * a)) * finiteFourier f ξ := by
  rw [finiteFourier_eq_average]
  rw [← finiteAverage_equiv (Equiv.addRight a)
    (fun x => f (x - a) * ZMod.stdAddChar (-(ξ * x)))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_add, neg_add,
    AddChar.map_add_eq_mul]
  simp_rw [← mul_assoc]
  rw [finiteAverage_mul_const, ← finiteFourier_eq_average, mul_comm]

theorem finiteFourier_convolution {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (ξ : ZMod q) :
    finiteFourier (finiteConvolution f g) ξ = finiteFourier f ξ * finiteFourier g ξ := by
  rw [finiteFourier_eq_average]
  simp only [finiteConvolution, ← finiteAverage_mul_const]
  rw [finiteAverage_comm]
  have hi (y : ZMod q) :
      finiteAverage (fun x => f y * g (x - y) * ZMod.stdAddChar (-(ξ * x))) =
        (f y * ZMod.stdAddChar (-(ξ * y))) * finiteFourier g ξ := by
    simp_rw [mul_assoc]
    rw [finiteAverage_const_mul, ← finiteFourier_eq_average, finiteFourier_translate]
  simp only [hi, finiteAverage_mul_const, ← finiteFourier_eq_average]

end Auto

end
/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/


/-!
# Chang's spectrum theorem and finite Bohr sets

This file was automatically generated by Codex.

Quantitative finite harmonic analysis for arbitrary finite abelian groups.
Circle-valued homomorphisms define Bohr sets; additive characters define
large spectra. The spectrum argument uses Mathlib's dissociation and
Riesz-product randomisation identities. The reference is blueprint
`lem:Chang`, lines 730-764.
-/


section

namespace Auto
open scoped BigOperators NNReal

/-- The source Bohr condition, expressed through the quotient-circle norm. -/
noncomputable def finiteBohrSet {G ι : Type*} [Fintype G] [AddCommGroup G]
    (phase : ι → G →+ UnitAddCircle) (ρ : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => ∀ i, ‖phase i x‖ < ρ)

theorem mem_finiteBohrSet {G ι : Type*} [Fintype G] [AddCommGroup G]
    (phase : ι → G →+ UnitAddCircle) (ρ : ℝ) (x : G) :
    x ∈ finiteBohrSet phase ρ ↔ ∀ i, ‖phase i x‖ < ρ := by
  classical
  simp [finiteBohrSet]

/-- A half-open equal-length partition of the unit circle. -/
noncomputable def unitCircleBin (N : ℕ) (hN : 0 < N) (x : UnitAddCircle) : Fin N :=
  ⟨⌊(N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)⌋₊, by
    have hx := (AddCircle.equivIco (1 : ℝ) 0 x).property
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    apply (Nat.floor_lt (mul_nonneg hn.le hx.1)).mpr
    nlinarith [hx.2]⟩

/-- Points in one partition interval differ by less than `1/N` in circle norm. -/
theorem unitCircleBin_norm_sub_lt {N : ℕ} (hN : 0 < N) {x y : UnitAddCircle}
    (hbin : unitCircleBin N hN x = unitCircleBin N hN y) :
    ‖x - y‖ < (1 : ℝ) / N := by
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
  let b : ℝ := AddCircle.equivIco (1 : ℝ) 0 y
  have ha : 0 ≤ a := (AddCircle.equivIco (1 : ℝ) 0 x).property.1
  have hb : 0 ≤ b := (AddCircle.equivIco (1 : ℝ) 0 y).property.1
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he : ⌊(N : ℝ) * a⌋₊ = ⌊(N : ℝ) * b⌋₊ := congrArg Fin.val hbin
  have ha0 := Nat.floor_le (mul_nonneg hn.le ha)
  have hb0 := Nat.floor_le (mul_nonneg hn.le hb)
  have ha1 := Nat.lt_floor_add_one ((N : ℝ) * a)
  have hb1 := Nat.lt_floor_add_one ((N : ℝ) * b)
  rw [he] at ha0 ha1
  have hab : |a - b| < (1 : ℝ) / N := by
    rw [abs_lt]
    constructor
    · have ht : b - a < (1 : ℝ) / N := (lt_div_iff₀ hn).mpr (by nlinarith)
      linarith
    · exact (lt_div_iff₀ hn).mpr (by nlinarith)
  have hcoe : ((a - b : ℝ) : UnitAddCircle) = x - y := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  rw [← hcoe]
  exact (QuotientAddGroup.norm_mk_le_norm (m := a - b)).trans_lt (by simpa using hab)

/-- The source partition size `ceil(2/rho)` has mesh at most `rho/2`
and at most `3/rho` intervals. -/
theorem bohr_partition_size {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < ⌈2 / ρ⌉₊ ∧ (1 : ℝ) / ⌈2 / ρ⌉₊ ≤ ρ / 2 ∧ (⌈2 / ρ⌉₊ : ℝ) ≤ 3 / ρ := by
  have hpos : 0 < 2 / ρ := by positivity
  have hn : 0 < ⌈2 / ρ⌉₊ := Nat.ceil_pos.mpr hpos
  have hnr : (0 : ℝ) < ⌈2 / ρ⌉₊ := by exact_mod_cast hn
  have hlo := Nat.le_ceil (2 / ρ)
  have hhi := Nat.ceil_lt_add_one hpos.le
  refine ⟨hn, ?_, ?_⟩
  · apply (div_le_iff₀ hnr).mpr
    have h := (div_le_iff₀ hρ).mp hlo
    nlinarith only [h]
  · apply (le_div_iff₀ hρ).mpr
    have h := (mul_lt_mul_iff_left₀ hρ).mpr hhi
    have hid : (2 / ρ + 1) * ρ = 2 + ρ := by field_simp
    rw [hid] at h
    linarith

/-- Blueprint `lem:Chang`, lines 735-748: a Bohr set defined by `d` circle
coordinates has at least `(rho/3)^d` of the group elements. The zero-coordinate
case and repeated or zero homomorphisms are included. -/
theorem finiteBohrSet_card_lower {G ι : Type*} [Fintype G] [AddCommGroup G] [Fintype ι]
    (phase : ι → G →+ UnitAddCircle) {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2) :
    (ρ / 3) ^ Fintype.card ι * Fintype.card G ≤ ((finiteBohrSet phase ρ).card : ℝ) := by
  classical
  let N : ℕ := ⌈2 / ρ⌉₊
  obtain ⟨hN, hmesh, hsize⟩ := bohr_partition_size hρ (by linarith)
  change 0 < N at hN
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι := by positivity
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let bins : G → ι → Fin N := fun x i => unitCircleBin N hN (phase i x)
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (M := ℝ) bins
    (b := (Fintype.card G : ℝ) / (N : ℝ) ^ Fintype.card ι) (by
      simp only [nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      field_simp
      rfl)
  let Y : Finset G := Finset.univ.filter (fun x => bins x = b)
  have hY : (Fintype.card G : ℝ) / (N : ℝ) ^ Fintype.card ι ≤ Y.card := hb
  have hYpos : 0 < Y.card := by exact_mod_cast (div_pos hg hp).trans_le hY
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hYpos
  have hmaps : Set.MapsTo (fun x => x - x₀) Y (finiteBohrSet phase ρ) := by
    intro x hx
    apply (mem_finiteBohrSet phase ρ _).mpr
    intro i
    rw [map_sub]
    have he : bins x = bins x₀ :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm
    have hd := unitCircleBin_norm_sub_lt hN (congrFun he i)
    exact hd.trans_le (hmesh.trans (by linarith))
  have hcard : Y.card ≤ (finiteBohrSet phase ρ).card :=
    Finset.card_le_card_of_injOn (fun x => x - x₀) hmaps
      (fun _ _ _ _ he => sub_left_inj.mp he)
  have hbase : ρ / 3 ≤ (1 : ℝ) / N := by
    apply (le_div_iff₀ hn).mpr
    have h := (le_div_iff₀ hρ).mp hsize
    change (N : ℝ) * ρ ≤ 3 at h
    nlinarith
  calc
    _ ≤ ((1 : ℝ) / N) ^ Fintype.card ι * Fintype.card G := by gcongr
    _ = (Fintype.card G : ℝ) / (N : ℝ) ^ Fintype.card ι := by rw [div_pow]; ring
    _ ≤ (Y.card : ℝ) := hY
    _ ≤ _ := by exact_mod_cast hcard

/-! ### Aligned characters and positive Riesz products -/

/-- The probability-normalized average of a character on a finite set. -/
noncomputable def characterMean {G : Type*} [AddCommGroup G]
    (X : Finset G) (ψ : AddChar G ℂ) : ℂ := 𝔼 x ∈ X, ψ x

/-- Rotate a Fourier coefficient so its real part is its norm. -/
theorem characterMean_phase {G : Type*} [AddCommGroup G]
    (X : Finset G) (ψ : AddChar G ℂ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (𝔼 x ∈ X, (ω * ψ x).re) = ‖characterMean X ψ‖ := by
  obtain ⟨ω, hω, he⟩ := Complex.exists_norm_eq_mul_self (characterMean X ψ)
  refine ⟨ω, hω, ?_⟩
  have hm := map_expect (Complex.reCLM.toLinearMap.restrictScalars ℚ≥0)
    (fun x => ω * ψ x) X
  change (𝔼 x ∈ X, ω * ψ x).re = (𝔼 x ∈ X, (ω * ψ x).re) at hm
  rw [← hm, ← Finset.mul_expect]
  change (ω * characterMean X ψ).re = _
  rw [← he, Complex.ofReal_re]

/-- The real Riesz product for finitely many additive characters. -/
noncomputable def finiteRieszProduct {G : Type*} [AddCommGroup G]
    (Λ : Finset (AddChar G ℂ)) (ω : AddChar G ℂ → ℂ) (t : ℝ) (x : G) : ℝ :=
  ∏ ψ ∈ Λ, (1 + t * (ω ψ * ψ x).re)

theorem character_rotated_re_abs_le {G : Type*} [Finite G] [AddCommGroup G]
    (ψ : AddChar G ℂ) {ω : ℂ} (hω : ‖ω‖ = 1) (x : G) : |(ω * ψ x).re| ≤ 1 := by
  calc
    _ ≤ ‖ω * ψ x‖ := Complex.abs_re_le_norm _
    _ = 1 := by rw [norm_mul, hω, ψ.norm_apply, mul_one]

/-- Every factor in the source product is strictly positive for `0 <= t <= 1/2`. -/
theorem finiteRieszProduct_pos {G : Type*} [Finite G] [AddCommGroup G]
    (Λ : Finset (AddChar G ℂ)) (ω : AddChar G ℂ → ℂ)
    (hω : ∀ ψ ∈ Λ, ‖ω ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (x : G) :
    0 < finiteRieszProduct Λ ω t x := by
  apply Finset.prod_pos
  intro ψ hψ
  have h := (abs_le.mp (character_rotated_re_abs_le ψ (hω ψ hψ) x)).1
  nlinarith [mul_nonneg ht (show 0 ≤ (ω ψ * ψ x).re + 1 by linarith)]

/-- Blueprint `lem:Chang`, lines 749-757: dissociation annihilates all
nonconstant terms, so the finite Riesz product has normalized mean one. -/
theorem finiteRieszProduct_mean_one {G : Type*} [Fintype G] [AddCommGroup G]
    (Λ : Finset (AddChar G ℂ)) (hΛ : AddDissociated (Λ : Set (AddChar G ℂ)))
    (ω : AddChar G ℂ → ℂ) (t : ℝ) : (𝔼 x, finiteRieszProduct Λ ω t x) = 1 := by
  classical
  let d : AddChar G ℂ → ℂ := fun ψ => if ψ ∈ Λ then (t : ℂ) * ω ψ else 0
  have hsupport : {ψ | d ψ ≠ 0} ⊆ (Λ : Set (AddChar G ℂ)) := by
    intro ψ hψ
    by_contra hn
    change ψ ∉ Λ at hn
    exact hψ (by simp [d, hn])
  have hd := AddDissociated.subset hsupport hΛ
  have hm := AddDissociated.randomisation (fun _ : AddChar G ℂ => (1 : ℝ)) d hd
  have he (x : G) : (∏ ψ, (1 + (d ψ * ψ x).re)) = finiteRieszProduct Λ ω t x := by
    calc
      _ = ∏ ψ ∈ Λ, (1 + (d ψ * ψ x).re) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro ψ _ hψ
        simp [d, hψ]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro ψ hψ
        simp [d, hψ, mul_assoc]
  simpa only [he, Finset.prod_const_one] using hm

/-! ### The logarithmic estimate and entropy bound -/

/-- The elementary logarithm estimate on the entire source interval. -/
theorem log_one_add_quadratic_lower {v : ℝ} (hv : |v| ≤ 1 / 2) :
    v - v ^ 2 ≤ Real.log (1 + v) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2
  have hd (x : ℝ) (hx : -(1 / 2) ≤ x) :
      HasDerivAt f (x * (1 + 2 * x) / (1 + x)) x := by
    have hp : 1 + x ≠ 0 := by linarith
    have h := (((hasDerivAt_id x).const_add 1).log hp).sub (hasDerivAt_id x)
    convert! h.add ((hasDerivAt_id x).pow 2) using 1
    dsimp
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x * (1 + 2 * x) / (1 + x))
      (convex_Icc _ _)
    · intro x hx
      exact (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (by linarith [(interior_subset hx).1])).hasDerivWithinAt
    · intro x hx
      have hx0 := (interior_subset hx).1
      positivity
  have ha : AntitoneOn f (Set.Icc (-(1 / 2) : ℝ) 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => x * (1 + 2 * x) / (1 + x))
      (convex_Icc _ _)
    · intro x hx
      exact (hd x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx).1).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx'.2 (by linarith [hx'.1])) (by linarith [hx'.1])
  have hf : 0 ≤ f v := by
    rcases le_total 0 v with hpos | hneg
    · have h := hm (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by constructor <;> norm_num)
        ⟨hpos, (abs_le.mp hv).2⟩ hpos
      simpa [f] using h
    · have h := ha ⟨(abs_le.mp hv).1, hneg⟩
        (show (0 : ℝ) ∈ Set.Icc (-(1 / 2)) 0 by constructor <;> norm_num) hneg
      simpa [f] using h
  dsimp [f] at hf
  linarith

/-- Blueprint `lem:Chang`, line 758: `log(1+t*u) >= t*u-t^2`
for `|u| <= 1` and `0 <= t <= 1/2`. -/
theorem log_riesz_factor_lower {u t : ℝ} (hu : |u| ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t * u - t ^ 2 ≤ Real.log (1 + t * u) := by
  have hab : |t * u| ≤ t := by rw [abs_mul, abs_of_nonneg ht]; nlinarith
  have h := log_one_add_quadratic_lower (hab.trans ht1)
  have hs : (t * u) ^ 2 ≤ t ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (t * u)) ht).mpr hab
  linarith

/-- Averaging the source logarithm estimate over a nonempty set. -/
theorem finiteRieszProduct_log_mean_lower {G : Type*} [Finite G] [AddCommGroup G]
    (X : Finset G) (hX : X.Nonempty) (Λ : Finset (AddChar G ℂ))
    (ω : AddChar G ℂ → ℂ) (hω : ∀ ψ ∈ Λ, ‖ω ψ‖ = 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (halign : ∀ ψ ∈ Λ, η ≤ 𝔼 x ∈ X, (ω ψ * ψ x).re) :
    (Λ.card : ℝ) * η ^ 2 / 4 ≤ 𝔼 x ∈ X, Real.log (finiteRieszProduct Λ ω (η / 2) x) := by
  have ht : 0 ≤ η / 2 := by positivity
  have ht1 : η / 2 ≤ 1 / 2 := by linarith
  have hfactor (ψ : AddChar G ℂ) (hψ : ψ ∈ Λ) (x : G) :
      0 < 1 + η / 2 * (ω ψ * ψ x).re := by
    have hr := (abs_le.mp (character_rotated_re_abs_le ψ (hω ψ hψ) x)).1
    nlinarith [mul_nonneg ht (show 0 ≤ (ω ψ * ψ x).re + 1 by linarith)]
  have hpoint (x : G) :
      (∑ ψ ∈ Λ, (η / 2 * (ω ψ * ψ x).re - (η / 2) ^ 2)) ≤
        Real.log (finiteRieszProduct Λ ω (η / 2) x) := by
    rw [finiteRieszProduct, Real.log_prod (fun ψ hψ => (hfactor ψ hψ x).ne')]
    apply Finset.sum_le_sum
    intro ψ hψ
    exact log_riesz_factor_lower (character_rotated_re_abs_le ψ (hω ψ hψ) x) ht ht1
  calc
    _ = ∑ _ψ ∈ Λ, (η / 2 * η - (η / 2) ^ 2) := by simp; ring
    _ ≤ ∑ ψ ∈ Λ, (𝔼 x ∈ X, (η / 2 * (ω ψ * ψ x).re - (η / 2) ^ 2)) := by
      apply Finset.sum_le_sum
      intro ψ hψ
      rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_const hX]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (halign ψ hψ) ht) _
    _ = 𝔼 x ∈ X, (∑ ψ ∈ Λ, (η / 2 * (ω ψ * ψ x).re - (η / 2) ^ 2)) :=
      (Finset.expect_sum_comm _ _ _).symm
    _ ≤ _ := Finset.expect_le_expect (fun x _ => hpoint x)

/-- Finite Jensen in the logarithmic form used by the entropy argument. -/
theorem finite_log_mean_le_log_mean {α : Type*} (X : Finset α) (hX : X.Nonempty)
    (F : α → ℝ) (hF : ∀ x ∈ X, 0 < F x) :
    (𝔼 x ∈ X, Real.log (F x)) ≤ Real.log (𝔼 x ∈ X, F x) := by
  have hn : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := X) (w := fun _ => (X.card : ℝ)⁻¹) (p := F)
    (fun _ _ => inv_nonneg.mpr hn.le) (by simp [hn.ne']) (fun x hx => hF x hx)
  simpa only [Finset.expect_eq_sum_div_card, div_eq_inv_mul, smul_eq_mul,
    ← Finset.mul_sum] using hj

/-- A positive function of global mean one has mean logarithm on `X` at most
the logarithm of the reciprocal density of `X`. -/
theorem finite_log_mean_le_log_density_inv {G : Type*} [Fintype G]
    (X : Finset G) (hX : X.Nonempty) (F : G → ℝ) (hF : ∀ x, 0 < F x)
    (hmean : (𝔼 x, F x) = 1) :
    (𝔼 x ∈ X, Real.log (F x)) ≤ Real.log ((Fintype.card G : ℝ) / X.card) := by
  have hn : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hng : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast hX.card_pos.trans_le (Finset.card_le_univ X)
  have hsum : ∑ x, F x = (Fintype.card G : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff hng.ne'] at hmean
    simpa using hmean
  have hbound : (𝔼 x ∈ X, F x) ≤ (Fintype.card G : ℝ) / X.card := by
    rw [Finset.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => (hF x).le)
  exact (finite_log_mean_le_log_mean X hX F (fun x _ => hF x)).trans
    (Real.log_le_log (Finset.expect_pos (fun x _ => hF x) hX) hbound)

/-- Blueprint `lem:Chang`, lines 749-763: every dissociated family of
characters with average norm at least `eta` has cardinality at most
`4 eta^(-2) log(1/beta)`, where `beta = |X|/|G|`. -/
theorem dissociated_spectrum_card_bound {G : Type*} [Fintype G] [AddCommGroup G]
    (X : Finset G) (hX : X.Nonempty) (Λ : Finset (AddChar G ℂ))
    (hΛ : AddDissociated (Λ : Set (AddChar G ℂ))) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hlarge : ∀ ψ ∈ Λ, η ≤ ‖characterMean X ψ‖) :
    (Λ.card : ℝ) ≤ 4 / η ^ 2 * Real.log ((Fintype.card G : ℝ) / X.card) := by
  choose ω hω halign using (fun ψ : AddChar G ℂ => characterMean_phase X ψ)
  have hlower := finiteRieszProduct_log_mean_lower X hX Λ ω (fun ψ _ => hω ψ) hη hη1
    (fun ψ hψ => by rw [halign ψ]; exact hlarge ψ hψ)
  have hupper := finite_log_mean_le_log_density_inv X hX (finiteRieszProduct Λ ω (η / 2))
    (finiteRieszProduct_pos Λ ω (fun ψ _ => hω ψ) (by positivity) (by linarith))
    (finiteRieszProduct_mean_one Λ hΛ ω (η / 2))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp
  calc
    _ ≤ 4 * Real.log ((Fintype.card G : ℝ) / X.card) := by linarith
    _ = _ := by field_simp

/-! ### Generating the large spectrum -/

/-- The large spectrum of a uniform finite-set measure, in the character dual. -/
noncomputable def largeCharacterSpectrum {G : Type*} [Fintype G] [AddCommGroup G]
    (X : Finset G) (η : ℝ) : Finset (AddChar G ℂ) := by
  classical
  exact Finset.univ.filter (fun ψ => η ≤ ‖characterMean X ψ‖)

theorem mem_largeCharacterSpectrum {G : Type*} [Fintype G] [AddCommGroup G]
    (X : Finset G) (η : ℝ) (ψ : AddChar G ℂ) :
    ψ ∈ largeCharacterSpectrum X η ↔ η ≤ ‖characterMean X ψ‖ := by
  classical
  simp [largeCharacterSpectrum]

/-- Chang's spectrum-generating conclusion for an arbitrary finite abelian
group. The span is Mathlib's signed span with coefficients in `{-1,0,1}`. -/
theorem characterSpectrum_generators {G : Type*} [Fintype G] [AddCommGroup G]
    (X : Finset G) (hX : X.Nonempty) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Λ : Finset (AddChar G ℂ), Λ ⊆ largeCharacterSpectrum X η ∧
      (Λ.card : ℝ) ≤ 4 / η ^ 2 * Real.log ((Fintype.card G : ℝ) / X.card) ∧
      largeCharacterSpectrum X η ⊆ Λ.addSpan := by
  classical
  let B : ℝ := 4 / η ^ 2 * Real.log ((Fintype.card G : ℝ) / X.card)
  have hn : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hratio : (1 : ℝ) ≤ (Fintype.card G : ℝ) / X.card := by
    apply (le_div_iff₀ hn).mpr
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ X)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.log_nonneg hratio)
  obtain ⟨Λ, hΛS, hΛcard, hspan⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := largeCharacterSpectrum X η) (d := ⌊B⌋₊) (by
        intro Λ hsub hdiss
        apply (Nat.le_floor_iff hB).mpr
        exact dissociated_spectrum_card_bound X hX Λ hdiss hη hη1
          (fun ψ hψ => (mem_largeCharacterSpectrum X η ψ).mp (hsub hψ)))
  refine ⟨Λ, hΛS, ?_, hspan⟩
  exact (show (Λ.card : ℝ) ≤ ⌊B⌋₊ by exact_mod_cast hΛcard).trans (Nat.floor_le hB)

open scoped Pointwise in
/-- Signed spans commute with an additive equivalence. -/
theorem addSpan_image_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (S : Finset G) : (S.image e).addSpan = S.addSpan.image e := by
  ext b
  constructor
  · intro hb
    obtain ⟨ε, hε, he⟩ := Finset.mem_addSpan.mp hb
    apply Finset.mem_image.mpr
    refine ⟨∑ a ∈ S, ε (e a) • a, ?_, ?_⟩
    · exact Finset.mem_addSpan.mpr ⟨fun a => ε (e a), fun a => hε (e a), rfl⟩
    · rw [map_sum]
      simp only [map_zsmul]
      rw [Finset.sum_image (fun a _ b _ h => e.injective h)] at he
      exact he
  · rintro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_addSpan.mp ha
    apply Finset.mem_addSpan.mpr
    refine ⟨fun b => ε (e.symm b), fun b => hε (e.symm b), ?_⟩
    rw [Finset.sum_image (fun a _ b _ h => e.injective h), map_sum]
    simp only [e.symm_apply_apply, map_zsmul]

/-! ### Cyclic frequencies and Bohr sets -/

/-- Identify a cyclic frequency with its negative-exponent Fourier character. -/
noncomputable def cyclicFrequencyEquiv (q : ℕ) [NeZero q] :
    ZMod q ≃+ AddChar (ZMod q) ℂ := by
  let f : ZMod q →+ AddChar (ZMod q) ℂ :=
    { toFun := fun ξ => ZMod.stdAddChar.mulShift (-ξ)
      map_zero' := by
        ext x
        change ZMod.stdAddChar ((-(0 : ZMod q))*x)=1
        rw [neg_zero,zero_mul,AddChar.map_zero_eq_one]
      map_add' := by
        intro ξ ζ
        ext x
        simp only [AddChar.mulShift_apply, AddChar.add_apply, neg_add, add_mul,
          AddChar.map_add_eq_mul] }
  have ev (ξ x : ZMod q) : f ξ x = ZMod.stdAddChar ((-ξ)*x) := by simp only [f,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddChar.mulShift_apply]
  apply AddEquiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,(AddChar.card_eq (α := ZMod q)).symm⟩
  intro ξ ζ h
  have he := congrArg (fun ψ : AddChar (ZMod q) ℂ => ψ 1) h
  simp only [ev,mul_one] at he
  exact neg_injective (ZMod.injective_stdAddChar he)

theorem cyclicFrequencyEquiv_apply (q : ℕ) [NeZero q] (ξ x : ZMod q) :
    cyclicFrequencyEquiv q ξ x = ZMod.stdAddChar (-(ξ * x)) := by
  change ZMod.stdAddChar ((-ξ) * x) = ZMod.stdAddChar (-(ξ * x))
  rw [neg_mul]

/-- The source cyclic Bohr set, using the exact quotient-circle norm of `s*x/q`. -/
noncomputable def cyclicBohrSet {q : ℕ} [NeZero q] (S : Finset (ZMod q)) (ρ : ℝ) :
    Finset (ZMod q) :=
  finiteBohrSet (fun s : S => ZMod.toAddCircle.comp (AddMonoidHom.mulLeft (s : ZMod q))) ρ

theorem mem_cyclicBohrSet {q : ℕ} [NeZero q] (S : Finset (ZMod q)) (ρ : ℝ) (x : ZMod q) :
    x ∈ cyclicBohrSet S ρ ↔ ∀ s ∈ S, ‖ZMod.toAddCircle (s * x)‖ < ρ := by
  rw [cyclicBohrSet, mem_finiteBohrSet]
  change (∀ s : S, ‖ZMod.toAddCircle ((s : ZMod q) * x)‖ < ρ) ↔ _
  simp only [Subtype.forall]

/-- Blueprint `lem:Chang`, first conclusion in its cyclic form. -/
theorem cyclicBohrSet_card_lower {q : ℕ} [NeZero q] (S : Finset (ZMod q))
    {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2) :
    (ρ / 3) ^ S.card * q ≤ ((cyclicBohrSet S ρ).card : ℝ) := by
  simpa only [cyclicBohrSet, Fintype.card_coe, ZMod.card] using
    finiteBohrSet_card_lower
      (fun s : S => ZMod.toAddCircle.comp (AddMonoidHom.mulLeft (s : ZMod q))) hρ hρhalf

end Auto

end
/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/


/-!
# The quasipolynomial dense Bogolyubov theorem

This file was automatically generated by Codex.

For a nonempty subset of a finite cyclic group of density alpha, its double
difference set contains a Bohr set of rank O(log^4(1/alpha)), reciprocal
radius O(alpha^(-1) log^4(1/alpha)), and density exp(-O(log^5(1/alpha))).
The proof combines sampling almost periods, Chang's spectrum theorem and
finite Fourier analysis. Statements and local definitions use Mathlib
and local vocabulary; proofs reuse the previously verified sampling and
spectrum prerequisites. Reference: blueprint `lem:dense-Bohr`, lines 786-820.
-/


namespace Auto

open scoped BigOperators Pointwise ComplexConjugate

/-- The positive source witness `mu_A * mu_A * 1_{-(A+A)}`, expressed using
probability averages on `A` so the normalization is explicit. -/
noncomputable def bogolyubovBaseFunction {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) : ℝ :=
  𝔼 a ∈ A, 𝔼 b ∈ A, if x - a - b ∈ -(A + A) then 1 else 0

/-- The witness is exactly one at the identity, not merely bounded below. -/
theorem bogolyubovBaseFunction_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) : bogolyubovBaseFunction A 0 = 1 := by
  have he : bogolyubovBaseFunction A 0 = 𝔼 _a ∈ A, 𝔼 _b ∈ A, (1 : ℝ) := by
    apply Finset.expect_congr rfl
    intro a ha
    apply Finset.expect_congr rfl
    intro b hb
    apply ite_eq_left
    have h := Finset.neg_mem_neg (Finset.add_mem_add ha hb)
    convert h using 1; abel
  rw [he]
  simp [Finset.expect_const hA]

/-- Every contributing pair in the witness certifies membership in the double difference set. -/
theorem bogolyubov_pair_mem_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {x a b : G} (ha : a ∈ A) (hb : b ∈ A)
    (h : x - a - b ∈ -(A + A)) : x ∈ 2 • A - 2 • A := by
  obtain ⟨y, hy, hxy⟩ := Finset.mem_neg.mp h
  have hsum : -(x - a - b) ∈ A + A := by rw [← hxy, neg_neg]; exact hy
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_add.mp hsum
  have hx : x = (a + b) - (c + d) := by rw [hcd]; abel
  rw [hx, two_nsmul]
  exact Finset.sub_mem_sub (Finset.add_mem_add ha hb) (Finset.add_mem_add hc hd)

/-- The witness vanishes outside the actual sum-difference set. -/
theorem bogolyubovBaseFunction_eq_zero_of_notMem {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {x : G} (hx : x ∉ 2 • A - 2 • A) : bogolyubovBaseFunction A x = 0 := by
  apply Finset.expect_eq_zero
  intro a ha
  apply Finset.expect_eq_zero
  intro b hb
  exact ite_eq_right (fun h => hx (bogolyubov_pair_mem_difference A ha hb h))

/-- Positivity of the witness is sufficient for the desired containment. -/
theorem bogolyubovBaseFunction_pos_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {x : G} (hx : 0 < bogolyubovBaseFunction A x) : x ∈ 2 • A - 2 • A := by
  by_contra hn
  rw [bogolyubovBaseFunction_eq_zero_of_notMem A hn] at hx
  exact (lt_irrefl 0) hx

/-- Jensen's inequality for the probability average on a nonempty finite set. -/
theorem bogolyubov_expect_norm_rpow_le {G : Type*} (A : Finset G) (hA : A.Nonempty)
    (f : G → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖𝔼 a ∈ A, f a‖ ^ p ≤ 𝔼 a ∈ A, ‖f a‖ ^ p := by
  let : Nonempty A := hA.to_subtype
  have h := uniformMean_norm_rpow_le (fun a : A => f a) hp
  have hs : (∑ a : A, ‖f a‖ ^ p) = ∑ a ∈ A, ‖f a‖ ^ p :=
    A.sum_coe_sort (fun a => ‖f a‖ ^ p)
  simpa only [uniformMean, Fintype.card_coe, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, smul_eq_mul, hs, Finset.sum_coe_sort,
    Finset.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm] using h

/-- Restricting a nonnegative probability average costs the reciprocal density. -/
theorem bogolyubov_expect_subset_le {G : Type*} [Fintype G]
    (A : Finset G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 a ∈ A, f a) ≤ (Fintype.card G : ℝ) / A.card * (𝔼 x, f x) := by
  classical
  by_cases hG : Fintype.card G = 0
  · have : IsEmpty G := Fintype.card_eq_zero_iff.mp hG
    simp [Finset.eq_empty_of_isEmpty A]
  have hG' : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast hG
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  calc
    _ ≤ (∑ x, f x) / A.card := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun x _ _ => hf x)
    _ = _ := by field_simp

/-- The finite probability-measure Holder estimate used to amplify almost periods. -/
theorem bogolyubov_expect_norm_le {G : Type*} [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖𝔼 a ∈ A, f a‖ ≤ ((Fintype.card G : ℝ) / A.card) ^ (1 / p) *
      (𝔼 x, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have h := (bogolyubov_expect_norm_rpow_le A hA f hp).trans
    (bogolyubov_expect_subset_le A (fun x => ‖f x‖ ^ p) (fun x => by positivity))
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ ‖𝔼 a ∈ A, f a‖ ^ p)
    h (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Finset.expect_nonneg (fun x _ => by positivity))] at hr
  exact hr

/-- Convolution with the uniform probability measure on a finite set. -/
noncomputable def bogolyubovAverage {G : Type*} [AddCommGroup G]
    (A : Finset G) (f : G → ℂ) (x : G) : ℂ := 𝔼 a ∈ A, f (x - a)

/-- A pointwise estimate for averaging an arbitrary function on a translate of `A`. -/
theorem bogolyubovAverage_norm_le {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p : ℝ} (hp : 1 ≤ p) (x : G) :
    ‖bogolyubovAverage A f x‖ ≤ ((Fintype.card G : ℝ) / A.card) ^ (1 / p) *
      (𝔼 y, ‖f y‖ ^ p) ^ (1 / p) := by
  have he : (𝔼 a, ‖f (x - a)‖ ^ p) = 𝔼 a, ‖f a‖ ^ p :=
    Fintype.expect_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  simpa only [bogolyubovAverage, he] using
    bogolyubov_expect_norm_le A hA (fun a => f (x - a)) hp

/-- Convolution turns an `L^p` translation bound into a uniform bound. -/
theorem bogolyubovAverage_translation_le {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℂ) {p : ℝ} (hp : 1 ≤ p) (u x : G) :
    ‖bogolyubovAverage A f (x + u) - bogolyubovAverage A f x‖ ≤
      ((Fintype.card G : ℝ) / A.card) ^ (1 / p) *
        (𝔼 y, ‖f (y + u) - f y‖ ^ p) ^ (1 / p) := by
  have he : bogolyubovAverage A f (x + u) - bogolyubovAverage A f x =
      bogolyubovAverage A (fun y => f (y + u) - f y) x := by
    simp only [bogolyubovAverage, Finset.expect_sub_distrib]
    congr 1
    apply Finset.expect_congr rfl
    intro a _
    congr 1
    abel
  rw [he]
  exact bogolyubovAverage_norm_le A hA _ hp x

/-- The density loss is at most `e` for the source's choice of the real exponent. -/
theorem bogolyubov_density_loss_le {α : ℝ} (hα : 0 < α) :
    (1 / α) ^ (1 / max 2 (Real.log (1 / α))) ≤ Real.exp 1 := by
  have hp : 0 < max 2 (Real.log (1 / α)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  rw [mul_one_div]
  exact (div_le_one hp).mpr (le_max_right _ _)

/-- Sampling almost periods after the second convolution, for any bounded input. -/
theorem bogolyubov_double_average_almost_periods {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (A : Finset G) (hA : A.Nonempty)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ X : Finset G, X.Nonempty ∧
      ((A.card : ℝ) / Fintype.card G) ^ (⌈64 * p / ε ^ 2⌉₊) / 2 ≤
        (X.card : ℝ) / Fintype.card G ∧
      ∀ k : ℕ, ∀ u ∈ k • X - k • X, ∀ x : G,
        ‖bogolyubovAverage A (bogolyubovAverage A f) (x + u) -
          bogolyubovAverage A (bogolyubovAverage A f) x‖ ≤
          ((Fintype.card G : ℝ) / A.card) ^ (1 / p) * (2 * k * ε) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hnorm : finiteLpNorm p f ≤ 1 := by
    have hm : uniformMean (fun x => ‖f x‖ ^ p) ≤ 1 := by
      calc
        _ ≤ uniformMean (fun _ : G => (1 : ℝ)) := uniformMean_mono (fun x => by
          simpa using Real.rpow_le_rpow (norm_nonneg _) (hf x) hp0.le)
        _ = 1 := uniformMean_const _
    simpa [finiteLpNorm] using Real.rpow_le_rpow
      (uniformMean_nonneg (fun x => by positivity)) hm (by positivity : 0 ≤ 1 / p)
  have hc (g : G → ℂ) (x : G) :
      finiteConvolution g (finiteSetDensity A) x = bogolyubovAverage A g x := by
    rw [finiteConvolution_setDensity]
    simp only [uniformMean, bogolyubovAverage, Fintype.card_coe, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast,
      Finset.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]
    rw [A.sum_coe_sort (fun a => g (x - a))]
  have hn (g : G → ℂ) : finiteLpNorm p g = (𝔼 x, ‖g x‖ ^ p) ^ (1 / p) := by
    simp only [finiteLpNorm, uniformMean, smul_eq_mul,
      Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]
  obtain ⟨X, hX, hd, ht⟩ := sampling_almost_periods_iterated A hA f hp hε
  refine ⟨X, hX, hd, ?_⟩
  intro k u hu x
  have ht' := ht k u hu
  simp only [hc, hn] at ht'
  have hsmall : (𝔼 y, ‖bogolyubovAverage A f (y + u) -
      bogolyubovAverage A f y‖ ^ p) ^ (1 / p) ≤ 2 * k * ε := by
    apply ht'.trans
    have hh := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * (k : ℝ) * ε)
    simpa only [hn, mul_one] using hh
  exact (bogolyubovAverage_translation_le A hA _ (by linarith) u x).trans
    (mul_le_mul_of_nonneg_left hsmall (by positivity))

/-- The real positive witness is the actual double convolution of the indicator. -/
theorem bogolyubovBaseFunction_eq_double_average {G : Type*} [AddCommGroup G]
    [DecidableEq G] (A : Finset G) (x : G) :
    (bogolyubovBaseFunction A x : ℂ) = bogolyubovAverage A
      (bogolyubovAverage A (fun y => if y ∈ -(A + A) then 1 else 0)) x := by
  simp only [bogolyubovBaseFunction, bogolyubovAverage, Finset.expect_eq_sum_div_card,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero]

/-- The source's real exponent, logarithmic number of iterations and tolerance. -/
noncomputable def bogolyubovExponent (α : ℝ) : ℝ := max 2 (Real.log (1 / α))

noncomputable def bogolyubovIterations (α : ℝ) : ℕ :=
  ⌈10 + Real.log (1 / α) / Real.log 2⌉₊

noncomputable def bogolyubovTolerance (α : ℝ) : ℝ :=
  (1000 * Real.exp 1 * bogolyubovIterations α)⁻¹

noncomputable def bogolyubovSampleSize (α : ℝ) : ℕ :=
  ⌈64 * bogolyubovExponent α / bogolyubovTolerance α ^ 2⌉₊

theorem bogolyubovIterations_pos {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    0 < bogolyubovIterations α := by
  apply Nat.ceil_pos.mpr
  have hl : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem bogolyubovTolerance_pos {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    0 < bogolyubovTolerance α := by
  have hk := bogolyubovIterations_pos hα hα1
  unfold bogolyubovTolerance
  positivity

/-- The parameters give the advertised uniform error, with room in the constant. -/
theorem bogolyubov_parameter_error {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (1 / α) ^ (1 / bogolyubovExponent α) *
      (2 * bogolyubovIterations α * bogolyubovTolerance α) ≤ 1 / 100 := by
  have hk : (bogolyubovIterations α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (bogolyubovIterations_pos hα hα1).ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc
    _ ≤ Real.exp 1 * (2 * bogolyubovIterations α * bogolyubovTolerance α) :=
      mul_le_mul_of_nonneg_right (bogolyubov_density_loss_le hα)
        (by have ht := bogolyubovTolerance_pos hα hα1; positivity)
    _ = 1 / 500 := by unfold bogolyubovTolerance; field_simp; ring
    _ ≤ 1 / 100 := by norm_num

/-- The positive witness has uniform almost periods on the required iterated difference set.
This is the displayed estimate in blueprint `lem:dense-Bohr`, lines 801-805. -/
theorem bogolyubov_witness_almost_periods {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (A : Finset G) (hA : A.Nonempty) :
    let α := (A.card : ℝ) / Fintype.card G
    ∃ X : Finset G, X.Nonempty ∧ α ^ bogolyubovSampleSize α / 2 ≤
      (X.card : ℝ) / Fintype.card G ∧
      ∀ u ∈ bogolyubovIterations α • X - bogolyubovIterations α • X, ∀ x : G,
        |bogolyubovBaseFunction A (x + u) - bogolyubovBaseFunction A x| ≤ 1 / 100 := by
  dsimp only
  let α : ℝ := (A.card : ℝ) / Fintype.card G
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    apply (div_le_one (by positivity : 0 < (Fintype.card G : ℝ))).mpr
    exact_mod_cast Finset.card_le_univ A
  let f : G → ℂ := fun y => if y ∈ -(A + A) then 1 else 0
  have hf (y : G) : ‖f y‖ ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  obtain ⟨X, hX, hd, ht⟩ := bogolyubov_double_average_almost_periods A hA f hf
    (le_max_left 2 (Real.log (1 / α))) (bogolyubovTolerance_pos hα hα1)
  refine ⟨X, hX, hd, ?_⟩
  intro u hu x
  have h := ht (bogolyubovIterations α) u hu x
  have hb (y : G) : bogolyubovAverage A (bogolyubovAverage A f) y =
      (bogolyubovBaseFunction A y : ℂ) :=
    (bogolyubovBaseFunction_eq_double_average A y).symm
  have hdensity : (Fintype.card G : ℝ) / A.card = 1 / α := by
    dsimp [α]
    rw [one_div_div]
  simp only [hb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    hdensity] at h
  exact h.trans (bogolyubov_parameter_error hα hα1)

/-- The chosen sampling length has the source's `O(p epsilon^(-2))` bound. -/
theorem bogolyubovSampleSize_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (bogolyubovSampleSize α : ℝ) ≤
      65 * bogolyubovExponent α / bogolyubovTolerance α ^ 2 := by
  have hk : 1 ≤ (bogolyubovIterations α : ℝ) := by
    exact_mod_cast bogolyubovIterations_pos hα hα1
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have ht0 := bogolyubovTolerance_pos hα hα1
  have ht1 : bogolyubovTolerance α ≤ 1 := by
    unfold bogolyubovTolerance
    apply (inv_le_one₀ (by positivity)).mpr
    nlinarith only [hk, he]
  have hp : 2 ≤ bogolyubovExponent α := le_max_left _ _
  have ht2 : bogolyubovTolerance α ^ 2 ≤ 1 := by nlinarith
  have hratio : 1 ≤ bogolyubovExponent α / bogolyubovTolerance α ^ 2 :=
    (one_le_div (sq_pos_of_pos ht0)).mpr (by linarith)
  calc
    _ ≤ 64 * bogolyubovExponent α / bogolyubovTolerance α ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by simp only [mul_div_assoc]; linarith

/-- Repeated averaging against the probability law of a difference of two points of `X`. -/
noncomputable def bogolyubovSmooth {G : Type*} [AddCommGroup G]
    (X : Finset G) : ℕ → (G → ℂ) → G → ℂ
  | 0, f, x => f x
  | k + 1, f, x => 𝔼 a ∈ X, 𝔼 b ∈ X, bogolyubovSmooth X k f (x + a - b)

theorem bogolyubovSmooth_sub_const {G : Type*} [AddCommGroup G]
    (X : Finset G) (hX : X.Nonempty) (k : ℕ) (f : G → ℂ) (c : ℂ) (x : G) :
    bogolyubovSmooth X k (fun y => f y - c) x = bogolyubovSmooth X k f x - c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [bogolyubovSmooth, ih, Finset.expect_sub_distrib,
      Finset.expect_const hX]

/-- The averaging law is supported on the actual iterated difference set. -/
theorem bogolyubovSmooth_norm_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hX : X.Nonempty) (k : ℕ) (f : G → ℂ) (x : G) (C : ℝ)
    (h : ∀ u ∈ k • X - k • X, ‖f (x + u)‖ ≤ C) :
    ‖bogolyubovSmooth X k f x‖ ≤ C := by
  induction k generalizing x with
  | zero => simpa [bogolyubovSmooth] using h 0 (by simp)
  | succ k ih =>
    calc
      _ ≤ 𝔼 a ∈ X, ‖𝔼 b ∈ X, bogolyubovSmooth X k f (x + a - b)‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _a ∈ X, 𝔼 _b ∈ X, C := by
        apply Finset.expect_le_expect
        intro a ha
        apply (RCLike.norm_expect_le (K := ℂ)).trans
        apply Finset.expect_le_expect
        intro b hb
        apply ih
        intro u hu
        obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_sub.mp hu
        have hm : (v + a) - (w + b) ∈ (k + 1) • X - (k + 1) • X := by
          rw [add_nsmul, one_nsmul]
          exact Finset.sub_mem_sub (Finset.add_mem_add hv ha) (Finset.add_mem_add hw hb)
        convert h _ hm using 1; congr 2; abel
      _ = C := by simp only [Finset.expect_const hX]

/-- Smoothing changes an almost-invariant function by at most its uniform translation error. -/
theorem bogolyubovSmooth_error_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hX : X.Nonempty) (k : ℕ) (f : G → ℂ) (δ : ℝ)
    (h : ∀ u ∈ k • X - k • X, ∀ x, ‖f (x + u) - f x‖ ≤ δ) (x : G) :
    ‖bogolyubovSmooth X k f x - f x‖ ≤ δ := by
  rw [← bogolyubovSmooth_sub_const X hX k f (f x) x]
  exact bogolyubovSmooth_norm_le X hX k _ x δ (fun u hu => h u hu x)

/-- Probability-normalized cyclic Fourier transform, with the negative-character convention. -/
noncomputable def bogolyubovFourier {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (ξ : ZMod q) : ℂ :=
  𝔼 x, f x * ZMod.stdAddChar (-(ξ * x))

theorem bogolyubovFourier_eq_dft {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (ξ : ZMod q) :
    bogolyubovFourier f ξ = (q : ℂ)⁻¹ * ZMod.dft f ξ := by
  simp only [bogolyubovFourier, Fintype.expect_eq_sum_div_card, ZMod.card,
    ZMod.dft_apply, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm x ξ, mul_comm]

theorem bogolyubovFourier_inversion {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (x : ZMod q) :
    f x = ∑ ξ, bogolyubovFourier f ξ * ZMod.stdAddChar (ξ * x) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_def] at h
  rw [← h]
  simp only [smul_eq_mul, bogolyubovFourier_eq_dft, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  ring

theorem bogolyubovFourier_expect {q : ℕ} [NeZero q] {I : Type*}
    (S : Finset I) (f : I → ZMod q → ℂ) (ξ : ZMod q) :
    bogolyubovFourier (fun x => 𝔼 a ∈ S, f a x) ξ =
      𝔼 a ∈ S, bogolyubovFourier (f a) ξ := by
  simp only [bogolyubovFourier, Finset.expect_mul]
  exact Finset.expect_comm _ _ (fun x a => f a x * ZMod.stdAddChar (-(ξ * x)))

theorem bogolyubovFourier_translate {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (a ξ : ZMod q) :
    bogolyubovFourier (fun x => f (x - a)) ξ =
      ZMod.stdAddChar (-(ξ * a)) * bogolyubovFourier f ξ := by
  unfold bogolyubovFourier
  have he := Fintype.expect_equiv (Equiv.addRight a)
    (fun x => f ((x + a) - a) * ZMod.stdAddChar (-(ξ * (x + a))))
    (fun x => f (x - a) * ZMod.stdAddChar (-(ξ * x))) (fun _ => rfl)
  rw [← he]
  simp only [add_sub_cancel_right, mul_add, neg_add,
    AddChar.map_add_eq_mul]
  simp_rw [← mul_assoc]
  rw [← Finset.expect_mul, mul_comm]

theorem bogolyubov_stdChar_conj {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv]

theorem bogolyubovFourier_average {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (f : ZMod q → ℂ) (ξ : ZMod q) :
    bogolyubovFourier (bogolyubovAverage A f) ξ =
      (𝔼 a ∈ A, ZMod.stdAddChar (-(ξ * a))) * bogolyubovFourier f ξ := by
  change bogolyubovFourier (fun x => 𝔼 a ∈ A, f (x - a)) ξ = _
  rw [bogolyubovFourier_expect]
  simp only [bogolyubovFourier_translate, ← Finset.expect_mul]

/-- One smoothing step multiplies each Fourier coefficient by the squared character mean. -/
theorem bogolyubovFourier_smooth_step {q : ℕ} [NeZero q]
    (X : Finset (ZMod q)) (f : ZMod q → ℂ) (ξ : ZMod q) :
    bogolyubovFourier (fun x => 𝔼 a ∈ X, 𝔼 b ∈ X, f (x + a - b)) ξ =
      (‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ ^ 2 : ℝ) * bogolyubovFourier f ξ := by
  have ht (a b : ZMod q) : bogolyubovFourier (fun x => f (x + a - b)) ξ =
      ZMod.stdAddChar (ξ * a) * ZMod.stdAddChar (-(ξ * b)) * bogolyubovFourier f ξ := by
    have he : (fun x => f (x + a - b)) = fun x => f (x - (b - a)) := by
      funext x
      congr 1
      abel
    rw [he, bogolyubovFourier_translate]
    have hc : -(ξ * (b - a)) = ξ * a + -(ξ * b) := by ring
    rw [hc, AddChar.map_add_eq_mul]
  have hc : (𝔼 a ∈ X, ZMod.stdAddChar (ξ * a)) =
      conj (𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))) := by
    rw [map_expect]
    simp only [bogolyubov_stdChar_conj, neg_neg]
  simp only [bogolyubovFourier_expect, ht]
  simp_rw [mul_assoc, ← Finset.mul_expect, ← Finset.expect_mul]
  rw [hc, ← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The iterated averaging multiplier in blueprint `lem:dense-Bohr`, line 810. -/
theorem bogolyubovFourier_smooth {q : ℕ} [NeZero q]
    (X : Finset (ZMod q)) (k : ℕ) (f : ZMod q → ℂ) (ξ : ZMod q) :
    bogolyubovFourier (bogolyubovSmooth X k f) ξ =
      (‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ ^ (2 * k) : ℝ) *
        bogolyubovFourier f ξ := by
  induction k with
  | zero => simp [bogolyubovSmooth]
  | succ k ih =>
    change bogolyubovFourier (fun x => 𝔼 a ∈ X, 𝔼 b ∈ X,
      bogolyubovSmooth X k f (x + a - b)) ξ = _
    rw [bogolyubovFourier_smooth_step, ih]
    simp only [Nat.mul_add, Nat.mul_one, pow_add, Complex.ofReal_mul]
    ring

theorem bogolyubovFourier_pairing {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    (𝔼 x, f x * conj (g x)) =
      ∑ ξ, bogolyubovFourier f ξ * conj (bogolyubovFourier g ξ) := by
  have hg (x : ZMod q) : f x * conj (g x) =
      ∑ ξ, (f x * ZMod.stdAddChar (-(ξ * x))) * conj (bogolyubovFourier g ξ) := by
    conv_lhs => rw [bogolyubovFourier_inversion g x]
    simp only [map_sum, map_mul, bogolyubov_stdChar_conj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    ring
  simp only [hg, Finset.expect_sum_comm, ← Finset.expect_mul, bogolyubovFourier]

theorem bogolyubovFourier_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (𝔼 x, ‖f x‖ ^ 2) = ∑ ξ, ‖bogolyubovFourier f ξ‖ ^ 2 := by
  have he (g : ZMod q → ℂ) : (𝔼 x, g x).re = 𝔼 x, (g x).re :=
    map_expect (Complex.reCLM.toLinearMap.restrictScalars ℚ≥0) g Finset.univ
  have h := congrArg Complex.re (bogolyubovFourier_pairing f f)
  simpa only [he, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, Complex.re_sum] using h

/-- The probability density of a finite subset, relative to normalized counting measure. -/
noncomputable def bogolyubovDensity {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) : ℂ :=
  if x ∈ A then (Fintype.card G : ℂ) / A.card else 0

theorem bogolyubovFourier_density {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (ξ : ZMod q) :
    bogolyubovFourier (bogolyubovDensity A) ξ =
      𝔼 a ∈ A, ZMod.stdAddChar (-(ξ * a)) := by
  simp only [bogolyubovFourier, bogolyubovDensity, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ZMod.card, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, ← Finset.mul_sum]
  simp only [Finset.univ_inter]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

/-- The squared Fourier mass of a probability density is exactly its reciprocal density. -/
theorem bogolyubov_character_mass {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : A.Nonempty) :
    (∑ ξ : ZMod q, ‖𝔼 a ∈ A, ZMod.stdAddChar (-(ξ * a))‖ ^ 2) =
      (q : ℝ) / A.card := by
  simp_rw [← bogolyubovFourier_density]
  rw [← bogolyubovFourier_parseval]
  simp only [Fintype.expect_eq_sum_div_card, bogolyubovDensity,
    apply_ite (norm : ℂ → ℝ), norm_div, Complex.norm_natCast, norm_zero,
    ite_pow, zero_pow (by decide : 2 ≠ 0), ZMod.card]
  rw [Finset.sum_ite_mem]
  simp only [Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  field_simp

theorem bogolyubovFourier_norm_le_one {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ξ : ZMod q) :
    ‖bogolyubovFourier f ξ‖ ≤ 1 := by
  calc
    _ ≤ 𝔼 x, ‖f x * ZMod.stdAddChar (-(ξ * x))‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 _x : ZMod q, (1 : ℝ) := by
      apply Finset.expect_le_expect
      intro x _
      simpa only [norm_mul, AddChar.norm_apply, mul_one] using hf x
    _ = 1 := Fintype.expect_const _

/-- The positive witness has Fourier l1 mass at most the reciprocal density of `A`. -/
theorem bogolyubov_witness_fourier_mass {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : A.Nonempty) :
    (∑ ξ, ‖bogolyubovFourier (fun x => (bogolyubovBaseFunction A x : ℂ)) ξ‖) ≤
      (q : ℝ) / A.card := by
  rw [← bogolyubov_character_mass A hA]
  apply Finset.sum_le_sum
  intro ξ _
  let f : ZMod q → ℂ := fun y => if y ∈ -(A + A) then 1 else 0
  have hf (y : ZMod q) : ‖f y‖ ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have he : (fun x => (bogolyubovBaseFunction A x : ℂ)) =
      bogolyubovAverage A (bogolyubovAverage A f) := by
    funext x
    exact bogolyubovBaseFunction_eq_double_average A x
  rw [he, bogolyubovFourier_average, bogolyubovFourier_average, norm_mul, norm_mul]
  have hh := mul_le_mul_of_nonneg_left (bogolyubovFourier_norm_le_one f hf ξ)
    (sq_nonneg ‖𝔼 a ∈ A, ZMod.stdAddChar (-(ξ * a))‖)
  simpa only [sq, mul_one, mul_assoc] using hh

/-- The circle exponential is Lipschitz for the quotient-circle distance. -/
theorem bogolyubov_circle_distance (x : UnitAddCircle) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ 2 * Real.pi * ‖x‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hi : ((round y : ℝ) : UnitAddCircle) = 0 := by
    simpa only [zsmul_eq_mul, mul_one, AddCircle.coe_period, smul_zero] using
      (AddCircle.coe_zsmul (p := (1 : ℝ)) (n := round y) (x := (1 : ℝ)))
  have hz : ((y - round y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [AddCircle.coe_sub, hi, sub_zero]
  rw [← hz, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (y - round y))
  simp only [div_one] at *
  rw [mul_comm _ Complex.I]
  apply h.trans_eq
  rw [hz, UnitAddCircle.norm_eq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem bogolyubov_stdChar_distance {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x - 1‖ ≤ 2 * Real.pi * ‖ZMod.toAddCircle x‖ :=
  bogolyubov_circle_distance (ZMod.toAddCircle x)

/-- A Bohr set, using the quotient norm on the additive circle. -/
noncomputable def bogolyubovBohrSet {q : ℕ} [NeZero q]
    (S : Finset (ZMod q)) (ρ : ℝ) : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter (fun u => ∀ s ∈ S, ‖ZMod.toAddCircle (s * u)‖ < ρ)

theorem mem_bogolyubovBohrSet {q : ℕ} [NeZero q]
    (S : Finset (ZMod q)) (ρ : ℝ) (u : ZMod q) :
    u ∈ bogolyubovBohrSet S ρ ↔ ∀ s ∈ S, ‖ZMod.toAddCircle (s * u)‖ < ρ := by
  classical
  simp [bogolyubovBohrSet]

/-- Every frequency in the signed span has controlled phase on the Bohr set. -/
theorem bogolyubov_span_phase {q : ℕ} [NeZero q]
    (S : Finset (ZMod q)) {ρ : ℝ} (hρ : 0 ≤ ρ) {u ξ : ZMod q}
    (hu : u ∈ bogolyubovBohrSet S ρ) (hξ : ξ ∈ S.addSpan) :
    ‖ZMod.stdAddChar (ξ * u) - 1‖ ≤ 2 * Real.pi * S.card * ρ := by
  have hs := (mem_bogolyubovBohrSet S ρ u).mp hu
  obtain ⟨ε, hε, rfl⟩ := Finset.mem_addSpan.mp hξ
  have hnorm : ‖ZMod.toAddCircle ((∑ s ∈ S, ε s • s) * u)‖ ≤ (S.card : ℝ) * ρ := by
    rw [Finset.sum_mul, map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _s ∈ S, ρ := by
        apply Finset.sum_le_sum
        intro s hs'
        rcases hε s with he | he | he
        · simpa only [he, neg_one_zsmul, neg_mul, map_neg, norm_neg] using (hs s hs').le
        · simpa only [he, zero_zsmul, zero_mul, map_zero, norm_zero] using hρ
        · simpa only [he, one_zsmul] using (hs s hs').le
      _ = _ := by simp
  apply (bogolyubov_stdChar_distance _).trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * Real.pi)

/-- Chang's theorem at threshold one half, in the exact cyclic character convention. -/
theorem bogolyubov_spectrum_generators {q : ℕ} [NeZero q]
    (X : Finset (ZMod q)) (hX : X.Nonempty) :
    ∃ S : Finset (ZMod q), (S.card : ℝ) ≤ 16 * Real.log ((q : ℝ) / X.card) ∧
      ∀ ξ, 1 / 2 ≤ ‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ → ξ ∈ S.addSpan := by
  classical
  obtain ⟨Λ, _, hcard, hspan⟩ := characterSpectrum_generators X hX
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  let e := cyclicFrequencyEquiv q
  refine ⟨Λ.image e.symm, ?_, ?_⟩
  · simpa only [Finset.card_image_of_injective _ e.symm.injective, ZMod.card,
      show (4 / (1 / 2 : ℝ) ^ 2) = 16 by norm_num] using hcard
  · intro ξ hξ
    rw [addSpan_image_equiv]
    apply Finset.mem_image.mpr
    refine ⟨e ξ, hspan ?_, e.symm_apply_apply ξ⟩
    rw [mem_largeCharacterSpectrum]
    simpa only [characterMean, e, cyclicFrequencyEquiv_apply] using hξ

theorem bogolyubov_character_mean_norm_le {q : ℕ} [NeZero q]
    (X : Finset (ZMod q)) (hX : X.Nonempty) (ξ : ZMod q) :
    ‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ ≤ 1 := by
  calc
    _ ≤ 𝔼 a ∈ X, ‖ZMod.stdAddChar (-(ξ * a))‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 1 := by simp only [AddChar.norm_apply, Finset.expect_const hX]

/-- Splitting at spectral threshold one half gives the uniform Fourier translation estimate. -/
theorem bogolyubov_spectrum_split {q : ℕ} [NeZero q]
    (X : Finset (ZMod q)) (hX : X.Nonempty) (S : Finset (ZMod q))
    (hS : ∀ ξ, 1 / 2 ≤ ‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ → ξ ∈ S.addSpan)
    (k : ℕ) (f : ZMod q → ℂ) {M ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : (∑ ξ, ‖bogolyubovFourier f ξ‖) ≤ M)
    {u : ZMod q} (hu : u ∈ bogolyubovBohrSet S ρ) :
    ‖bogolyubovSmooth X k f u - bogolyubovSmooth X k f 0‖ ≤
      M * (2 * Real.pi * S.card * ρ + 2 * (1 / 2 : ℝ) ^ (2 * k)) := by
  classical
  let B : ℝ := 2 * Real.pi * S.card * ρ
  let T : ℝ := 2 * (1 / 2 : ℝ) ^ (2 * k)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have he : bogolyubovSmooth X k f u - bogolyubovSmooth X k f 0 =
      ∑ ξ, bogolyubovFourier (bogolyubovSmooth X k f) ξ *
        (ZMod.stdAddChar (ξ * u) - 1) := by
    rw [bogolyubovFourier_inversion (bogolyubovSmooth X k f) u,
      bogolyubovFourier_inversion (bogolyubovSmooth X k f) 0,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ξ _
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
    ring
  have ht (ξ : ZMod q) :
      ‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ ^ (2 * k) *
        ‖ZMod.stdAddChar (ξ * u) - 1‖ ≤ B + T := by
    by_cases hlarge : 1 / 2 ≤ ‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖
    · have hp := bogolyubov_span_phase S hρ hu (hS ξ hlarge)
      have hc := pow_le_one₀ (norm_nonneg _) (bogolyubov_character_mean_norm_le X hX ξ)
        (n := 2 * k)
      calc
        _ ≤ 1 * B := mul_le_mul hc hp (norm_nonneg _) (by norm_num)
        _ ≤ B + T := by linarith
    · have hc : ‖𝔼 a ∈ X, ZMod.stdAddChar (-(ξ * a))‖ ^ (2 * k) ≤
          (1 / 2 : ℝ) ^ (2 * k) := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hlarge) _
      have hp : ‖ZMod.stdAddChar (ξ * u) - 1‖ ≤ 2 := by
        simpa only [AddChar.norm_apply, norm_one, one_add_one_eq_two] using
          norm_sub_le (ZMod.stdAddChar (ξ * u)) (1 : ℂ)
      calc
        _ ≤ (1 / 2 : ℝ) ^ (2 * k) * 2 :=
          mul_le_mul hc hp (norm_nonneg _) (by positivity)
        _ ≤ B + T := by dsimp [T]; nlinarith
  rw [he]
  calc
    _ ≤ ∑ ξ, ‖bogolyubovFourier (bogolyubovSmooth X k f) ξ *
        (ZMod.stdAddChar (ξ * u) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ ξ, ‖bogolyubovFourier f ξ‖ * (B + T) := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [norm_mul, bogolyubovFourier_smooth, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (ht ξ) (norm_nonneg (bogolyubovFourier f ξ))]
    _ = (∑ ξ, ‖bogolyubovFourier f ξ‖) * (B + T) := (Finset.sum_mul ..).symm
    _ ≤ M * (B + T) := mul_le_mul_of_nonneg_right hM (add_nonneg hB hT)

/-- The logarithmic iteration count suppresses the small spectrum by the required constant. -/
theorem bogolyubov_small_spectrum_error {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (1 / α) * (2 * (1 / 2 : ℝ) ^ (2 * bogolyubovIterations α)) ≤ 1 / 100 := by
  let k := bogolyubovIterations α
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 10 + Real.log (1 / α) / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hl : Real.log (1 / α) + 10 * Real.log 2 ≤ Real.log 2 * k := by
    have hh := mul_le_mul_of_nonneg_right hk h2.le
    rw [add_mul, div_mul_cancel₀ _ h2.ne'] at hh
    nlinarith
  have hb : (1 / α) * (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ k := by
    have hh := Real.exp_le_exp.mpr hl
    have he10 : Real.exp (10 * Real.log 2) = (2 : ℝ) ^ 10 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [Real.exp_add, Real.exp_log (by positivity), he10, Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at hh
    exact hh
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hhalf : (1 / 2 : ℝ) ^ k ≤ α / 1024 := by
    rw [div_pow, one_pow]
    apply (div_le_div_iff₀ hpow (by norm_num : (0 : ℝ) < 1024)).mpr
    have hh := mul_le_mul_of_nonneg_left hb hα.le
    norm_num at hh
    field_simp at hh
    nlinarith
  have hdec : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ k := by
    rw [mul_comm 2 k, pow_mul]
    have hh := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  calc
    _ ≤ (1 / α) * (2 * (α / 1024)) := by gcongr; exact hdec.trans hhalf
    _ = 1 / 512 := by field_simp; ring
    _ ≤ 1 / 100 := by norm_num

/-- The source radius balances the large spectrum against reciprocal density. -/
noncomputable def bogolyubovRadius (α : ℝ) (d : ℕ) : ℝ := α / (1000 * (d + 1))

theorem bogolyubov_large_spectrum_error {α : ℝ} (hα : 0 < α) (d : ℕ) :
    (1 / α) * (2 * Real.pi * d * bogolyubovRadius α d) ≤ 1 / 100 := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have he : (1 / α) * (2 * Real.pi * d * bogolyubovRadius α d) =
      2 * Real.pi * d / (1000 * (d + 1)) := by
    unfold bogolyubovRadius
    field_simp
  rw [he]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * (d + 1))).mpr
  nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Sampling and Chang produce a smoothing that is close to the positive witness and nearly
constant on a Bohr set. This completes the spectral estimate of `lem:dense-Bohr`. -/
theorem bogolyubov_smoothing_structure {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : A.Nonempty) :
    let α := (A.card : ℝ) / q
    let F := fun x => (bogolyubovBaseFunction A x : ℂ)
    ∃ X S : Finset (ZMod q), X.Nonempty ∧
      α ^ bogolyubovSampleSize α / 2 ≤ (X.card : ℝ) / q ∧
      (S.card : ℝ) ≤ 16 * Real.log ((q : ℝ) / X.card) ∧
      (∀ x, ‖bogolyubovSmooth X (bogolyubovIterations α) F x - F x‖ ≤ 1 / 100) ∧
      ∀ u ∈ bogolyubovBohrSet S (bogolyubovRadius α S.card),
        ‖bogolyubovSmooth X (bogolyubovIterations α) F u -
          bogolyubovSmooth X (bogolyubovIterations α) F 0‖ ≤ 1 / 50 := by
  dsimp only
  let α : ℝ := (A.card : ℝ) / q
  let F : ZMod q → ℂ := fun x => (bogolyubovBaseFunction A x : ℂ)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    apply (div_le_one (by positivity : 0 < (q : ℝ))).mpr
    exact_mod_cast (show A.card ≤ q by simpa only [ZMod.card] using Finset.card_le_univ A)
  obtain ⟨X, hX, hd, ht⟩ := bogolyubov_witness_almost_periods A hA
  simp only [ZMod.card] at hd ht
  obtain ⟨S, hcard, hS⟩ := bogolyubov_spectrum_generators X hX
  refine ⟨X, S, hX, hd, hcard, ?_, ?_⟩
  · intro x
    apply bogolyubovSmooth_error_le X hX _ F (1 / 100) _ x
    intro u hu y
    simpa only [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ht u hu y
  · intro u hu
    have hρ : 0 ≤ bogolyubovRadius α S.card := by unfold bogolyubovRadius; positivity
    have hmass : (∑ ξ, ‖bogolyubovFourier F ξ‖) ≤ 1 / α := by
      simpa only [α, one_div_div] using bogolyubov_witness_fourier_mass A hA
    have hh := bogolyubov_spectrum_split X hX S hS (bogolyubovIterations α) F hρ hmass hu
    apply hh.trans
    rw [mul_add]
    have hl := bogolyubov_large_spectrum_error hα S.card
    have hs := bogolyubov_small_spectrum_error hα hα1
    linarith

/-- The logarithmic parameter used in the quasipolynomial estimates. -/
noncomputable def bogolyubovLog (α : ℝ) : ℝ := 1 + Real.log (1 / α)

theorem bogolyubovLog_one_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ bogolyubovLog α := by
  have h := Real.log_nonneg ((one_le_div hα).mpr hα1)
  dsimp [bogolyubovLog]
  linarith

/-- Explicit polynomial logarithmic bounds for the source parameters. -/
theorem bogolyubov_parameters_polynomial {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    bogolyubovExponent α ≤ 2 * bogolyubovLog α ∧
    (bogolyubovIterations α : ℝ) ≤ 16 * bogolyubovLog α ∧
    (bogolyubovTolerance α)⁻¹ ≤ 48000 * bogolyubovLog α ∧
    (bogolyubovSampleSize α : ℝ) ≤ 10 ^ 12 * bogolyubovLog α ^ 3 := by
  let L := bogolyubovLog α
  have hL : 1 ≤ L := bogolyubovLog_one_le hα hα1
  have hl : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2pos : 0 < Real.log 2 := by linarith
  have hp : bogolyubovExponent α ≤ 2 * L := by
    apply max_le <;> dsimp [L, bogolyubovLog] at * <;> linarith
  have hk : (bogolyubovIterations α : ℝ) ≤ 16 * L := by
    have hd : Real.log (1 / α) / Real.log 2 ≤ 2 * Real.log (1 / α) := by
      apply (div_le_iff₀ h2pos).mpr
      nlinarith [mul_nonneg hl (sub_nonneg.mpr h2)]
    have hc := (Nat.ceil_lt_add_one
      (show 0 ≤ 10 + Real.log (1 / α) / Real.log 2 by positivity)).le
    change (bogolyubovIterations α : ℝ) ≤ _ at hc
    dsimp [L, bogolyubovLog] at *
    linarith
  have ht : (bogolyubovTolerance α)⁻¹ ≤ 48000 * L := by
    simp only [bogolyubovTolerance, inv_inv]
    calc
      _ ≤ 1000 * 3 * (16 * L) := by
        gcongr
        exact Real.exp_one_lt_three.le
      _ = _ := by ring
  refine ⟨hp, hk, ht, ?_⟩
  have hp0 : 0 ≤ bogolyubovExponent α := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have ht0 := (bogolyubovTolerance_pos hα hα1).le
  calc
    _ ≤ 65 * bogolyubovExponent α / bogolyubovTolerance α ^ 2 :=
      bogolyubovSampleSize_le hα hα1
    _ = 65 * bogolyubovExponent α * ((bogolyubovTolerance α)⁻¹) ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
    _ ≤ 65 * (2 * L) * (48000 * L) ^ 2 := by gcongr
    _ ≤ 10 ^ 12 * L ^ 3 := by nlinarith [pow_nonneg (by linarith : 0 ≤ L) 3]

/-- The sampling density costs at most four powers of the logarithmic parameter. -/
theorem bogolyubov_log_density_bound {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (_hβ : 0 < β) (hd : α ^ bogolyubovSampleSize α / 2 ≤ β) :
    Real.log (1 / β) ≤ 2 * 10 ^ 12 * bogolyubovLog α ^ 4 := by
  let L := bogolyubovLog α
  have hL : 1 ≤ L := bogolyubovLog_one_le hα hα1
  have hL0 : 0 ≤ L := by linarith
  have hl := Real.log_le_log (by positivity : 0 < α ^ bogolyubovSampleSize α / 2) hd
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hl
  have ha : Real.log α = -(L - 1) := by
    dsimp [L, bogolyubovLog]
    rw [one_div, Real.log_inv]
    ring
  have hb : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
  have hn := (bogolyubov_parameters_polynomial hα hα1).2.2.2
  have hp : (bogolyubovSampleSize α : ℝ) * (L - 1) ≤ 10 ^ 12 * L ^ 4 := by
    calc
      _ ≤ (10 ^ 12 * L ^ 3) * L := mul_le_mul hn (by linarith)
        (by linarith) (by positivity)
      _ = _ := by ring
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [ha] at hl
  rw [hb]
  nlinarith

/-- The quantitative Bohr containment obtained from the positive witness. -/
theorem bogolyubov_bohr_containment {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : A.Nonempty) :
    let α := (A.card : ℝ) / q
    ∃ S : Finset (ZMod q), (S.card : ℝ) ≤ 10 ^ 14 * bogolyubovLog α ^ 4 ∧
      bogolyubovBohrSet S (bogolyubovRadius α S.card) ⊆ 2 • A - 2 • A := by
  dsimp only
  let α : ℝ := (A.card : ℝ) / q
  let F : ZMod q → ℂ := fun x => (bogolyubovBaseFunction A x : ℂ)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    apply (div_le_one hq).mpr
    exact_mod_cast (show A.card ≤ q by simpa only [ZMod.card] using Finset.card_le_univ A)
  obtain ⟨X, S, hX, hd, hcard, hclose, hflat⟩ := bogolyubov_smoothing_structure A hA
  refine ⟨S, ?_, ?_⟩
  · have hβ : (0 : ℝ) < (X.card : ℝ) / q := by positivity
    have hlog := bogolyubov_log_density_bound hα hα1 hβ hd
    rw [one_div_div] at hlog
    nlinarith [pow_nonneg (le_trans (by norm_num) (bogolyubovLog_one_le hα hα1)) 4]
  · intro u hu
    let F' := bogolyubovSmooth X (bogolyubovIterations α) F
    have hc0 : ‖F' 0 - F 0‖ ≤ 1 / 100 := hclose 0
    have hcu : ‖F u - F' u‖ ≤ 1 / 100 := by rw [norm_sub_rev]; exact hclose u
    have hfu : ‖F' u - F' 0‖ ≤ 1 / 50 := hflat u hu
    have hh : ‖F u - F 0‖ ≤ 1 / 25 := by
      have he : F u - F 0 = (F u - F' u) + (F' u - F' 0) + (F' 0 - F 0) := by abel
      rw [he]
      have h1 := norm_add_le ((F u - F' u) + (F' u - F' 0)) (F' 0 - F 0)
      have h2 := norm_add_le (F u - F' u) (F' u - F' 0)
      linarith
    have hreal : |bogolyubovBaseFunction A u - 1| ≤ 1 / 25 := by
      simpa only [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        bogolyubovBaseFunction_zero A hA] using hh
    apply bogolyubovBaseFunction_pos_mem
    have hlow := (abs_le.mp hreal).1
    linarith

/-- The source radius is positive, small, and has a polynomial logarithmic reciprocal. -/
theorem bogolyubov_radius_bounds {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (d : ℕ)
    (hd : (d : ℝ) ≤ 10 ^ 14 * bogolyubovLog α ^ 4) :
    0 < bogolyubovRadius α d ∧ bogolyubovRadius α d < 1 / 2 ∧
      (bogolyubovRadius α d)⁻¹ ≤ 10 ^ 18 * α⁻¹ * bogolyubovLog α ^ 4 := by
  have hL : 1 ≤ bogolyubovLog α := bogolyubovLog_one_le hα hα1
  have hL4 : 1 ≤ bogolyubovLog α ^ 4 := one_le_pow₀ hL
  have hpos : 0 < bogolyubovRadius α d := by unfold bogolyubovRadius; positivity
  refine ⟨hpos, ?_, ?_⟩
  · unfold bogolyubovRadius
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 1000 * (d + 1))).mpr
    nlinarith [Nat.cast_nonneg d (α := ℝ)]
  · have he : (bogolyubovRadius α d)⁻¹ = 1000 * ((d : ℝ) + 1) * α⁻¹ := by
      simp only [bogolyubovRadius, div_eq_mul_inv, mul_inv_rev, inv_inv]
    rw [he, mul_assoc (10 ^ 18), mul_comm α⁻¹, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hα.le)
    nlinarith

/-- The logarithm of the inverse radius costs only one more logarithmic factor. -/
theorem bogolyubov_radius_log_bound {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (d : ℕ)
    (hd : (d : ℝ) ≤ 10 ^ 14 * bogolyubovLog α ^ 4) :
    Real.log (3 / bogolyubovRadius α d) ≤ 4 * 10 ^ 18 * bogolyubovLog α := by
  let L := bogolyubovLog α
  have hL : 1 ≤ L := bogolyubovLog_one_le hα hα1
  have hL0 : 0 < L := by linarith
  obtain ⟨hρ, _, hinv⟩ := bogolyubov_radius_bounds hα hα1 d hd
  have hb : 3 / bogolyubovRadius α d ≤ 3 * 10 ^ 18 * α⁻¹ * L ^ 4 := by
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 3)]
  have hh := Real.log_le_log (by positivity : 0 < 3 / bogolyubovRadius α d) hb
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv] at hh
  have ha : -Real.log α = L - 1 := by
    dsimp [L, bogolyubovLog]
    rw [one_div, Real.log_inv]
    ring
  have hc : Real.log (3 * 10 ^ 18) ≤ 3 * 10 ^ 18 := Real.log_le_self (by positivity)
  have hlogL : Real.log L ≤ L := Real.log_le_self hL0.le
  rw [ha] at hh
  change Real.log (3 / bogolyubovRadius α d) ≤ 4 * 10 ^ 18 * L
  norm_num at hh hc ⊢
  nlinarith

end Auto

open Finset Function
open scoped Pointwise
noncomputable section

/- The order-eight integer embedding and the extension to double
differences use Gabriel Dahia's Apache-2.0 proofs in ChangFreimanRuzsa,
Int.lean and GAP/FreimanHom.lean, revision dfa8b875201637ab9718569c180468a8fabf9eae. -/
private lemma abs_le_sup_natAbs {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) : |x| ≤ X.sup Int.natAbs := by
  rw [Int.abs_eq_natAbs]
  exact mod_cast le_sup hx

private lemma abs_sum_le_card_nsmul {X : Finset ℤ} {s : Multiset ℤ} (hs : ∀ x ∈ s, x ∈ X) :
    |s.sum| ≤ Multiset.card s • ((X.sup Int.natAbs : ℕ) : ℤ) := by
  refine Multiset.abs_sum_le_sum_abs.trans ?_
  simpa using (s.map abs).sum_le_card_nsmul _
    (by simpa using fun x hx ↦ abs_le_sup_natAbs (hs x hx))

private lemma intCast_inj_of_abs_sub_lt {q : ℕ} {a b : ℤ} (h : |b - a| < q) :
    (a : ZMod q) = b ↔ a = b :=
  ⟨fun hab ↦ (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 hab) h)).symm, fun hab ↦ by rw [hab]⟩

/-- Reduction modulo `q` is a Freiman isomorphism of order `8` on a set of integers of absolute
value less than `q / 16`. -/
private lemma isAddFreimanIso_intCast {q : ℕ} {X : Finset ℤ} (hq : 16 * X.sup Int.natAbs < q) :
    IsAddFreimanIso 8 (X : Set ℤ) (X.image (Int.cast : ℤ → ZMod q) : Set (ZMod q)) Int.cast where
  bijOn := by
    rw [coe_image]
    refine Set.InjOn.bijOn_image ?_
    intro x hx y hy h
    refine (intCast_inj_of_abs_sub_lt ?_).1 h
    linarith [abs_sub y x, abs_le_sup_natAbs hx, abs_le_sup_natAbs hy,
      (by exact_mod_cast hq : 16 * ((X.sup Int.natAbs : ℕ) : ℤ) < q), abs_nonneg x]
  map_sum_eq_map_sum s t hs ht hs' ht' := by
    rw [← Int.cast_multiset_sum, ← Int.cast_multiset_sum]
    refine intCast_inj_of_abs_sub_lt ?_
    linarith [abs_sub t.sum s.sum, (by exact_mod_cast hq : 16 * ((X.sup Int.natAbs : ℕ) : ℤ) < q),
      (by simpa [hs'] using abs_sum_le_card_nsmul (X := X) fun x hx ↦ mem_coe.1 (hs hx) :
        |s.sum| ≤ 8 * X.sup Int.natAbs),
      (by simpa [ht'] using abs_sum_le_card_nsmul (X := X) fun x hx ↦ mem_coe.1 (ht hx) :
        |t.sum| ≤ 8 * X.sup Int.natAbs)]


section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-- The map induced on `B + B - (B + B)` by a map `ψ` defined on `B`. It sends `a + b - c - d` to
`ψ a + ψ b - ψ c - ψ d` for a chosen representation. -/
private def signedTransport (B : Finset H) (ψ : H → G) : H → G :=
  (fun (a, b, c, d) ↦ ψ a + ψ b - ψ c - ψ d) ∘
    invFunOn (fun (a, b, c, d) ↦ a + b - c - d)
      ((B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H))

omit [DecidableEq G] in
private lemma signedTransport_spec {B : Finset H} (ψ : H → G) {z : H}
    (hz : z ∈ (B + B) - (B + B)) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      z = a + b - c - d ∧ signedTransport B ψ z = ψ a + ψ b - ψ c - ψ d := by
  have hB : z ∈ (fun (a, b, c, d) ↦ a + b - c - d) ''
      ((B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H)) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.1 hv
    exact ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, sub_sub _ _ _⟩
  obtain ⟨ha, hb, hc, hd⟩ := invFunOn_mem hB
  exact ⟨_, ha, _, hb, _, hc, _, hd, (invFunOn_eq hB).symm, rfl⟩

private lemma signedTransport_mem {A : Finset G} {B : Finset H} {ψ : H → G}
    (hψ : Set.MapsTo ψ B A) {z : H} (hz : z ∈ (B + B) - (B + B)) :
    signedTransport B ψ z ∈ (A + A) - (A + A) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, -, hz⟩ := signedTransport_spec ψ hz
  rw [hz, sub_sub]
  exact sub_mem_sub (add_mem_add (hψ ha) (hψ hb)) (add_mem_add (hψ hc) (hψ hd))

omit [DecidableEq G] in
/-- If `ψ` is a Freiman `8`-isomorphism on `B`, then the induced map on a subset `S` of
`B + B - (B + B)` is a Freiman `2`-isomorphism: a relation `z₁ + z₂ = z₃ + z₄` has eight terms of
`B` on each side. -/
private lemma isAddFreimanIso_signedTransport {A : Finset G} {B : Finset H} {ψ : H → G}
    (hψ : IsAddFreimanIso 8 (B : Set H) (A : Set G) ψ) {S : Set H}
    (hS : S ⊆ (((B + B) - (B + B) : Finset H) : Set H)) :
    IsAddFreimanIso 2 S (signedTransport B ψ '' S) (signedTransport B ψ) := by
  have h : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ z₃ ∈ S, ∀ z₄ ∈ S,
      signedTransport B ψ z₁ + signedTransport B ψ z₂ =
        signedTransport B ψ z₃ + signedTransport B ψ z₄ ↔ z₁ + z₂ = z₃ + z₄ := by
    intro z₁ h₁ z₂ h₂ z₃ h₃ z₄ h₄
    obtain ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, d₁, hd₁, rfl, hg₁⟩ := signedTransport_spec ψ (hS h₁)
    obtain ⟨a₂, ha₂, b₂, hb₂, c₂, hc₂, d₂, hd₂, rfl, hg₂⟩ := signedTransport_spec ψ (hS h₂)
    obtain ⟨a₃, ha₃, b₃, hb₃, c₃, hc₃, d₃, hd₃, rfl, hg₃⟩ := signedTransport_spec ψ (hS h₃)
    obtain ⟨a₄, ha₄, b₄, hb₄, c₄, hc₄, d₄, hd₄, rfl, hg₄⟩ := signedTransport_spec ψ (hS h₄)
    have h := hψ.map_sum_eq_map_sum
      (s := a₁ ::ₘ b₁ ::ₘ a₂ ::ₘ b₂ ::ₘ c₃ ::ₘ d₃ ::ₘ c₄ ::ₘ {d₄})
      (t := a₃ ::ₘ b₃ ::ₘ a₄ ::ₘ b₄ ::ₘ c₁ ::ₘ d₁ ::ₘ c₂ ::ₘ {d₂})
      (by simp [*]) (by simp [*]) (by simp) (by simp)
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, ← sub_eq_zero (b := _ + _)] at h
    rw [hg₁, hg₂, hg₃, hg₄, ← sub_eq_zero, ← sub_eq_zero (a := _ + _)]
    convert h using 2 <;> abel
  refine isAddFreimanIso_two.2 ⟨Set.InjOn.bijOn_image ?_, h⟩
  intro x hx y hy hxy
  exact add_right_cancel ((h x hx y hy y hy y hy).1 (by rw [hxy]))

end

/-- An order-eight prime model of density at least 1/(16 K^16) for a set of
integers with difference ratio K. The model prime is larger than the initial set. -/
theorem integer_prime_model (B : Finset ℤ) (hB : B.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hd : ((B-B).card : ℝ) ≤ K*B.card) : ∃ (p : ℕ) (B₀ : Finset ℤ) (A : Finset (ZMod p)) (φ : ℤ → ZMod p),
    p.Prime ∧ B.card < p ∧ (p : ℝ) ≤ 2*K^16*B.card ∧ B₀ ⊆ B ∧ B.card ≤ 8*A.card ∧
    IsAddFreimanIso 8 (B₀ : Set ℤ) (A : Set (ZMod p)) φ := by
  classical
  obtain ⟨q,hq,hqprime⟩ := Nat.exists_infinite_primes (16*B.sup Int.natAbs+1)
  let X := B.image (Int.cast : ℤ → ZMod q)
  have hcast := isAddFreimanIso_intCast (X := B) (q := q) (by omega)
  have hcard : X.card=B.card := card_image_of_injOn hcast.bijOn.injOn
  have hX : X.Nonempty := hB.image _
  have hdiff : ((X-X).card : ℝ) ≤ K*X.card := by
    have he : X-X ⊆ (B-B).image (Int.cast : ℤ → ZMod q) := by
      intro y hy
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hy
      change a ∈ B.image (Int.cast : ℤ → ZMod q) at ha
      change b ∈ B.image (Int.cast : ℤ → ZMod q) at hb
      obtain ⟨u,hu,hua⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,hvb⟩ := Finset.mem_image.mp hb
      rw [←hua,←hvb]
      exact mem_image.mpr ⟨u-v,sub_mem_sub hu hv,Int.cast_sub ..⟩
    rw [hcard]
    exact (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans hd
  let M := max B.card (8 • X-8 • X).card
  have hM : 0 < M := hB.card_pos.trans_le (le_max_left ..)
  obtain ⟨p,hp,hp₁,hp₂⟩ := Nat.bertrand M hM.ne'
  have hu : (M : ℝ) ≤ K^16*B.card := by
    dsimp [M]; rw [Nat.cast_max]; apply max_le
    · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hK)
    · have h := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X 8 8)
      push_cast at h
      apply h.trans
      rw [←hcard]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr hX.card_pos)).mpr hdiff) 16
  obtain ⟨X₁,hX₁,hs,f,hf⟩ := ChangFreimanRuzsa.exists_subset_card_le_mul_card_isAddFreimanIso
    (s := 8) (m := p) hqprime (by decide) hX ((le_max_right ..).trans hp₁.le)
  obtain ⟨B₀,hB₀,hB₁⟩ := subset_image_iff.mp hX₁
  let φ : ℤ → ZMod q := Int.cast
  have hinj := hcast.bijOn.injOn.mono (coe_subset.mpr hB₀)
  have hiso : IsAddFreimanIso 8 (B₀ : Set ℤ) (X₁ : Set (ZMod q)) φ := by
    apply hcast.subset (coe_subset.mpr hB₀)
    rw [←hB₁,coe_image]; exact hinj.bijOn_image
  refine ⟨p,B₀,X₁.image f,f ∘ φ,hp,(le_max_left ..).trans_lt hp₁,?_,hB₀,?_,hf.comp hiso⟩
  · have h : (p : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast hp₂
    nlinarith only [h,hu]
  · rwa [card_image_of_injOn hf.bijOn.injOn,←hcard]

/-- A sufficiently large prime model contains a progression through zero
in its double difference set, with the explicit Bohr size test. -/
theorem dense_progression {p T : ℕ} [NeZero p] (A : Finset (ZMod p)) (hA : A.Nonempty) (hT : 1 ≤ T)
    (hsize : ∀ d : ℕ, (d : ℝ) ≤ 10^14 * (Auto.bogolyubovLog ((A.card : ℝ)/p))^4 →
      1 < (Auto.bogolyubovRadius ((A.card : ℝ)/p) d/(3*T))^d*(p : ℝ)) :
    ∃ v : ZMod p, v ≠ 0 ∧ ∀ j : ℕ, j ≤ T → j • v ∈ 2 • A - 2 • A := by
  classical
  let α := (A.card : ℝ)/p
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have ha : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) hp
  have ha₁ : α ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast (ZMod.card p ▸ A.card_le_univ))
  obtain ⟨S,hd,hS⟩ := Auto.bogolyubov_bohr_containment A hA
  let ρ := Auto.bogolyubovRadius α S.card
  obtain ⟨hr,hr',_⟩ := Auto.bogolyubov_radius_bounds ha ha₁ S.card hd
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have ht₀ := zero_lt_one.trans_le ht
  have hδ := div_pos hr ht₀
  have hB := Auto.cyclicBohrSet_card_lower S hδ ((div_le_self hr.le ht).trans_lt hr')
  rw [show ρ/(T : ℝ)/3 = ρ/(3*(T : ℝ)) by ring] at hB
  have hc : 1 < (Auto.cyclicBohrSet S (ρ/T)).card := by exact_mod_cast (hsize S.card hd).trans_le hB
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  obtain ⟨v,hv,hv₀⟩ : ∃ v ∈ Auto.cyclicBohrSet S (ρ/T), v ≠ 0 := by
    by_cases he : a=0
    · exact ⟨b,hb,(he ▸ hab).symm⟩
    · exact ⟨a,ha,he⟩
  refine ⟨v,hv₀,?_⟩
  intro j hj
  apply hS; apply (Auto.mem_bogolyubovBohrSet _ _ _).mpr
  intro s hs
  have hs' := (Auto.mem_cyclicBohrSet _ _ _).mp hv s hs
  have he : s*(j • v) = j • (s*v) := (AddMonoidHom.mulLeft s).map_nsmul j v
  rw [he,map_nsmul]
  by_cases hj' : j=0
  · simpa [hj'] using hr
  have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj')
  apply norm_nsmul_le.trans_lt
  apply (mul_lt_mul_of_pos_left hs' hjR).trans_le
  calc
    (j : ℝ)*(ρ/T) ≤ (T : ℝ)*(ρ/T) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
    _ = ρ := by field_simp

/-- Lift a progression in the double difference of an order-eight model
through an ordinary nonzero integer stride. -/
private theorem lift_segment {p T : ℕ} {B : Finset ℤ} {A : Finset (ZMod p)} {φ : ℤ → ZMod p}
    (hφ : IsAddFreimanIso 8 (B : Set ℤ) (A : Set (ZMod p)) φ) (hT : 1 ≤ T) {v : ZMod p}
    (hv : v ≠ 0) (hprog : ∀ j : ℕ, j ≤ T → j • v ∈ 2 • A - 2 • A) :
    ∃ a d : ℤ, d ≠ 0 ∧ ∀ j : ℕ, j ≤ T → a+j • d ∈ 2 • B-2 • B := by
  classical
  let S : Set (ZMod p) := ↑((2 • A-2 • A) : Finset (ZMod p))
  let f := signedTransport A (invFunOn φ (B : Set ℤ))
  have hs : S ⊆ (((A+A)-(A+A) : Finset (ZMod p)) : Set (ZMod p)) := by simp only [S,two_nsmul,Set.Subset.rfl]
  have hf := isAddFreimanIso_signedTransport hφ.invFunOn hs
  have h₀ : (0 : ZMod p) ∈ S := by simpa only [S,mem_coe,zero_nsmul] using hprog 0 (Nat.zero_le _)
  have h₁ : v ∈ S := by simpa only [S,mem_coe,one_nsmul] using hprog 1 hT
  let d := f v-f 0
  have hd : d ≠ 0 := fun he => hv (hf.bijOn.injOn h₁ h₀ (sub_eq_zero.mp he))
  have val (j : ℕ) (hj : j ≤ T) : f (j • v)=f 0+j • d := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' := (Nat.le_succ j).trans hj
      have he : f ((j+1) • v)+f 0=f (j • v)+f v := hf.isAddFreimanHom.add_eq_add
        (hprog _ hj) h₀ (hprog _ hj') h₁ (by rw [succ_nsmul,add_zero])
      calc
        f ((j+1) • v) = f (j • v)+f v-f 0 := by omega
        _ = f 0+(j+1) • d := by rw [ih hj',succ_nsmul]; dsimp only [d]; abel
  refine ⟨f 0,d,hd,?_⟩
  intro j hj
  rw [←val j hj,two_nsmul]
  exact signedTransport_mem hφ.invFunOn.bijOn.mapsTo (hs (hprog j hj))

/-- A finite set of integers with small difference ratio contains a long
progression in its double difference whenever the displayed size test holds. -/
theorem integer_progression (B : Finset ℤ) (hB : B.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hd : ((B-B).card : ℝ) ≤ K*B.card) {T : ℕ} (hT : 1 ≤ T)
    (hsize : ∀ d : ℕ, (d : ℝ) ≤ 10^14*(1+Real.log (16*K^16))^4 →
      (48000*K^16*(d+1)*(T : ℝ))^d < (B.card : ℝ)) :
    ∃ a d : ℤ, d ≠ 0 ∧ ∀ j : ℕ, j ≤ T → a+j • d ∈ 2 • B-2 • B := by
  classical
  obtain ⟨p,B₀,A,φ,hp,hp₁,hp₂,hB₀,hA₀,hφ⟩ := integer_prime_model B hB hK hd
  let _ : Fact p.Prime := ⟨hp⟩
  have hA : A.Nonempty := card_pos.mp (by have := hB.card_pos; omega)
  let α := (A.card : ℝ)/p
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hAR : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hα : 0 < α := div_pos hAR hpR
  have hK₀ := zero_lt_one.trans_le hK
  have hQ : 1/α ≤ 16*K^16 := by
    have hba : (B.card : ℝ) ≤ 8*A.card := by exact_mod_cast hA₀
    rw [show 1/α=(p : ℝ)/A.card by dsimp [α]; field_simp,div_le_iff₀ hAR]
    exact hp₂.trans ((mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ 2*K^16)).trans_eq (by ring))
  have hl : Auto.bogolyubovLog α ≤ 1+Real.log (16*K^16) := by
    unfold Auto.bogolyubovLog; linarith only [Real.log_le_log (one_div_pos.mpr hα) hQ]
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨v,hv,hprog⟩ := dense_progression A hA hT (by
    intro d hd'
    have hα₁ : α ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (ZMod.card p ▸ A.card_le_univ))
    have hlog := Auto.bogolyubovLog_one_le hα hα₁
    have hbig := hsize d (hd'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hlog) hl 4) (by norm_num)))
    let U := 48000*K^16*(d+1)*(T : ℝ)
    let r := Auto.bogolyubovRadius α d/(3*T)
    have hr : 0 < r := by dsimp [r,Auto.bogolyubovRadius]; positivity
    have he : 1/r ≤ U := by
      have hi : 1/r = (1/α)*(3000*(d+1)*(T : ℝ)) := by dsimp [r,Auto.bogolyubovRadius]; field_simp; ring
      rw [hi]; exact (mul_le_mul_of_nonneg_right hQ (by positivity)).trans_eq (by dsimp [U]; ring)
    have hp' : (1/r)^d < (p : ℝ) := (pow_le_pow_left₀ (one_div_pos.mpr hr).le he _).trans_lt (hbig.trans (by exact_mod_cast hp₁))
    rw [one_div,inv_pow,← one_div,div_lt_iff₀ (pow_pos hr d)] at hp'
    simpa only [mul_comm (p : ℝ)] using hp')
  obtain ⟨a,d,hne,h⟩ := lift_segment hφ hT hv hprog
  refine ⟨a,d,hne,fun j hj => ?_⟩
  have hsub : 2 • B₀-2 • B₀ ⊆ 2 • B-2 • B := by gcongr
  exact hsub (h j hj)

end

end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.AdditiveModel

namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy
open Finset Filter
open scoped Pointwise Topology Classical
noncomputable section

private theorem log_scale_top : Tendsto (fun X : ℕ => 1+Real.log X) atTop atTop :=
  tendsto_atTop_mono (f := fun X : ℕ => Real.log X) (fun _ => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem slow_eighth (M : ℝ) (hM : 0 ≤ M) : ∀ᶠ l : ℝ in atTop, M*(1+Real.log l)^8 < (l-1)/2 := by
  let D := M*17^8
  filter_upwards [eventually_ge_atTop (1 : ℝ),Real.tendsto_sqrt_atTop.eventually_ge_atTop (4*D+4)] with l hl hL
  have hx := zero_lt_one.trans_le hl
  have hlog := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ)<1/16)
  have hsmall : 1+Real.log l ≤ 17*l^(1/16 : ℝ) := by linarith only [hlog,Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1/16)]
  have hid : (l^(1/16 : ℝ))^8=Real.sqrt l := by rw [←Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow]; norm_num
  have hz₀ : 0 ≤ 1+Real.log l := by linarith [Real.log_nonneg hl]
  calc
    _ ≤ M*(17*l^(1/16 : ℝ))^8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hsmall _) hM
    _ = D*Real.sqrt l := by rw [mul_pow,hid]; dsimp [D]; ring
    _ < _ := by nlinarith only [mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg l),Real.sq_sqrt hx.le,hL,show 0≤D by dsimp [D]; positivity]

/-- Denominator cutoff for the compact Ramanujan model. -/
def subpowerCutoff (l : ℝ) : ℕ := ⌈Real.exp (l^(9/10:ℝ))⌉₊

private theorem subpower_log_cost (D : ℝ) (hD : 0 ≤ D) : ∀ᶠ l : ℝ in atTop,
    (D*(1+Real.log l)^4)*Real.log (((subpowerCutoff l)^40 : ℕ) : ℝ) < (l-1)/4 := by
  let A := D*101^4*120
  have hA : 0 ≤ A := by dsimp [A]; positivity
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/50)).eventually_ge_atTop (8*A+8)] with l hl hb
  have hl₁ : 1 ≤ l := by linarith
  have hpos := zero_lt_one.trans_le hl₁
  let u := l^(9/10 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hl₁ (by norm_num)
  have he : 1 ≤ Real.exp u := Real.one_le_exp (by linarith only [hu])
  have hR₁ : 1 ≤ (subpowerCutoff l : ℝ) := he.trans (Nat.le_ceil _)
  have hR : (subpowerCutoff l : ℝ) ≤ 2*Real.exp u := by
    have hh := Nat.ceil_lt_add_one (Real.exp_pos u).le; change (⌈Real.exp u⌉₊ : ℝ) ≤ _; linarith
  have hlogR := Real.log_le_log (zero_lt_one.trans_le hR₁) hR
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hlogR
  have hlogT : Real.log (((subpowerCutoff l)^40 : ℕ) : ℝ) ≤ 120*u := by
    rw [Nat.cast_pow,Real.log_pow]; norm_num1; linarith only [hlogR,Real.log_le_self (by norm_num : (0:ℝ)≤2),hu]
  have hlZ := Real.log_le_rpow_div hpos.le (by norm_num : (0:ℝ)<1/100)
  have hZ : 1+Real.log l ≤ 101*l^(1/100:ℝ) := by linarith only [hlZ,Real.one_le_rpow hl₁ (by norm_num : (0 : ℝ)≤1/100)]
  have hZ₀ : 0 ≤ 1+Real.log l := by linarith only [Real.log_nonneg hl₁]
  have hZ4 : (1+Real.log l)^4 ≤ 101^4*l^((1/100:ℝ)*4) := by
    have hh := pow_le_pow_left₀ hZ₀ hZ 4
    rw [mul_pow,←Real.rpow_mul_natCast hpos.le] at hh; norm_num1 at hh ⊢; exact hh
  have hmain : D*(1+Real.log l)^4*Real.log (((subpowerCutoff l)^40 : ℕ) : ℝ) ≤ A*l^(47/50 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hlogT (mul_nonneg hD (pow_nonneg hZ₀ 4))).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ4 hD) (by positivity : 0 ≤ 120*u)).trans_eq
    dsimp [A,u]; rw [show (47/50:ℝ)=(1/100)*4+9/10 by norm_num,Real.rpow_add hpos]; ring
  have heq : l^(3/50:ℝ)*l^(47/50:ℝ)=l := by rw [←Real.rpow_add hpos,show (3/50:ℝ)+47/50=1 by norm_num,Real.rpow_one]
  have hs := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hpos.le (47/50:ℝ))
  rw [heq] at hs
  exact hmain.trans_lt (by nlinarith only [hs,hl,Real.one_le_rpow hl₁ (by norm_num : (0:ℝ)≤47/50)])

set_option maxRecDepth 12000 in
private theorem long_progression_size : ∀ᶠ X : ℕ in atTop,
    let l := 1+Real.log X
    let T := (subpowerCutoff l)^40
    ∀ b : ℕ, Real.sqrt X ≤ l^9*b → ∀ d : ℕ, (d : ℝ) ≤ 10^14*(1+Real.log (16*(l^81)^16))^4 →
      (48000*(l^81)^16*(d+1)*(T : ℝ))^d < (b : ℝ) := by
  let D : ℝ := 10^14*1320^4
  let C : ℝ := 54000+D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ D*C+9 := by positivity
  filter_upwards [log_scale_top.eventually (slow_eighth _ (mul_nonneg (by norm_num : (0:ℝ)≤2) hM)),log_scale_top.eventually (subpower_log_cost D hD),eventually_ge_atTop (1 : ℕ)] with X hslow hextra hX l T b hb d hd
  let z := 1+Real.log l
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx := zero_lt_one.trans_le hx1
  have hl : 1 ≤ l := by dsimp [l]; linarith only [Real.log_nonneg hx1]
  have hl₀ := zero_lt_one.trans_le hl
  have hln := Real.log_nonneg hl
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hz₀ := zero_lt_one.trans_le hz
  have hz4 : 1 ≤ z^4 := one_le_pow₀ hz
  have hz8 : 1 ≤ z^8 := one_le_pow₀ hz
  have hL4 : Real.log l ≤ z^4 := (show Real.log l ≤ z by dsimp [z]; linarith).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hz (show 1 ≤ 4 by decide))
  have hL8 : Real.log l ≤ z^8 := hL4.trans (pow_le_pow_right₀ hz (by decide))
  have hR₁ : 1 ≤ (subpowerCutoff l : ℝ) := (Real.one_le_exp (Real.rpow_nonneg hl₀.le _)).trans (Nat.le_ceil _)
  have hT₁ : 1 ≤ (T : ℝ) := by dsimp [T]; rw [Nat.cast_pow]; exact one_le_pow₀ hR₁
  have hT := zero_lt_one.trans_le hT₁
  have hlogK : Real.log (16*(l^81)^16)=Real.log 16+1296*Real.log l := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]; norm_num; ring
  have hka : 1 ≤ 16*(l^81)^16 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ hl))
  have hdr : (d : ℝ) ≤ D*z^4 := by
    have hh : 1+Real.log (16*(l^81)^16) ≤ 1320*z := by
      dsimp [z]; rw [hlogK]; linarith only [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 16),hln]
    calc
      _ ≤ 10^14*(1+Real.log (16*(l^81)^16))^4 := hd
      _ ≤ 10^14*(1320*z)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [Real.log_nonneg hka]) hh 4) (by norm_num)
      _ = D*z^4 := by dsimp [D]; ring
  let U := 48000*(l^81)^16*(d+1)*(T : ℝ)
  have hU : 0 < U := by dsimp [U]; positivity
  have htlog := Real.log_nonneg hT₁
  have hlogU : Real.log U ≤ C*z^4+Real.log T := by
    have hdlog := Real.log_le_self (by positivity : 0 ≤ (d : ℝ)+1)
    dsimp [U]; rw [Real.log_mul (by positivity) hT.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    dsimp [C]
    nlinarith only [hdlog,hdr,hL4,hz4,Real.log_le_self (by norm_num : (0 : ℝ)≤48000)]
  have hmass : Real.log (l^9*U^d) < Real.log (Real.sqrt X) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_sqrt hx.le]
    apply lt_of_le_of_lt _ (show (D*C+9)*z^8+(D*z^4)*Real.log T < Real.log X/2 by
      change 2*(D*C+9)*z^8 < (l-1)/2 at hslow
      change (D*z^4)*Real.log T < (l-1)/4 at hextra
      dsimp only [l] at hslow hextra; linarith only [hslow,hextra])
    have hh := (mul_le_mul_of_nonneg_left hlogU (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_right hdr (add_nonneg (mul_nonneg hC (pow_nonneg hz₀.le _)) htlog))
    calc
      _ ≤ 9*z^8+(D*z^4)*(C*z^4+Real.log T) := add_le_add (mul_le_mul_of_nonneg_left hL8 (by norm_num : (0 : ℝ) ≤ 9)) hh
      _ = _ := by ring
  have hpos : 0 < l^9*U^d := mul_pos (pow_pos hl₀ 9) (pow_pos hU d)
  have hlt : l^9*U^d < Real.sqrt X := (Real.log_lt_log_iff hpos (Real.sqrt_pos.mpr hx)).mp hmass
  change U^d < (b : ℝ)
  exact lt_of_mul_lt_mul_left (hlt.trans_le hb) (pow_nonneg hl₀.le 9)

private theorem long_exceptional_progression (hgrh : ZerosOnLine) {ε : ℝ} (hε : 0 < ε)  : ∀ᶠ X : ℕ in atTop,
    ∀ S ⊆ regionFinset X, ε*Real.sqrt X ≤ S.card → ∃ (V : Finset ℤ) (a d : ℤ),
      V.Nonempty ∧ (∀ v ∈ V, ∃ n ∈ S, (n : ℤ)=v) ∧ ((V-V).card : ℝ) ≤ (1+Real.log X)^81*V.card ∧
      d ≠ 0 ∧ ∀ j : ℕ, j ≤ (subpowerCutoff (1+Real.log X))^40 → a+j • d ∈ 2 • V-2 • V := by
  obtain ⟨C,hC,hstruct⟩ := small_difference_subset hgrh hε
  filter_upwards [hstruct,long_progression_size,log_scale_top.eventually_ge_atTop (max 1 (max C (C/ε))),eventually_ge_atTop (1 : ℕ)] with X hX hs hl h1 S hS hbig
  let l := 1+Real.log X
  have hℓ : 1 ≤ l := (le_max_left ..).trans hl
  have hl₀ := zero_lt_one.trans_le hℓ
  have hc : C ≤ l := (le_max_left ..).trans ((le_max_right ..).trans hl)
  have hce : C/ε ≤ l := (le_max_right ..).trans ((le_max_right ..).trans hl)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨V,hV,hcount,hdiff⟩ := hX S hS hbig
  have hmass : Real.sqrt X ≤ l^9*V.card := by
    apply le_of_mul_le_mul_left (a := ε) _ hε
    apply (hbig.trans hcount).trans
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hce) (pow_nonneg hl₀.le 8)) (Nat.cast_nonneg V.card)
    convert he using 1; ring
  have hV₀ : V.Nonempty := by
    apply Finset.card_pos.mp; by_contra! hz; have he : (V.card : ℝ)=0 := by exact_mod_cast (by omega : V.card=0)
    rw [he,mul_zero] at hmass; exact (Real.sqrt_pos.mpr hx).not_ge hmass
  have hK : ((V-V).card : ℝ) ≤ l^81*V.card := hdiff.trans (by
    change C*l^80*V.card ≤ _
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hl₀.le 80)) (Nat.cast_nonneg V.card) using 1; ring)
  have hR : 1 ≤ subpowerCutoff l := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hT : 1 ≤ (subpowerCutoff l)^40 := one_le_pow₀ hR
  obtain ⟨a,d,hd,hp⟩ := AdditiveModel.integer_progression V hV₀ (one_le_pow₀ hℓ) hK hT (hs V.card hmass)
  exact ⟨V,a,d,hV₀,hV,hK,hd,hp⟩

private theorem polylog_le_long (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    let l := 1+Real.log X
    ⌈l^A⌉₊ ≤ (subpowerCutoff l)^40 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<9/10)).bound (by positivity : 0 < 1/((A : ℝ)+1))
  filter_upwards [log_scale_top.eventually h,log_scale_top.eventually_ge_atTop 1] with X hx hl l
  change ‖Real.log l‖ ≤ 1/((A : ℝ)+1)*‖l^(9/10:ℝ)‖ at hx
  change 1 ≤ l at hl
  have hl₀ := zero_lt_one.trans_le hl
  rw [Real.norm_of_nonneg (Real.log_nonneg hl),Real.norm_of_nonneg (Real.rpow_nonneg hl₀.le _)] at hx
  have hlA : Real.log (l^A) ≤ l^(9/10:ℝ) := by
    rw [Real.log_pow]; have hh := (le_div_iff₀ (by positivity : 0 < (A : ℝ)+1)).mp (show Real.log l ≤ l^(9/10:ℝ)/((A : ℝ)+1) by simpa [div_eq_mul_inv,mul_comm] using hx)
    nlinarith only [hh,Real.log_nonneg hl]
  have hR : 1 ≤ subpowerCutoff l := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  apply (Nat.ceil_le_ceil ((Real.log_le_iff_le_exp (pow_pos hl₀ _)).mp hlA)).trans
  change subpowerCutoff l ≤ (subpowerCutoff l)^40
  simpa only [pow_one] using (Nat.pow_le_pow_right hR (by decide : 1 ≤ 40))

/-- A square-root-sized dyadic exceptional set produces a genuine integer
progression of every prescribed polylogarithmic length in a double difference. -/
theorem exceptional_progression (hgrh : ZerosOnLine) {ε : ℝ} (hε : 0 < ε) (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ S ⊆ regionFinset X, ε*Real.sqrt X ≤ S.card → ∃ (V : Finset ℤ) (a d : ℤ),
      V.Nonempty ∧ (∀ v ∈ V, ∃ n ∈ S, (n : ℤ)=v) ∧ ((V-V).card : ℝ) ≤ (1+Real.log X)^81*V.card ∧
      d ≠ 0 ∧ ∀ j : ℕ, j ≤ ⌈(1+Real.log X)^A⌉₊ → a+j • d ∈ 2 • V-2 • V := by
  filter_upwards [long_exceptional_progression hgrh hε,polylog_le_long A] with X hX hlen S hS hbig
  obtain ⟨V,a,d,hV,hVS,hK,hd,hj⟩ := hX S hS hbig
  exact ⟨V,a,d,hV,hVS,hK,hd,fun j h => hj j (h.trans hlen)⟩

/-- Indices in a signed integer progression whose totals are members of S. -/
def progressionHits (S : Finset ℕ) (t d : ℤ) (T : ℕ) :=
  (range T).filter fun j => ∃ n ∈ S, (n : ℤ)=t+j • d

private theorem translate_with_many (S : Finset ℕ) {V : Finset ℤ} (hV : V.Nonempty)
    (hVS : ∀ v ∈ V, ∃ n ∈ S, (n : ℤ)=v) {K : ℝ} (hK : 0 < K) (hd : ((V-V).card : ℝ) ≤ K*V.card)
    {a d : ℤ} {T : ℕ} (hprog : ∀ j : ℕ, j < T → a+j • d ∈ 2 • V-2 • V) :
    ∃ t : ℤ, (T : ℝ) ≤ K^5*(progressionHits S t d T).card := by
  classical
  let D := 3 • V - 2 • V
  let W := V ×ˢ range T
  let f (u : ℤ × ℕ) := u.1-(a+u.2 • d)
  have hV₀ : 0 < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hD : (D.card : ℝ) ≤ K^5*V.card := by
    have hh := (NNRat.cast_le (K:=ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hV V 3 2)
    push_cast at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hV₀).mpr hd) 5) hV₀.le)
  have hmaps (u : ℤ × ℕ) (hu : u ∈ W) : f u ∈ D := by
    obtain ⟨hx,hj⟩ := mem_product.mp hu
    obtain ⟨c,hc,e,he,hce⟩ := Finset.mem_sub.mp (hprog u.2 (mem_range.mp hj))
    change u.1-(a+u.2 • d) ∈ 3 • V-2 • V
    rw [←hce,show u.1-(c-e)=(e+u.1)-c by abel]
    apply sub_mem_sub _ hc
    rw [show (3 : ℕ)=2+1 by decide,succ_nsmul]; exact add_mem_add he hx
  have hw : D.card • ((T : ℝ)/K^5) ≤ (W.card : ℝ) := by
    dsimp only [W]; rw [nsmul_eq_mul,card_product,card_range,Nat.cast_mul]
    calc
      _ ≤ (K^5*V.card)*(T/K^5) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by field_simp
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps (Finset.Nonempty.sub hV.nsmul hV.nsmul) hw
  have hcount : (W.filter (fun u => f u=y)).card ≤ (progressionHits S (y+a) d T).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨w,j⟩ hu
      obtain ⟨hw,hf⟩ := mem_filter.mp hu
      obtain ⟨hw,hj⟩ := mem_product.mp hw
      obtain ⟨n,hn,he⟩ := hVS w hw
      apply mem_filter.mpr; refine ⟨hj,n,hn,?_⟩
      change w-(a+j • d)=y at hf
      change (n : ℤ)=(y+a)+j • d
      rw [he]; omega
    · rintro ⟨w,j⟩ hu ⟨w',j'⟩ hu' hj
      change j=j' at hj; subst j'
      have h := (mem_filter.mp hu).2.trans (mem_filter.mp hu').2.symm
      change w-(a+j • d)=w'-(a+j • d) at h
      exact Prod.ext (by omega) rfl
  refine ⟨y+a,?_⟩
  exact (div_le_iff₀' (pow_pos hK 5)).mp (hy.trans (Nat.cast_le.mpr hcount))

/-- A square-root population of actual exceptions occupies a fraction at least
(1+log X)^(-405) in a progression of subpower length. -/
theorem long_concentration (hgrh : ZerosOnLine) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    ∀ S ⊆ regionFinset X, ε*Real.sqrt X ≤ S.card → ∃ t d : ℤ, d ≠ 0 ∧
      let l := 1+Real.log X
      let T := (subpowerCutoff l)^40
      (T : ℝ) ≤ l^405*(progressionHits S t d T).card := by
  filter_upwards [long_exceptional_progression hgrh hε,log_scale_top.eventually_ge_atTop 1] with X hp hl S hS hbig
  obtain ⟨V,a,d,hV,hVS,hdiff,hd,h⟩ := hp S hS hbig
  obtain ⟨t,ht⟩ := translate_with_many S hV hVS (pow_pos (zero_lt_one.trans_le hl) _) hdiff (fun j hj => h j hj.le)
  exact ⟨t,d,hd,by simpa only [←pow_mul] using ht⟩

set_option maxRecDepth 12000 in
/-- A uniform strict upper bound for the subpower progression count implies the frozen target. -/
theorem target_of_long_counts (hgrh : ZerosOnLine)
    (hlocal : ∀ᶠ X : ℕ in atTop, ∀ t d : ℤ, d ≠ 0 →
      let l := 1+Real.log X
      let T := (subpowerCutoff l)^40
      l^405*(progressionHits (regionFinset X) t d T).card < (T : ℝ)) : Target := by
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [long_concentration hgrh hε,hlocal] with X hX hbound
  rw [region_count]
  by_contra! hfail
  obtain ⟨t,d,hd,hpop⟩ := hX (regionFinset X) Subset.rfl hfail.le
  exact (hbound t d hd).not_ge hpop

/-- If the square-root target fails, then for any fixed A the exceptions
occupy at least T/(1+log X)^405 positions on a genuine T-term progression,
where T is the ceiling of (1+log X)^A. -/
theorem progression_concentration (hgrh : ZerosOnLine) {ε : ℝ} (hε : 0 < ε) (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ S ⊆ regionFinset X, ε*Real.sqrt X ≤ S.card → ∃ t d : ℤ, d ≠ 0 ∧
      let l := 1+Real.log X
      let T := ⌈l^A⌉₊
      (T : ℝ) ≤ l^405*(progressionHits S t d T).card := by
  filter_upwards [exceptional_progression hgrh hε A,log_scale_top.eventually_ge_atTop 1] with X hp hl S hS hbig
  obtain ⟨V,a,d,hV,hVS,hdiff,hd,h⟩ := hp S hS hbig
  obtain ⟨t,ht⟩ := translate_with_many S hV hVS (pow_pos (zero_lt_one.trans_le hl) _) hdiff (fun j hj => h j hj.le)
  exact ⟨t,d,hd,by simpa only [←pow_mul] using ht⟩

set_option maxRecDepth 12000 in
/-- Uniformly excluding this density on polylogarithmic progressions at a
single length exponent suffices for the frozen dyadic statement. -/
theorem target_of_progression_counts (hgrh : ZerosOnLine) (A : ℕ)
    (hlocal : ∀ᶠ X : ℕ in atTop, ∀ t d : ℤ, d ≠ 0 →
      let l := 1+Real.log X
      let T := ⌈l^A⌉₊
      l^405*(progressionHits (regionFinset X) t d T).card < (T : ℝ)) : Target := by
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ((region X).ncard : ℝ) ≤ ε*Real.sqrt X
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [progression_concentration hgrh hε A,hlocal] with X hX hbound
  rw [region_count]
  by_contra! hfail
  obtain ⟨t,d,hd,hpop⟩ := hX (regionFinset X) Subset.rfl hfail.le
  exact (hbound t d hd).not_ge hpop

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy

namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
open MeasureTheory Set Filter Real
noncomputable section

private theorem bounded_interval {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := B)).mono_fun' hm.aestronglyMeasurable (ae_of_all _ hb)

/-- Averaging over a common right endpoint transfers a dyadic multiplicative
second moment to a fixed additive interval. The constants are independent of
both lengths and of the bounded measurable discrepancy. -/
private theorem fixed_from_relative {H : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry H))
    (hpos : ∀ y z, 0 ≤ H y z) {B : ℝ} (hB : ∀ y z, H y z ≤ B)
    (htri : ∀ y z w, H y z ≤ 2*(H y w+H z w)) {X s M : ℝ} (hx : 0 < X) (hs : 0 < s) (hsx : s ≤ X) (hM : 0 ≤ M)
    (hr : ∀ δ ∈ Icc (s/(3*X)) (3*s/X), (∫ y in X..4*X, H y (y*(1+δ))) ≤ M) :
    (∫ y in X..2*X, H y (y+s)) ≤ 36*M := by
  let lo := s/(3*X)
  let hi := 3*s/X
  let D (y : ℝ) := ∫ δ in lo..hi, H y (y*(1+δ))
  have hlo : lo ≤ hi := by dsimp [lo,hi]; apply (div_le_div_iff₀ (by positivity) hx).mpr; nlinarith only [mul_pos hs hx]
  have hhi : hi-lo ≤ 3*s/X := by dsimp [lo,hi]; linarith only [show 0 ≤ s/(3*X) by positivity]
  have hnorm (y z : ℝ) : ‖H y z‖ ≤ B := by rw [Real.norm_eq_abs,abs_of_nonneg (hpos y z)]; exact hB _ _
  have ih (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (a b : ℝ) : IntervalIntegrable (fun u => H (f u) (g u)) volume a b :=
    bounded_interval (hm.comp (hf.prodMk hg)) (fun u => hnorm _ _) _ _
  have hdp (y : ℝ) : 0 ≤ D y := intervalIntegral.integral_nonneg_of_forall hlo (fun _ => hpos _ _)
  have hdb (y : ℝ) : ‖D y‖ ≤ (hi-lo)*B := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hdp y)]
    apply (intervalIntegral.integral_mono_on hlo (ih _ _ measurable_const (by fun_prop) _ _) intervalIntegrable_const (fun _ _ => hB _ _)).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul]
  have hprod : Measurable (Function.uncurry (fun y δ : ℝ => H y (y*(1+δ)))) :=
    hm.comp (measurable_fst.prodMk (measurable_fst.mul (measurable_const.add measurable_snd)))
  have hdm : Measurable D := by
    dsimp only [D]; simp only [intervalIntegral.integral_of_le hlo]
    exact (hprod.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc lo hi))).measurable
  have iD (a b : ℝ) := bounded_interval hdm hdb a b
  have stretch {y u₁ u₂ : ℝ} (hy : X ≤ y) (hy' : y ≤ 3*X) (ha : s ≤ u₁) (hab : u₁ ≤ u₂) (hb : u₂ ≤ 3*s) :
      (∫ u in u₁..u₂, H y (y+u)) ≤ 3*X*D y := by
    have hy₀ := hx.trans_le hy
    have h₁ : lo ≤ u₁/y := (div_le_div_iff₀ (by positivity : 0 < 3*X) hy₀).mpr ((mul_le_mul_of_nonneg_left hy' hs.le).trans (mul_le_mul_of_nonneg_right ha (by positivity)))
    have h₂ : u₂/y ≤ hi := (div_le_div_iff₀ hy₀ hx).mpr ((mul_le_mul_of_nonneg_right hb hx.le).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
    have hint : (∫ δ in u₁/y..u₂/y, H y (y*(1+δ))) = y⁻¹*(∫ u in u₁..u₂, H y (y+u)) := by
      simp_rw [show ∀ δ : ℝ, y*(1+δ)=y+y*δ by intro; ring]
      rw [intervalIntegral.integral_comp_mul_left (fun u => H y (y+u)) hy₀.ne',smul_eq_mul,
        show y*(u₁/y)=u₁ by field_simp,show y*(u₂/y)=u₂ by field_simp]
    have hsub := intervalIntegral.integral_mono_interval h₁ (div_le_div_of_nonneg_right hab hy₀.le) h₂
      (ae_of_all _ (fun δ => hpos y (y*(1+δ)))) (ih _ _ measurable_const (by fun_prop) _ _)
    calc
      _ = y*(∫ δ in u₁/y..u₂/y, H y (y*(1+δ))) := by rw [hint]; field_simp
      _ ≤ y*D y := mul_le_mul_of_nonneg_left hsub hy₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hy' (hdp _)
  have point (y : ℝ) (hy : y ∈ Icc X (2*X)) : s*H y (y+s) ≤ 6*X*(D y+D (y+s)) := by
    have he : (∫ u in s..2*s, H (y+s) (y+s+u)) = ∫ u in 2*s..3*s, H (y+s) (y+u) := by
      simp_rw [add_assoc y s]
      rw [intervalIntegral.integral_comp_add_left (fun u => H (y+s) (y+u)) s,show s+s=2*s by ring,show s+2*s=3*s by ring]
    have h₁ := stretch hy.1 (by linarith [hy.2]) (le_of_lt (by linarith : s < 2*s)) (by linarith : 2*s ≤ 3*s) le_rfl
    have h₂ := stretch (by linarith [hy.1] : X ≤ y+s) (by linarith [hy.2]) le_rfl (by linarith : s ≤ 2*s) (by linarith)
    rw [he] at h₂
    have hcomp := intervalIntegral.integral_mono_on (by linarith : 2*s ≤ 3*s)
      (f := fun _ => H y (y+s)) intervalIntegrable_const
      (((ih _ _ measurable_const (by fun_prop) _ _).add (ih _ _ measurable_const (by fun_prop) _ _)).const_mul 2)
      (fun u _ => htri y (y+s) (y+u))
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ih _ _ measurable_const (by fun_prop) _ _) (ih _ _ measurable_const (by fun_prop) _ _)] at hcomp
    linarith only [hcomp,h₁,h₂]
  have hrect : Integrable (Function.uncurry (fun y δ : ℝ => H y (y*(1+δ))))
      ((volume.restrict (Ioc X (4*X))).prod (volume.restrict (Ioc lo hi))) := by
    rw [Measure.prod_restrict]
    apply (integrableOn_const (C := B) (by rw [Measure.prod_prod,volume_Ioc,volume_Ioc]; finiteness)).mono' hprod.aestronglyMeasurable
    exact ae_of_all _ (fun u => hnorm u.1 _)
  have htotal : (∫ y in X..4*X, D y) ≤ (hi-lo)*M := by
    have swap : (∫ y in X..4*X, D y) = ∫ δ in lo..hi, ∫ y in X..4*X, H y (y*(1+δ)) := by
      dsimp only [D]; simp only [intervalIntegral.integral_of_le hlo,intervalIntegral.integral_of_le (by linarith : X ≤ 4*X)]
      exact integral_integral_swap hrect
    rw [swap]
    apply (intervalIntegral.integral_mono_on hlo ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).mpr ?_) intervalIntegrable_const hr).trans_eq
    · rw [intervalIntegral.integral_const,smul_eq_mul]
    · simp only [intervalIntegral.integral_of_le (by linarith : X ≤ 4*X)]
      exact hrect.integral_prod_right
  have iDs (a b : ℝ) := bounded_interval (hdm.comp (measurable_id.add_const s)) (fun y : ℝ => hdb (y+s)) a b
  have hsub {u v : ℝ} (hu : X ≤ u) (huv : u ≤ v) (hv : v ≤ 4*X) := intervalIntegral.integral_mono_interval hu huv hv (ae_of_all _ hdp) (iD X (4*X))
  have hineq := intervalIntegral.integral_mono_on (by linarith : X ≤ 2*X) ((ih _ _ measurable_id (by fun_prop) _ _).const_mul s)
    (((iD _ _).add (iDs _ _)).const_mul (6*X)) point
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (iD _ _) (iDs _ _)] at hineq
  simp only [Function.comp_apply,id_eq] at hineq
  rw [intervalIntegral.integral_comp_add_right D s] at hineq
  have hd' := mul_le_mul_of_nonneg_right hhi hM
  have hu := (hsub le_rfl (by linarith : X ≤ 2*X) (by linarith)).trans (htotal.trans hd')
  have hv := (hsub (by linarith : X ≤ X+s) (by linarith : X+s ≤ 2*X+s) (by linarith)).trans (htotal.trans hd')
  apply le_of_mul_le_mul_left (a := s) _ hs
  calc
    _ ≤ _ := hineq
    _ ≤ 6*X*((3*s/X)*M+(3*s/X)*M) := mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity)
    _ = _ := by field_simp; ring

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
open Finset Set Filter MeasureTheory Real
open scoped Topology Classical
noncomputable section

/-- Mangoldt mass strictly below the real endpoint in one reduced class. -/
def classPsi {q : ℕ} (a : (ZMod q)ˣ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ZMod q)=a), ArithmeticFunction.vonMangoldt n

private theorem classPsi_nonneg {q : ℕ} (a : (ZMod q)ˣ) (y : ℝ) : 0 ≤ classPsi a y :=
  sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem classPsi_mono {q : ℕ} (a : (ZMod q)ˣ) : Monotone (classPsi a) := by
  intro y z hyz
  apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.ceil_mono hyz)))
  exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- The fixed-interval sum of squared discrepancies over all reduced classes. -/
def classVariance (q : ℕ) [NeZero q] (y z : ℝ) : ℝ :=
  ∑ a : (ZMod q)ˣ, (classPsi a z-classPsi a y-(z-y)/(q.totient : ℝ))^2

private theorem classVariance_nonneg (q : ℕ) [NeZero q] (y z : ℝ) : 0 ≤ classVariance q y z := sum_nonneg (fun _ _ => sq_nonneg _)

private theorem classVariance_measurable (q : ℕ) [NeZero q] {α : Type*} [MeasurableSpace α]
    (f g : α → ℝ) (hf : Measurable f) (hg : Measurable g) : Measurable (fun u => classVariance q (f u) (g u)) := by
  unfold classVariance
  apply Finset.measurable_fun_sum; intro a _
  have hp := (classPsi_mono a).measurable
  simpa only [Function.comp_def,Pi.sub_apply] using (((hp.comp hg).sub (hp.comp hf)).sub ((hg.sub hf).div_const (q.totient : ℝ))).pow_const 2

private theorem classVariance_triangle (q : ℕ) [NeZero q] (y z w : ℝ) : classVariance q y z ≤ 2*(classVariance q y w+classVariance q z w) := by
  dsimp only [classVariance]; rw [←sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum; intro a _
  let F (x : ℝ) := classPsi a x-x/(q.totient : ℝ)
  have h (i j : ℝ) : classPsi a j-classPsi a i-(j-i)/(q.totient : ℝ)=F j-F i := by dsimp [F]; ring
  simp only [h]
  nlinarith only [sq_nonneg ((F w-F y)+(F w-F z))]

private theorem classVariance_bounded (q : ℕ) [NeZero q] (N : ℝ) : ∃ B : ℝ, ∀ y ∈ Set.Icc 0 N, ∀ z ∈ Set.Icc 0 N, classVariance q y z ≤ B := by
  let A (a : (ZMod q)ˣ) := 2*classPsi a N+2*N/(q.totient : ℝ)
  refine ⟨∑ a : (ZMod q)ˣ, (A a)^2,fun y hy z hz => sum_le_sum fun a _ => ?_⟩
  have hψ := abs_sub (classPsi a z-classPsi a y) ((z-y)/(q.totient : ℝ))
  have hadd : |classPsi a z-classPsi a y| ≤ 2*classPsi a N := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (classPsi_nonneg a z),abs_of_nonneg (classPsi_nonneg a y)]
    linarith only [classPsi_mono a hz.2,classPsi_mono a hy.2])
  have hlen : |z-y| ≤ 2*N := (abs_sub _ _).trans (by rw [abs_of_nonneg hz.1,abs_of_nonneg hy.1]; linarith [hz.2,hy.2])
  rw [abs_div,show |(q.totient : ℝ)|=(q.totient : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)] at hψ
  have hbd := hψ.trans (add_le_add hadd (div_le_div_of_nonneg_right hlen (Nat.cast_nonneg _)))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2

private def cappedClass {q : ℕ} (a : (ZMod q)ˣ) (z : ℝ) :=
  (Finset.Ioc 0 ⌊z⌋₊).filter (fun n : ℕ => (n : ZMod q)=a)

private theorem capped_prefix {q : ℕ} (a : (ZMod q)ˣ) {z w : ℝ} (hz : 0 ≤ z) (hw : w ≤ z) :
    classPsi a w = ∑ n ∈ cappedClass a z, if (n : ℝ)<w then ArithmeticFunction.vonMangoldt n else 0 := by
  have hset : (Finset.Ico 1 ⌈w⌉₊).filter (fun n : ℕ => (n : ZMod q)=a) = (cappedClass a z).filter (fun n : ℕ => (n : ℝ)<w) := by
    ext n; simp only [cappedClass,mem_filter,Finset.mem_Ico,Finset.mem_Ioc,Nat.lt_ceil,Nat.le_floor_iff hz]
    constructor
    · rintro ⟨⟨hn,hn'⟩,ha⟩; exact ⟨⟨⟨hn,hn'.le.trans hw⟩,ha⟩,hn'⟩
    · rintro ⟨⟨⟨hn,_⟩,ha⟩,hn'⟩; exact ⟨⟨hn,hn'⟩,ha⟩
  rw [classPsi,hset,Finset.sum_filter]

private theorem sharp_indicator {n : ℕ} (hn₀ : 0 < (n : ℝ)) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ)) v =
      (( (if (n : ℝ)<Real.exp (v+1/T) then ArithmeticFunction.vonMangoldt n else 0)-
        (if (n : ℝ)<Real.exp v then ArithmeticFunction.vonMangoldt n else 0) : ℝ) : ℂ) := by
  have hyz : Real.exp v ≤ Real.exp (v+1/T) := Real.exp_le_exp.mpr (by linarith only [one_div_pos.mpr hT])
  have he : v ∈ Set.Ioc (Real.log n-1/T) (Real.log n) ↔ Real.exp v ≤ (n : ℝ) ∧ (n : ℝ)<Real.exp (v+1/T) := by
    rw [Set.mem_Ioc,←Real.le_log_iff_exp_le hn₀,←Real.log_lt_iff_lt_exp hn₀]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases hny : (n : ℝ)<Real.exp v
  · rw [indicator_of_notMem (fun h => hny.not_ge (he.mp h).1),ite_eq_left hny,ite_eq_left (hny.trans_le hyz),sub_self,Complex.ofReal_zero]
  · by_cases hnz : (n : ℝ)<Real.exp (v+1/T)
    · rw [indicator_of_mem (he.mpr ⟨le_of_not_gt hny,hnz⟩),ite_eq_right hny,ite_eq_left hnz,sub_zero]
    · rw [indicator_of_notMem (fun h => hnz (he.mp h).2),ite_eq_right hny,ite_eq_right hnz,sub_self,Complex.ofReal_zero]

private theorem sharp_eq_class {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    sharpWindow a T v = ((classPsi a (Real.exp (v+1/T))-classPsi a (Real.exp v)-(Real.exp (v+1/T)-Real.exp v)/(q.totient : ℝ) : ℝ) : ℂ) := by
  let y := Real.exp v
  let z := Real.exp (v+1/T)
  have hyz : y ≤ z := Real.exp_le_exp.mpr (by linarith only [one_div_pos.mpr hT])
  have hz := (Real.exp_pos (v+1/T)).le
  have hsum : (∑ n ∈ cappedClass a z, (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ)) v) = ((classPsi a z-classPsi a y : ℝ) : ℂ) := by
    rw [capped_prefix a hz le_rfl,capped_prefix a hz hyz,←sum_sub_distrib,Complex.ofReal_sum]
    exact sum_congr rfl (fun n hn => sharp_indicator (Nat.cast_pos.mpr (Finset.mem_Ioc.mp (mem_filter.mp hn).1).1) hT v)
  change (∑ n ∈ cappedClass a z, _)-((z-y : ℝ) : ℂ)/(q.totient : ℂ)=((classPsi a z-classPsi a y-(z-y)/(q.totient : ℝ) : ℝ) : ℂ)
  rw [hsum,Complex.ofReal_sub (classPsi a z-classPsi a y),Complex.ofReal_div,Complex.ofReal_natCast]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem relative_in_y {q : ℕ} [NeZero q] {K Y δ : ℝ} (hY : 1 ≤ Y) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hvar : ∀ {T : ℝ}, 1 ≤ T → (∫ v in Set.Icc (Real.log Y) (Real.log (2*Y)), ∑ a : (ZMod q)ˣ, ‖sharpWindow a T v‖^2) ≤
      K*Y*(5+Real.log (24*Y))^2*(logHeight q T)^2/T) :
    (∫ y in Y..2*Y, classVariance q y (y*(1+δ))) ≤
      2*Y*(K*Y*(5+Real.log (24*Y))^2*(logHeight q (1/Real.log (1+δ)))^2)*Real.log (1+δ) := by
  let I := Set.Icc (Real.log Y) (Real.log (2*Y))
  let T := 1/Real.log (1+δ)
  let F (y : ℝ) := classVariance q y (y*(1+δ))
  have hy := zero_lt_one.trans_le hY
  have h2 : 0 < 2*Y := by positivity
  have hδ' : 0 < 1+δ := by positivity
  have hℓ := Real.log_pos (by linarith : 1 < 1+δ)
  have hlog : Real.log (1+δ) ≤ δ := by linarith only [Real.log_le_sub_one_of_pos hδ']
  have ht₁ : 1 ≤ T := (le_div_iff₀ hℓ).mpr (by simpa using hlog.trans hδ₁)
  have ht := zero_lt_one.trans_le ht₁
  have hl := Real.log_le_log hy (by linarith : Y ≤ 2*Y)
  have hI := Real.continuous_exp.continuousOn.image_Icc_of_monotoneOn hl (Real.exp_monotone.monotoneOn _)
  rw [Real.exp_log hy,Real.exp_log h2] at hI
  have hbounds {v : ℝ} (hv : v ∈ I) : Real.exp v ∈ Set.Icc Y (2*Y) := hI ▸ ⟨v,hv,rfl⟩
  have he (v : ℝ) : Real.exp (v+1/T) = Real.exp v*(1+δ) := by simp [T,Real.exp_add,Real.exp_log hδ']
  have hF : Measurable F := classVariance_measurable q id (fun y : ℝ => y*(1+δ)) measurable_id (measurable_id.mul_const (1+δ))
  obtain ⟨B,hB⟩ := classVariance_bounded q (4*Y)
  have hi : IntegrableOn (fun v => F (Real.exp v)) I := by
    apply (integrableOn_const (C:=B) (s:=I) (μ:=volume) isCompact_Icc.measure_lt_top.ne).mono' (hF.comp Real.continuous_exp.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    change ‖classVariance q (Real.exp v) (Real.exp v*(1+δ))‖ ≤ B
    rw [Real.norm_eq_abs,abs_of_nonneg (classVariance_nonneg _ _ _)]
    refine hB _ ⟨(Real.exp_pos _).le,by linarith [(hbounds hv).2]⟩ _ ⟨by positivity,?_⟩
    exact (mul_le_mul (hbounds hv).2 (by linarith : 1+δ≤2) hδ'.le h2.le).trans_eq (by ring)
  have hsum (v : ℝ) : F (Real.exp v) = ∑ a : (ZMod q)ˣ, ‖sharpWindow a T v‖^2 := by
    dsimp only [F,classVariance]; apply sum_congr rfl; intro a _
    rw [sharp_eq_class a ht,he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = ∫ y in Set.Icc Y (2*Y), F y := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith : Y ≤ 2*Y)]
    _ = ∫ v in I, Real.exp v*F (Real.exp v) := by
      rw [←hI]; simpa only [abs_of_pos (Real.exp_pos _),smul_eq_mul] using integral_image_eq_integral_abs_deriv_smul (s:=I) measurableSet_Icc
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F
    _ ≤ ∫ v in I, (2*Y)*F (Real.exp v) := integral_mono_of_nonneg
      (ae_of_all _ fun v => mul_nonneg (Real.exp_pos _).le (classVariance_nonneg _ _ _)) (hi.const_mul _)
      ((ae_restrict_mem measurableSet_Icc).mono fun v hv => mul_le_mul_of_nonneg_right (hbounds hv).2 (classVariance_nonneg _ _ _))
    _ = 2*Y*(∫ v in I, ∑ a : (ZMod q)ˣ, ‖sharpWindow a T v‖^2) := by rw [integral_const_mul]; simp only [hsum]
    _ ≤ 2*Y*(K*Y*(5+Real.log (24*Y))^2*(logHeight q T)^2/T) := mul_le_mul_of_nonneg_left (hvar ht₁) h2.le
    _ = _ := by
      let U := K*Y*(5+Real.log (24*Y))^2*(logHeight q T)^2
      change 2*Y*(U/T)=2*Y*U*Real.log (1+δ)
      rw [div_eq_mul_inv U T,show T⁻¹=Real.log (1+δ) by simp [T]]; ring

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
/-- Fixed-length Selberg variance for Mangoldt mass in reduced classes.
The starting points range from X to 2X and the length s may vary with X. -/
theorem fixed_dyadic_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] {X s : ℝ}, 1 ≤ X → 1 ≤ s → 3*s ≤ X →
    (∫ y in X..2*X, classVariance q y (y+s)) ≤ C*X*s*(5+Real.log (48*X))^2*(logHeight q (6*X))^2 := by
  obtain ⟨K,hK,hv⟩ := sharp_dyadic_variance hf cut
  refine ⟨1728*K,by positivity,?_⟩
  intro q _ X s hX hs hsx
  have hx := zero_lt_one.trans_le hX
  have hs₀ := zero_lt_one.trans_le hs
  let N := 8*X
  let p (y : ℝ) := min N (max 0 y)
  let H (y z : ℝ) := classVariance q (p y) (p z)
  let Q := (5+Real.log (48*X))^2*(logHeight q (6*X))^2
  let M := 48*K*X*s*Q
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hp (y : ℝ) : p y ∈ Set.Icc 0 N := ⟨le_min (by dsimp [N]; positivity) (le_max_left ..),min_le_left ..⟩
  have hp' {y : ℝ} (hy : 0 ≤ y) (hyn : y ≤ N) : p y=y := by dsimp [p]; rw [max_eq_right hy,min_eq_right hyn]
  have hpm : Measurable p := by dsimp [p]; fun_prop
  have hm : Measurable (Function.uncurry H) := classVariance_measurable q (fun z : ℝ × ℝ => p z.1) (fun z => p z.2) (hpm.comp measurable_fst) (hpm.comp measurable_snd)
  obtain ⟨B,hB⟩ := classVariance_bounded q N
  have hb (y z : ℝ) : H y z ≤ B := hB _ (hp _) _ (hp _)
  have hp₀ (y z : ℝ) : 0 ≤ H y z := classVariance_nonneg _ _ _
  have hnorm (y z : ℝ) : ‖H y z‖ ≤ B := by rw [Real.norm_eq_abs,abs_of_nonneg (hp₀ _ _)]; exact hb _ _
  have hi (δ u v : ℝ) : IntervalIntegrable (fun y => H y (y*(1+δ))) volume u v :=
    bounded_interval (hm.comp (measurable_id.prodMk (measurable_id.mul_const (1+δ)))) (fun y => hnorm y (y*(1+δ))) u v
  have hrel (δ : ℝ) (hδ : δ ∈ Set.Icc (s/(3*X)) (3*s/X)) : (∫ y in X..4*X, H y (y*(1+δ))) ≤ M := by
    have hd : 0 < δ := (by positivity : 0 < s/(3*X)).trans_le hδ.1
    have hd₁ : δ ≤ 1 := hδ.2.trans ((div_le_one hx).mpr hsx)
    have hlog := Real.log_pos (by linarith : 1 < 1+δ)
    have hlog' : Real.log (1+δ) ≤ 3*s/X := (show Real.log (1+δ) ≤ δ by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]).trans hδ.2
    have hdlog : δ/2 ≤ Real.log (1+δ) := by
      calc
        _ ≤ δ/(1+δ) := div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
        _ = 1-(1+δ)⁻¹ := by field_simp; ring
        _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by positivity)
    have hT : 1/Real.log (1+δ) ≤ 6*X := (div_le_iff₀ hlog).mpr (by
      have h := (div_le_iff₀ (by positivity : 0 < 3*X)).mp hδ.1
      nlinarith only [h,hs,mul_le_mul_of_nonneg_right hdlog hx.le])
    have hheight : logHeight q (1/Real.log (1+δ)) ≤ logHeight q (6*X) := by
      unfold logHeight
      rw [abs_of_pos (one_div_pos.mpr hlog),abs_of_pos (by positivity : 0 < 6*X)]
      apply Real.log_le_log (by have hq := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q); positivity)
      gcongr
    have half {Y : ℝ} (hy : X ≤ Y) (hy' : Y ≤ 2*X) : (∫ y in Y..2*Y, H y (y*(1+δ))) ≤ 24*K*X*s*Q := by
      have hY := hX.trans hy
      have hY₀ := hx.trans_le hy
      have hlogY : 5+Real.log (24*Y) ≤ 5+Real.log (48*X) := by
        apply add_le_add_right; exact Real.log_le_log (by positivity) (by linarith)
      calc
        _ = ∫ y in Y..2*Y, classVariance q y (y*(1+δ)) := by
          apply intervalIntegral.integral_congr; intro y hyI
          rw [uIcc_of_le (by linarith : Y ≤ 2*Y)] at hyI
          have hyy := hY₀.trans_le hyI.1
          have hup : y ≤ 4*X := by linarith [hyI.2]
          dsimp only [H]; rw [hp' hyy.le (by dsimp [N]; linarith),hp' (by positivity) (by dsimp [N]; nlinarith only [mul_le_mul_of_nonneg_left hd₁ hyy.le,hup])]
        _ ≤ _ := relative_in_y hY hd hd₁ (fun h => hv q hY h)
        _ ≤ 2*(2*X)*(K*(2*X)*(5+Real.log (48*X))^2*(logHeight q (6*X))^2)*(3*s/X) := by
          gcongr <;> positivity [logHeight_ge_one q (1/Real.log (1+δ)),Real.log_nonneg (by linarith : 1 ≤ 24*Y)]
        _ = _ := by dsimp [Q]; field_simp; ring
    have h₁ := half (le_refl X) (by linarith)
    have h₂ := half (by linarith : X ≤ 2*X) le_rfl
    rw [show 4*X=2*(2*X) by ring,←intervalIntegral.integral_add_adjacent_intervals (hi δ X (2*X)) (hi δ (2*X) (2*(2*X)))]
    dsimp [M]; linarith only [h₁,h₂]
  have h := fixed_from_relative hm hp₀ hb (fun y z w => classVariance_triangle q (p y) (p z) (p w)) hx hs₀ (by linarith) (by dsimp [M]; positivity) hrel
  calc
    _ = ∫ y in X..2*X, H y (y+s) := by
      apply intervalIntegral.integral_congr; intro y hy
      rw [uIcc_of_le (by linarith : X ≤ 2*X)] at hy
      dsimp only [H]; rw [hp' (hx.le.trans hy.1) (by dsimp [N]; linarith [hy.2]),hp' (by linarith [hy.1]) (by dsimp [N]; linarith [hy.2])]
    _ ≤ 36*M := h
    _ = _ := by dsimp [M,Q]; ring

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
end

section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
open Finset Set MeasureTheory Real
open scoped Topology Classical
noncomputable section

/-- The discrepancy of the first J terms after x in a reduced class. -/
def prefixError (q J x : ℕ) : ℝ :=
  (∑ j ∈ range J, ArithmeticFunction.vonMangoldt (x+q*(j+1)))-(q : ℝ)*J/(q.totient : ℝ)

private theorem class_prefix {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x J : ℕ) (ha : (x : ZMod q)=a)
    {y : ℝ} (hy : y ∈ Set.Ioc (x : ℝ) (x+q)) :
    classPsi a (y+(q : ℝ)*J)-classPsi a y = ∑ j ∈ range J, ArithmeticFunction.vonMangoldt (x+q*(j+1)) := by
  let z := y+(q : ℝ)*J
  let S (w : ℝ) := (Finset.Ico 1 ⌈w⌉₊).filter (fun n : ℕ => (n : ZMod q)=a)
  let i (j : ℕ) := x+q*(j+1)
  have hq := NeZero.pos q
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hyz : y ≤ z := le_add_of_nonneg_right (by positivity)
  have hsub : S y ⊆ S z := filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.ceil_mono hyz))
  have hmem (n : ℕ) : n ∈ S z \ S y ↔ y ≤ (n : ℝ) ∧ (n : ℝ)<z ∧ (n : ZMod q)=a := by
    rw [Finset.mem_sdiff]; simp only [S,Finset.mem_filter,Finset.mem_Ico,Nat.lt_ceil]
    constructor
    · rintro ⟨⟨⟨hn,hnz⟩,hna⟩,hn'⟩; refine ⟨le_of_not_gt (fun hny => hn' ⟨⟨hn,hny⟩,hna⟩),hnz,hna⟩
    · rintro ⟨hny,hnz,hna⟩; have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst n; simp only [Nat.cast_zero] at hny; linarith [hy.1,Nat.cast_nonneg (α:=ℝ) x])
      exact ⟨⟨⟨hn,hnz⟩,hna⟩,fun h => h.1.2.not_ge hny⟩
  have him : (range J).image i = S z \ S y := by
    ext n; rw [hmem,Finset.mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩; have hj' := mem_range.mp hj
      have h₁ : (x+q : ℕ) ≤ i j := by dsimp [i]; nlinarith only [Nat.zero_le (q*j)]
      have h₂ : i j ≤ x+q*J := Nat.add_le_add_left (Nat.mul_le_mul_left _ hj') _
      refine ⟨hy.2.trans (by exact_mod_cast h₁),?_,?_⟩
      · have he : (i j : ℝ) ≤ (x : ℝ)+(q : ℝ)*J := by exact_mod_cast h₂
        dsimp [z]; linarith only [he,hy.1]
      · dsimp [i]; push_cast; simp only [ZMod.natCast_self,zero_mul,add_zero,ha]
    · rintro ⟨hny,hnz,hna⟩
      have hxn : x<n := by exact_mod_cast hy.1.trans_le hny
      have hmod := (ZMod.natCast_eq_natCast_iff x n q).mp (ha.trans hna.symm)
      obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hxn.le).mp hmod
      have he : n=x+q*k := by omega
      have hk₀ : k ≠ 0 := by rintro rfl; simp only [mul_zero,add_zero] at he; omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
      refine ⟨j,mem_range.mpr ?_,he.symm⟩
      have hlim : n<x+q*(J+1) := by
        apply Nat.cast_lt (α:=ℝ) |>.mp; push_cast; dsimp [z] at hnz; linarith only [hnz,hy.2]
      rw [he] at hlim
      exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hlim))
  have hsum := Finset.sum_sdiff (f := ArithmeticFunction.vonMangoldt) hsub
  change (∑ n ∈ S z, ArithmeticFunction.vonMangoldt n)-(∑ n ∈ S y, ArithmeticFunction.vonMangoldt n)=_
  rw [←hsum,add_sub_cancel_right,←him,Finset.sum_image (fun j _ k _ h => by
    change x+q*(j+1)=x+q*(k+1) at h
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)))]

private theorem unique_start {q x x' : ℕ} (a : (ZMod q)ˣ) (h : (x : ZMod q)=a) (h' : (x' : ZMod q)=a) {y : ℝ}
    (hy : y ∈ Set.Ioc (x : ℝ) (x+q)) (hy' : y ∈ Set.Ioc (x' : ℝ) (x'+q)) : x=x' := by
  apply ((ZMod.natCast_eq_natCast_iff x x' q).mp (h.trans h'.symm)).eq_of_abs_lt
  apply Int.cast_lt (R:=ℝ) |>.mp
  push_cast; rw [abs_lt]; constructor <;> linarith only [hy.1,hy.2,hy'.1,hy'.2]

/-- Integer starting points in the dyadic interval lying in a given reduced class. -/
def classStarts {q : ℕ} (a : (ZMod q)ˣ) (X : ℕ) := (Finset.Icc X (2*X)).filter (fun x : ℕ => (x : ZMod q)=a)

private theorem interval_classVariance (q : ℕ) [NeZero q] {a b w : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hw : 0 ≤ w) :
    IntervalIntegrable (fun y => classVariance q y (y+w)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  obtain ⟨B,hB⟩ := classVariance_bounded q (b+w)
  have hm : Measurable (fun y : ℝ => classVariance q y (y+w)) := classVariance_measurable q id (fun y : ℝ => y+w) measurable_id (measurable_id.add_const w)
  apply (integrableOn_const (C:=B) (s:=Set.Ioc a b) (μ:=volume) (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (classVariance_nonneg _ _ _)]
  exact hB _ ⟨ha.trans hy.1.le,hy.2.trans (le_add_of_nonneg_right hw)⟩ _ ⟨add_nonneg (ha.trans hy.1.le) hw,add_le_add hy.2 le_rfl⟩

private theorem discrete_to_integral (q X J : ℕ) [NeZero q] (hq : q ≤ X) :
    (q : ℝ)*(∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, (prefixError q J x)^2) ≤
      ∫ y in (X : ℝ)..4*X, classVariance q y (y+(q : ℝ)*J) := by
  let I := Set.Ioc (X : ℝ) (4*X)
  let Z (x : ℕ) := Set.Ioc (x : ℝ) (x+q)
  let W (x : ℕ) := (Z x).indicator (fun _ : ℝ => (prefixError q J x)^2)
  let D (a : (ZMod q)ˣ) (y : ℝ) := (classPsi a (y+(q : ℝ)*J)-classPsi a y-((y+(q : ℝ)*J)-y)/(q.totient : ℝ))^2
  have hq₀ := Nat.cast_nonneg (α:=ℝ) q
  have hx₀ := Nat.cast_nonneg (α:=ℝ) X
  have hi (x : ℕ) : Integrable (W x) := (integrableOn_const (C:=(prefixError q J x)^2) (s:=Z x) (μ:=volume) (by rw [show Z x = Set.Ioc (x : ℝ) (x+q) from rfl,volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  have area (a : (ZMod q)ˣ) (x : ℕ) (hx : x ∈ classStarts a X) : (∫ y in I, W x y)=(q : ℝ)*(prefixError q J x)^2 := by
    have hz := Finset.mem_Icc.mp (mem_filter.mp hx).1
    have hle : (x : ℝ) ≤ 2*X := by exact_mod_cast hz.2
    have hqX : (q : ℝ) ≤ X := by exact_mod_cast hq
    have hsub : Z x ⊆ I := Set.Ioc_subset_Ioc (by exact_mod_cast hz.1) (by linarith)
    rw [show W x=(Z x).indicator (fun _ : ℝ => (prefixError q J x)^2) by rfl,setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr hsub,setIntegral_const,Measure.real,volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]; ring
  have hp (a : (ZMod q)ˣ) (y : ℝ) : (∑ x ∈ classStarts a X, W x y) ≤ D a y := by
    by_cases h : ∃ x ∈ classStarts a X, y ∈ Z x
    · obtain ⟨x,hx,hy⟩ := h
      rw [sum_eq_single x]
      · have hpr := class_prefix a x J (mem_filter.mp hx).2 hy
        dsimp only [W,D]; rw [indicator_of_mem hy,hpr]; dsimp [prefixError]; ring_nf; exact le_rfl
      · intro z hz hne; exact indicator_of_notMem (fun hzy => hne (unique_start a (mem_filter.mp hz).2 (mem_filter.mp hx).2 hzy hy)) _
      · exact fun hn => False.elim (hn hx)
    · rw [sum_eq_zero (fun x hx => indicator_of_notMem (fun hy => h ⟨x,hx,hy⟩) _)]
      exact sq_nonneg _
  have hInt : IntegrableOn (fun y => classVariance q y (y+(q : ℝ)*J)) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hx₀] : (X : ℝ) ≤ 4*X)).mp (interval_classVariance q hx₀ (by linarith only [hx₀]) (by positivity))
  calc
    _ = ∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, ∫ y in I, W x y := by
      rw [mul_sum]; apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro x hx; exact (area _ _ hx).symm
    _ = ∫ y in I, ∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, W x y := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun x _ => (hi x).integrableOn))]; apply sum_congr rfl; intro a _
      exact (integral_finsetSum _ (fun x _ => (hi x).integrableOn)).symm
    _ ≤ ∫ y in I, classVariance q y (y+(q : ℝ)*J) := integral_mono_of_nonneg (ae_of_all _ fun y => sum_nonneg fun a _ => sum_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) y) hInt (ae_of_all _ fun y => sum_le_sum fun a _ => hp a y)
    _ = _ := (intervalIntegral.integral_of_le (by linarith only [hx₀] : (X : ℝ) ≤ 4*X)).symm

/-- Mean square for actual Mangoldt sums of J consecutive terms of an
arithmetic progression, summed over all reduced integer starting points. -/
theorem reduced_prefix_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q X J : ℕ) [NeZero q], 1 ≤ J → 3*q*J ≤ X →
      (∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, (prefixError q J x)^2) ≤ C*X*J*(1+Real.log X)^4 := by
  obtain ⟨K,hK,hv⟩ := fixed_dyadic_variance hf cut
  refine ⟨3*K*101^2*30^2,by positivity,?_⟩
  intro q X J _ hJ hsize
  have hq := NeZero.pos q
  have hqX : q ≤ X := (show q ≤ 3*q*J by nlinarith only [Nat.mul_le_mul_left (3*q) hJ,Nat.zero_le q]).trans hsize
  have hX : 1 ≤ (X : ℝ) := by exact_mod_cast hq.trans_le hqX
  have hx := zero_lt_one.trans_le hX
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  let s := (q : ℝ)*J
  let l := 1+Real.log X
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast hJ)
  have hs' : 3*s ≤ X := by dsimp [s]; rw [←mul_assoc]; exact_mod_cast hsize
  have hl : 1 ≤ l := by dsimp [l]; linarith only [Real.log_nonneg hX]
  let E (y : ℝ) := classVariance q y (y+s)
  have half {Y : ℝ} (hy : (X : ℝ) ≤ Y) (hy' : Y ≤ 2*X) : (∫ y in Y..2*Y, E y) ≤ K*Y*s*(101*l)^2*(30*l)^2 := by
    have hY := hX.trans hy
    have hy₀ := hx.trans_le hy
    have hℓ : 5+Real.log (48*Y) ≤ 101*l := by
      have he := Real.log_le_log (by positivity : 0 < 48*Y) (by linarith : 48*Y ≤ 96*(X : ℝ))
      rw [Real.log_mul (by norm_num) hx.ne'] at he
      dsimp [l]; linarith only [he,Real.log_le_self (by norm_num : (0 : ℝ)≤96),Real.log_nonneg hX]
    have hh : logHeight q (6*Y) ≤ 30*l := by
      dsimp [logHeight]; rw [abs_of_pos (by positivity : 0 < 6*Y)]
      have hqX' : (q : ℝ) ≤ X := by exact_mod_cast hqX
      have harg : 2*(q : ℝ)*(2+6*Y) ≤ 28*(X : ℝ)^2 := by
        have he := mul_le_mul (mul_le_mul_of_nonneg_left hqX' (by norm_num : (0 : ℝ)≤2)) (show 2+6*Y ≤ 14*X by linarith only [hX,hy']) (by positivity : 0 ≤ 2+6*Y) (by positivity : 0 ≤ 2*(X : ℝ))
        nlinarith only [he]
      have he := Real.log_le_log (by positivity : 0 < 2*(q : ℝ)*(2+6*Y)) harg
      rw [Real.log_mul (by norm_num : (28 : ℝ) ≠ 0) (by positivity : (X : ℝ)^2 ≠ 0),Real.log_pow] at he
      norm_num1 at he
      apply he.trans
      dsimp [l]; linarith only [Real.log_le_self (by norm_num : (0 : ℝ)≤28),Real.log_nonneg hX]
    apply (hv q hY hs (hs'.trans hy)).trans
    gcongr <;> positivity [Real.log_nonneg (by linarith : 1 ≤ 48*Y),logHeight_ge_one q (6*Y)]
  have hInt := discrete_to_integral q X J hqX
  change (q : ℝ)*_ ≤ ∫ y in (X : ℝ)..4*X, E y at hInt
  have hi {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable E volume u v := interval_classVariance q hu huv (zero_le_one.trans hs)
  rw [show 4*(X : ℝ)=2*(2*X) by ring,←intervalIntegral.integral_add_adjacent_intervals (hi hx.le (by linarith : (X : ℝ) ≤ 2*X)) (hi (by positivity) (by linarith : 2*(X : ℝ) ≤ 2*(2*X)))] at hInt
  apply le_of_mul_le_mul_left (a := (q : ℝ)) _ hq₀
  apply hInt.trans ((add_le_add (half (le_refl (X : ℝ)) (by linarith)) (half (by linarith : (X : ℝ) ≤ 2*X) le_rfl)).trans_eq ?_)
  dsimp [s,l]; ring

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.Progressions
end

section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.LocalModel
open Finset Filter Complex ArithmeticFunction
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc
open scoped Classical ComplexConjugate Topology
noncomputable section

private def amplitude (q : ℕ) : ℂ := ram q 1/(q.totient : ℂ)
private def row (q n : ℕ) : ℂ := amplitude q*conj (ram q n)

/-- A truncated Ramanujan expansion of the prime density. -/
def primeModel (R n : ℕ) : ℂ := ∑ d ∈ Icc 1 R, row d n

private theorem ram_high_zero {p : ℕ} (hp : p.Prime) (k : ℕ) : ram (p^(k+2)) 1=0 := by
  have h (j : ℕ) : ¬p^(j+1) ∣ 1 := fun hd => (Nat.one_lt_pow (by omega) hp.one_lt).ne' (Nat.dvd_one.mp hd)
  rw [ram_primePower p (k+1) 1 hp,ite_eq_right (h (k+1)),ite_eq_right (h k),sub_zero]

private theorem ram_one_moebius (q : ℕ) (hq : 0 < q) : ram q 1 = ((moebius q : ℤ) : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rcases k with _|_|k
    · simp [ram_one]
    · rw [pow_one,ram_prime hp,ite_eq_right (fun h => hp.ne_one (Nat.dvd_one.mp h)),moebius_apply_prime hp]; norm_num
    · rw [ram_high_zero hp k,moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega : k+1+1≠1),Int.cast_zero]
  | coprime a b ha hb hc ia ib => rw [ram_mul (by omega) (by omega) hc,isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul,ia (by omega),ib (by omega)]

private theorem amplitude_bound (q : ℕ) (hq : 0 < q) : ‖amplitude q‖ ≤ 1/(q.totient : ℝ) := by
  rw [amplitude,ram_one_moebius q hq,norm_div,Complex.norm_natCast,Complex.norm_intCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (abs_moebius_le_one (n:=q))

private theorem row_one (n : ℕ) : row 1 n=1 := by simp [row,amplitude,ram_one]

private theorem row_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (n : ℕ) :
    row (a*b) n=row a n*row b n := by
  simp only [row,amplitude,ram_mul ha hb hc,Nat.totient_mul hc,Nat.cast_mul,map_mul]; ring

private theorem row_large_power {p : ℕ} (hp : p.Prime) (k n : ℕ) : row (p^(k+2)) n=0 := by
  simp only [row,amplitude,ram_high_zero hp k,zero_div,zero_mul]

private theorem row_at_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    row p n+1 = if n.Coprime p then (p : ℂ)/((p : ℂ)-1) else 0 := by
  simp only [row,amplitude,ram_prime hp,ite_eq_right (fun h => hp.ne_one (Nat.dvd_one.mp h)),Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  have hz : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases hd : p ∣ n
  · have hc : ¬n.Coprime p := fun h => hp.coprime_iff_not_dvd.mp h.symm hd
    simp only [ite_eq_left hd,ite_eq_right hc,map_sub,map_natCast,map_one]; field_simp; ring
  · have hc := (hp.coprime_iff_not_dvd.mpr hd).symm
    simp only [ite_eq_right hd,ite_eq_left hc,map_sub,show conj (0:ℂ)=0 by simp,map_one]; field_simp; ring

/-- Keeping exactly the frequencies constant along a stride m gives the
uniform density on residue classes coprime to m. -/
theorem complete_stride (m n : ℕ) (hm : 0 < m) : (∑ d ∈ m.divisors, row d n) =
    if n.Coprime m then (m : ℂ)/(m.totient : ℂ) else 0 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simp [row_one]
    | succ k =>
      rw [Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ',Finset.sum_range_succ',pow_zero,pow_one,row_one]
      have hz : (∑ j ∈ range k, row (p^(j+1+1)) n)=0 := sum_eq_zero (fun j _ => row_large_power hp j n)
      rw [hz,zero_add,row_at_prime hp]
      simp only [Nat.coprime_pow_right_iff (Nat.succ_pos _) n p,Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_pow]
      rw [pow_succ (p : ℂ) k]
      by_cases hc : n.Coprime p
      · simp only [ite_eq_left hc]; have hpp : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hpm : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
        field_simp
      · simp only [ite_eq_right hc]
  | coprime a b ha hb hc ia ib =>
    have hprod : (∑ d ∈ (a*b).divisors, row d n)=∑ u ∈ a.divisors ×ˢ b.divisors, row (u.1*u.2) n := by
      rw [hc.divisors_mul,Finset.sum_map]; exact Finset.sum_attach _ (fun u : ℕ × ℕ => row (u.1*u.2) n)
    rw [hprod,sum_product]
    calc
      _ = (∑ d ∈ a.divisors, row d n)*(∑ e ∈ b.divisors, row e n) := by
        rw [sum_mul]; apply sum_congr rfl; intro d hd; rw [mul_sum]; apply sum_congr rfl; intro e he
        exact row_mul (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
          (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd) hc)) n
      _ = _ := by
        rw [ia (by omega),ib (by omega)]
        simp only [Nat.coprime_mul_iff_right,Nat.totient_mul hc,Nat.cast_mul]
        by_cases h₁ : n.Coprime a
        · by_cases h₂ : n.Coprime b
          · rw [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left (And.intro h₁ h₂),div_mul_div_comm]
          · rw [ite_eq_right h₂,ite_eq_right (fun h : n.Coprime a ∧ n.Coprime b => h₂ h.2),mul_zero]
        · rw [ite_eq_right h₁,ite_eq_right (fun h : n.Coprime a ∧ n.Coprime b => h₁ h.1),zero_mul]

private theorem singular_floor {R v : ℕ} (hR : 1 ≤ R) (hv : Even v) :
    (1:ℝ)/3 ≤ (∑ q ∈ Icc 1 R, coefficient q v).re := by
  let W (q : ℕ) : ℝ := if q ≤ R then 1 else 0
  have h := arithmetic_floor (Q:=R) hv W (fun q => by dsimp [W]; split <;> norm_num) (fun i j _ hij => by
    dsimp only [W]; by_cases hj : j ≤ R
    · rw [ite_eq_left hj,ite_eq_left (hij.trans hj)]
    · rw [ite_eq_right hj]; split <;> norm_num) (fun _ h => ite_eq_right h.not_ge)
  rw [show W 1=1 by exact ite_eq_left hR] at h
  rw [Complex.re_sum]
  apply h.trans_eq; apply sum_congr rfl; intro q hq; rw [show W q=1 by exact ite_eq_left (mem_Icc.mp hq).2,mul_one]

private def wave (d a k : ℕ) : ℂ := phase ((k : ℝ)*a/d)

private theorem norm_wave (d a k : ℕ) : ‖wave d a k‖=1 := by
  simp [wave,phase,Complex.norm_exp,Complex.mul_re]

private theorem wave_std {d : ℕ} [NeZero d] (a k : ℕ) : wave d a k = ZMod.stdAddChar ((a : ZMod d)*(k : ZMod d)) := by
  change phase _ = GoldbachDensity.rationalAdditivePhase d a (k : ZMod d)
  rw [GoldbachDensity.rationalAdditivePhase_nat]; unfold phase; congr 1; push_cast; ring

private theorem wave_reflect (d a v k : ℕ) (hk : k ≤ v) : conj (wave d a (v-k))=conj (wave d a v)*wave d a k := by
  simp only [wave,phase,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Nat.cast_sub hk]
  congr 1; push_cast; ring

private theorem ram_sum (d v : ℕ) : ram d v=∑ a ∈ (range d).filter (fun a => a.Coprime d), wave d a v := rfl

private theorem row_reflect {k v : ℕ} (hk : k ≤ v) (d : ℕ) : row d (v-k) =
    ∑ a ∈ (range d).filter (fun a => a.Coprime d), amplitude d*conj (wave d a v)*wave d a k := by
  rw [row,ram_sum,map_sum,mul_sum]; apply sum_congr rfl; intro a _; rw [wave_reflect _ _ _ _ hk,mul_assoc]

private theorem main_row (d v Y : ℕ) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d), amplitude d*conj (wave d a v)*(amplitude d*(Y : ℂ)/3))=
      coefficient d v*((Y : ℂ)/3) := by
  rw [coefficient,ram_sum d v,map_sum]; change _=(amplitude d)^2*_*(Y/3)
  rw [Finset.mul_sum,Finset.sum_mul]; apply sum_congr rfl; intro a _; ring

/-- The compact Mangoldt weight used in the reflected convolution. -/
def primeWeight (Y n : ℕ) : ℂ := (vonMangoldt n : ℂ)*(1-(n : ℂ)/(Y : ℂ))^2

private def massInterval (Y : ℕ) := Ioc 0 Y

private theorem char_weight (Y : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    (∑ k ∈ massInterval Y, primeWeight Y k*χ (k : ZMod d))=
      GoldbachCubicRiesz.cutoffSum (LSeries.term (GoldbachSmoothing.twistedCoefficient χ) 0) (Y : ℝ) := by
  rw [GoldbachCubicRiesz.cutoffSum,Nat.floor_natCast]; apply sum_congr rfl; intro k hk
  have hk₀ := (mem_Ioc.mp hk).1.ne'
  rw [LSeries.term_of_ne_zero hk₀,Complex.cpow_zero,div_one]; dsimp [primeWeight,GoldbachSmoothing.twistedCoefficient]; ring

private theorem norm_weight {Y k : ℕ} (hk : k ∈ massInterval Y) : ‖primeWeight Y k‖ ≤ vonMangoldt k := by
  obtain ⟨hk₀,hle⟩ := mem_Ioc.mp hk
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr (hk₀.trans_le hle)
  have hleft : 0 ≤ 1-(k : ℝ)/Y := sub_nonneg.mpr ((div_le_one hy).mpr (Nat.cast_le.mpr hle))
  have hright : 1-(k : ℝ)/Y ≤ 1 := by linarith only [div_nonneg (Nat.cast_nonneg (α:=ℝ) k) hy.le]
  have he : (1-(k : ℂ)/Y) = ((1-(k : ℝ)/Y : ℝ) : ℂ) := by push_cast; rfl
  rw [primeWeight,norm_mul,he,norm_pow,Complex.norm_of_nonneg hleft,Complex.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (pow_le_one₀ hleft hright)

private theorem additive_weights (d a : ℕ) [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, ‖GoldbachTwistedMellin.additiveWeight (a : ZMod d) χ‖) ≤ (d : ℝ) := by
  have hφ : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hc : Fintype.card (DirichletCharacter ℂ d)=d.totient := by rw [←Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, (d : ℝ)/d.totient := by
      apply sum_le_sum; intro χ _; rw [GoldbachTwistedMellin.weight_expansion,norm_div,Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hφ.le
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _r : ZMod d, (1:ℝ) := by
          apply sum_le_sum; intro r _; simp only [norm_mul,Complex.norm_conj,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]; exact χ.norm_le_one r
        _ = _ := by simp [ZMod.card]
    _ = _ := by simp only [sum_const,card_univ,hc,nsmul_eq_mul]; field_simp

private theorem weight_at_trivial {d : ℕ} [NeZero d] {a : ℕ} (hc : a.Coprime d) :
    GoldbachTwistedMellin.additiveWeight (a : ZMod d) 1=amplitude d := by
  rw [amplitude,←unitMean_eq_ram hc,GoldbachTwistedMellin.additiveWeight_one,GoldbachGRHWindow.additiveModel_eq_reduced_sum,unitMean]
  apply congrArg (fun z : ℂ => z / (d.totient : ℂ)); apply sum_congr rfl; intro k _
  unfold phase; congr 1; push_cast; ring

private theorem nonunit_weight {d Y : ℕ} [NeZero d] (hY : 0 < Y) (a : ℕ) :
    ‖∑ k ∈ (massInterval Y).filter (fun k : ℕ => ¬ IsUnit (k : ZMod d)), primeWeight Y k*ZMod.stdAddChar ((a : ZMod d)*(k : ZMod d))‖ ≤
      (d : ℝ)*Real.log Y := by
  let S := (massInterval Y).filter (fun k : ℕ => ¬IsUnit (k : ZMod d))
  have hh : S ⊆ (range (Y+1)).filter (fun k : ℕ => ¬k.Coprime d) := by
    intro k hk; obtain ⟨hm,hu⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by have h := (mem_Ioc.mp hm).2; omega),fun hc => hu ((ZMod.isUnit_iff_coprime _ _).mpr hc)⟩
  have hcard : d.primeFactors.card ≤ d := (card_le_card (show d.primeFactors ⊆ Icc 1 d from fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,Nat.le_of_mem_primeFactors hp⟩)).trans_eq (by simp)
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ k ∈ S, vonMangoldt k := by
      apply sum_le_sum; intro k hk; rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]; exact norm_weight (mem_filter.mp hk).1
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => vonMangoldt_nonneg)).trans ((GoldbachDensityProgression.sum_vonMangoldt_not_coprime_le d Y (NeZero.pos _) hY).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.log_nonneg (by exact_mod_cast hY))))

/-- A compact prime sum at a reduced rational frequency. Its main coefficient
is the same as the amplitude in the Ramanujan model. -/
theorem rational_prime (hf : WideCharacters.CriticalLine.HalfPlane) : ∃ C : ℝ, 0 < C ∧ ∀ {Y d a : ℕ},
    1 ≤ Y → 0 < d → a.Coprime d → ‖(∑ k ∈ massInterval Y, primeWeight Y k*wave d a k)-amplitude d*(Y : ℂ)/3‖ ≤
    (d : ℝ)*(C*Real.sqrt Y*(5+Real.log Y)*logHeight d 0 + Real.log Y) := by
  obtain ⟨C,hC,hχ⟩ := Progressions.cubic_twist_bound hf
  refine ⟨C,hC,?_⟩
  intro Y d a hY hd ha
  let _ : NeZero d := ⟨hd.ne'⟩
  let M (χ : DirichletCharacter ℂ d) : ℂ := if χ=1 then (Y : ℂ)/3 else 0
  let Z (χ : DirichletCharacter ℂ d) := ∑ k ∈ massInterval Y,primeWeight Y k*χ (k : ZMod d)
  let W (χ : DirichletCharacter ℂ d) := GoldbachTwistedMellin.additiveWeight (a : ZMod d) χ
  let E := C*Real.sqrt Y*(5+Real.log Y)*logHeight d 0
  have hY₁ : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hE : 0 ≤ E := by dsimp [E]; positivity [logHeight_ge_one d 0,Real.log_nonneg hY₁]
  have hterm (χ : DirichletCharacter ℂ d) : ‖Z χ-M χ‖ ≤ E := by
    have hh := hχ d χ hY₁ 0
    simp only [Complex.ofReal_zero,zero_mul,sub_zero,Complex.cpow_one,Complex.ofReal_natCast] at hh
    have hs : GoldbachCubicRiesz.symbol 1=1/3 := by norm_num [GoldbachCubicRiesz.symbol]
    rw [hs] at hh
    have he : principalFlag χ*((Y : ℂ)*(1/3))=M χ := by
      by_cases hc : χ=1 <;> simp [M,principalFlag,hc,div_eq_mul_inv]
    rw [he] at hh
    dsimp only [Z]; rw [char_weight]; exact hh
  have hmain : (∑ χ : DirichletCharacter ℂ d, W χ*M χ)=amplitude d*(Y : ℂ)/3 := by
    simp only [M,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true,W,weight_at_trivial ha]; ring
  have he : (∑ k ∈ massInterval Y,primeWeight Y k*wave d a k)-amplitude d*(Y : ℂ)/3 =
      (∑ χ : DirichletCharacter ℂ d, W χ*(Z χ-M χ))+
      ∑ k ∈ (massInterval Y).filter (fun k : ℕ => ¬IsUnit (k : ZMod d)), primeWeight Y k*ZMod.stdAddChar ((a : ZMod d)*(k : ZMod d)) := by
    simp only [wave_std, mul_sub, sum_sub_distrib]
    rw [GoldbachTwistedMellin.sum_character_transfer (massInterval Y) (primeWeight Y) (a : ZMod d),←hmain]; dsimp only [W,Z]; ring
  rw [he]
  apply (norm_add_le ..).trans
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ d, ‖W χ‖*E)+(d : ℝ)*Real.log Y := by
      apply add_le_add _ (nonunit_weight hY a); apply (norm_sum_le ..).trans; exact sum_le_sum fun χ _ => by rw [norm_mul]; gcongr; exact hterm χ
    _ ≤ (d : ℝ)*E+(d : ℝ)*Real.log Y := by rw [←sum_mul]; gcongr; exact additive_weights d a
    _ = _ := by dsimp [E]; ring

private theorem amplitude_one_bound {d : ℕ} (hd : 0 < d) : ‖amplitude d‖ ≤ 1 :=
  (amplitude_bound _ hd).trans ((div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd))).mpr (by exact_mod_cast Nat.totient_pos.mpr hd))

/-- Convolution against the compact Mangoldt weight on the positive integers. -/
def convolution (F : ℕ → ℂ) (Y v : ℕ) := ∑ k ∈ massInterval Y, primeWeight Y k*F (v-k)

private theorem convolution_model_error (Y R v : ℕ) (hv : Y ≤ v) {E : ℝ} (hE : 0 ≤ E)
    (happrox : ∀ d ∈ Icc 1 R, ∀ a ∈ (range d).filter (fun a => a.Coprime d),
      ‖(∑ k ∈ massInterval Y,primeWeight Y k*wave d a k)-amplitude d*(Y : ℂ)/3‖ ≤ (R : ℝ)*E) :
    ‖convolution (primeModel R) Y v-(∑ d ∈ Icc 1 R, coefficient d v)*((Y : ℂ)/3)‖ ≤ (R : ℝ)^3*E := by
  let A (d : ℕ) := (range d).filter (fun a => a.Coprime d)
  let P (d a : ℕ) := ∑ k ∈ massInterval Y,primeWeight Y k*wave d a k
  let b (d a : ℕ) := amplitude d*conj (wave d a v)
  have sumrow (d : ℕ) : (∑ k ∈ massInterval Y,primeWeight Y k*row d (v-k))=∑ a ∈ A d, b d a*P d a := by
    calc
      _ = ∑ k ∈ massInterval Y, ∑ a ∈ A d, b d a*(primeWeight Y k*wave d a k) := by
        apply sum_congr rfl; intro k hk; rw [row_reflect ((mem_Ioc.mp hk).2.trans hv),mul_sum]
        apply sum_congr rfl; intro a _; dsimp [b]; ring
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro a _; rw [←mul_sum]
  have each (d : ℕ) (hd : d ∈ Icc 1 R) : ‖(∑ k ∈ massInterval Y,primeWeight Y k*row d (v-k))-coefficient d v*((Y : ℂ)/3)‖ ≤ R*((R : ℝ)*E) := by
    rw [sumrow,←main_row d v Y,←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _a ∈ A d, (R : ℝ)*E := by
        apply sum_le_sum; intro a ha
        change ‖b d a*P d a-b d a*(amplitude d*(Y : ℂ)/3)‖ ≤ _
        have hh : ‖b d a‖ ≤ 1 := by dsimp only [b]; rw [norm_mul,Complex.norm_conj,norm_wave,mul_one]; exact amplitude_one_bound (mem_Icc.mp hd).1
        rw [←mul_sub,norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (happrox d hd a ha)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast (show (A d).card ≤ R by
        exact (card_le_card (filter_subset _ _)).trans ((card_range d).le.trans (mem_Icc.mp hd).2))
  have hsplit : convolution (primeModel R) Y v=∑ d ∈ Icc 1 R,∑ k ∈ massInterval Y,primeWeight Y k*row d (v-k) := by
    simp only [convolution,primeModel,Finset.mul_sum]; rw [sum_comm]
  rw [hsplit,Finset.sum_mul,←sum_sub_distrib]
  apply (norm_sum_le ..).trans ((sum_le_sum each).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp only [Nat.add_sub_cancel]; ring

private theorem convolution_actual {Y v : ℕ} (hy : Y ≤ v) :
    ‖convolution (fun n => (vonMangoldt n : ℂ)) Y v‖ ≤ GoldbachDensityTransfer.mangoldtConvolution v := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ k ∈ massInterval Y, vonMangoldt k*vonMangoldt (v-k) := by
      apply sum_le_sum; intro k hk; rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]; exact mul_le_mul_of_nonneg_right (norm_weight hk) vonMangoldt_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hk).2.trans hy))) (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

/-- For every denominator cutoff up to a small power of the prime-sum scale,
the compact model exceeds the actual convolution by a positive linear amount
at every missing even integer in the specified range. -/
theorem missing_deficit (hf : WideCharacters.CriticalLine.HalfPlane) : ∀ᶠ Y : ℕ in atTop,
    ∀ R v : ℕ, 1 ≤ R → (R : ℝ) ≤ (Y : ℝ)^(1/16 : ℝ) → Y ≤ v → v ≤ 16*Y → Bad v →
      (Y : ℝ)/20 ≤ (convolution (primeModel R) Y v-convolution (fun n => (vonMangoldt n : ℂ)) Y v).re := by
  obtain ⟨C,hC,hχ⟩ := rational_prime hf
  let A := 36*(C+1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : 0 < (5/16:ℝ))).bound (by positivity : 0 < 1/(40*A))
  obtain ⟨N,hN⟩ := GoldbachDensityTransfer.exceptional_mangoldt_eventually (1/1280) (by norm_num)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,ht.eventually_ge_atTop 1,eventually_ge_atTop (max 1 N)] with Y hs hl hY R v hR hRY hv hv' hbad
  have hY₁ : 1 ≤ (Y : ℝ) := by exact_mod_cast (le_max_left 1 N).trans hY
  have hy := zero_lt_one.trans_le hY₁
  change 1 ≤ Real.log (Y : ℝ) at hl
  let L := 5+Real.log Y
  let E : ℝ := (C+1)*Real.sqrt Y*L^2
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hl]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hRU := hRY.trans ((Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num : (1/16:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have happrox := convolution_model_error Y R v hv hE (by
    intro d hd a ha
    have hd₀ := (mem_Icc.mp hd).1
    have hdR : (d : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hd).2
    have hdY := hdR.trans hRU
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
    have hH : logHeight d 0 ≤ L := by
      dsimp [logHeight,L]; rw [abs_zero,add_zero,show 2*(d : ℝ)*2=4*d by ring,Real.log_mul (by norm_num) hd'.ne']
      linarith only [Real.log_le_self (by norm_num : (0 : ℝ)≤4),Real.log_le_log hd' hdY]
    have hroot : 1 ≤ Real.sqrt Y := (Real.one_le_sqrt.mpr hY₁)
    have hln : Real.log Y ≤ Real.sqrt Y*L^2 := by
      calc
        _ ≤ L := by dsimp [L]; linarith
        _ ≤ L^2 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1≤2)
        _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hroot
    apply (hχ (by exact_mod_cast hY₁) hd₀ (mem_filter.mp ha).2).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ C*Real.sqrt Y*L)) hln) hd'.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hdR hE)
    dsimp [E]; ring_nf; exact le_rfl)
  have hRpow := pow_le_pow_left₀ (Nat.cast_nonneg R) hRY 3
  rw [←Real.rpow_mul_natCast hy.le] at hRpow
  have hRoot := Real.sqrt_eq_rpow (Y : ℝ)
  have hPoly : L^2 ≤ 36*(Real.log Y)^2 := by
    have h := pow_le_pow_left₀ (zero_le_one.trans hL) (show L ≤ 6*Real.log Y by dsimp [L]; linarith only [hl]) 2
    nlinarith only [h]
  change ‖(Real.log (Y : ℝ))^(2 : ℝ)‖ ≤ 1/(40*A)*‖(Y : ℝ)^(5/16 : ℝ)‖ at hs
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)] at hs
  have htotal : (R : ℝ)^3*E ≤ (Y : ℝ)/40 := by
    calc
      _ ≤ (Y : ℝ)^((1/16 : ℝ)*(3:ℕ))*((C+1)*Real.sqrt Y*(36*(1/(40*A)*(Y : ℝ)^(5/16 : ℝ)))) := by
        apply mul_le_mul hRpow (mul_le_mul_of_nonneg_left (hPoly.trans (mul_le_mul_of_nonneg_left hs (by norm_num))) (by positivity : 0 ≤ (C+1)*Real.sqrt Y)) hE (Real.rpow_nonneg hy.le _)
      _ = ((C+1)*36/(40*A))*((Y : ℝ)^((1/16 : ℝ)*(3:ℕ))*(Y : ℝ)^(1/2:ℝ)*(Y : ℝ)^(5/16:ℝ)) := by rw [hRoot]; ring
      _ = _ := by rw [←Real.rpow_add hy,←Real.rpow_add hy,show (1/16:ℝ)*(3:ℕ)+1/2+5/16=1 by norm_num,Real.rpow_one]; dsimp [A]; field_simp
  have hpos := singular_floor hR hbad.2.1
  have hlow := Complex.abs_re_le_norm (convolution (primeModel R) Y v-(∑ d ∈ Icc 1 R,coefficient d v)*((Y : ℂ)/3))
  have hdiff := (abs_le.mp (hlow.trans (happrox.trans htotal))).1
  have he : GoldbachDensityTransfer.exceptional v := ⟨hbad.1,Nat.even_iff.mp hbad.2.1,zero_pairs_of_bad hbad⟩
  have hprime := (Complex.re_le_norm _).trans ((convolution_actual hv).trans (hN v ((le_max_right 1 N).trans (hY.trans hv)) he))
  rw [Complex.sub_re] at hdiff ⊢
  have hm : ((∑ d ∈ Icc 1 R,coefficient d v)*((Y : ℂ)/3)).re=(∑ d ∈ Icc 1 R,coefficient d v).re*((Y : ℝ)/3) := by
    rw [show (Y : ℂ)/3=(((Y : ℝ)/3 : ℝ) : ℂ) by push_cast; rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hm] at hdiff
  have hvR : (v : ℝ) ≤ 16*Y := by exact_mod_cast hv'
  nlinarith only [hdiff,hprime,hvR,mul_le_mul_of_nonneg_right hpos (by positivity : 0 ≤ (Y : ℝ)/3)]

private theorem numerator_card (d : ℕ) : ((range d).filter fun a => a.Coprime d).card=d.totient := by
  rw [Nat.totient_eq_card_coprime]; congr 1; ext a; simp only [mem_filter,Nat.coprime_comm]

private theorem norm_row {d : ℕ} (hd : 0 < d) (n : ℕ) : ‖row d n‖ ≤ 1 := by
  have hp : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  rw [row,norm_mul,Complex.norm_conj,ram_sum]
  apply (mul_le_mul (amplitude_bound _ hd) (norm_sum_le ..) (norm_nonneg _) (by positivity)).trans
  simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one,numerator_card]; exact (one_div_mul_cancel hp.ne').le

private theorem translated_wave {d : ℕ} [NeZero d] (a x m j : ℕ) :
    wave d a (x+m*j)=wave d a x*(wave d a m)^j := by
  simp only [wave_std,Nat.cast_add,Nat.cast_mul,mul_add,AddChar.map_add_eq_mul]
  rw [←AddChar.map_nsmul_eq_pow]; congr 2; rw [nsmul_eq_mul]; ring

private theorem geometric_prefix {z : ℂ} {d : ℕ} (hd : 0 < d) (hz : ‖z‖=1) (hneq : z≠1) (hperiod : z^d=1) (J : ℕ) :
    ‖∑ j ∈ range J,z^j‖ ≤ d := by
  have hpow : z^J=z^(J.mod d) := calc
    z^J=z^(d*(J/d)+J.mod d) := congrArg (z^·) (Nat.div_add_mod J d).symm
    _ = _ := by rw [pow_add,pow_mul,hperiod,one_pow,one_mul]
  rw [geom_sum_eq hneq,hpow,←geom_sum_eq hneq]
  apply (norm_sum_le ..).trans
  simp only [norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt J hd).le

private theorem wave_prefix {d m a : ℕ} (hd : 0 < d) (ha : a.Coprime d) (hnd : ¬d ∣ m) (x J : ℕ) :
    ‖∑ j ∈ range J, wave d a (x+m*j)‖ ≤ d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hn : wave d a m≠1 := by
    rw [wave_std,←AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=d)),Ne,ZMod.injective_stdAddChar.eq_iff]
    exact fun h => hnd ((ZMod.natCast_eq_zero_iff m d).mp (((ZMod.isUnit_iff_coprime _ _).mpr ha).mul_right_eq_zero.mp h))
  have hp : (wave d a m)^d=1 := by
    rw [wave_std,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  simp only [translated_wave,←mul_sum,norm_mul,norm_wave,one_mul]
  exact geometric_prefix hd (norm_wave ..) hn hp J

private theorem row_prefix {d m : ℕ} (hd : 0 < d) (hnd : ¬d ∣ m) (x J : ℕ) :
    ‖∑ j ∈ range J,row d (x+m*j)‖ ≤ d := by
  let A := (range d).filter (fun a => a.Coprime d)
  have hh : (∑ j ∈ range J,row d (x+m*j))=amplitude d*conj (∑ a ∈ A,∑ j ∈ range J,wave d a (x+m*j)) := by
    simp only [row,ram_sum,←mul_sum,←map_sum]; rw [sum_comm]
  rw [hh,norm_mul,Complex.norm_conj]
  apply (mul_le_mul (amplitude_bound _ hd) (norm_sum_le ..) (norm_nonneg _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => wave_prefix hd (mem_filter.mp ha).2 hnd x J) (by positivity : 0 ≤ 1/(d.totient : ℝ))).trans
  rw [sum_const,nsmul_eq_mul]; change 1/(d.totient : ℝ)*(((((range d).filter fun a => a.Coprime d).card : ℕ) : ℝ)*d) ≤ d
  rw [numerator_card,←mul_assoc,one_div_mul_cancel (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)).ne',one_mul]

private theorem row_constant {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m) (x j : ℕ) : row d (x+m*j)=row d x := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have he : (m : ZMod d)=0 := (ZMod.natCast_eq_zero_iff m d).mpr hdm
  simp only [row,ram_sum,wave_std,Nat.cast_add,Nat.cast_mul,he,zero_mul,add_zero]

/-- The truncated Ramanujan model on any progression equals the contribution
of its constant rows, with error at most the square of the cutoff. -/
theorem truncated_stride (R m x J : ℕ) :
    ‖(∑ j ∈ range J,primeModel R (x+m*j))-(J : ℂ)*(∑ d ∈ (Icc 1 R).filter (fun d => d ∣ m),row d x)‖ ≤ (R : ℝ)^2 := by
  let S := Icc 1 R
  let P (d : ℕ) := ∑ j ∈ range J,row d (x+m*j)
  have hs : (∑ j ∈ range J,primeModel R (x+m*j))=∑ d ∈ S,P d := by
    change (∑ j ∈ range J,∑ d ∈ S,row d (x+m*j))=_; rw [sum_comm]
  have hkeep : (∑ d ∈ S.filter (fun d => d ∣ m),P d)=(J : ℂ)*∑ d ∈ S.filter (fun d => d ∣ m),row d x := by
    rw [Finset.mul_sum]; apply sum_congr rfl; intro d hd; dsimp [P]
    simp only [row_constant (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2,sum_const,card_range,nsmul_eq_mul]
  rw [hs,←hkeep,←sum_filter_add_sum_filter_not S (fun d => d ∣ m) P,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _d ∈ S.filter (fun d => ¬d ∣ m), (R : ℝ) := sum_le_sum fun d hd => (row_prefix (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2 x J).trans (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pow_two]; apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (card_le_card (filter_subset _ S)).trans_eq (by dsimp [S]; simp)


private theorem wave_power {d : ℕ} [NeZero d] (a j : ℕ) : wave d a j=(wave d a 1)^j := by
  simpa only [one_mul,zero_add,show wave d a 0=1 by rw [wave_std,Nat.cast_zero,mul_zero,AddChar.map_zero_eq_one],one_mul] using translated_wave (d:=d) a 0 1 j

private theorem wave_orthogonal {d : ℕ} (hd : 0 < d) {a b : ℕ} (ha : a<d) (hb : b<d) :
    (∑ k ∈ range d,wave d a k*conj (wave d b k))=if a=b then (d : ℂ) else 0 := by
  by_cases hab : a=b
  · subst b; simp only [Complex.mul_conj',norm_wave,Complex.ofReal_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
  let _ : NeZero d := ⟨hd.ne'⟩
  let z := wave d a 1*conj (wave d b 1)
  have hn : z≠1 := by
    dsimp only [z]; rw [←Complex.inv_eq_conj (norm_wave ..),←div_eq_mul_inv,Ne,div_eq_one_iff_eq ((norm_ne_zero_iff.mp (by rw [norm_wave]; norm_num)))]
    intro he; simp only [wave_std,Nat.cast_one,mul_one,ZMod.injective_stdAddChar.eq_iff] at he
    exact hab (by simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he)
  have hpow (a : ℕ) : (wave d a 1)^d=1 := by rw [←wave_power,wave_std,ZMod.natCast_self,mul_zero,AddChar.map_zero_eq_one]
  have hp : z^d=1 := by dsimp only [z]; rw [mul_pow,←map_pow,hpow,hpow,map_one,mul_one]
  have hz (k : ℕ) : wave d a k*conj (wave d b k)=z^k := by rw [wave_power (j:=k),wave_power (a:=b) (j:=k),map_pow]; exact (mul_pow ..).symm
  simp only [hz,geom_sum_eq hn,hp,sub_self,zero_div,ite_eq_right hab]

/-- Parseval for a finite list of coefficients at distinct natural residues. -/
private theorem finite_parseval {d : ℕ} (hd : 0 < d) (A : Finset ℕ) (hA : A ⊆ range d) (f : ℕ → ℂ) :
    (∑ k ∈ range d,‖∑ a ∈ A,f a*wave d a k‖^2)=(d : ℝ)*∑ a ∈ A,‖f a‖^2 := by
  let F (k : ℕ) := ∑ a ∈ A,f a*wave d a k
  have hpoint (k : ℕ) : F k*conj (F k)=∑ a ∈ A,∑ b ∈ A,(f a*conj (f b))*(wave d a k*conj (wave d b k)) := by
    dsimp only [F]; simp only [map_sum,map_mul,Finset.sum_mul_sum]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  have he : (∑ k ∈ range d,F k*conj (F k))=(d : ℂ)*∑ a ∈ A,f a*conj (f a) := by
    simp only [hpoint]; rw [sum_comm,Finset.mul_sum]; apply sum_congr rfl; intro a ha
    rw [sum_comm]; simp_rw [←mul_sum]; apply (sum_eq_single_of_mem a ha ?_).trans
    · rw [wave_orthogonal hd (mem_range.mp (hA ha)) (mem_range.mp (hA ha)),ite_eq_left rfl]; ring
    · intro b hb hba; rw [wave_orthogonal hd (mem_range.mp (hA ha)) (mem_range.mp (hA hb)),ite_eq_right hba.symm,mul_zero]
  have hc := congrArg Complex.re he
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul] at hc
  exact hc

private theorem row_period_mass {d : ℕ} (hd : 0 < d) : (∑ n ∈ range d,‖row d n‖^2) ≤ (d : ℝ)/d.totient := by
  let A := (range d).filter (fun a => a.Coprime d)
  have he := finite_parseval hd A (filter_subset _ _) (fun _ => (1:ℂ))
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  change (∑ k ∈ range d, ‖∑ a ∈ A,wave d a k‖^2)=(d : ℝ)*A.card at he
  have hp : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  simp only [row,norm_mul,Complex.norm_conj,mul_pow,←mul_sum,ram_sum]
  rw [he,show A.card=d.totient from numerator_card d]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (amplitude_bound _ hd) 2) (by positivity : 0 ≤ (d : ℝ)*d.totient)).trans_eq
  field_simp

set_option maxHeartbeats 600000 in
private theorem row_interval_mass {d : ℕ} (hd : 0 < d) (X : ℕ) :
    (∑ n ∈ range X,‖row d n‖^2) ≤ ((X : ℝ)+d)/d.totient := by
  let F (n : ℕ) := ‖row d n‖^2
  have periods (k : ℕ) : (∑ n ∈ range (k*d),F n)=(k : ℝ)*∑ n ∈ range d,F n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      apply congrArg (fun z : ℝ => (k : ℝ)*(∑ n ∈ range d,F n)+z)
      apply sum_congr rfl; intro n _; dsimp only [F]; rw [show k*d+n=n+d*k by ring, row_constant hd (dvd_refl _) n k]
  have hh : X ≤ (X/d+1)*d := by have := Nat.div_add_mod X d; have := Nat.mod_lt X hd; rw [Nat.add_mul,one_mul,Nat.mul_comm (X/d) d]; omega
  apply (sum_le_sum_of_subset_of_nonneg (range_mono hh) (f:=F) (fun n _ _ => sq_nonneg ‖row d n‖)).trans
  change (∑ n ∈ range ((X/d+1)*d),F n) ≤ _
  rw [periods]; apply (mul_le_mul_of_nonneg_left (row_period_mass hd) (Nat.cast_nonneg _)).trans
  rw [←mul_div_assoc]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast; nlinarith only [show ((X/d : ℕ) : ℝ)*d ≤ X by exact_mod_cast Nat.div_mul_le_self X d]

private theorem prime_factor_count {m : ℕ} (hm : 0 < m) : (m.primeFactors.card : ℝ) ≤ 2*Real.log m := by
  have hh : 2^m.primeFactors.card ≤ m := by
    rw [←prod_const (s:=m.primeFactors) 2]
    exact (prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
  have he := Real.log_le_log (by positivity : (0:ℝ)<2^m.primeFactors.card) (by exact_mod_cast hh : (2:ℝ)^m.primeFactors.card ≤ m)
  rw [Real.log_pow] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) m.primeFactors.card)]

private theorem divisor_product {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ m.divisors.filter Squarefree,(d : ℝ)^(-(1/4):ℝ))=∏ p ∈ m.primeFactors, (1+(p : ℝ)^(-(1/4):ℝ)) := by
  rw [Nat.sum_divisors_filter_squarefree hm.ne',prod_one_add]
  have hs : (UniqueFactorizationMonoid.normalizedFactors m).toFinset=m.primeFactors := by rw [Nat.factors_eq]; rfl
  rw [hs]; apply sum_congr rfl; intro s _; rw [prod_val,Nat.cast_prod,Real.finsetProd_rpow s (fun i : ℕ => (i : ℝ)) (fun i _ => Nat.cast_nonneg _)]; rfl

private theorem small_divisor_product {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : 1 ≤ l) (hmℓ : Real.log m ≤ l) :
    (∑ d ∈ m.divisors.filter Squarefree,(d : ℝ)^(-(1/4):ℝ)) ≤ Real.exp (3*l^(4/5:ℝ)) := by
  let B := l^(4/5 : ℝ)
  let w (p : ℕ) := (p : ℝ)^(-(1/4) : ℝ)
  let small : Finset ℕ := m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ B)
  let large : Finset ℕ := m.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ B)
  have hl₀ := zero_lt_one.trans_le hl
  have hB : 0 < B := Real.rpow_pos_of_pos hl₀ _
  have hsmall : (small.card : ℝ) ≤ B := by
    have hsub : small ⊆ Icc 1 ⌊B⌋₊ := fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,Nat.le_floor (mem_filter.mp hp).2⟩
    have hh : small.card ≤ ⌊B⌋₊ := (card_le_card hsub).trans_eq (by simp)
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hB.le)
  have hcount : (large.card : ℝ) ≤ 2*l := (Nat.cast_le.mpr (show large.card ≤ m.primeFactors.card from card_le_card (filter_subset _ _))).trans ((prime_factor_count hm).trans (mul_le_mul_of_nonneg_left hmℓ (by norm_num)))
  have hsmall_sum : (∑ p ∈ small,w p) ≤ B := by
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun p hp => Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos) (by norm_num))).trans
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hsmall
  have hbpow : B^(-(1/4):ℝ)=l^(-(1/5):ℝ) := by dsimp [B]; rw [←Real.rpow_mul hl₀.le]; norm_num
  have hlarge_sum : (∑ p ∈ large,w p) ≤ 2*B := by
    apply (sum_le_sum (g:=fun _ => B^(-(1/4):ℝ)) (fun p hp => Real.rpow_le_rpow_of_nonpos hB (le_of_not_ge (mem_filter.mp hp).2) (by norm_num))).trans
    rw [sum_const,nsmul_eq_mul,hbpow]
    apply (mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hl₀.le _)).trans_eq
    have hh : l*l^(-(1/5):ℝ)=B := by
      calc
        _ = l^(1:ℝ)*l^(-(1/5):ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hl₀]; dsimp [B]; norm_num
    rw [mul_assoc,hh]
  have hs : (∑ p ∈ m.primeFactors,w p) ≤ 3*B := by
    rw [←sum_filter_add_sum_filter_not m.primeFactors (fun p : ℕ => (p : ℝ)≤B) w]
    change (∑ p ∈ small,w p)+(∑ p ∈ large,w p) ≤ 3*B
    linarith only [hsmall_sum,hlarge_sum]
  rw [divisor_product hm]; apply le_trans _ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]; apply prod_le_prod₀ (fun p _ => by positivity)
  intro p _; simpa [w,add_comm] using Real.add_one_le_exp (w p)

/-- Discarding squarefree divisors larger than an exponential in a fractional
power of the logarithm saves a power of that cutoff, uniformly in the stride. -/
theorem divisor_tail : ∀ᶠ l : ℝ in atTop, ∀ (m R : ℕ), 0 < m → Real.log m ≤ l → Real.exp (l^(9/10:ℝ)) ≤ R →
    (∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ R<d),(d : ℝ)^(-(1/2):ℝ)) ≤ (R : ℝ)^(-(1/8):ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop 24] with l hl hlarge m R hm hmℓ hR
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ : 0 < (R : ℝ) := (Real.exp_pos _).trans_le hR
  have hpow : 24*l^(4/5:ℝ) ≤ l^(9/10:ℝ) := by
    apply (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hl₀.le _)).trans_eq
    rw [←Real.rpow_add hl₀]; norm_num
  have hlog := Real.log_le_log (Real.exp_pos _) hR
  rw [Real.log_exp] at hlog
  have hprod : Real.exp (3*l^(4/5:ℝ)) ≤ (R : ℝ)^(1/8:ℝ) := by rw [Real.rpow_def_of_pos hR₀]; apply Real.exp_le_exp.mpr; linarith only [hpow,hlog]
  let S := m.divisors.filter (fun d => Squarefree d ∧ R<d)
  have hsum : (∑ d ∈ S,(d : ℝ)^(-(1/2):ℝ)) ≤ (R : ℝ)^(-(1/4):ℝ)*∑ d ∈ m.divisors.filter Squarefree,(d : ℝ)^(-(1/4):ℝ) := by
    rw [Finset.mul_sum]
    apply (sum_le_sum (g:=fun d : ℕ => (R : ℝ)^(-(1/4):ℝ)*(d : ℝ)^(-(1/4):ℝ)) (fun d hd => ?_)).trans
    · exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.1⟩) (fun _ _ _ => by positivity)
    · have hD : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
      rw [show (-(1/2):ℝ)= -(1/4)+ -(1/4) by norm_num,Real.rpow_add hD]
      apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR₀ (Nat.cast_le.mpr (mem_filter.mp hd).2.2.le) (by norm_num)) (Real.rpow_nonneg hD.le _)
  apply hsum.trans ((mul_le_mul_of_nonneg_left ((small_divisor_product hm hl hmℓ).trans hprod) (Real.rpow_nonneg hR₀.le _)).trans_eq ?_)
  rw [←Real.rpow_add hR₀]; norm_num
private def reducedDensity (m x : ℕ) : ℝ := if x.Coprime m then (m : ℝ)/m.totient else 0
private def mangoldtSum (m J x : ℕ) : ℝ := ∑ j ∈ range J,vonMangoldt (x+m*(j+1))

private theorem unit_total (m X : ℕ) [NeZero m] (f : ℕ → ℝ) :
    (∑ a : (ZMod m)ˣ,∑ x ∈ Progressions.classStarts a X,f x)=∑ x ∈ (Icc X (2*X)).filter (fun x => x.Coprime m),f x := by
  simp only [Progressions.classStarts,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro x _
  by_cases hx : x.Coprime m
  · have hu := (ZMod.isUnit_iff_coprime x m).mpr hx
    rw [ite_eq_left hx,sum_eq_single_of_mem hu.unit (mem_univ _) (fun b _ hne => ite_eq_right (fun h : (x : ZMod m)=b => hne (Units.ext (h.symm.trans hu.unit_spec.symm))))]
    exact ite_eq_left hu.unit_spec.symm
  · rw [ite_eq_right hx]; apply sum_eq_zero; intro a _; exact ite_eq_right (fun h : (x : ZMod m)=a => hx ((ZMod.isUnit_iff_coprime _ _).mp (h ▸ a.isUnit)))

private theorem nonunit_mangoldt {m X J : ℕ} (hm : 0 < m) (hJ : 0 < J) (hsize : 3*m*J ≤ X) :
    (∑ x ∈ (Icc X (2*X)).filter (fun x => ¬x.Coprime m),(mangoldtSum m J x)^2) ≤ 18*(X:ℝ)*J*(1+Real.log X)^4 := by
  let S := (Icc X (2*X)).filter (fun x : ℕ => ¬x.Coprime m)
  let L := 1+Real.log X
  let B := Real.log ((3*X:ℕ):ℝ)
  have hmJ : m*J ≤ X := (by nlinarith only [hsize,Nat.zero_le (m*J)] : m*J ≤ X)
  have hJX := (Nat.le_mul_of_pos_left J hm).trans hmJ
  have hmX := (Nat.le_mul_of_pos_right m hJ).trans hmJ
  have hX := hJ.trans_le hJX
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans_le hx₁
  have hB : 0 ≤ B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*X by omega))
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hx₁]
  have hB' : B ≤ 3*L := by dsimp [B,L]; rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx₀.ne']; linarith only [Real.log_le_self (by norm_num : (0:ℝ)≤3),Real.log_nonneg hx₁]
  have hcnt : (m.primeFactors.card : ℝ) ≤ 2*L := by
    have h := prime_factor_count hm
    apply h.trans; dsimp [L]; linarith only [Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmX : (m:ℝ)≤X)]
  have hindex (x j : ℕ) (hx : x ∈ S) (hj : j ∈ range J) : x+m*(j+1) ≤ 3*X := by
    have h : m*(j+1) ≤ X := (Nat.mul_le_mul_left m (Nat.succ_le_of_lt (mem_range.mp hj))).trans hmJ
    have hh := (mem_Icc.mp (mem_filter.mp hx).1).2; omega
  have hpoint (x : ℕ) (hx : x ∈ S) : mangoldtSum m J x ≤ J*B := by
    apply (sum_le_sum (g:=fun _ => B) (fun j hj => vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (Nat.add_pos_right x (Nat.mul_pos hm (Nat.succ_pos j)))) (Nat.cast_le.mpr (hindex x j hx hj))))).trans_eq
    simp [B]
  have hmass : (∑ x ∈ S,mangoldtSum m J x) ≤ (J : ℝ)*(m.primeFactors.card*B) := by
    simp only [mangoldtSum]; rw [sum_comm]; apply (sum_le_sum (g:=fun _ => (m.primeFactors.card : ℝ)*B) (fun j hj => ?_)).trans_eq
    · simp
    · let shift (x : ℕ) := x+m*(j+1)
      have hi : Set.InjOn shift (S : Set ℕ) := fun _ _ _ _ h => Nat.add_right_cancel h
      have hsub : S.image shift ⊆ (range (3*X+1)).filter (fun n => ¬n.Coprime m) := by
        rintro _ hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hindex x j hx hj)),fun h => (mem_filter.mp hx).2 ((Nat.coprime_add_mul_left_left ..).mp h)⟩
      calc
        _ = ∑ n ∈ S.image shift, vonMangoldt n := (sum_image (f:=fun n => vonMangoldt n) hi).symm
        _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans (GoldbachDensityProgression.sum_vonMangoldt_not_coprime_le _ _ hm (by omega))
  have hJ₀ := Nat.cast_nonneg (α:=ℝ) J
  calc
    _ ≤ ∑ x ∈ S, mangoldtSum m J x*(J*B) := sum_le_sum fun x hx => by rw [pow_two]; apply mul_le_mul_of_nonneg_left (hpoint x hx); exact sum_nonneg fun _ _ => vonMangoldt_nonneg
    _ ≤ (J : ℝ)*(m.primeFactors.card*B)*(J*B) := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hmass (mul_nonneg hJ₀ hB)
    _ ≤ (J : ℝ)*(2*L*(3*L))*((X : ℝ)*(3*L)) := by gcongr
    _ = 18*(X : ℝ)*J*L^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3≤4)) (by positivity)

/-- The discrete Selberg bound including starts in every residue class. -/
theorem all_start_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) : ∃ C : ℝ, 0 < C ∧
    ∀ (m X J : ℕ), 0 < m → 0 < J → 3*m*J ≤ X →
      (∑ x ∈ Icc X (2*X),(mangoldtSum m J x-(J : ℝ)*reducedDensity m x)^2) ≤ C*X*J*(1+Real.log X)^4 := by
  obtain ⟨C,hC,h⟩ := Progressions.reduced_prefix_variance hf cut
  refine ⟨C+18,by positivity,?_⟩
  intro m X J hm hJ hsize; let _ : NeZero m := ⟨hm.ne'⟩
  have hunit := h m X J hJ hsize
  rw [unit_total] at hunit
  let S := Icc X (2*X)
  let F (x : ℕ) := (mangoldtSum m J x-(J : ℝ)*reducedDensity m x)^2
  have hu : (∑ x ∈ S.filter (fun x => x.Coprime m),F x)=∑ x ∈ S.filter (fun x => x.Coprime m),(Progressions.prefixError m J x)^2 := by
    apply sum_congr rfl; intro x hx; dsimp only [F,reducedDensity,mangoldtSum,Progressions.prefixError]; rw [ite_eq_left (mem_filter.mp hx).2]; ring
  have hn : (∑ x ∈ S.filter (fun x => ¬x.Coprime m),F x)=∑ x ∈ S.filter (fun x => ¬x.Coprime m),(mangoldtSum m J x)^2 := by
    apply sum_congr rfl; intro x hx; dsimp only [F,reducedDensity]; rw [ite_eq_right (mem_filter.mp hx).2,mul_zero,sub_zero]
  change (∑ x ∈ S,F x) ≤ _
  rw [←sum_filter_add_sum_filter_not S (fun x => x.Coprime m) F,hu,hn]
  apply (add_le_add hunit (nonunit_mangoldt hm hJ hsize)).trans_eq; ring

private theorem family_square {ι κ : Type*} (S : Finset ι) (A : Finset κ) (f : ι → κ → ℂ) (w : κ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ d ∈ A,0 ≤ w d) (h : ∀ d ∈ A,(∑ x ∈ S,‖f x d‖^2) ≤ M*(w d)^2) :
    (∑ x ∈ S,‖∑ d ∈ A,f x d‖^2) ≤ M*(∑ d ∈ A,w d)^2 := by
  have hr (d : κ) (hd : d ∈ A) : Real.sqrt (∑ x ∈ S,‖f x d‖^2) ≤ Real.sqrt M*w d := by
    simpa only [Real.sqrt_mul hM,Real.sqrt_sq (hw d hd)] using Real.sqrt_le_sqrt (h d hd)
  have hp (d e : κ) (hd : d ∈ A) (he : e ∈ A) : (∑ x ∈ S,‖f x d‖*‖f x e‖) ≤ M*(w d*w e) := by
    apply (Real.sum_mul_le_sqrt_mul_sqrt S (fun x => ‖f x d‖) (fun x => ‖f x e‖)).trans
    apply (mul_le_mul (hr d hd) (hr e he) (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hw d hd))).trans_eq
    rw [show Real.sqrt M*w d*(Real.sqrt M*w e)=(Real.sqrt M)^2*(w d*w e) by ring,Real.sq_sqrt hM]
  apply (sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A (f x)) 2)).trans
  simp only [pow_two,Finset.mul_sum,Finset.sum_mul]; rw [sum_comm]; apply sum_le_sum; intro d hd
  rw [sum_comm]; exact sum_le_sum (fun e he => hp e d he hd)

private theorem row_squarefree {d : ℕ} (hd : 0 < d) (hs : ¬Squarefree d) (x : ℕ) : row d x=0 := by
  simp only [row,amplitude,ram_one_moebius d hd,moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_div,zero_mul]

private def missingDivisors (R m : ℕ) := m.divisors.filter (fun d => Squarefree d ∧ R<d)

private theorem split_rows {m : ℕ} (hm : 0 < m) (R x : ℕ) :
    (reducedDensity m x : ℂ)=(∑ d ∈ (Icc 1 R).filter (fun d => d ∣ m),row d x)+∑ d ∈ missingDivisors R m,row d x := by
  have hden : (reducedDensity m x : ℂ)=∑ d ∈ m.divisors,row d x := by
    have hh := complete_stride m x hm
    change (∑ d ∈ m.divisors,row d x)=_ at hh
    rw [hh]; dsimp only [reducedDensity]; split <;> push_cast <;> rfl
  have hkeep : m.divisors.filter (fun d => d≤R)=(Icc 1 R).filter (fun d => d ∣ m) := by
    ext d; simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,hm.ne'⟩,h.1.2⟩⟩
  rw [hden,←sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ R) (fun d => row d x),hkeep]
  apply congrArg (fun z : ℂ => _ + z)
  let S := m.divisors.filter (fun d => ¬d≤R)
  have hin : S.filter Squarefree=missingDivisors R m := by ext d; simp only [S,missingDivisors,mem_filter,not_le]; tauto
  rw [←hin]; exact (sum_filter_of_ne (fun d hd hz => by by_contra hf; exact hz (row_squarefree (Nat.pos_of_mem_divisors (mem_filter.mp hd).1) hf x))).symm

private def modelSum (R m J x : ℕ) := ∑ j ∈ range J,primeModel R (x+m*(j+1))

private theorem model_point {m : ℕ} (hm : 0 < m) (R x J : ℕ) :
    ‖modelSum R m J x-(J : ℂ)*(reducedDensity m x : ℂ)‖ ≤ (R : ℝ)^2+(J : ℝ)*‖∑ d ∈ missingDivisors R m,row d x‖ := by
  let D := (Icc 1 R).filter (fun d => d ∣ m)
  have hshift : modelSum R m J x=∑ j ∈ range J,primeModel R (x+m+m*j) := by
    apply sum_congr rfl; intro j _; congr 1; ring
  have he : (∑ d ∈ D,row d (x+m))=∑ d ∈ D,row d x := by
    apply sum_congr rfl; intro d hd; simpa only [mul_one] using row_constant (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2 x 1
  have hh := truncated_stride R m (x+m) J
  change ‖(∑ j ∈ range J,primeModel R (x+m+m*j))-(J : ℂ)*∑ d ∈ D,row d (x+m)‖ ≤ _ at hh
  rw [←hshift,he] at hh
  rw [split_rows hm R x,mul_add,←sub_sub]
  exact (norm_sub_le ..).trans (add_le_add hh (by rw [norm_mul,Complex.norm_natCast]))

private theorem single_row_square {d X : ℕ} (hd : 0 < d) (hdX : d ≤ X) {l : ℝ} (hl : 1 ≤ l) (hℓ : Real.log X ≤ l) :
    (∑ n ∈ Icc X (2*X),‖row d n‖^2) ≤ (64*(X : ℝ)*l)*((d : ℝ)^(-(1/2):ℝ))^2 := by
  have hsub : Icc X (2*X) ⊆ range (2*X+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hx := hd.trans_le hdX
  have hxR := (Nat.cast_pos.mpr hx : (0:ℝ)<X)
  have hdR := (Nat.cast_pos.mpr hd : (0:ℝ)<d)
  have hφ := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd) : (0:ℝ)<d.totient)
  have hlog : Real.log ((d+2:ℕ):ℝ) ≤ 4*l := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<d+2)) (Nat.cast_le.mpr (by omega : d+2 ≤ 3*X) : ((d+2:ℕ):ℝ) ≤ (3*X:ℕ))
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hxR.ne'] at hh
    linarith only [hh,hl,hℓ,Real.log_le_self (by norm_num : (0:ℝ) ≤ 3)]
  have hratio := (DeepThreeQuarters.totient_ratio_le_four_log d hd).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg ‖row d n‖)).trans ((row_interval_mass hd (2*X+1)).trans ?_)
  have htop : (((2*X+1:ℕ):ℝ)+d) ≤ 4*X := by exact_mod_cast (by omega : 2*X+1+d ≤ 4*X)
  apply (div_le_div_of_nonneg_right htop hφ.le).trans
  have hpow : ((d : ℝ)^(-(1/2):ℝ))^2=(d : ℝ)⁻¹ := by rw [←Real.rpow_mul_natCast hdR.le]; norm_num [Real.rpow_neg_one]
  rw [hpow,←div_eq_mul_inv,div_le_div_iff₀ hφ hdR]
  have h := (div_le_iff₀ hφ).mp hratio
  nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*(X : ℝ))]

private theorem tail_square {m X R : ℕ} (hm : 0 < m) (hmX : m ≤ X) {l : ℝ} (hl : 1 ≤ l) (hℓ : Real.log X ≤ l)
    (hweight : (∑ d ∈ missingDivisors R m,(d : ℝ)^(-(1/2):ℝ)) ≤ (R : ℝ)^(-(1/8):ℝ)) :
    (∑ x ∈ Icc X (2*X),‖∑ d ∈ missingDivisors R m,row d x‖^2) ≤ (64*(X : ℝ)*l)*((R : ℝ)^(-(1/8):ℝ))^2 := by
  let w (d : ℕ) := (d : ℝ)^(-(1/2):ℝ)
  apply (family_square (Icc X (2*X)) (missingDivisors R m) (fun x d => row d x) w (by positivity : 0 ≤ 64*(X : ℝ)*l) (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_).trans
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _) hweight 2) (by positivity)
  · intro d hd; have hdiv := (mem_filter.mp hd).1
    exact single_row_square (Nat.pos_of_mem_divisors hdiv) ((Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hdiv)).trans hmX) hl hℓ

/-- Difference between the truncated Ramanujan density and the Mangoldt weight. -/
def difference (R n : ℕ) := primeModel R n-(vonMangoldt n : ℂ)

private theorem square_three {a b c t : ℝ} (ht : 0 ≤ t) (h : t ≤ a+b+c) : t^2 ≤ 3*(a^2+b^2+c^2) := by
  have hh := pow_le_pow_left₀ ht h 2
  nlinarith only [hh,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

/-- Uniform discrete mean square for the discrepancy of the compact model
on progressions of length R^5, including nonunit starting points. -/
theorem difference_variance (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l : ℝ in atTop, ∀ (m X R : ℕ), 0 < m → 3*m*R^5 ≤ X →
      Real.log X ≤ l → Real.exp (l^(9/10:ℝ)) ≤ R →
      (∑ x ∈ Icc X (2*X),‖∑ j ∈ range (R^5),difference R (x+m*(j+1))‖^2) ≤
        K*(X : ℝ)*((R^5:ℕ):ℝ)^2*(1+l)^4*(R : ℝ)^(-(1/4):ℝ) := by
  obtain ⟨C,hC,hactual⟩ := all_start_variance hf cut
  refine ⟨3*(66+C),by positivity,?_⟩
  filter_upwards [divisor_tail,eventually_ge_atTop (1:ℝ)] with l htail hl m X R hm hsize hℓ hR
  let J := R^5
  let V := (R : ℝ)^(-(1/4):ℝ)
  let U := (J : ℝ)^2*V
  let L := (1+l)^4
  let S := Icc X (2*X)
  let t (x : ℕ) := ‖∑ d ∈ missingDivisors R m,row d x‖
  let e (x : ℕ) := mangoldtSum m J x-(J : ℝ)*reducedDensity m x
  have hR₁ : 1 ≤ (R : ℝ) := (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hl) _)).trans hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hJ₁ : 1 ≤ J := one_le_pow₀ (by exact_mod_cast hR₁ : 1 ≤ R)
  have hmX := (Nat.le_mul_of_pos_right m hJ₁).trans (show m*J ≤ X by dsimp [J]; nlinarith only [hsize,Nat.zero_le (m*R^5)])
  have hX := hm.trans_le hmX
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans_le hx₁
  have hJR : (R : ℝ) ≤ J := by dsimp [J]; rw [Nat.cast_pow]; simpa only [pow_one] using (pow_le_pow_right₀ hR₁ (by decide : 1 ≤ 5))
  have hV : 0 ≤ V := Real.rpow_nonneg hR₀.le _
  have hRV : 1 ≤ (R : ℝ)*V := by
    calc
      _ ≤ (R : ℝ)^(1+ -(1/4):ℝ) := Real.one_le_rpow hR₁ (by norm_num)
      _ = _ := by rw [Real.rpow_add hR₀,Real.rpow_one]
  have hJ := hRV.trans (mul_le_mul_of_nonneg_right hJR hV)
  have hJU : (J : ℝ) ≤ U := by dsimp [U]; rw [pow_two,mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hJ
  have hR4 : (R : ℝ)^4 ≤ U := by apply le_trans _ hJU; dsimp [J]; rw [Nat.cast_pow]; exact pow_le_pow_right₀ hR₁ (by decide)
  have hL₁ : 1 ≤ L := one_le_pow₀ (by linarith only [hl] : 1 ≤ 1+l)
  have hlL : l ≤ L := by apply (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)).trans; simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1+l) (by decide : 1≤4)
  have hcard : (S.card : ℝ) ≤ 2*X := by dsimp [S]; rw [Nat.card_Icc]; exact_mod_cast (by omega : 2*X+1-X ≤ 2*X)
  have hW := htail m R hm ((Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmX : (m : ℝ)≤X)).trans hℓ) hR
  have hT := tail_square hm hmX hl hℓ hW
  have hpow : ((R : ℝ)^(-(1/8):ℝ))^2=V := by dsimp [V]; rw [←Real.rpow_mul_natCast hR₀.le]; norm_num
  rw [hpow] at hT
  change (∑ x ∈ S,(t x)^2) ≤ 64*(X : ℝ)*l*V at hT
  have hE := hactual m X J hm hJ₁ hsize
  have hp (x : ℕ) : ‖∑ j ∈ range J,difference R (x+m*(j+1))‖^2 ≤
      3*((R : ℝ)^4+(J : ℝ)^2*(t x)^2+(e x)^2) := by
    have heq : (∑ j ∈ range J,difference R (x+m*(j+1)))=(modelSum R m J x-(J : ℂ)*(reducedDensity m x : ℂ))-(e x : ℂ) := by
      dsimp only [difference,modelSum,e,mangoldtSum]; push_cast; rw [sum_sub_distrib]; ring
    rw [heq]; have hh : ‖(modelSum R m J x-(J : ℂ)*(reducedDensity m x : ℂ))-(e x : ℂ)‖ ≤ (R : ℝ)^2+(J : ℝ)*t x+‖(e x : ℂ)‖ := (norm_sub_le _ _).trans (add_le_add (model_point hm R x J) le_rfl)
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    apply (square_three (norm_nonneg _) hh).trans_eq
    rw [sq_abs]; ring
  have htop := (sum_le_sum fun x (_ : x ∈ S) => hp x)
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at htop
  have ha : (S.card : ℝ)*(R : ℝ)^4 ≤ 2*X*U*L := by
    apply (mul_le_mul hcard hR4 (by positivity) (by positivity)).trans (le_mul_of_one_le_right (by dsimp [U]; positivity) hL₁)
  have hb : (J : ℝ)^2*(∑ x ∈ S,(t x)^2) ≤ 64*X*U*L := by
    apply (mul_le_mul_of_nonneg_left hT (sq_nonneg _)).trans
    have hh := mul_le_mul_of_nonneg_left hlL (by dsimp [U]; positivity : 0 ≤ 64*(X : ℝ)*U)
    convert hh using 1; dsimp [U]; ring
  have hc : (∑ x ∈ S,(e x)^2) ≤ C*X*U*L := by
    apply hE.trans; exact mul_le_mul (mul_le_mul_of_nonneg_left hJU (by positivity)) (pow_le_pow_left₀ (by linarith only [Real.log_nonneg hx₁]) (by linarith only [hℓ]) 4) (by positivity) (by dsimp [U]; positivity)
  apply htop.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (by norm_num : (0:ℝ)≤3)).trans_eq ?_)
  dsimp [U,V,L,J]; ring

private theorem phase_norm (θ : ℝ) : ‖phase θ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]

private theorem phase_power (θ : ℝ) (r : ℕ) : (phase θ)^r=phase ((r : ℝ)*θ) := by
  unfold phase; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring

private theorem phase_int_shift (u : ℝ) (k : ℤ) : phase (u-(k : ℝ))=phase u := by
  have hh : phase (k : ℝ)=1 := by
    unfold phase; convert Complex.exp_int_mul_two_pi_mul_I k using 2; push_cast; ring
  have he : phase (u-(k : ℝ))=phase u/phase (k : ℝ) := by unfold phase; rw [←Complex.exp_sub]; congr 1; push_cast; ring
  rw [he,hh,div_one]

private theorem approximate_phase (θ : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q ∧ ‖(phase θ)^r-1‖ ≤ 2*Real.pi/Q := by
  obtain ⟨r,hr,hrQ,he⟩ := Real.exists_nat_abs_mul_sub_round_le θ hQ
  let u := (r : ℝ)*θ-(round ((r : ℝ)*θ) : ℝ)
  have hh : ‖phase u-1‖ ≤ 2*Real.pi*|u| := by
    unfold phase; rw [mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  refine ⟨r,hr,hrQ,?_⟩; rw [phase_power,←phase_int_shift ((r : ℝ)*θ) (round ((r : ℝ)*θ))]
  apply hh.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0≤2*Real.pi)).trans ?_)
  rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hQ) (by linarith)

private theorem rotation_powers {z : ℂ} (hz : ‖z‖=1) (j : ℕ) : ‖z^j-1‖ ≤ (j : ℝ)*‖z-1‖ := by
  rw [←geom_sum_mul z j,norm_mul]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le ..).trans; simp [norm_pow,hz]

/-- A finite Fourier sum along integer indices of a progression. -/
def windowSum (f : ℕ → ℂ) (q T x : ℕ) (z : ℂ) := ∑ i ∈ range T,f (x+q*i)*z^i

private theorem shifted_sum (f : ℕ → ℂ) (q T x h : ℕ) {z : ℂ} (hz : ‖z‖=1) {B : ℝ}
    (hb : ∀ i : ℕ, i < T+h → ‖f (x+q*i)‖ ≤ B) :
    ‖windowSum f q T x z-(∑ i ∈ range T,f (x+q*(h+i))*z^i)‖ ≤ 2*h*B+(T : ℝ)*B*‖z^h-1‖ := by
  let b (i : ℕ) := f (x+q*i)*z^i
  let Z := ∑ i ∈ range T,f (x+q*(h+i))*z^i
  have hn (i : ℕ) (hi : i<T+h) : ‖b i‖ ≤ B := by dsimp only [b]; rw [norm_mul,norm_pow,hz,one_pow,mul_one]; exact hb i hi
  have heq : (∑ i ∈ range T,b (h+i))=z^h*Z := by
    dsimp only [b,Z]; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [pow_add]; ring
  have he : windowSum f q T x z-z^h*Z=(∑ i ∈ range h,b i)-∑ i ∈ range h,b (T+i) := by
    have hh := (Finset.sum_range_add b T h).symm.trans ((congrArg (fun n : ℕ => ∑ i ∈ range n,b i) (Nat.add_comm T h)).trans (Finset.sum_range_add b h T))
    rw [heq] at hh; change (∑ i ∈ range T,b i)-_=_; linear_combination hh
  have hhead : ‖∑ i ∈ range h,b i‖ ≤ (h : ℝ)*B := by
    apply (norm_sum_le_of_le _ (fun i hi => hn i (by have := mem_range.mp hi; omega))).trans_eq; simp
  have hlast : ‖∑ i ∈ range h,b (T+i)‖ ≤ (h : ℝ)*B := by
    apply (norm_sum_le_of_le _ (fun i hi => hn _ (by have := mem_range.mp hi; omega))).trans_eq; simp
  have hZ : ‖Z‖ ≤ (T : ℝ)*B := by
    dsimp only [Z]; apply (norm_sum_le_of_le _ (n:=fun _ => B) (fun i hi => ?_)).trans_eq (by simp)
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]; exact hb _ (by have := mem_range.mp hi; omega)
  change ‖windowSum f q T x z-Z‖ ≤ _
  rw [show windowSum f q T x z-Z=(windowSum f q T x z-z^h*Z)+(z^h-1)*Z by ring]
  apply (norm_add_le ..).trans; rw [he,norm_mul,mul_comm ‖z^h-1‖]
  exact add_le_add ((norm_sub_le ..).trans ((add_le_add hhead hlast).trans_eq (by ring))) (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))

private theorem smooth_window (f : ℕ → ℂ) (q T x r J : ℕ) {z : ℂ} (hz : ‖z‖=1) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : ‖z^r-1‖ ≤ δ) (hb : ∀ i : ℕ,i<T+r*J → ‖f (x+q*i)‖ ≤ B) :
    ‖(J : ℂ)*windowSum f q T x z-(∑ i ∈ range T,z^i*∑ j ∈ range J,f (x+q*i+(q*r)*(j+1)))‖ ≤
      (J : ℝ)*(2*(r*J : ℕ)*B+(T : ℝ)*B*((J : ℝ)*δ)) := by
  let A := windowSum f q T x z
  let Z (j : ℕ) := ∑ i ∈ range T,f (x+q*(r*(j+1)+i))*z^i
  have hsum : (∑ i ∈ range T,z^i*∑ j ∈ range J,f (x+q*i+(q*r)*(j+1)))=∑ j ∈ range J,Z j := by
    simp only [Finset.mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
    rw [show x+q*(r*(j+1)+i)=x+q*i+(q*r)*(j+1) by ring,mul_comm]
  rw [hsum,show (J : ℂ)*windowSum f q T x z=∑ _j ∈ range J,A by simp [A],←sum_sub_distrib]
  apply (norm_sum_le_of_le _ (n:=fun _ => 2*((r*J : ℕ) : ℝ)*B+(T : ℝ)*B*((J : ℝ)*δ)) (fun j hj => ?_)).trans_eq (by simp only [sum_const,card_range,nsmul_eq_mul])
  have hjJ := Nat.succ_le_of_lt (mem_range.mp hj)
  have hh : r*(j+1) ≤ r*J := Nat.mul_le_mul_left r hjJ
  have hrot : ‖z^(r*(j+1))-1‖ ≤ (J : ℝ)*δ := by
    rw [pow_mul]; apply (rotation_powers (by rw [norm_pow,hz,one_pow] : ‖z^r‖=1) (j+1)).trans
    exact mul_le_mul (Nat.cast_le.mpr hjJ) hδ (norm_nonneg _) (Nat.cast_nonneg _)
  apply (shifted_sum f q T x (r*(j+1)) hz (fun i hi => hb i (by omega))).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hB) (mul_le_mul_of_nonneg_left hrot (mul_nonneg (Nat.cast_nonneg _) hB))

/-- Averaging translates by a near-period of the phase reduces every local
Fourier moment to the same unweighted progression estimate. -/
private theorem window_variance (f : ℕ → ℂ) (q T J r : ℕ) (S : Finset ℕ) {z : ℂ} (hz : ‖z‖=1) {B δ W : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hδ : ‖z^r-1‖ ≤ δ)
    (hb : ∀ x ∈ S,∀ i : ℕ,i<T+r*J → ‖f (x+q*i)‖ ≤ B)
    (h : ∀ i ∈ range T,(∑ x ∈ S,‖∑ j ∈ range J,f (x+q*i+(q*r)*(j+1))‖^2) ≤ W) :
    (J : ℝ)^2*(∑ x ∈ S,‖windowSum f q T x z‖^2) ≤
      2*((T : ℝ)^2*W+(S.card : ℝ)*((J : ℝ)*(2*(r*J : ℕ)*B+(T : ℝ)*B*((J : ℝ)*δ)))^2) := by
  let G (x i : ℕ) := z^i*∑ j ∈ range J,f (x+q*i+(q*r)*(j+1))
  let K := (J : ℝ)*(2*(r*J : ℕ)*B+(T : ℝ)*B*((J : ℝ)*δ))
  have hG := family_square S (range T) G (fun _ => (1:ℝ)) hW (fun _ _ => zero_le_one) (fun i hi => by simpa only [G,norm_mul,norm_pow,hz,one_pow,one_mul,mul_one] using h i hi)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,mul_comm W] at hG
  have hp (x : ℕ) (hx : x ∈ S) : (J : ℝ)^2*‖windowSum f q T x z‖^2 ≤ 2*(‖∑ i ∈ range T,G x i‖^2+K^2) := by
    have he := smooth_window f q T x r J hz hB hδ (hb x hx)
    have ht := (show ‖(J : ℂ)*windowSum f q T x z‖ ≤ ‖∑ i ∈ range T,G x i‖+‖(J : ℂ)*windowSum f q T x z-∑ i ∈ range T,G x i‖ by simpa only [add_sub_cancel] using norm_add_le (∑ i ∈ range T,G x i) ((J : ℂ)*windowSum f q T x z-∑ i ∈ range T,G x i)).trans (add_le_add le_rfl he)
    rw [norm_mul,Complex.norm_natCast] at ht
    have hh := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg J) (norm_nonneg _)) ht 2
    rw [mul_pow] at hh; change _ ≤ (‖∑ i ∈ range T,G x i‖+K)^2 at hh
    nlinarith only [hh,sq_nonneg (‖∑ i ∈ range T,G x i‖-K)]
  rw [Finset.mul_sum]; apply (sum_le_sum hp).trans
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_left (add_le_add hG le_rfl) (by norm_num)

private theorem model_cap (R n : ℕ) : ‖primeModel R n‖ ≤ R := by
  change ‖∑ d ∈ Icc 1 R,row d n‖ ≤ _
  apply (norm_sum_le_of_le _ (fun d hd => norm_row (mem_Icc.mp hd).1 n)).trans_eq; simp

private theorem split_positive_sum (f : ℕ → ℝ) (hf : ∀ n,0 ≤ f n) (a b c : ℕ) :
    (∑ x ∈ Icc a c,f x) ≤ (∑ x ∈ Icc a b,f x)+∑ x ∈ Icc b c,f x := by
  have hs : Icc a c ⊆ Icc a b ∪ Icc b c := by intro n hn; obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn; rcases le_total n b with h|h; exact mem_union_left _ (mem_Icc.mpr ⟨hn₁,h⟩); exact mem_union_right _ (mem_Icc.mpr ⟨h,hn₂⟩)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)).trans
  rw [←Finset.sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

private theorem four_dyadic (f : ℕ → ℝ) (hf : ∀ n,0 ≤ f n) (Y : ℕ) :
    (∑ x ∈ Icc Y (16*Y),f x) ≤ (∑ x ∈ Icc Y (2*Y),f x)+(∑ x ∈ Icc (2*Y) (4*Y),f x)+(∑ x ∈ Icc (4*Y) (8*Y),f x)+∑ x ∈ Icc (8*Y) (16*Y),f x := by
  have h₁ := split_positive_sum f hf Y (8*Y) (16*Y)
  have h₂ := split_positive_sum f hf Y (4*Y) (8*Y)
  have h₃ := split_positive_sum f hf Y (2*Y) (4*Y)
  linarith only [h₁,h₂,h₃]

/-- The local Fourier variance, uniformly in the frequency and stride. -/
theorem local_spectrum (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℝ in atTop, ∀ (Y q R : ℕ), 0 < Y → 0 < q → 4*q*R^20 ≤ Y →
      Real.log ((8*Y:ℕ):ℝ) ≤ l → Real.exp (l^(9/10:ℝ)) ≤ R → ∀ θ : ℝ,
      (∑ x ∈ Icc Y (12*Y),‖windowSum (difference R) q (2*R^20) x (phase θ)‖^2) ≤
        C*(Y : ℝ)*((2*R^20:ℕ):ℝ)^2*(1+l)^4*(R : ℝ)^(-(1/4):ℝ) := by
  obtain ⟨K,hK,hprefix⟩ := difference_variance hf cut
  refine ⟨2*(15*K+13*1296),by positivity,?_⟩
  filter_upwards [hprefix,eventually_ge_atTop (1:ℝ)] with l hv hl Y q R hY hq hsize hℓ hR θ
  have hR₁ : 1 ≤ (R : ℝ) := (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hl) _)).trans hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hRN : 1 ≤ R := by exact_mod_cast hR₁
  let J := R^5; let Q := R^10; let H := R^20; let T := 2*H
  let S := Icc Y (12*Y); let B := 4*(R : ℝ)*(1+l)
  let V := (R : ℝ)^(-(1/4):ℝ); let L := (1+l)^4
  have hL₁ : 1 ≤ 1+l := by linarith only [hl]
  have hJ : 0 < J := pow_pos hRN _
  have hQ : 0 < Q := pow_pos hRN _
  have hJH : Q*J ≤ H := by dsimp [Q,J,H]; rw [←pow_add]; exact Nat.pow_le_pow_right hRN (by decide)
  obtain ⟨r,hr,hrQ,hrot⟩ := approximate_phase θ hQ
  have hrJ : r*J ≤ H := (Nat.mul_le_mul_right J hrQ).trans hJH
  have hqH : 4*(q*H) ≤ Y := by simpa only [Nat.mul_assoc] using hsize
  have hspan : q*(T+r*J) ≤ Y := by
    rw [Nat.mul_add]; have hh := Nat.mul_le_mul_left q hrJ; dsimp only [T]; rw [show q*(2*H)=2*(q*H) by ring]; omega
  let F (n : ℕ) := ‖∑ j ∈ range J,difference R (n+(q*r)*(j+1))‖^2
  let M := K*(J : ℝ)^2*L*V
  have hbudget : 3*(q*r)*J ≤ Y := by have hh := Nat.mul_le_mul_left q hrJ; rw [show 3*(q*r)*J=3*(q*(r*J)) by ring]; omega
  have hbase (X : ℕ) (hlow : Y ≤ X) (hhi : X ≤ 8*Y) : (∑ n ∈ Icc X (2*X),F n) ≤ X*M := by
    have hh := hv (q*r) X R (Nat.mul_pos hq hr) (hbudget.trans hlow) ((Real.log_le_log (Nat.cast_pos.mpr (hY.trans_le hlow)) (Nat.cast_le.mpr hhi : (X:ℝ) ≤ (8*Y:ℕ))).trans hℓ) hR
    exact hh.trans_eq (by dsimp [M,J,L,V]; ring)
  have hfull : (∑ n ∈ Icc Y (16*Y),F n) ≤ 15*Y*M := by
    have h₁ := hbase Y le_rfl (by omega); have h₂ := hbase (2*Y) (by omega) (by omega)
    have h₃ := hbase (4*Y) (by omega) (by omega); have h₄ := hbase (8*Y) (by omega) le_rfl
    simp only [show 2*(2*Y)=4*Y by ring,show 2*(4*Y)=8*Y by ring,show 2*(8*Y)=16*Y by ring,Nat.cast_mul,Nat.cast_ofNat] at h₂ h₃ h₄
    apply (four_dyadic F (fun _ => sq_nonneg _) Y).trans; linarith only [h₁,h₂,h₃,h₄]
  have hshift (i : ℕ) (hi : i ∈ range T) : (∑ x ∈ S,F (x+q*i)) ≤ 15*Y*M := by
    have hh := (Nat.mul_le_mul_left q (show i ≤ T+r*J by have := mem_range.mp hi; omega)).trans hspan
    have hsub : S.image (fun x => x+q*i) ⊆ Icc Y (16*Y) := by rintro _ hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn; obtain ⟨hx,hu⟩ := mem_Icc.mp hx; exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [←sum_image (f:=F) (show Set.InjOn (fun x : ℕ => x+q*i) (S : Set ℕ) from fun _ _ _ _ h => Nat.add_right_cancel h)]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hfull
  have hb (x : ℕ) (hx : x ∈ S) (i : ℕ) (hi : i<T+r*J) : ‖difference R (x+q*i)‖ ≤ B := by
    obtain ⟨hx,hu⟩ := mem_Icc.mp hx
    have hh := (Nat.mul_le_mul_left q hi.le).trans hspan
    have htop : x+q*i ≤ 2*(8*Y) := by omega
    have hn := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<x+q*i)) (Nat.cast_le.mpr htop : ((x+q*i:ℕ):ℝ) ≤ (2*(8*Y):ℕ))
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast (by omega : 8*Y≠0))] at hn
    have hmang : ‖(vonMangoldt (x+q*i) : ℂ)‖ ≤ Real.log ((x+q*i:ℕ):ℝ) := by rw [Complex.norm_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log
    apply (norm_sub_le ..).trans ((add_le_add (model_cap R _) hmang).trans ?_)
    dsimp [B]; nlinarith only [hn,hℓ,Real.log_le_self (by norm_num : 0 ≤ (2:ℝ)),hR₁,hl,mul_le_mul_of_nonneg_right hR₁ (zero_le_one.trans hl)]
  let δ := 2*Real.pi/Q
  let E := 2*((r*J:ℕ):ℝ)*B+(T : ℝ)*B*((J : ℝ)*δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ 15*(Y : ℝ)*M := by dsimp [M,L,V]; positivity
  have hvar := window_variance (difference R) q T J r S (phase_norm θ) hB hW hrot hb hshift
  change (J : ℝ)^2* _ ≤ 2*((T : ℝ)^2*(15*Y*M)+(S.card : ℝ)*((J : ℝ)*E)^2) at hvar
  have hQ₀ : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hδ : δ ≤ 8/(Q : ℝ) := div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_four]) hQ₀.le
  have hE : E ≤ (T : ℝ)*(1+l)*36/(R : ℝ)^4 := by
    dsimp only [E]; apply (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right J hrQ)) (by norm_num : (0:ℝ)≤2)) hB) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg J)) (mul_nonneg (Nat.cast_nonneg T) hB))).trans_eq
    dsimp [B,J,Q,H,T]; push_cast; field_simp; ring
  have hE₀ : 0 ≤ E := by dsimp [E,δ,B]; positivity
  have hpower : (1/(R : ℝ)^4)^2 ≤ V := by
    calc
      _ = (R : ℝ)^(-8 : ℝ) := by rw [show (-8:ℝ)= -((8:ℕ):ℝ) by norm_num,Real.rpow_neg hR₀.le,Real.rpow_natCast]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)
  have hE2 : E^2 ≤ 1296*(T : ℝ)^2*L*V := by
    apply (pow_le_pow_left₀ hE₀ hE 2).trans
    have hle := mul_le_mul (pow_le_pow_right₀ hL₁ (by decide : 2≤4)) hpower (sq_nonneg _) (pow_nonneg (zero_le_one.trans hL₁) 4)
    convert mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1296*(T : ℝ)^2) using 1 <;> (try dsimp only [L]) <;> ring
  have hcard : (S.card : ℝ) ≤ 13*Y := by dsimp [S]; rw [Nat.card_Icc]; exact_mod_cast (by omega : 12*Y+1-Y ≤ 13*Y)
  have herr := mul_le_mul hcard (mul_le_mul_of_nonneg_left hE2 (sq_nonneg (J : ℝ))) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity : 0 ≤ 13*(Y : ℝ))
  rw [mul_pow] at hvar
  apply le_of_mul_le_mul_left (a:=(J : ℝ)^2) _ (pow_pos (Nat.cast_pos.mpr hJ) _)
  apply hvar.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) (by norm_num : (0:ℝ)≤2)).trans_eq ?_)
  dsimp [M,L,V,J,T,H]; ring

private theorem frequency_add {P : ℕ} [NeZero P] (i j a : ℕ) : wave P (i+j) a=wave P i a*wave P j a := by
  simp only [wave_std,Nat.cast_add,add_mul,AddChar.map_add_eq_mul]

private def productCoeff (S : Finset ℕ) (I J : ℕ) (f g : ℕ → ℕ → ℂ) (u : ℕ) :=
  ∑ x ∈ S,∑ i ∈ range I,∑ j ∈ range J, if i+j=u then f x i*g x j else 0

private theorem convolution_bessel (S : Finset ℕ) (I J P : ℕ) (hP : 0 < P) (hJ : J ≤ P)
    (hspan : ∀ i ∈ range I,∀ j ∈ range J,i+j<P) (f g : ℕ → ℕ → ℂ) {W : ℝ}
    (h : ∀ a ∈ range P,(∑ x ∈ S,‖∑ i ∈ range I,f x i*wave P i a‖^2) ≤ W) :
    (∑ u ∈ range P,‖productCoeff S I J f g u‖^2) ≤ W*(∑ x ∈ S,∑ j ∈ range J,‖g x j‖^2) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  let F (x a : ℕ) := ∑ i ∈ range I,f x i*wave P i a
  let G (x a : ℕ) := ∑ j ∈ range J,g x j*wave P j a
  have hp (a : ℕ) : (∑ u ∈ range P,productCoeff S I J f g u*wave P u a)=∑ x ∈ S,F x a*G x a := by
    simp only [productCoeff,Finset.sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro x _
    dsimp only [F,G]; rw [sum_mul_sum,sum_comm]; apply sum_congr rfl; intro i hi; rw [sum_comm]; apply sum_congr rfl; intro j hj
    rw [sum_eq_single_of_mem (i+j) (mem_range.mpr (hspan i hi j hj)) (fun u _ hne => by rw [ite_eq_right hne.symm,zero_mul]),ite_eq_left rfl,frequency_add]; ring
  have hpoint (a : ℕ) (ha : a ∈ range P) : ‖∑ x ∈ S,F x a*G x a‖^2 ≤ W*∑ x ∈ S,‖G x a‖^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun x => F x a*G x a)) 2
    simp only [norm_mul] at hh
    exact hh.trans ((sum_mul_sq_le_sq_mul_sq S (fun x => ‖F x a‖) (fun x => ‖G x a‖)).trans (mul_le_mul_of_nonneg_right (h a ha) (sum_nonneg fun _ _ => sq_nonneg _)))
  have henergy : (∑ a ∈ range P,∑ x ∈ S,‖G x a‖^2)=(P : ℝ)*(∑ x ∈ S,∑ j ∈ range J,‖g x j‖^2) := by
    rw [sum_comm,Finset.mul_sum]; exact sum_congr rfl fun x _ => finite_parseval hP (range J) (range_mono hJ) (g x)
  apply le_of_mul_le_mul_left (a:=(P : ℝ)) _ (Nat.cast_pos.mpr hP)
  rw [←finite_parseval hP (range P) Subset.rfl]; simp only [hp]
  apply (sum_le_sum hpoint).trans_eq; rw [←mul_sum,henergy]; ring

private theorem reflected_indices {M : Type*} [AddCommMonoid M] (Y a b : ℕ) (hlo : 3*Y ≤ a) (hhi : a ≤ 12*Y) (hb : b ≤ Y) (V : ℕ → ℕ → M) :
    (∑ x ∈ (Icc Y (12*Y)).filter (fun x : ℕ => a-(x+b) ∈ massInterval Y),V x (a-(x+b)))=∑ k ∈ massInterval Y,V (a-(k+b)) k := by
  apply sum_bij' (fun x _ => a-(x+b)) (fun k _ => a-(k+b))
  · intro x hx; exact (mem_filter.mp hx).2
  · intro k hk; obtain ⟨hk₀,hkY⟩ := mem_Ioc.mp hk
    apply mem_filter.mpr; refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [show a-(a-(k+b)+b)=k by omega]; exact mem_Ioc.mpr ⟨hk₀,hkY⟩
  · intro x hx; have hh := (mem_Ioc.mp (mem_filter.mp hx).2).1; omega
  · intro k hk; obtain ⟨hk₀,hkY⟩ := mem_Ioc.mp hk; omega
  · intro x hx; have hh := (mem_Ioc.mp (mem_filter.mp hx).2).1; rw [show a-(a-(x+b)+b)=x by omega]

private def reflectedWeight (Y a b x : ℕ) := if a-(x+b) ∈ massInterval Y then primeWeight Y (a-(x+b)) else 0

private theorem reflected_mass {Y a : ℕ} (hlo : 3*Y ≤ a) (hhi : a ≤ 12*Y) {b : ℕ} (hb : b ≤ Y) :
    (∑ x ∈ Icc Y (12*Y),‖reflectedWeight Y a b x‖^2) ≤ (Y : ℝ)*(Real.log Y)^2 := by
  have he : (∑ x ∈ Icc Y (12*Y),‖reflectedWeight Y a b x‖^2)=∑ k ∈ massInterval Y,‖primeWeight Y k‖^2 := by
    rw [←reflected_indices Y a b hlo hhi hb (fun _ k => ‖primeWeight Y k‖^2),sum_filter]; apply sum_congr rfl; intro x _
    dsimp only [reflectedWeight]; split <;> simp
  rw [he]; apply (sum_le_sum (g:=fun _ => (Real.log Y)^2) (fun k hk => pow_le_pow_left₀ (norm_nonneg _) ((norm_weight hk).trans (vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hk).1) (Nat.cast_le.mpr (mem_Ioc.mp hk).2)))) 2)).trans_eq
  simp [massInterval]

private theorem reflected_entry (f : ℕ → ℂ) {Y a b : ℕ} (hlo : 3*Y ≤ a) (hhi : a ≤ 12*Y) (hb : b ≤ Y) (z : ℕ) :
    (∑ x ∈ Icc Y (12*Y),f (x+b+z)*reflectedWeight Y a b x)=convolution f Y (a+z) := by
  have hh := reflected_indices Y a b hlo hhi hb (fun x k => f (x+b+z)*primeWeight Y k)
  rw [sum_filter] at hh
  calc
    _ = ∑ x ∈ Icc Y (12*Y), if a-(x+b) ∈ massInterval Y then f (x+b+z)*primeWeight Y (a-(x+b)) else 0 := by simp only [reflectedWeight,mul_ite,mul_zero]
    _ = _ := hh
    _ = _ := by apply sum_congr rfl; intro k hk; have hkY := (mem_Ioc.mp hk).2; rw [show a-(k+b)+b+z=a+z-k by omega,mul_comm]

/-- Reflection in the other Mangoldt variable transfers a uniform Fourier
variance to the square sum of the actual convolution on a short progression. -/
private theorem reflected_square (f : ℕ → ℂ) {Y q a H : ℕ} (hH : 0 < H)
    (hlo : 3*Y ≤ a) (hhi : a ≤ 12*Y) (hb : q*H ≤ Y) {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ θ : ℝ,(∑ x ∈ Icc Y (12*Y),‖windowSum f q (2*H) x (phase θ)‖^2) ≤ W) :
    (H : ℝ)^2*(∑ k ∈ range H,‖convolution f Y (a+q*k)‖^2) ≤ W*((H : ℝ)*Y*(Real.log Y)^2) := by
  let S := Icc Y (12*Y); let P := 4*H
  let F (x i : ℕ) := f (x+q*i)
  let G (x j : ℕ) := reflectedWeight Y a (q*(H-1-j)) x
  let D := productCoeff S (2*H) H F G
  have hspec (v : ℕ) (_ : v ∈ range P) : (∑ x ∈ S,‖∑ i ∈ range (2*H),F x i*wave P i v‖^2) ≤ W := by
    have he (i : ℕ) : wave P i v=(phase ((v : ℝ)/P))^i := by rw [phase_power,wave]; congr 1; ring
    simpa only [he,F,windowSum] using h ((v : ℝ)/P)
  have henergy := convolution_bessel S (2*H) H P (by dsimp [P]; omega) (by dsimp [P]; omega) (fun i hi j hj => by have := mem_range.mp hi; have := mem_range.mp hj; dsimp [P]; omega) F G hspec
  have hg : (∑ x ∈ S,∑ j ∈ range H,‖G x j‖^2) ≤ (H : ℝ)*Y*(Real.log Y)^2 := by
    rw [sum_comm]; apply (sum_le_sum (fun j (_ : j ∈ range H) => reflected_mass hlo hhi ((Nat.mul_le_mul_left q (by omega : H-1-j ≤ H)).trans hb))).trans_eq
    rw [sum_const,card_range,nsmul_eq_mul]; ring
  have he (k : ℕ) (hk : k ∈ range H) : D (H-1+k)=(H : ℂ)*convolution f Y (a+q*k) := by
    have hkH := mem_range.mp hk
    dsimp only [D,productCoeff]
    calc
      _ = ∑ x ∈ S,∑ j ∈ range H,F x ((H-1-j)+k)*G x j := by
        apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro j hj; have hjH := mem_range.mp hj
        rw [sum_eq_single_of_mem ((H-1-j)+k) (mem_range.mpr (by omega)) (fun i _ hi => ite_eq_right (by omega : ¬i+j=H-1+k)),ite_eq_left (by omega : H-1-j+k+j=H-1+k)]
      _ = ∑ _j ∈ range H,convolution f Y (a+q*k) := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj; dsimp only [F,G,S]; simp only [Nat.mul_add,←Nat.add_assoc]
        exact reflected_entry f hlo hhi ((Nat.mul_le_mul_left q (by omega : H-1-j≤H)).trans hb) (q*k)
      _ = _ := by simp
  have hin : Set.InjOn (fun k : ℕ => H-1+k) (range H : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
  have hsub : (range H).image (fun k => H-1+k) ⊆ range P := by
    rintro _ hn; obtain ⟨k,hk,rfl⟩ := mem_image.mp hn; have := mem_range.mp hk; dsimp [P]; exact mem_range.mpr (by omega)
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun u => ‖D u‖^2) hsub (fun u _ _ => sq_nonneg _)
  rw [sum_image hin] at hle; apply le_trans _ (hle.trans (henergy.trans (mul_le_mul_of_nonneg_left hg hW)))
  rw [Finset.mul_sum]; exact sum_le_sum fun k hk => by rw [he k hk,norm_mul,Complex.norm_natCast,mul_pow]

private theorem local_missing_count {Y R q H a : ℕ} {C l : ℝ} (hY : 0 < Y) (hH : 0 < H) (hC : 0 < C) (hl : 1 ≤ l)
    (hlog : Real.log Y ≤ l) (hlo : 3*Y ≤ a) (hhi : a ≤ 12*Y) (hb : q*H ≤ Y)
    (hfloor : ∀ v : ℕ,Y ≤ v → v ≤ 16*Y → Bad v → (Y : ℝ)/20 ≤ (convolution (primeModel R) Y v-convolution (fun n => (vonMangoldt n : ℂ)) Y v).re)
    (hW : ∀ θ : ℝ,(∑ x ∈ Icc Y (12*Y),‖windowSum (difference R) q (2*H) x (phase θ)‖^2) ≤ C*(Y : ℝ)*((2*H:ℕ):ℝ)^2*(1+l)^4*(R : ℝ)^(-(1/4):ℝ)) :
    (((range H).filter (fun k => Bad (a+q*k))).card : ℝ) ≤ 1600*C*H*(1+l)^6*(R : ℝ)^(-(1/4):ℝ) := by
  let D := (range H).filter (fun k => Bad (a+q*k))
  let V := (R : ℝ)^(-(1/4):ℝ)
  let W := C*(Y : ℝ)*((2*H:ℕ):ℝ)^2*(1+l)^4*V
  have hV : 0 ≤ V := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hW₀ : 0 ≤ W := by dsimp [W]; positivity
  have he := reflected_square (difference R) hH hlo hhi hb hW₀ hW
  have hgap (k : ℕ) (hk : k ∈ D) : (Y : ℝ)/20 ≤ ‖convolution (difference R) Y (a+q*k)‖ := by
    obtain ⟨hk,hbad⟩ := mem_filter.mp hk
    have hh := (Nat.mul_le_mul_left q (mem_range.mp hk).le).trans hb
    have hu := hfloor (a+q*k) (by omega) (by omega) hbad
    have hid : convolution (difference R) Y (a+q*k)=convolution (primeModel R) Y (a+q*k)-convolution (fun n => (vonMangoldt n : ℂ)) Y (a+q*k) := by simp only [convolution,difference,mul_sub,sum_sub_distrib]
    rw [hid]; exact hu.trans (Complex.re_le_norm _)
  have hmass : (D.card : ℝ)*((Y : ℝ)/20)^2 ≤ ∑ k ∈ range H,‖convolution (difference R) Y (a+q*k)‖^2 := by
    rw [←nsmul_eq_mul,←sum_const]
    exact (sum_le_sum (fun k hk => pow_le_pow_left₀ (by positivity) (hgap k hk) 2)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  have hlog₂ := pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hY)) (hlog.trans (le_add_of_nonneg_left zero_le_one)) 2
  have he' := (mul_le_mul_of_nonneg_left hmass (sq_nonneg (H : ℝ))).trans (he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog₂ (by positivity : 0 ≤ (H : ℝ)*Y)) hW₀))
  apply le_of_mul_le_mul_left (a:=(H : ℝ)^2*((Y : ℝ)/20)^2) _ (by positivity)
  dsimp [W,V] at he'; push_cast at he'
  convert he' using 1 <;> ring

/-- Uniform density bound for actual missing even totals in a short segment. -/
theorem segment_count (hf : WideCharacters.CriticalLine.HalfPlane) (cut : GoldbachMajorCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∃ Y₀ : ℕ, ∀ᶠ l : ℝ in atTop, ∀ (Y R q a : ℕ), Y₀ ≤ Y → 0 < q →
      Real.log ((8*Y:ℕ):ℝ) ≤ l → Real.exp (l^(9/10:ℝ)) ≤ R → (R : ℝ) ≤ (Y : ℝ)^(1/16:ℝ) →
      4*q*R^20 ≤ Y → 3*Y ≤ a → a ≤ 12*Y →
      (((range (R^20)).filter (fun k => Bad (a+q*k))).card : ℝ) ≤ 1600*K*(R^20 : ℕ)*(1+l)^6*(R : ℝ)^(-(1/4):ℝ) := by
  obtain ⟨K,hK,hspec⟩ := local_spectrum hf cut
  obtain ⟨Y₀,hfloor⟩ := eventually_atTop.mp (missing_deficit hf)
  refine ⟨K,hK,max 1 Y₀,?_⟩
  filter_upwards [hspec,eventually_ge_atTop (1:ℝ)] with l hs hl Y R q a hY hq hlog hR hR' hsize ha hb
  have hY₁ : 0 < Y := (le_max_left 1 Y₀).trans hY
  have hR₁ : 1 ≤ R := by exact_mod_cast (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hl) _)).trans hR
  have hprev := hs Y q R hY₁ hq hsize hlog hR
  have hqH : q*R^20 ≤ Y := by rw [Nat.mul_assoc] at hsize; omega
  have hlogY := (Real.log_le_log (Nat.cast_pos.mpr hY₁) (Nat.cast_le.mpr (show Y ≤ 8*Y by omega) : (Y : ℝ) ≤ (8*Y:ℕ))).trans hlog
  exact local_missing_count hY₁ (pow_pos hR₁ _) hK hl hlogY ha hb hqH (fun v hv hv' => hfloor Y ((le_max_right 1 Y₀).trans hY) R v hR₁ hR' hv hv') hprev



end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.LocalModel
end

section
open Goldbach
namespace Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy
open Finset Filter
open scoped Classical Topology
noncomputable section

private theorem orient_hits (S : Finset ℕ) (t d : ℤ) (hd : d≠0) (T : ℕ) :
    ∃ (b : ℤ) (q : ℕ), 0 < q ∧ (progressionHits S t d T).card ≤ (progressionHits S b (q : ℤ) T).card := by
  by_cases h : 0 ≤ d
  · exact ⟨t,d.toNat,by omega,by rw [Int.toNat_of_nonneg h]⟩
  let q := (-d).toNat
  have hq : (q : ℤ)= -d := Int.toNat_of_nonneg (by omega)
  refine ⟨t+(T-1) • d,q,by dsimp [q]; omega,card_le_card_of_injOn (fun j => T-1-j) ?_ ?_⟩
  · intro j hj; obtain ⟨hj, n,hn,he⟩ := mem_filter.mp hj; have hlt := mem_range.mp hj
    apply mem_filter.mpr; refine ⟨mem_range.mpr (by change T-1-j<T; omega),n,hn,?_⟩
    rw [he,hq]; simp only [nsmul_eq_mul,Nat.cast_sub (by omega : j≤T-1)]; ring
  · intro i hi j hj h; have h₁ := mem_range.mp (mem_filter.mp hi).1; have h₂ := mem_range.mp (mem_filter.mp hj).1
    change T-1-i=T-1-j at h; omega

private theorem dense_block (S : Finset ℕ) (t : ℤ) (q H : ℕ) (hH : 0 < H) :
    ∃ b : ℤ, ((progressionHits S t (q : ℤ) (H*H)).card : ℝ) ≤ (H : ℝ)*(progressionHits S b (q : ℤ) H).card := by
  let D := progressionHits S t (q : ℤ) (H*H)
  have hm (j : ℕ) (hj : j ∈ D) : j/H ∈ range H := mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (mem_range.mp (mem_filter.mp hj).1))
  have hr : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hn : (range H).Nonempty := ⟨0,mem_range.mpr hH⟩
  have hh : (range H).card • ((D.card : ℝ)/H) ≤ D.card := by rw [card_range,nsmul_eq_mul]; field_simp; exact le_rfl
  obtain ⟨v,hv,hcount⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hn hh
  let b := t+(v*H) • (q : ℤ)
  have hin : (D.filter (fun j => j/H=v)).card ≤ (progressionHits S b (q : ℤ) H).card := by
    apply card_le_card_of_injOn (fun j => j.mod H)
    · intro j hj; obtain ⟨hj,hv'⟩ := mem_filter.mp hj; obtain ⟨_,n,hn,he⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hH),n,hn,?_⟩
      have hsum : j=v*H+j.mod H := by have h := Nat.div_add_mod j H; rw [hv',Nat.mul_comm] at h; exact h.symm
      change (n : ℤ)=_; rw [he]; dsimp only [b]; simp only [nsmul_eq_mul]
      have hz : (j : ℤ)=((v*H:ℕ):ℤ)+(j.mod H : ℕ) := by exact_mod_cast hsum
      linear_combination (q : ℤ)*hz
    · intro i hi j hj hij; have hi' := (mem_filter.mp hi).2; have hj' := (mem_filter.mp hj).2
      change i.mod H=j.mod H at hij
      have h₁ : H*(i/H)+i.mod H=i := Nat.div_add_mod i H; have h₂ : H*(j/H)+j.mod H=j := Nat.div_add_mod j H; rw [hi',hij] at h₁; rw [hj'] at h₂; omega
  refine ⟨b,?_⟩; exact (div_le_iff₀' hr).mp (hcount.trans (Nat.cast_le.mpr hin))

private theorem small_stride {X H q T : ℕ} {t : ℤ} (hcnt : 16*H+1 < (progressionHits (regionFinset X) t (q : ℤ) T).card) :
    4*q*H ≤ X/4 := by
  let D := progressionHits (regionFinset X) t (q : ℤ) T
  have hD : D.Nonempty := card_pos.mp (by change 0 < (progressionHits _ _ _ _).card; omega)
  let u := D.min' hD; let v := D.max' hD
  have huo : u ≤ v := D.min'_le v (D.max'_mem hD)
  have hsub : D ⊆ Icc u v := fun j hj => mem_Icc.mpr ⟨D.min'_le j hj,D.le_max' j hj⟩
  have hcard := card_le_card hsub; rw [Nat.card_Icc] at hcard
  change 16*H+1 < D.card at hcnt
  have hspan : 16*H ≤ v-u := by omega
  obtain ⟨_,n,hn,he⟩ := mem_filter.mp (D.min'_mem hD)
  obtain ⟨_,n',hn',he'⟩ := mem_filter.mp (D.max'_mem hD)
  have hnX := (mem_Ioc.mp (mem_filter.mp (show n ∈ regionFinset X from hn)).1).1
  have hnX' := (mem_Ioc.mp (mem_filter.mp (show n' ∈ regionFinset X from hn')).1).2
  have hdiff : (q : ℤ)*((v-u:ℕ):ℤ)=(n' : ℤ)-n := by
    rw [Nat.cast_sub huo]; change (n : ℤ)=t+u • (q : ℤ) at he; change (n' : ℤ)=t+v • (q : ℤ) at he'; rw [he,he']; simp only [nsmul_eq_mul]; ring
  have hx : q*(v-u) ≤ X := by exact_mod_cast (show (q : ℤ)*((v-u:ℕ):ℤ) ≤ X by rw [hdiff]; omega)
  have hh := (Nat.mul_le_mul_left q hspan).trans hx
  exact (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by convert hh using 1; ring)

private theorem block_center {X q H : ℕ} {t : ℤ} (hY : 4 ≤ X/4) (hstride : 4*q*H ≤ X/4)
    (hD : (progressionHits (regionFinset X) t (q : ℤ) H).Nonempty) :
    ∃ a : ℕ, 3*(X/4) ≤ a ∧ a ≤ 12*(X/4) ∧ (progressionHits (regionFinset X) t (q : ℤ) H).card ≤
      ((range H).filter (fun k => Bad (a+q*k))).card := by
  obtain ⟨j,hj⟩ := hD
  obtain ⟨hj,n,hn,he⟩ := mem_filter.mp hj; have hjH := mem_range.mp hj
  obtain ⟨hnX,hnX'⟩ := mem_Ioc.mp (mem_filter.mp (show n ∈ regionFinset X from hn)).1
  have hh : q*j ≤ q*H := Nat.mul_le_mul_left q hjH.le
  have hqH : q*H ≤ X/4 := by rw [Nat.mul_assoc] at hstride; omega
  change (n : ℤ)=t+j • (q : ℤ) at he
  rw [nsmul_eq_mul,mul_comm (j : ℤ),←Nat.cast_mul] at he
  have ht : 0 ≤ t := by omega
  refine ⟨t.toNat,by omega,by omega,card_le_card (fun k hk => ?_)⟩
  obtain ⟨hk,v,hv,he⟩ := mem_filter.mp hk
  apply mem_filter.mpr; refine ⟨hk,?_⟩
  have hb := (mem_filter.mp (show v ∈ regionFinset X from hv)).2.1
  have hv' : v=t.toNat+q*k := by
    change (v : ℤ)=t+k • (q : ℤ) at he
    exact_mod_cast (show (v : ℤ)=((t.toNat+q*k : ℕ) : ℤ) by push_cast; rw [Int.toNat_of_nonneg ht,he,nsmul_eq_mul]; ring)
  simpa only [←hv'] using hb

private theorem cutoff_dominates (C : ℝ) (hC : 0 < C) (A : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ l : ℝ in atTop,
    C*(1+l)^A < (subpowerCutoff l : ℝ)^δ := by
  let η := δ/(4*((A : ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<9/10)).bound hη
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).const_mul_atTop (r:=δ/2) (by positivity)
  filter_upwards [hh,ht.eventually_gt_atTop (Real.log C+(A : ℝ)*Real.log 2),eventually_ge_atTop (1:ℝ)] with l hlog hlarge hl
  let u := l^(9/10:ℝ)
  have hl₀ := zero_lt_one.trans_le hl
  have hu : 0 < u := Real.rpow_pos_of_pos hl₀ _
  change Real.log C+(A : ℝ)*Real.log 2 < δ/2*u at hlarge
  change ‖Real.log l‖ ≤ η*‖u‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hl),Real.norm_of_nonneg hu.le] at hlog
  have hR : Real.exp u ≤ (subpowerCutoff l : ℝ) := Nat.le_ceil _
  have hr := Real.log_le_log (Real.exp_pos u) hR; rw [Real.log_exp] at hr
  have ha : (A : ℝ)*η ≤ δ/2 := by dsimp [η]; field_simp; nlinarith only [hδ,mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) A)]
  have hp := Real.log_le_log (by positivity : 0<1+l) (by linarith only [hl] : 1+l ≤ 2*l)
  rw [Real.log_mul (by norm_num) hl₀.ne'] at hp
  apply (Real.log_lt_log_iff (mul_pos hC (pow_pos (by positivity) _)) (Real.rpow_pos_of_pos ((Real.exp_pos _).trans_le hR) _)).mp
  rw [Real.log_mul hC.ne' (by positivity),Real.log_pow,Real.log_rpow ((Real.exp_pos _).trans_le hR)]
  nlinarith only [hlarge,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) A),mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) A),mul_le_mul_of_nonneg_right ha hu.le,mul_le_mul_of_nonneg_left hr hδ.le]

private theorem cutoff_fits : ∀ᶠ X : ℕ in atTop,
    (subpowerCutoff (1+Real.log X) : ℝ) ≤ ((X/4:ℕ):ℝ)^(1/16:ℝ) := by
  have hℓ : Tendsto (fun X : ℕ => 1+Real.log X) atTop atTop := tendsto_atTop_mono (f:=fun X : ℕ => Real.log X) (fun _ => le_add_of_nonneg_left zero_le_one) (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp hℓ
  filter_upwards [hℓ.eventually_ge_atTop 300,ht.eventually_ge_atTop 128,eventually_ge_atTop (32:ℕ)] with X hl hb hX
  let l := 1+Real.log X; let Y := X/4; let u := l^(9/10:ℝ)
  change 300 ≤ l at hl; change 128 ≤ l^(1/10:ℝ) at hb
  have hl₀ : 0 < l := by linarith
  have hu : 0 < u := Real.rpow_pos_of_pos hl₀ _
  have hprod := mul_le_mul_of_nonneg_right hb hu.le
  have he : l^(1/10:ℝ)*u=l := by dsimp [u]; rw [←Real.rpow_add hl₀,show (1/10:ℝ)+9/10=1 by norm_num,Real.rpow_one]
  rw [he] at hprod
  have hY : 8 ≤ Y := by dsimp [Y]; omega
  have hYR : 0 < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxR : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR : (subpowerCutoff l : ℝ) ≤ 2*Real.exp u := by
    have hh := Nat.ceil_lt_add_one (Real.exp_pos u).le; have he := Real.one_le_exp hu.le
    change (⌈Real.exp u⌉₊ : ℝ) ≤ _; linarith
  have hlogX := Real.log_le_log hxR (by exact_mod_cast (show X ≤ 8*Y by dsimp [Y]; omega) : (X : ℝ)≤8*Y)
  rw [Real.log_mul (by norm_num) hYR.ne'] at hlogX
  have hlog8 := Real.log_le_log (by norm_num : (0:ℝ)<8) (by exact_mod_cast hY : (8:ℝ) ≤ Y)
  apply hR.trans; apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hYR _)).mp
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp,Real.log_rpow hYR]
  change 300 ≤ 1+Real.log X at hl; change 128*u ≤ 1+Real.log X at hprod
  linarith only [hl,hprod,hlogX,hlog8,Real.log_le_self (by norm_num : (0:ℝ)≤2)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem target_after_segments (hz : ZerosOnLine) {K : ℝ} (hK : 0 < K) {Y₀ : ℕ}
    (hs : ∀ᶠ l : ℝ in atTop, ∀ (Y R q a : ℕ), Y₀ ≤ Y → 0 < q →
      Real.log ((8*Y:ℕ):ℝ) ≤ l → Real.exp (l^(9/10:ℝ)) ≤ R → (R : ℝ) ≤ (Y : ℝ)^(1/16:ℝ) →
      4*q*R^20 ≤ Y → 3*Y ≤ a → a ≤ 12*Y →
      (((range (R^20)).filter (fun k => Bad (a+q*k))).card : ℝ) ≤ 1600*K*(R^20 : ℕ)*(1+l)^6*(R : ℝ)^(-(1/4):ℝ)) : Target := by
  let C := 100+1600*K
  have hC : 0 < C := by dsimp [C]; positivity
  have hlTop : Tendsto (fun X : ℕ => 1+Real.log X) atTop atTop := tendsto_atTop_mono (f:=fun X : ℕ => Real.log X) (fun _ => le_add_of_nonneg_left zero_le_one) (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply target_of_long_counts hz
  filter_upwards [hlTop.eventually hs,hlTop.eventually (cutoff_dominates C hC 411 (by norm_num : (0:ℝ)<1/4)),cutoff_fits,hlTop.eventually_ge_atTop 1,(Nat.tendsto_div_const_atTop (by decide : (4:ℕ)≠0)).eventually_ge_atTop (max Y₀ 4)] with X hseg hdom hfit hl hY t d hd
  let l := 1+Real.log X; let R := subpowerCutoff l; let H := R^20; let Y := X/4
  change 1 ≤ l at hl; change max Y₀ 4 ≤ Y at hY
  change C*(1+l)^411 < (R : ℝ)^(1/4:ℝ) at hdom
  change (R : ℝ) ≤ (Y : ℝ)^(1/16:ℝ) at hfit
  have hL : 1 ≤ 1+l := by linarith
  have hR : Real.exp (l^(9/10:ℝ)) ≤ (R : ℝ) := Nat.le_ceil _
  have hR₁ : 1 ≤ (R : ℝ) := (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hl) _)).trans hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hH : 0 < H := pow_pos (by exact_mod_cast hR₁ : 1 ≤ R) _
  have hH₀ : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hY4 : 4 ≤ Y := (le_max_right ..).trans hY
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by dsimp [Y] at hY4; omega)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < 8*Y by omega)) (by exact_mod_cast (show 8*Y ≤ 2*X by dsimp [Y]; omega) : ((8*Y:ℕ):ℝ) ≤ 2*X)
  rw [Real.log_mul (by norm_num) hx.ne'] at hlog
  have h8 : Real.log ((8*Y:ℕ):ℝ) ≤ l := by dsimp [l]; linarith only [hlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl405 : l^405 ≤ (1+l)^405 := pow_le_pow_left₀ (zero_le_one.trans hl) (le_add_of_nonneg_left zero_le_one) _
  have h411 : l^405*(1+l)^6 ≤ (1+l)^411 := by
    apply (mul_le_mul_of_nonneg_right hl405 (by positivity)).trans_eq; rw [←pow_add]
  have hPH : (R : ℝ)^(1/4:ℝ) ≤ (H : ℝ) := by
    dsimp [H]; rw [Nat.cast_pow,←Real.rpow_natCast (R : ℝ) 20]; apply Real.rpow_le_rpow_of_exponent_le hR₁; norm_num
  have hsmall : 17*l^405 < (H : ℝ) := by
    apply lt_of_le_of_lt _ (hdom.trans_le hPH)
    exact mul_le_mul (by dsimp [C]; linarith : (17:ℝ) ≤ C) (hl405.trans (pow_le_pow_right₀ hL (by decide))) (by positivity) hC.le
  have hGain : l^405*(1600*K*(1+l)^6*(R : ℝ)^(-(1/4):ℝ)) < 1 := by
    have ha (p c w z : ℝ) : p*(c*w*z⁻¹)=(c*(p*w))/z := by ring
    rw [Real.rpow_neg hR₀.le,ha,div_lt_one (Real.rpow_pos_of_pos hR₀ _)]
    exact (mul_le_mul (by dsimp [C]; linarith : 1600*K ≤ C) h411 (by positivity) hC.le).trans_lt hdom
  change l^405*(progressionHits (regionFinset X) t d (R^40)).card < (R^40 : ℕ)
  have hpower : R^40=H*H := by dsimp [H]; rw [←pow_add]
  rw [hpower,Nat.cast_mul]; by_contra! hmany
  obtain ⟨b,q,hq,hor⟩ := orient_hits (regionFinset X) t d hd (H*H)
  let S := regionFinset X
  have hpop : (H : ℝ)*H ≤ l^405*(progressionHits S b (q : ℤ) (H*H)).card := hmany.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hor) (by positivity))
  have hcnt : 16*H+1 < (progressionHits S b (q : ℤ) (H*H)).card := by
    by_contra! hshort
    have hN : 16*H+1 ≤ 17*H := (Nat.add_le_add_left hH (16*H)).trans_eq (by ring)
    have hh : ((progressionHits S b (q : ℤ) (H*H)).card : ℝ) ≤ ((17*H:ℕ):ℝ) := Nat.cast_le.mpr (hshort.trans hN)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    have he := hpop.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hl) 405))
    exact (mul_lt_mul_of_pos_right hsmall hH₀).not_ge (he.trans_eq ((mul_left_comm (l^405) 17 (H : ℝ)).trans (mul_assoc ..).symm))
  have hstride := small_stride hcnt
  obtain ⟨u,hu⟩ := dense_block S b q H hH
  let D := progressionHits S u (q : ℤ) H
  have hblock : (H : ℝ) ≤ l^405*D.card := by
    apply le_of_mul_le_mul_left (a:=(H : ℝ)) _ hH₀
    exact (hpop.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans hl) 405))).trans_eq (mul_left_comm _ _ _)
  have hne : D.Nonempty := by
    apply nonempty_iff_ne_empty.mpr; intro he
    rw [he,card_empty,Nat.cast_zero,mul_zero] at hblock; exact hH₀.not_ge hblock
  obtain ⟨a,hlo,hhi,hcard⟩ := block_center hY4 hstride hne
  have hupper := hseg Y R q a ((le_max_left ..).trans hY) hq h8 hR hfit hstride hlo hhi
  have he := hblock.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcard).trans hupper) (by positivity))
  have hlt := mul_lt_mul_of_pos_right hGain hH₀
  change (H : ℝ) ≤ l^405*(1600*K*(H : ℝ)*(1+l)^6*(R : ℝ)^(-(1/4):ℝ)) at he
  have ha (p c h s v : ℝ) : p*(c*h*s*v)=p*(c*s*v)*h := by ring
  rw [one_mul] at hlt; exact hlt.not_ge (he.trans_eq (ha ..))

/-- Dirichlet GRH supplies both analytic inputs for the dyadic exception bound. -/
theorem target_under_grh (hf : WideCharacters.CriticalLine.HalfPlane) (hz : ZerosOnLine) : Target := by
  obtain ⟨K,hK,Y₀,hseg⟩ := LocalModel.segment_count hf initialMajorCutoff
  exact target_after_segments hz hK hseg

end
end Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy
end

theorem Conjectures.Cuts.Task7f13ea231801a253532c4c73 :
  have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ x1 x7 ∧ ¬(3 : ℕ) ∣ x7}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ) := by
  exact Conjectures.Cuts.DyadicExceptions7f13.SparseEnergy.EndpointEnergy.target_under_grh
    LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re
