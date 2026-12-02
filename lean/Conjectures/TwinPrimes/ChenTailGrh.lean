import Mathlib
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.MertensSmallRangeCert
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.RhSchoenfeldPsi

section
namespace ChenSections.EulerGamma
open Filter Real
open scoped Topology
private theorem log_step {x : ℝ} (hx : 1 ≤ x) :
    1 / (2 * (x+1) * (x+2)) ≤ log (x+1) - log x - 1/(x+1) ∧
    log (x+1) - log x - 1/(x+1) ≤ 1 / (2*x*(x+1)) := by
  let u := 1 / (2*x+1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by dsimp [u]; apply (div_lt_one (by linarith)).mpr; linarith
  have hid : (1+u)/(1-u) = (x+1)/x := by
    dsimp [u]
    field_simp
    nlinarith
  have lo := Real.sum_range_le_log_div hu hu' 1
  have hi := Real.log_div_le_sum_range_add hu hu' 1
  rw [hid, Real.log_div (by linarith) (by linarith)] at lo hi
  norm_num at lo hi
  have hlo : 1 / (2*(x+1)*(x+2)) + 1/(x+1) ≤ 2*u := by
    dsimp [u]
    field_simp
    nlinarith
  have hhi : 2*(u + u^3/(1-u^2)) = 1/(2*x*(x+1)) + 1/(x+1) := by
    have hxpos : 0 < x := by linarith
    dsimp [u]
    field_simp
    ring_nf
    field_simp
    ring
  constructor <;> linarith
private noncomputable def lowerApprox (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+1)
private noncomputable def upperApprox (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+2)
private theorem lower_mono : Monotone lowerApprox := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (log_step (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
  have hid : (1/2)/(n+1:ℝ) - (1/2)/(n+1+1:ℝ) = 1/(2*(n+1)*(n+1+1):ℝ) := by
    field_simp
    ring
  unfold lowerApprox
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div] at h hid ⊢
  linarith [hid]
private theorem upper_anti : Antitone upperApprox := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (log_step (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  have hid : (1/2)/(n+2:ℝ) - (1/2)/(n+1+2:ℝ) =
      1/(2*(n+1+1)*(n+1+2):ℝ) := by
    field_simp
    ring
  unfold upperApprox
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div] at h hid ⊢
  linarith [hid]
theorem harmonic_enclosure (n : ℕ) :
    (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+2) := by
  have hh := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlo : Tendsto lowerApprox atTop (𝓝 eulerMascheroniConstant) := by
    unfold lowerApprox
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sub_zero] using hh.sub hl
  have hhi : Tendsto upperApprox atTop (𝓝 eulerMascheroniConstant) := by
    unfold upperApprox
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sub_zero] using hh.sub hu
  exact ⟨lower_mono.ge_of_tendsto hlo n, upper_anti.le_of_tendsto hhi n⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem harmonic_512 : (6.81651653 : ℚ) < harmonic 512 ∧ harmonic 512 < 6.81651654 := by
  decide +kernel
theorem gamma_bounds :
    (0.577215 : ℝ) < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.577218 := by
  have h := harmonic_enclosure 511
  change (harmonic 512 : ℝ) - log (511+1) - (1/2)/(511+1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (harmonic 512 : ℝ) - log (511+1) - (1/2)/(511+2) at h
  have l : log (512:ℝ) = 9*log 2 := by
    rw [show (512:ℝ) = 2^9 by norm_num, Real.log_pow]; norm_num
  have hlo : ((6.81651653:ℚ):ℝ) < (harmonic 512:ℝ) := Rat.cast_lt.mpr harmonic_512.1
  have hhi : (harmonic 512:ℝ) < ((6.81651654:ℚ):ℝ) := Rat.cast_lt.mpr harmonic_512.2
  generalize he : harmonic 512 = H at h hlo hhi
  norm_num at h hlo hhi
  rw [l] at h
  constructor <;> linarith [h.1, h.2, Real.log_two_gt_d9, Real.log_two_lt_d9]
theorem exp_gamma_bounds :
    (1.78107 : ℝ) < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < 1.78108 := by
  have h₁ := Real.log_div_le_sum_range_add (x := 78107/278107) (by norm_num) (by norm_num) 8
  have h₂ := Real.sum_range_le_log_div (x := 78108/278108) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h₁ h₂
  constructor
  · apply (log_lt_iff_lt_exp (by norm_num)).mp
    linarith [gamma_bounds.1]
  · apply (lt_log_iff_exp_lt (by norm_num)).mp
    linarith [gamma_bounds.2]
end ChenSections.EulerGamma
end

section
namespace ChenSections.Manuscript
open scoped BigOperators Classical
noncomputable section
def countedPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun p => p.Prime ∧ 2 ≤ N - p ∧
    Squarefree (N - p) ∧ (N - p).primeFactorsList.length ≤ 2
def lowerWeight (N : ℕ) : ℝ :=
  ∑ p ∈ (countedPrimes N).filter (fun p => p.Coprime N),
    Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ))
def lowerProduct (N : ℕ) : ℝ :=
  ∏ p ∈ ((Finset.range (⌊Real.exp (65 / 16 : ℝ)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N)), (1 - 1 / ((p : ℝ) - 1))
abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}
def singularSeries (N : ℕ) : ℝ :=
  2 * Real.exp (-Real.eulerMascheroniConstant) *
    (∏' p : OddPrime, (1 - 1 / (((p.val : ℝ) - 1) ^ 2))) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
def LowerProposition : Prop :=
  ∀ N : ℕ, Even N → 42.83 ≤ Real.log N → Real.log N ≤ 43 →
    0.008 * ((N : ℝ) / 6) * lowerProduct N < lowerWeight N
def UpperProposition : Prop :=
  ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
    0.0059 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card
theorem lowerProduct_pos (N : ℕ) : 0 < lowerProduct N := by
  apply Finset.prod_pos
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).mpr (by linarith)
theorem oddPrime_square_losses_summable :
    Summable (fun p : OddPrime => 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  have hi : Function.Injective (fun p : OddPrime => p.val - 1) := by
    intro p q h
    apply Subtype.ext
    have hp := p.property.2
    have hq := q.property.2
    change p.val - 1 = q.val - 1 at h
    omega
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hi
  exact hs.congr (fun p => by
    have hp : 1 ≤ p.val := by have := p.property.2; omega
    simp [Nat.cast_sub hp])
private theorem oddPrime_factor_pos (p : OddPrime) :
    0 < (1 - 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  have hp : (2 : ℝ) < p.val := by exact_mod_cast p.property.2
  apply sub_pos.mpr
  apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
  nlinarith [sq_nonneg ((p.val : ℝ) - 2)]
theorem oddPrime_product_converges :
    Multipliable (fun p : OddPrime => 1 - 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  apply multipliable_one_sub_of_summable
  exact oddPrime_square_losses_summable.congr (fun p => (Real.norm_of_nonneg (by positivity)).symm)
theorem oddPrime_product_pos : 0 < ∏' p : OddPrime, (1 - 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  have ha := tprod_one_add_ne_zero_of_summable
    (f := fun p : OddPrime => -(1 / (((p.val : ℝ) - 1) ^ 2)))
    (fun p => by simpa only [← sub_eq_add_neg] using (oddPrime_factor_pos p).ne')
    (oddPrime_square_losses_summable.congr (fun p => by
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]))
  apply lt_of_le_of_ne (tprod_nonneg (fun p => (oddPrime_factor_pos p).le))
  simpa only [← sub_eq_add_neg, ne_eq, eq_comm] using ha
theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  unfold singularSeries
  apply mul_pos (mul_pos (by positivity) oddPrime_product_pos)
  apply Finset.prod_pos
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)
theorem singularSeries_nonneg (N : ℕ) : 0 ≤ singularSeries N := by
  exact (singularSeries_pos N).le
theorem prime_or_distinct_semiprime {m : ℕ} (hm : 2 ≤ m) (hs : Squarefree m)
    (hΩ : m.primeFactorsList.length ≤ 2) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r := by
  have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
  have hnodup := hs.nodup_primeFactorsList
  have hall : ∀ p ∈ m.primeFactorsList, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  generalize he : m.primeFactorsList = l at hprod hnodup hall hΩ
  cases l with
  | nil => simp at hprod; omega
  | cons q rest =>
    cases rest with
    | nil =>
      have hq := hall q (by simp)
      simp at hprod
      exact Or.inl (hprod ▸ hq)
    | cons r rest =>
      cases rest with
      | nil =>
        right
        refine ⟨q, r, hall q (by simp), hall r (by simp), ?_, ?_⟩
        · simpa using hnodup
        · simpa using hprod.symm
      | cons t tail => simp at hΩ
def HasRepresentation (N : ℕ) : Prop :=
  ∃ p m : ℕ, N = p + m ∧ p.Prime ∧
    (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r)
theorem representation_of_mem {N p : ℕ} (hp : p ∈ countedPrimes N) : HasRepresentation N := by
  obtain ⟨hle, hprime, htwo, hsq, hlen⟩ := Finset.mem_filter.mp hp
  have hlt := Finset.mem_range.mp hle
  exact ⟨p, N - p, by omega, hprime, prime_or_distinct_semiprime htwo hsq hlen⟩
theorem lowerWeight_le_count (N : ℕ) (hN : 1 < N) :
    lowerWeight N ≤ ((countedPrimes N).filter (fun p => p.Coprime N)).card * (Real.log N / 4) := by
  have hnR : (1 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := by linarith
  have hlog := Real.log_nonneg hnR.le
  unfold lowerWeight
  calc
    _ ≤ ∑ _p ∈ (countedPrimes N).filter (fun p => p.Coprime N), Real.log N / 4 := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := (Finset.mem_filter.mp hp).1
      obtain ⟨hl, hprime, _⟩ := Finset.mem_filter.mp hm
      have hlt : (p : ℝ) < N := by exact_mod_cast (Finset.mem_range.mp hl)
      have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hdiv : (p : ℝ) / N ≤ 1 := (div_le_one hnpos).mpr hlt.le
      have hquad : 0 ≤ ((p : ℝ) / N) * (1 - p / (N : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hdiv)
      have hmax : ((p : ℝ) / N) * (1 - p / (N : ℝ)) ≤ 1/4 := by
        nlinarith [sq_nonneg ((p : ℝ) / N - 1/2)]
      calc
        _ = Real.log p * (((p : ℝ) / N) * (1 - p / (N : ℝ))) := by ring
        _ ≤ Real.log N * (((p : ℝ) / N) * (1 - p / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (Real.log_le_log hpos hlt.le) hquad
        _ ≤ Real.log N * (1/4) := mul_le_mul_of_nonneg_left hmax hlog
        _ = _ := by ring
    _ = _ := by simp
theorem count_of_lower (h : LowerProposition) (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43) :
    0.032 * ((N : ℝ) / 6) * lowerProduct N / Real.log N <
      ((countedPrimes N).filter (fun p => p.Coprime N)).card := by
  have hN : 1 < N := by
    by_contra! hc
    interval_cases N <;> norm_num at hlo
  have hbound := lt_of_lt_of_le (h N he hlo hhi) (lowerWeight_le_count N hN)
  apply (div_lt_iff₀ (by linarith : 0 < Real.log N)).mpr
  linarith
theorem representation_of_lower (h : LowerProposition) (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43) : HasRepresentation N := by
  have hweight := h N he hlo hhi
  have hn : (0 : ℝ) ≤ 0.008 * ((N : ℝ) / 6) * lowerProduct N :=
    mul_nonneg (by positivity) (lowerProduct_pos N).le
  by_contra hnorep
  have hempty : countedPrimes N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun _ hp => hnorep (representation_of_mem hp))
  simp [lowerWeight, hempty] at hweight
  linarith
theorem representation_of_upper (h : UpperProposition) (N : ℕ) (he : Even N)
    (hlo : 4600 ≤ Real.log N) : HasRepresentation N := by
  have hc := h N he hlo
  have hn : 0 ≤ 0.0059 * singularSeries N * N / (Real.log N)^2 := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (singularSeries_nonneg N))
      (Nat.cast_nonneg _)) (sq_nonneg _)
  have hcard : 0 < (countedPrimes N).card := by exact_mod_cast lt_of_le_of_lt hn hc
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  exact representation_of_mem hp
end
end ChenSections.Manuscript
end

section
namespace ChenSections.PrimitiveCharacters
noncomputable section
open scoped Classical
def primitiveFamily (p : ℕ) : Finset (DirichletCharacter ℂ p) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
theorem primitive_iff_nonprincipal {p : ℕ} [hp : Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    χ.IsPrimitive ↔ χ ≠ 1 := by
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro he h₁
    rw [(χ.eq_one_iff_conductor_eq_one).mp h₁] at he
    exact hp.out.ne_one he.symm
  · intro hχ
    rcases (Nat.dvd_prime hp.out).mp χ.conductor_dvd_level with h | h
    · exact False.elim (hχ (χ.eq_one_iff_conductor_eq_one.mpr h))
    · exact h
theorem primitiveFamily_eq_erase (p : ℕ) [Fact p.Prime] :
    primitiveFamily p = Finset.univ.erase (1 : DirichletCharacter ℂ p) := by
  classical
  ext χ
  simp [primitiveFamily, primitive_iff_nonprincipal]
theorem primitiveFamily_card (p : ℕ) [hp : Fact p.Prime] :
    (primitiveFamily p).card = p-2 := by
  classical
  rw [primitiveFamily_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.totient_prime hp.out]
  omega
private theorem star_value {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (a : ZMod p) :
    star (χ a) = χ a⁻¹ := by
  rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply']
theorem primePrimitiveInner {p : ℕ} [hp : Fact p.Prime] (a b : ZMod p)
    (ha : IsUnit a) (hb : IsUnit b) :
    (∑ χ ∈ primitiveFamily p, star (χ a) * χ b) / ((p : ℂ)-1) =
      (if a = b then 1 else 0) - 1 / ((p : ℂ)-1) := by
  classical
  rw [primitiveFamily_eq_erase]
  simp_rw [star_value]
  have ht := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
  have hs := Finset.sum_erase_add Finset.univ
    (fun χ : DirichletCharacter ℂ p => χ a⁻¹ * χ b) (Finset.mem_univ 1)
  rw [ht, Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_le, Nat.cast_one] at hs
  rw [MulChar.one_apply ha.inv, MulChar.one_apply hb, mul_one] at hs
  have hd : (p : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one)
  rw [eq_sub_of_add_eq hs, sub_div]
  split_ifs <;> simp [hd]
theorem primePrimitiveDifference {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (∑ χ ∈ primitiveFamily p, star (χ (a : ZMod p)) * χ (b : ZMod p)) / ((p : ℂ)-1) =
      (if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1) := by
  have hau : IsUnit (a : ZMod p) :=
    isUnit_iff_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
  have hbu : IsUnit (b : ZMod p) :=
    isUnit_iff_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb)
  rw [primePrimitiveInner _ _ hau hbu]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
theorem primePrimitiveMeanSquare {ι : Type*} {p : ℕ} [Fact p.Prime]
    (window : Finset ι) (residue : ι → ZMod p) (weight : ι → ℂ)
    (hunit : ∀ i ∈ window, IsUnit (residue i)) :
    (∑ χ ∈ primitiveFamily p,
      star (∑ i ∈ window, weight i * χ (residue i)) *
        (∑ i ∈ window, weight i * χ (residue i))) / ((p : ℂ) - 1) =
    ∑ i ∈ window, ∑ j ∈ window, (star (weight i) * weight j) *
      ((if residue i = residue j then 1 else 0) - 1 / ((p : ℂ) - 1)) := by
  classical
  have swap (f : ι → ι → DirichletCharacter ℂ p → ℂ) :
      (∑ χ ∈ primitiveFamily p, ∑ i ∈ window, ∑ j ∈ window, f i j χ) =
      ∑ i ∈ window, ∑ j ∈ window, ∑ χ ∈ primitiveFamily p, f i j χ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  calc
    _ = (∑ χ ∈ primitiveFamily p, ∑ i ∈ window, ∑ j ∈ window,
        (star (weight i) * weight j) * (star (χ (residue i)) * χ (residue j))) /
        ((p : ℂ) - 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro χ _
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    _ = _ := by
      rw [swap, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, mul_div_assoc, primePrimitiveInner _ _ (hunit i hi) (hunit j hj)]
theorem primePrimitiveMeanSquare_norm {ι : Type*} {p : ℕ} [Fact p.Prime]
    (window : Finset ι) (residue : ι → ZMod p) (weight : ι → ℂ)
    (hunit : ∀ i ∈ window, IsUnit (residue i)) :
    (∑ χ ∈ primitiveFamily p, ‖∑ i ∈ window, weight i * χ (residue i)‖^2) / ((p : ℝ)-1) =
      (∑ i ∈ window, ∑ j ∈ window, (star (weight i) * weight j) *
        ((if residue i = residue j then 1 else 0) - 1 / ((p : ℂ)-1))).re := by
  have hnorm (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.sq_norm]
    exact Complex.mul_conj z
  have he := primePrimitiveMeanSquare window residue weight hunit
  simp_rw [hnorm] at he
  apply_fun Complex.re at he
  simpa only [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re] using he
end
end ChenSections.PrimitiveCharacters
end

section
namespace ChenSections.SharedWindows
open Finset
noncomputable section
private theorem separated_card {s : Finset ℕ} {lower upper gap : ℝ} (hl : lower ≤ upper)
    (hg : 0 ≤ gap) (hb : ∀ x ∈ s, lower ≤ (x : ℝ) ∧ (x : ℝ) ≤ upper)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a < b → gap ≤ (b : ℝ) - a) :
    ((s.card : ℝ) - 1) * gap ≤ upper - lower := by
  induction s using Finset.induction_on_max generalizing upper with
  | empty => simp; linarith
  | insert x s hx ih =>
    have hn : x ∉ s := fun h => (lt_irrefl x) (hx x h)
    have hxu := (hb x (mem_insert_self _ _)).2
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp; linarith
    · have hx' := s.max'_mem hs
      have hsep := hd _ (mem_insert_of_mem hx') x (mem_insert_self _ _) (hx _ hx')
      have hmax := ih (upper := ((s.max' hs : ℕ) : ℝ))
        (hb _ (mem_insert_of_mem hx')).1
        (fun z hz => ⟨(hb z (mem_insert_of_mem hz)).1, by exact_mod_cast s.le_max' z hz⟩)
        (fun a ha b hbe hab => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hbe) hab)
      linarith
private theorem residue_gap {a b m : ℕ} (hm : Odd m) (ha : Odd a) (hb : Odd b)
    (hab : a < b) (hd : (m : ℤ) ∣ (b : ℤ) - a) : (2 : ℝ) * m ≤ (b : ℝ) - a := by
  rcases hm with ⟨k, hk⟩
  rcases ha with ⟨i, hi⟩
  rcases hb with ⟨j, hj⟩
  rcases hd with ⟨t, ht⟩
  have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  have htpos : 0 < t := by
    have : 0 < (m : ℤ) * t := by rw [← ht]; exact sub_pos.mpr (by exact_mod_cast hab)
    exact (mul_pos_iff_of_pos_left hmpos).mp this
  have hmod := congrArg (fun x : ℤ => x % 2) ht
  have hme : (m : ℤ) % 2 = 1 := by omega
  have hae : (a : ℤ) % 2 = 1 := by omega
  have hbe : (b : ℤ) % 2 = 1 := by omega
  change ((b : ℤ) - a) % 2 = ((m : ℤ) * t) % 2 at hmod
  rw [Int.sub_emod, Int.mul_emod, hbe, hae, hme] at hmod
  have htwo : (2 : ℤ) ≤ t := by omega
  have := mul_le_mul_of_nonneg_left htwo hmpos.le
  rw [← ht] at this
  exact_mod_cast (by linarith : 2 * (m : ℤ) ≤ (b : ℤ) - a)
theorem residue_neighbors {s : Finset ℕ} {m x : ℕ} {lower upper : ℝ}
    (hm : Odd m) (hx : x ∈ s)
    (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper) :
    (((s.filter fun a : ℕ => (m : ℤ) ∣ (a : ℤ) - x).erase x).card : ℝ) * (2 * m) ≤
      upper - lower := by
  classical
  let t := s.filter fun a : ℕ => (m : ℤ) ∣ (a : ℤ) - x
  have hxt : x ∈ t := by simp [t, hx]
  have hsep := separated_card (s := t) (lower := lower) (upper := upper)
    (gap := 2 * (m : ℝ)) ((hw x hx).2.1.trans (hw x hx).2.2) (by positivity)
    (fun a ha => (hw a (mem_filter.mp ha).1).2)
    (fun a ha b hb hab => residue_gap hm (hw a (mem_filter.mp ha).1).1
      (hw b (mem_filter.mp hb).1).1 hab (by
        have h := dvd_sub (mem_filter.mp hb).2 (mem_filter.mp ha).2
        convert h using 1; ring))
  change ((t.erase x).card : ℝ) * _ ≤ _
  rw [card_erase_of_mem hxt, Nat.cast_sub (card_pos.mpr ⟨x,hxt⟩), Nat.cast_one]
  exact hsep
def onCongruence (m a b : ℕ) : Prop := a ≠ b ∧ (m : ℤ) ∣ (b : ℤ) - a
instance (m a b : ℕ) : Decidable (onCongruence m a b) := by unfold onCongruence; infer_instance
theorem onCongruence_comm (m a b : ℕ) : onCongruence m a b ↔ onCongruence m b a := by
  unfold onCongruence
  rw [ne_comm, ← dvd_neg, neg_sub]
theorem ordered_spacing {s : Finset ℕ} {m : ℕ} {lower upper H : ℝ} (w : ℕ → ℝ)
    (hm : Odd m) (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper)
    (hwidth : lower ≤ upper) (hmass : ∑ a ∈ s, (w a)^2 ≤ H) :
    (∑ a ∈ s, ∑ b ∈ s, if onCongruence m a b then w a * w b else 0)
      ≤ H * (upper-lower) / 2 / m := by
  classical
  have hmpos : 0 < (m : ℝ) := by
    obtain ⟨k, hk⟩ := hm
    exact_mod_cast (by omega : 0 < m)
  let G (a b : ℕ) := if onCongruence m a b then (w a)^2 else 0
  have hrow (a : ℕ) (ha : a ∈ s) :
      ∑ b ∈ s, G a b ≤ (w a)^2 * ((upper-lower)/(2*m)) := by
    have he : (s.filter (onCongruence m a)) = (s.filter fun b : ℕ => (m : ℤ) ∣ (b : ℤ)-a).erase a := by
      ext b
      simp [onCongruence, ne_comm, and_left_comm]
    have hc := residue_neighbors hm ha hw
    have hc' : ((s.filter (onCongruence m a)).card : ℝ) ≤ (upper-lower)/(2*m) := by
      rw [he]; exact (le_div_iff₀ (by positivity)).mpr hc
    simp only [G, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg (w a))]
  have hswap : (∑ a ∈ s, ∑ b ∈ s, G b a) = ∑ a ∈ s, ∑ b ∈ s, G a b := Finset.sum_comm
  have hav : 2 * (∑ a ∈ s, ∑ b ∈ s, if onCongruence m a b then w a * w b else 0)
      ≤ (∑ a ∈ s, ∑ b ∈ s, G a b) + ∑ a ∈ s, ∑ b ∈ s, G b a := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => by
      unfold G
      by_cases h : onCongruence m a b
      · simp only [ite_eq_left h, ite_eq_left ((onCongruence_comm m a b).mp h)]
        nlinarith [sq_nonneg (w a - w b)]
      · simp [h, mt (onCongruence_comm m a b).mpr h]
  rw [hswap] at hav
  have hh := Finset.sum_le_sum hrow
  rw [← Finset.sum_mul] at hh
  have ht := mul_le_mul_of_nonneg_right hmass (div_nonneg (sub_nonneg.mpr hwidth)
    (show 0 ≤ 2*(m:ℝ) by positivity))
  calc
    _ ≤ H * ((upper-lower)/(2*m)) := by linarith
    _ = _ := by ring
end
end ChenSections.SharedWindows
end

section
namespace ChenSections.TailConductor
open Finset Real
noncomputable section
theorem dyadic_cover {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) :
    ∃ j : ℕ, 2^j * R ≤ x ∧ x < 2 * (2^j * R) := by
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near (x := x/R) (y := (2:ℝ))
    ((one_le_div hR).mpr hx) (by norm_num)
  refine ⟨j, (le_div_iff₀ hR).mp hl, ?_⟩
  have he := (div_lt_iff₀ hR).mp hu
  rw [pow_succ] at he
  linarith
def dyadicIndex (R : ℝ) (x : ℕ) : ℕ :=
  if h : 0 < R ∧ R ≤ (x:ℝ) then (dyadic_cover h.1 h.2).choose else 0
theorem dyadicIndex_mem {R : ℝ} {x : ℕ} (hR : 0 < R) (hx : R ≤ x) :
    2^(dyadicIndex R x)*R ≤ (x:ℝ) ∧ (x:ℝ) < 2*(2^(dyadicIndex R x)*R) := by
  simp only [dyadicIndex, dite_eq_left (show 0 < R ∧ R ≤ x from ⟨hR,hx⟩)]
  exact (dyadic_cover hR hx).choose_spec
theorem sum_dyadic_partition {s : Finset ℕ} (R : ℝ) (value : ℕ → ℝ) :
    ∑ r ∈ s, value r = ∑ j ∈ s.image (dyadicIndex R),
      ∑ r ∈ s.filter (fun r => dyadicIndex R r = j), value r := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem _ hr)]
private theorem powers_two_sum (k : ℕ) : ∑ j ∈ range k, (2:ℝ)^j = 2^k-1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
private theorem reciprocal_two_sum (k : ℕ) : ∑ j ∈ range k, 1/(2:ℝ)^j = 2-2/2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    ring
theorem dyadic_totals (s : Finset ℕ) {R H c : ℝ} (hR : 1 ≤ R) (hc : 1 ≤ c)
    (hHp : 0 < H) (hH : 2 ≤ Real.log H) (hs : ∀ j ∈ s, 2^j*R ≤ H/c) :
    (∑ j ∈ s, 2^j*R) ≤ 2*H/c ∧
      (∑ j ∈ s, 1/(2^j*R)) ≤ 2/R ∧ (s.card:ℝ) ≤ 2*Real.log H := by
  have hRp : 0 < R := by linarith
  have hcp : 0 < c := by linarith
  by_cases he : s.Nonempty
  · let m := s.max' he
    have hmem : m ∈ s := s.max'_mem he
    have hsub : s ⊆ range (m+1) := fun j hj => mem_range.mpr (by
      have := s.le_max' j hj
      dsimp [m]; omega)
    have hlast := hs m hmem
    constructor
    · calc
        _ ≤ ∑ j ∈ range (m+1), (2:ℝ)^j*R :=
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
        _ = (2^(m+1)-1)*R := by rw [← sum_mul, powers_two_sum]
        _ ≤ _ := by
          rw [pow_succ, show 2*H/c = 2*(H/c) by ring]
          nlinarith only [hlast, hRp]
    constructor
    · calc
        _ ≤ ∑ j ∈ range (m+1), 1/((2:ℝ)^j*R) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
        _ = (2-2/2^(m+1))/R := by
          simp only [← div_div, ← sum_div, reciprocal_two_sum]
        _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hRp.le
    · have hpowpos : (0:ℝ) < 2^m := by positivity
      have hpow : (2:ℝ)^m ≤ H := by
        have hlast' := (le_div_iff₀ hcp).mp hlast
        have h₁ := mul_le_mul_of_nonneg_left hR hpowpos.le
        have h₂ := mul_le_mul_of_nonneg_left hc (mul_nonneg hpowpos.le hRp.le)
        linarith
      have hlog := Real.log_le_log hpowpos hpow
      rw [Real.log_pow] at hlog
      have hcard : (s.card:ℝ) ≤ m+1 := by
        exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
      have hln : (2/3:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α := ℝ) m)]
  · have hs' : s = ∅ := not_nonempty_iff_eq_empty.mp he
    subst s
    simp only [sum_empty, card_empty, Nat.cast_zero]
    exact ⟨by positivity, by positivity, by linarith⟩
theorem dyadic_aggregate (s : Finset ℕ) (value : ℕ → ℝ) {R H c A B C : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hHp : 0 < H) (hH : 2 ≤ Real.log H)
    (hcond : ∀ r ∈ s, R ≤ (r:ℝ) ∧ (r:ℝ) ≤ H/c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hblock : ∀ j ∈ s.image (dyadicIndex R),
      (∑ r ∈ s.filter (fun r => dyadicIndex R r = j), value r) ≤
        A*(2^j*R) + B + C*(1/(2^j*R))) :
    (∑ r ∈ s, value r) ≤ A*(2*H/c) + B*(2*Real.log H) + C*(2/R) := by
  let blocks := s.image (dyadicIndex R)
  have hRp : 0 < R := by linarith
  have ht := dyadic_totals blocks hR hc hHp hH (fun j hj => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact (dyadicIndex_mem hRp (hcond r hr).1).1.trans (hcond r hr).2)
  rw [sum_dyadic_partition R value]
  refine (sum_le_sum hblock).trans ?_
  change (∑ j ∈ blocks, (A*(2^j*R)+B+C*(1/(2^j*R)))) ≤ _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht.1 hA)
      (by simpa only [mul_comm B] using mul_le_mul_of_nonneg_right ht.2.2 hB))
    (mul_le_mul_of_nonneg_left ht.2.1 hC)
end
end ChenSections.TailConductor
end

section
namespace ChenSections.SwitchedIntegral
open Finset Real MeasureTheory Set
open scoped Interval
noncomputable section
private def coefficient (n : ℕ) : ℝ :=
  log 2 - ∑ j ∈ range n, (3 / 2 : ℝ) ^ (j + 1) / (j + 1)
private def polynomial (u : ℝ) :=
  ∑ i ∈ range 8, coefficient (i+1) * u^i
private theorem eighth_negative : coefficient 8 < 0 := by
  have h := Real.log_two_lt_d9
  norm_num [coefficient, sum_range_succ]
  linarith
private theorem finite_expansion (u : ℝ) :
    (1-u)*(log 2 + u*polynomial u) =
    log 2 - (∑ j ∈ range 8, ((3/2)*u)^(j+1)/(j+1)) - coefficient 8*u^9 := by
  norm_num [polynomial, coefficient, sum_range_succ]
  ring
theorem integrand_le {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3) :
    log (2-3*u)/(u*(1-u)) ≤ log 2/u + polynomial u := by
  have hx : 0 ≤ 3 / 2 * u := by positivity
  have hx' : (3 / 2 : ℝ) * u < 1 := by linarith
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := 3/2*u) (by simpa [abs_of_nonneg hx] using hx')
  have hle := hsum.summable.sum_le_tsum (range 8) (fun n _ => by positivity)
  rw [hsum.tsum_eq] at hle
  have hlog : log (2-3*u) = log 2 + log (1-3/2*u) := by
    rw [show 2-3*u = 2*(1-3/2*u) by ring, Real.log_mul (by norm_num) (by linarith)]
  have hrem : coefficient 8 * u^9 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg eighth_negative.le (by positivity)
  apply (div_le_iff₀ (mul_pos hu (by linarith))).mpr
  rw [hlog, show (log 2/u + polynomial u) * (u*(1-u)) =
      (1-u)*(log 2 + u*polynomial u) by field_simp, finite_expansion]
  linarith
theorem integral_le_eight_terms {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∫ u in a..b, log (2-3*u)/(u*(1-u))) ≤
    log 2 * log (b/a) + ∑ i ∈ range 8,
      (log 2 - ∑ j ∈ range (i+1), (3/2 : ℝ)^(j+1)/(j+1)) *
      ((b^(i+1)-a^(i+1))/(i+1)) := by
  have hpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x ∧ x ≤ 1/3 := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1, hx.2.trans hb⟩
  have hc : ContinuousOn (fun u : ℝ => log (2-3*u)/(u*(1-u))) (uIcc a b) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro x hx
      obtain ⟨_, h⟩ := hpos x hx
      linarith
    · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    · intro x hx
      obtain ⟨h₀, h₁⟩ := hpos x hx
      exact mul_ne_zero h₀.ne' (sub_ne_zero.mpr (ne_of_gt (by linarith : x < 1)))
  have hlog : ContinuousOn (fun u : ℝ => log 2/u) (uIcc a b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hpos x hx).1.ne')
  have hpoly : Continuous polynomial := by unfold polynomial; fun_prop
  calc
    _ ≤ ∫ u in a..b, log 2/u + polynomial u :=
      intervalIntegral.integral_mono_on hab hc.intervalIntegrable
        (hlog.add hpoly.continuousOn).intervalIntegrable (fun u hu =>
          integrand_le (ha.trans_le hu.1) (hu.2.trans hb))
    _ = _ := by
      rw [intervalIntegral.integral_add hlog.intervalIntegrable (hpoly.intervalIntegrable a b)]
      have hid : (fun x : ℝ => log 2 / x) = fun x => log 2 * (1 / x) := by funext; ring
      rw [hid, intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans_le hab)]
      congr 1
      unfold polynomial
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        (show Continuous (fun u : ℝ => coefficient (i+1)*u^i) by fun_prop).intervalIntegrable ..)]
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      rfl
theorem inner_integral {L u : ℝ} (hL : 0 < L) (hu : u ≤ 1/3) :
    (∫ v in L/3..(L*(1-u)/2), 1/(v*(L*(1-u)-v))) =
      log (2-3*u)/(L*(1-u)) := by
  have ht : 0 < L*(1-u) := mul_pos hL (by linarith)
  have hab : L/3 ≤ L*(1-u)/2 := by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hu)]
  have hin (x : ℝ) (hx : x ∈ uIcc (L/3) (L*(1-u)/2)) :
      0 < x ∧ 0 < L*(1-u)-x := by
    rw [uIcc_of_le hab] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hderiv (x : ℝ) (hx : x ∈ uIcc (L/3) (L*(1-u)/2)) :
      HasDerivAt (fun t : ℝ => (log t - log (L*(1-u)-t))/(L*(1-u)))
        (1/(x*(L*(1-u)-x))) x := by
    obtain ⟨hx₁,hx₂⟩ := hin x hx
    have hd := ((Real.hasDerivAt_log hx₁.ne').sub
      (((hasDerivAt_id x).const_sub (L*(1-u))).log hx₂.ne')).div_const (L*(1-u))
    have hunit : 0 < 1-u := by linarith
    convert hd using 1 <;> dsimp
    field_simp [hx₁.ne',hx₂.ne',ht.ne',hunit.ne',hL.ne']
    ring
  have hc : ContinuousOn (fun x : ℝ => 1/(x*(L*(1-u)-x))) (uIcc (L/3) (L*(1-u)/2)) :=
    continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun x hx => mul_ne_zero (hin x hx).1.ne' (hin x hx).2.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  rw [show L*(1-u)-L*(1-u)/2 = L*(1-u)/2 by ring, sub_self, zero_div, zero_sub]
  have hrem : 0 < L*(1-u)-L/3 := by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hu)]
  have heq : (L*(1-u)-L/3)/(L/3) = 2-3*u := by field_simp; ring
  rw [← heq, Real.log_div hrem.ne' (by positivity)]
  ring
private theorem outer_deriv {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) :
    HasDerivAt (fun x : ℝ => log (2-3*x)/(1-x))
      (((-3/(2-3*u))*(1-u) + log (2-3*u))/(1-u)^2) u := by
  have hp : 0 < 2-3*u := by linarith [hu.2]
  have hq : 0 < 1-u := by linarith [hu.2]
  have hd := ((((hasDerivAt_id u).const_mul 3).const_sub 2).log hp.ne').div
    ((hasDerivAt_id u).const_sub 1) hq.ne'
  convert hd using 1 <;> first | rfl | simp
theorem outer_weight_antitone : AntitoneOn
    (fun u : ℝ => log (2-3*u)/(1-u)) (Icc (0:ℝ) (1/3)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
  · exact fun u hu => (outer_deriv hu).continuousAt.continuousWithinAt
  · exact fun u hu => (outer_deriv (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hi : u ∈ Icc (0:ℝ) (1/3) := interior_subset hu
    rw [(outer_deriv hi).deriv]
    have hp : 0 < 2-3*u := by linarith [hi.2]
    have hlog := Real.log_le_sub_one_of_pos hp
    have hr : 1 ≤ 3*(1-u)/(2-3*u) := (le_div_iff₀ hp).mpr (by linarith)
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [show (-3/(2-3*u))*(1-u) = -(3*(1-u)/(2-3*u)) by ring]
    linarith [hi.1]
theorem outer_weight_range {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) :
    0 ≤ log (2-3*u)/(1-u) ∧ log (2-3*u)/(1-u) ≤ 1 := by
  constructor
  · exact div_nonneg (Real.log_nonneg (by linarith [hu.2])) (by linarith [hu.2])
  · have h := outer_weight_antitone (show (0:ℝ) ∈ Icc 0 (1/3:ℝ) by constructor <;> norm_num) hu hu.1
    norm_num at h
    linarith [Real.log_two_lt_d9]
end
end ChenSections.SwitchedIntegral
end

section
namespace ChenSections.UpperBranchHarmonic
open Finset intervalIntegral Set MeasureTheory
private theorem integral_on_subinterval {f : ℝ → ℝ} {a b l r : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : a ≤ l) (hl : l ≤ r) (hb : r ≤ b) :
    IntervalIntegrable f volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hl]
  exact hf.mono (Icc_subset_Icc ha hb)
theorem monotone_atomic_sum (S : Finset ℕ) (position mass : ℕ → ℝ)
    (w density : ℝ → ℝ) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hloc : ∀ p ∈ S, position p ∈ Icc a b)
    (hm : ∀ p ∈ S, 0 ≤ mass p)
    (hW : ContinuousOn w (Icc a b)) (hinc : MonotoneOn w (Icc a b)) (h₀ : 0 ≤ w a)
    (hd : ContinuousOn density (Icc a b)) (hd₀ : ∀ x ∈ Icc a b, 0 ≤ density x)
    (htail : ∀ x ∈ Icc a b, ∑ p ∈ S.filter (fun p => x ≤ position p), mass p ≤
      (∫ t in x..b, density t) + δ) :
    (∑ p ∈ S, w (position p)*mass p) ≤ (∫ x in a..b, w x*density x) + δ*w b := by
  classical
  have hind (T : Finset ℕ) : T ⊆ S → ∀ l ∈ Icc a b, ∀ base ≤ w l,
      (∀ p ∈ T, l ≤ position p) →
      (∑ p ∈ T, (w (position p)-base)*mass p) ≤
      (∫ x in l..b, (w x-base)*density x) + δ*(w b-base) := by
    refine Finset.strongInductionOn T ?_
    · intro T ih hTS l hl base hb hT
      have hnon {s t : ℝ} (hs : l ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
          0 ≤ ∫ x in s..t, (w x-base)*density x := by
        apply intervalIntegral.integral_nonneg hst
        intro x hx
        have hxl := hs.trans hx.1
        have hxab : x ∈ Icc a b := ⟨hl.1.trans hxl,hx.2.trans ht⟩
        exact mul_nonneg (sub_nonneg.mpr (hb.trans (hinc hl hxab hxl))) (hd₀ x hxab)
      by_cases hne : T.Nonempty
      · let t := (T.image position).min' (hne.image position)
        have htmem : t ∈ T.image position := min'_mem _ _
        obtain ⟨p,hp,hpt⟩ := mem_image.mp htmem
        have hmin (q : ℕ) (hq : q ∈ T) : t ≤ position q :=
          min'_le _ _ (mem_image_of_mem position hq)
        have ht : t ∈ Icc a b := hpt ▸ hloc p (hTS hp)
        have hlt : l ≤ t := hpt ▸ hT p hp
        have hpos : 0 ≤ w t-base := sub_nonneg.mpr (hb.trans (hinc hl ht hlt))
        have hi := ih (T.erase p) (erase_ssubset hp) (fun _ h => hTS (mem_of_mem_erase h))
          t ht (w t) le_rfl (fun q hq => hmin q (mem_of_mem_erase hq))
        have hmass : ∑ q ∈ T, mass q ≤ (∫ x in t..b, density x) + δ := by
          apply le_trans _ (htail t ht)
          apply sum_le_sum_of_subset_of_nonneg
          · exact fun q hq => mem_filter.mpr ⟨hTS hq,hmin q hq⟩
          · exact fun q hq _ => hm q (mem_filter.mp hq).1
        have heq :
            ∑ q ∈ T, (w (position q)-base)*mass q =
              (w t-base)*(∑ q ∈ T, mass q) +
              ∑ q ∈ T.erase p, (w (position q)-w t)*mass q := by
          have hz : ∑ q ∈ T.erase p, (w (position q)-w t)*mass q =
                    ∑ q ∈ T, (w (position q)-w t)*mass q := by
            simpa [hpt] using sum_erase_add (s := T) (fun q => (w (position q)-w t)*mass q) hp
          rw [hz,mul_sum,←sum_add_distrib]
          exact sum_congr rfl fun q _ => by ring
        have hc := integral_on_subinterval hd ht.1 ht.2 le_rfl
        have hi₁ (c : ℝ) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
            IntervalIntegrable (fun x => (w x-c)*density x) volume u v :=
          integral_on_subinterval ((hW.sub (continuousOn_const (c := c))).mul hd) hu huv hv
        have heqi : (w t-base)*(∫ x in t..b, density x) +
            (∫ x in t..b, (w x-w t)*density x) = ∫ x in t..b, (w x-base)*density x := by
          rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add
            (f := fun x => (w t-base)*density x) (g := fun x => (w x-w t)*density x)
            (hc.const_mul _) (hi₁ _ ht.1 ht.2 le_rfl)]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp only
          ring
        have hadd := integral_add_adjacent_intervals (hi₁ base hl.1 hlt ht.2)
          (hi₁ base ht.1 ht.2 le_rfl)
        rw [heq]
        nlinarith only [hi, mul_le_mul_of_nonneg_left hmass hpos, heqi, hadd,
          hnon le_rfl hlt ht.2]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
        exact add_nonneg (hnon le_rfl hl.2 le_rfl)
          (mul_nonneg hδ (sub_nonneg.mpr (hb.trans (hinc hl ⟨hab,le_rfl⟩ hl.2))))
  simpa using hind S (by intro p hp; exact hp) a ⟨le_rfl,hab⟩ 0 h₀
    (fun p hp => (hloc p hp).1)
theorem antitone_atomic_sum (S : Finset ℕ) (position mass : ℕ → ℝ)
    (w density : ℝ → ℝ) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hloc : ∀ p ∈ S, position p ∈ Icc a b) (hm : ∀ p ∈ S, 0 ≤ mass p)
    (hW : ContinuousOn w (Icc a b)) (hdec : AntitoneOn w (Icc a b)) (h₀ : 0 ≤ w b)
    (hd : ContinuousOn density (Icc a b)) (hd₀ : ∀ x ∈ Icc a b, 0 ≤ density x)
    (hprefix : ∀ x ∈ Icc a b, ∑ p ∈ S.filter (fun p => position p ≤ x), mass p ≤
      (∫ t in a..x, density t) + δ) :
    (∑ p ∈ S, w (position p)*mass p) ≤ (∫ x in a..b, w x*density x) + δ*w a := by
  have flip {x:ℝ} (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := monotone_atomic_sum S (fun p => -position p) mass
    (fun x => w (-x)) (fun x => density (-x)) (neg_le_neg hab) hδ
    (fun p hp => ⟨neg_le_neg (hloc p hp).2,neg_le_neg (hloc p hp).1⟩) hm
    (hW.comp continuous_neg.continuousOn (fun _ hx => flip hx))
    (fun _ hx _ hy hxy => hdec (flip hy) (flip hx) (neg_le_neg hxy))
    (by simpa using h₀) (hd.comp continuous_neg.continuousOn (fun _ hx => flip hx))
    (fun x hx => hd₀ _ (flip hx))
  have ht (x : ℝ) (hx : x ∈ Icc (-b) (-a)) :
      (∑ p ∈ S.filter (fun p => x ≤ -position p), mass p) ≤
        (∫ t in x..(-a), density (-t)) + δ := by
    rw [intervalIntegral.integral_comp_neg]
    have heq : S.filter (fun p => x ≤ -position p) = S.filter (fun p => position p ≤ -x) := by
      ext p
      simp only [mem_filter]
      constructor <;> rintro ⟨hp,h⟩ <;> exact ⟨hp,by linarith⟩
    simpa only [heq,neg_neg] using hprefix (-x) (flip hx)
  specialize h ht
  have he := intervalIntegral.integral_comp_neg (fun t:ℝ => w t*density t) (a := -b) (b := -a)
  simpa [he] using h
end ChenSections.UpperBranchHarmonic
end

section
namespace ChenSections.UpperErrorNonunits
open scoped BigOperators Classical
theorem nonunit_count (s : Finset ℕ) {d M : ℕ} (hd : d ≠ 0) {z : ℝ} (hz : 0 < z)
    (hs : s ⊆ Finset.Icc 1 M)
    (hrough : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    (((s.filter fun n => ¬n.Coprime d).card : ℕ) : ℝ) ≤
      d.primeFactors.card * ((M:ℝ)/z) := by
  let divisors := d.primeFactors.filter (fun p : ℕ => z ≤ (p:ℝ))
  let multiples (p : ℕ) := (Finset.range (M+1)).filter (fun n => n ≠ 0 ∧ p ∣ n)
  have hsub : (s.filter fun n => ¬n.Coprime d) ⊆ divisors.biUnion multiples := by
    intro n hn
    obtain ⟨hn, hnc⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    obtain ⟨hnpos,hnM⟩ := Finset.mem_Icc.mp (hs hn)
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩,hrough n hn p hp hpn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hpn⟩⟩
  have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : (((s.filter fun n => ¬n.Coprime d).card : ℕ) : ℝ)
      ≤ ∑ p ∈ divisors, ((multiples p).card:ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ _ := hreal
    _ ≤ ∑ _p ∈ divisors, ((M:ℝ)/z) := by
      apply Finset.sum_le_sum
      intro p hp
      change ((Finset.filter _ (Finset.range M.succ)).card:ℝ) ≤ _
      rw [Nat.card_multiples']
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hz
        (Finset.mem_filter.mp hp).2)
    _ = (divisors.card:ℝ) * (M/z) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _) : divisors.card ≤ d.primeFactors.card)) (by positivity)
theorem full_center_cost (s t : Finset ℕ) {d M K : ℕ} (hd : d ≠ 0) {z : ℝ} (hz : 0 < z)
    (hs : s ⊆ Finset.Icc 1 M) (ht : t ⊆ Finset.Icc 1 K)
    (hsrough : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p)
    (htrough : ∀ n ∈ t, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    |(s.card:ℝ)*t.card/(d.totient:ℝ) -
      (s.filter (fun q => q.Coprime d)).card*(t.filter (fun n => n.Coprime d)).card/d.totient|
      ≤ 2 * M * K * d.primeFactors.card / (z*d.totient) := by
  have hsbad := nonunit_count s hd hz hs hsrough
  have htbad := nonunit_count t hd hz ht htrough
  have hsall := Finset.card_filter_add_card_filter_not (s := s) (fun q => q.Coprime d)
  have htall := Finset.card_filter_add_card_filter_not (s := t) (fun n => n.Coprime d)
  have hsC : (s.card:ℝ) ≤ M := by exact_mod_cast (Finset.card_le_card hs).trans_eq (by simp)
  have htC : (t.card:ℝ) ≤ K := by exact_mod_cast (Finset.card_le_card ht).trans_eq (by simp)
  have hsG : ((s.filter (fun q => q.Coprime d)).card:ℝ) ≤ s.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have htG : ((t.filter (fun n => n.Coprime d)).card:ℝ) ≤ t.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h1 : (s.card:ℝ) - (s.filter (fun q => q.Coprime d)).card =
      (s.filter (fun q => ¬q.Coprime d)).card := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast hsall.symm
  have h2 : (t.card:ℝ) - (t.filter (fun n => n.Coprime d)).card =
      (t.filter (fun n => ¬n.Coprime d)).card := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast htall.symm
  have hdφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)
  have hNN : (0:ℝ) ≤ (s.card:ℝ)*t.card -
      (s.filter (fun q => q.Coprime d)).card*(t.filter (fun n => n.Coprime d)).card :=
    sub_nonneg.mpr (mul_le_mul hsG htG (by positivity) (by positivity))
  rw [←sub_div, abs_of_nonneg (div_nonneg hNN hdφ.le), ←div_div, div_le_div_iff_of_pos_right hdφ]
  calc
    _ = ((s.card:ℝ) - (s.filter (fun q => q.Coprime d)).card) * t.card +
      (s.filter (fun q => q.Coprime d)).card * ((t.card:ℝ) - (t.filter (fun n => n.Coprime d)).card) := by ring
    _ ≤ d.primeFactors.card*((M:ℝ)/z)*K + M*(d.primeFactors.card*((K:ℝ)/z)) := by
      rw [h1,h2]
      exact add_le_add (mul_le_mul hsbad htC (by positivity) (by positivity))
        (mul_le_mul (hsG.trans hsC) htbad (by positivity) (by positivity))
    _ = _ := by ring
end ChenSections.UpperErrorNonunits
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators ComplexConjugate
theorem stdAddChar_conj {p : ℕ} [NeZero p] (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by simp [ZMod.stdAddChar_apply]
  rw [← Complex.inv_eq_conj hn, AddChar.map_neg_eq_inv]
noncomputable def additiveFourier {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ZMod.dft f a
theorem additiveFourier_apply {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier f a = (p : ℂ)⁻¹ *
      ∑ x : ZMod p, f x * ZMod.stdAddChar (-(x * a)) := by
  simp only [additiveFourier, ZMod.dft_apply, smul_eq_mul, mul_comm]
theorem additiveFourier_inversion {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (x : ZMod p) :
    f x = ∑ a : ZMod p, additiveFourier f a * ZMod.stdAddChar (a * x) := by
  have hinv := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at hinv
  calc
    f x = (p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * x) * ZMod.dft f a := by
      simpa only [smul_eq_mul] using hinv.symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [additiveFourier]
      ring
theorem additiveFourier_conjugate_coefficient {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) :
    (∑ x : ZMod p, ZMod.stdAddChar (x * a) * conj (f x)) =
      (p : ℂ) * conj (additiveFourier f a) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveFourier_apply]
  simp only [map_mul, map_inv₀, map_natCast, map_sum, stdAddChar_conj, neg_neg]
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem additiveFourier_energy {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ x : ZMod p, ‖f x‖ ^ 2) =
      (p : ℝ) * ∑ a : ZMod p, ‖additiveFourier f a‖ ^ 2 := by
  have heq : (∑ x : ZMod p, f x * conj (f x)) =
      (p : ℂ) * ∑ a : ZMod p, additiveFourier f a * conj (additiveFourier f a) := by
    calc
      _ = ∑ x : ZMod p, ∑ a : ZMod p,
          additiveFourier f a * ZMod.stdAddChar (a * x) * conj (f x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul, ← additiveFourier_inversion]
      _ = ∑ a : ZMod p, additiveFourier f a *
          ∑ x : ZMod p, ZMod.stdAddChar (x * a) * conj (f x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_comm x a]
        ring
      _ = _ := by
        simp_rw [additiveFourier_conjugate_coefficient]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at heq
  exact_mod_cast heq
theorem additiveFourier_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ a : ZMod p, ‖additiveFourier f a‖ ^ 2) =
      (p : ℝ)⁻¹ * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
  rw [additiveFourier_energy f]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
theorem additiveFourier_sub {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => f x - g x) a = additiveFourier f a - additiveFourier g a := by
  simp only [additiveFourier_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
theorem additiveFourier_const {p : ℕ} [NeZero p] (c : ℂ) (a : ZMod p) :
    additiveFourier (fun _ : ZMod p => c) a = if a = 0 then c else 0 := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveFourier_apply]
  simp only [← mul_neg, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift (-a) (ZMod.isPrimitive_stdAddChar p)]
  simp only [ZMod.card, neg_eq_zero]
  by_cases ha : a = 0
  · simp only [ha, ite_true]
    field_simp
  · simp only [ha, ite_false, Nat.cast_zero, mul_zero]
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
section
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
 theorem skew_kernel_square_entry (h k : ι → ι → K)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) (s t : ι) :
    (∑ r, h r s * h r t) =
      (if s = t then ∑ r, h r s ^ 2 else 0) +
        h s t * ((∑ r, k r s) - ∑ r, k r t) + 2 * h s t * k s t := by
  by_cases hst : s = t
  · subst t
    simp [hdiag, sq]
  · have he (r : ι) : h r s * h r t = h s t * (k r s - k r t) +
        (if r = s then h s t * k s t else 0) +
        (if r = t then h s t * k s t else 0) := by
      by_cases hrs : r = s
      · subst r
        simp [hdiag, kdiag, hst]
      · by_cases hrt : r = t
        · subst r
          rw [hdiag, kdiag, kskew t s]
          simp only [hrs, ↓reduceIte]
          ring
        · simp only [hrs, hrt, ↓reduceIte, add_zero]
          exact htriple r s t hrs hrt hst
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [hst, ↓reduceIte, zero_add, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
end
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
noncomputable def cosecantKernel (x y : ℝ) : ℝ := (Real.sin (Real.pi * (x - y)))⁻¹
noncomputable def cotangentKernel (x y : ℝ) : ℝ :=
  Real.cos (Real.pi * (x - y)) / Real.sin (Real.pi * (x - y))
@[simp] theorem cosecantKernel_self (x : ℝ) : cosecantKernel x x = 0 := by
  simp [cosecantKernel]
@[simp] theorem cotangentKernel_self (x : ℝ) : cotangentKernel x x = 0 := by
  simp [cotangentKernel]
theorem cosecantKernel_skew (x y : ℝ) : cosecantKernel x y = -cosecantKernel y x := by
  have he : Real.pi * (x - y) = -(Real.pi * (y - x)) := by ring
  simp [cosecantKernel, he]
theorem cotangentKernel_skew (x y : ℝ) : cotangentKernel x y = -cotangentKernel y x := by
  have he : Real.pi * (x - y) = -(Real.pi * (y - x)) := by ring
  simp [cotangentKernel, he, div_neg]
theorem cosecantKernel_triple (x y z : ℝ)
    (hxy : Real.sin (Real.pi * (x - y)) ≠ 0)
    (hxz : Real.sin (Real.pi * (x - z)) ≠ 0)
    (hyz : Real.sin (Real.pi * (y - z)) ≠ 0) :
    cosecantKernel x y * cosecantKernel x z =
      cosecantKernel y z * (cotangentKernel x y - cotangentKernel x z) := by
  have he : Real.pi * (y - z) = Real.pi * (x - z) - Real.pi * (x - y) := by ring
  have hs := Real.sin_sub (Real.pi * (x - z)) (Real.pi * (x - y))
  rw [← he] at hs
  unfold cosecantKernel cotangentKernel
  field_simp
  nlinarith
theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hd (t : ℝ) : deriv f t = Real.sin t - t + t ^ 3 / 6 := by
    dsimp [f]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hd]
    have ht0 : 0 ≤ t := (Set.mem_Ici.mp (interior_subset ht))
    have hs := Real.sin_ge_sub_cube ht0
    linarith
  have hh := hm (show 0 ∈ Set.Ici (0 : ℝ) by simp) hx hx
  simpa [f] using hh
theorem sine_cosecant_majorant {x : ℝ} (hx : 0 < x) (hxp : x ≤ Real.pi / 2) :
    1 / (Real.sin x) ^ 2 + 2 * |Real.cos x / (Real.sin x) ^ 2| ≤ 3 / x ^ 2 := by
  have hx2 : x < 2 := by linarith [Real.pi_lt_four]
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxp⟩
  have hxSq : x ^ 2 ≤ 4 := by nlinarith
  have hcube := mul_le_mul_of_nonneg_right hxSq hx.le
  have hl : 0 ≤ x - x ^ 3 / 6 := by nlinarith
  have hsin := Real.sin_ge_sub_cube hx.le
  have hsq := mul_self_le_mul_self hl hsin
  have hcos := mul_le_mul_of_nonneg_left (cos_quartic_upper hx.le) (sq_nonneg x)
  have hpoly : (1 + 2 * Real.cos x) * x ^ 2 ≤ 3 * (Real.sin x) ^ 2 := by nlinarith
  rw [abs_of_nonneg (div_nonneg hc (sq_nonneg _))]
  have he : 1 / (Real.sin x) ^ 2 + 2 * (Real.cos x / (Real.sin x) ^ 2) =
      (1 + 2 * Real.cos x) / (Real.sin x) ^ 2 := by ring
  rw [he]
  exact (div_le_div_iff₀ (sq_pos_of_pos hs) (sq_pos_of_pos hx)).mpr hpoly
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
theorem hermitian_eigenvector_left {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u : ι → ℂ) (μ : ℝ) (heig : A *ᵥ u = (μ : ℂ) • u) (v : ι → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = (μ : ℂ) * (star u ⬝ᵥ v) := by
  have h := hA.star_dotProduct_mulVec_comm u v
  rw [heig, dotProduct_smul] at h
  apply star_injective
  rw [h]
  simp [dotProduct, mul_comm]
theorem hermitian_eigenvector_commutator {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (D : Matrix ι ι ℂ) (u : ι → ℂ) (μ : ℝ) (heig : A *ᵥ u = (μ : ℂ) • u) :
    star u ⬝ᵥ ((D * A - A * D) *ᵥ u) = 0 := by
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    heig, mulVec_smul, dotProduct_smul, hermitian_eigenvector_left hA u μ heig]
  simp only [smul_eq_mul, sub_self]
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped Classical BigOperators
noncomputable def sieveAdditivePhase (q h : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * h / q))
def reducedNumerators (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun h => h.Coprime q)
noncomputable def additiveSieveSum {M : ℕ} (c : Fin M → ℂ) (J : ℤ) (q h : ℕ) : ℂ :=
  ∑ n, c n * sieveAdditivePhase q h (J + (n.val : ℤ))
def PublishedAdditiveLargeSieve : Prop :=
  ∀ M Q : ℕ, 1 ≤ M → 1 ≤ Q → ∀ J : ℤ, ∀ c : Fin M → ℂ,
    (∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q, ‖additiveSieveSum c J q h‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
 theorem ordered_separated_lower {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    ∀ i, δ * (i.val + 1) ≤ x i := by
  have hi : ∀ k : ℕ, ∀ hk : k < n, δ * ((k : ℝ) + 1) ≤ x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa using hfirst ⟨0, hk⟩
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hg := hgap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp)
      push_cast
      linarith
  intro i
  exact hi i.val i.isLt
 theorem finite_positive_inverse_squares (n : ℕ) :
    (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have he : (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) =
      ∑ j ∈ Finset.range (n + 1), 1 / (j : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) n,
      Finset.sum_range_succ']
    simp
  rw [he, ← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum _ (fun j _ => by positivity)
 theorem ordered_separated_inverse_squares {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    (∑ i, 1 / (x i) ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have hx := ordered_separated_lower x δ hfirst hgap
  have hb (i : Fin n) : 1 / (x i) ^ 2 ≤
      (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := by
    have hi : 0 < (i.val : ℝ) + 1 := by positivity
    have hxi : 0 < x i := lt_of_lt_of_le hδ (hfirst i)
    have hs : (δ * ((i.val : ℝ) + 1)) ^ 2 ≤ (x i) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hx i) 2
    calc
      _ ≤ 1 / (δ * ((i.val : ℝ) + 1)) ^ 2 := one_div_le_one_div_of_le (by positivity) hs
      _ = _ := by simp only [mul_pow, one_div, mul_inv]
  calc
    _ ≤ ∑ i : Fin n, (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := Finset.sum_le_sum (fun i _ => hb i)
    _ = (δ ^ 2)⁻¹ * ∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (δ ^ 2)⁻¹ * (Real.pi ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left (finite_positive_inverse_squares n) (by positivity)
    _ = _ := by ring
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
theorem real_symmetric_quadratic_upper (v : ι → ι → ℝ)
    (hv : ∀ s t, v s t = v t s) (u : ι → ℂ) :
    ‖star u ⬝ᵥ ((fun s t => (v s t : ℂ)) *ᵥ u)‖ ≤
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
  have he : star u ⬝ᵥ ((fun s t => (v s t : ℂ)) *ᵥ u) =
      ∑ s, ∑ t, star (u s) * (v s t : ℂ) * u t := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hswap : (∑ s, ∑ t, |v s t| * ‖u t‖ ^ 2) =
      ∑ s, ∑ t, |v s t| * ‖u s‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [hv t s]
  have hfactor : (∑ s, ∑ t, |v s t| * ‖u s‖ ^ 2) =
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, mul_comm]
  have havg : (∑ s, ∑ t, |v s t| * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2) =
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
    simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hswap]
    rw [hfactor]
    ring
  rw [he]
  calc
    _ ≤ ∑ s, ‖∑ t, star (u s) * (v s t : ℂ) * u t‖ := norm_sum_le _ _
    _ ≤ ∑ s, ∑ t, ‖star (u s) * (v s t : ℂ) * u t‖ :=
      Finset.sum_le_sum (fun s _ => norm_sum_le _ _)
    _ = ∑ s, ∑ t, |v s t| * ‖u s‖ * ‖u t‖ := by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ s, ∑ t, |v s t| * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t _
      have hh := mul_le_mul_of_nonneg_left (sq_nonneg (‖u s‖ - ‖u t‖)) (abs_nonneg (v s t))
      nlinarith
    _ = _ := havg
end Ostmann
end OAI
end

section
namespace TernaryGoldbach.PNTMertens
section EulerMaclaurin
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
set_option maxHeartbeats 1600000 in
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end EulerMaclaurin
theorem eventuallyEq_iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl
section
open Real Filter Asymptotics
theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
theorem one_eq_o_log_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log (log x)) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
end
end TernaryGoldbach.PNTMertens
section Issue1584
open MeasureTheory Set Filter Topology
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · 
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · 
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  have hf1 : f 1 = 0 := by simp [hf_def]
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj : InjOn f (Ici 1) := hmono.injOn
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace TernaryGoldbach.PNTMertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, Nat.cast_one, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', Set.uIcc_of_le hx]
    fun_prop (disch := grind)
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem one_eq_o_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log x) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp tendsto_log_atTop
theorem sum_mangoldt_div_eq_log' :
    (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! E₁Λ.bounded using 1
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    ext; ring
private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
theorem sum_log_prime_div_eq_log' : E₁p =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop, E₁p]
    exact ⟨ log 4 + 4, 1, fun _ ↦ sum_log_prime_div_eq_log ⟩
theorem sum_log_prime_div_eq_log'' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! sum_log_prime_div_eq_log' using 1
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private lemma measurable_E₁Λ : Measurable E₁Λ :=
  ((measurable_from_top (f := fun n : ℕ => ∑ d ∈ Ioc 0 n, (Λ d) / (d : ℝ))).comp
    Nat.measurable_floor).sub Real.measurable_log
private lemma measurable_E₁p : Measurable E₁p :=
  ((measurable_from_top (f := fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, (log p) / (p : ℝ))).comp
    Nat.measurable_floor).sub Real.measurable_log
private lemma measurable_E₂Λ_aux : Measurable E₂Λ :=
  (((measurable_from_top (f := fun n : ℕ => ∑ d ∈ Ioc 0 n, (Λ d) / ((d : ℝ) * log d))).comp
    Nat.measurable_floor).sub (Real.measurable_log.comp Real.measurable_log)).sub measurable_const
theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (measurable_E₁Λ.div (measurable_id.mul (Real.measurable_log.pow_const 2)))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (measurable_E₁p.div (measurable_id.mul (Real.measurable_log.pow_const 2)))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one
theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]
private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  · 
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  · 
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [TernaryGoldbach.PNTMertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [TernaryGoldbach.PNTMertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      rcases eq_or_lt_of_le hdR with hd1 | hd1
      · have : A = Set.Ioi (d:ℝ) := by
          ext x
          simp only [A, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
          rw [← hd1]
          exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
        rw [this]
      · have : A = Set.Ici (d:ℝ) := by
          ext x
          simp only [A, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
          exact ⟨fun h => h.2, fun h => ⟨hd1.trans_le h, h⟩⟩
        rw [this]
        exact MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp
end LogZetaInteg
end
private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs
private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs
private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]
private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · 
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  · 
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith
private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · 
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · 
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) measurable_E₂Λ_aux ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  rw [log_zeta_eq_integ s hs]
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]
private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal
private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
private lemma measurable_E₂Λ : Measurable E₂Λ := measurable_E₂Λ_aux
private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin
end
theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]
theorem sum_mangoldt_div_log_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) = log (log x) + eulerMascheroniConstant + E₂Λ x := by
    grind [γ.eq_eulerMascheroni]
end TernaryGoldbach.PNTMertens
end

section
open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace ChenSections.UpperErrorTernary
theorem sum_inv_mul_pred_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / (n * (n - 1)) ≤ 1 / a - 1 / b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have hab' : a ≤ b := by omega
      rw [sum_Ioc_succ_top hab']
      have := ih hab'
      have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have e : (1 : ℝ) / (((b : ℝ) + 1) * ((b : ℝ) + 1 - 1)) = 1 / b - 1 / (b + 1) := by
        rw [show (b : ℝ) + 1 - 1 = b by ring]; field_simp; ring
      push_cast; rw [e]; linarith
    · have : a = b + 1 := by omega
      subst this; simp
theorem neg_log_le (p K : ℕ) (hp : 2 ≤ p) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ ∑ i ∈ range K, (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
      (1 / (p : ℝ)) ^ (K + 1) / (1 - 1 / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hy : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hp0]; exact_mod_cast (by omega : 1 < p)
  have h := Real.abs_log_sub_add_sum_range_le hy K
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / p)] at h
  have := (abs_le.1 h).1
  linarith
theorem logF_le (x : ℕ) (hx : 4 ≤ x) :
    ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) + 3 / Nat.sqrt x := by
  set P := (Icc 1 x).filter Nat.Prime with hP
  set s := Nat.sqrt x with hs
  have hs1 : 2 ≤ s := by rw [hs, Nat.le_sqrt]; omega
  have hss : s * s ≤ x := Nat.sqrt_le x
  have hss' : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set K : ℕ → ℕ := fun p => Nat.log p x with hK
  have hpt : ∀ p ∈ P, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
        (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) := by
    intro p hp
    have hp2 := (mem_filter.1 hp).2.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have e : Real.log ((p : ℝ) / (p - 1)) = -Real.log (1 - 1 / (p : ℝ)) := by
      rw [← Real.log_inv]; congr 1; field_simp
    rw [e]; exact neg_log_le p (K p) hp2
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  have hmain : ∑ p ∈ P, ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) := by
    rw [sum_sigma']
    set S := P.sigma (fun p => range (K p)) with hS
    set f : ℕ → ℝ := fun d => (Λ d : ℝ) / (d * Real.log d) with hf
    set g : (Σ _ : ℕ, ℕ) → ℕ := fun σ => σ.1 ^ (σ.2 + 1) with hg
    have hinj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b := by
      rintro ⟨p, i⟩ h1 ⟨q, j⟩ h2 he
      have hp := (mem_filter.1 (mem_sigma.1 h1).1).2
      have hq := (mem_filter.1 (mem_sigma.1 h2).1).2
      obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hp hq he
      rfl
    have hval : ∀ σ ∈ S, (1 / (σ.1 : ℝ)) ^ (σ.2 + 1) / (σ.2 + 1) = f (g σ) := by
      rintro ⟨p, i⟩ hσ
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp only [hf, hg]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      rw [Real.log_pow, one_div_pow]
      push_cast
      field_simp
    rw [sum_congr rfl hval, ← sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨⟨p, i⟩, hσ, rfl⟩ := mem_image.1 hd
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hi := mem_range.1 (mem_sigma.1 hσ).2
      rw [mem_Ioc]
      refine ⟨pow_pos hp.pos _, ?_⟩
      calc p ^ (i + 1) ≤ p ^ (K p) := Nat.pow_le_pow_right hp.pos hi
        _ ≤ x := Nat.pow_log_le_self p (by omega)
    · intro d _ _
      have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
      have : (0 : ℝ) ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      simp only [hf]
      positivity
  have htail : ∑ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) ≤ 3 / s := by
    have hT : ∀ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) ≤
        (if p ≤ s then (2 : ℝ) / x else 1 / ((p : ℝ) * (p - 1))) := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      have hp2 := hpp.two_le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have e : (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) =
          1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) := by
        rw [one_div_pow]
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [e]
      split_ifs with h
      · 
        have hlt : x < p ^ (K p + 1) := Nat.lt_pow_succ_log_self hpp.one_lt x
        have hlt' : (x : ℝ) < (p : ℝ) ^ (K p + 1) := by exact_mod_cast hlt
        have h2 : (p : ℝ) / (p - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) ≤ 1 / x * 2 :=
              mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hx0 hlt'.le) h2
                (by positivity) (by positivity)
          _ = 2 / x := by ring
      · have hK1 : 1 ≤ K p := by
          rw [hK]; exact Nat.le_log_of_pow_le hpp.one_lt (by
            have := (mem_Icc.1 (mem_filter.1 hp).1).2; simpa using this)
        have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (K p + 1) := pow_le_pow_right₀ hp1.le (by omega)
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) ≤ 1 / (p : ℝ) ^ 2 * (p / (p - 1)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
                (by have : (0 : ℝ) < p - 1 := by linarith
                    positivity)
          _ = 1 / (p * (p - 1)) := by
              have : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
    refine (sum_le_sum hT).trans ?_
    rw [sum_ite]
    have hA : ∑ p ∈ P.filter (fun p => p ≤ s), (2 : ℝ) / x ≤ s * (2 / x) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (P.filter (fun p => p ≤ s)).card ≤ (Icc 1 s).card := by
        apply card_le_card
        intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Icc.2 ⟨(mem_Icc.1 h2.1).1, h1.2⟩
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : (P.filter (fun p => p ≤ s)).card ≤ s)
    have hB : ∑ p ∈ P.filter (fun p => ¬ p ≤ s), (1 : ℝ) / (p * (p - 1)) ≤ 1 / s - 1 / x := by
      refine le_trans ?_ (sum_inv_mul_pred_le (a := s) (b := x) (by omega) (by nlinarith))
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Ioc.2 ⟨by omega, (mem_Icc.1 h2.1).2⟩
      · intro n hn _
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by have := (mem_Ioc.1 hn).1; omega)
        have : (0 : ℝ) ≤ n - 1 := by linarith
        positivity
    have hsx : (s : ℝ) * (2 / x) ≤ 2 / s := by
      have : ((s * s : ℕ) : ℝ) ≤ x := by exact_mod_cast hss
      push_cast at this
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hs0]; nlinarith
    have : (0 : ℝ) ≤ 1 / x := by positivity
    have e3 : (3 : ℝ) / s = 2 / s + 1 / s := by ring
    linarith
  linarith
theorem sum_vonMangoldt_mul_eq (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) * f m =
      ∑ p ∈ Nat.primesLE n, ∑ k ∈ Icc 1 (p.log n), Real.log p * f (p ^ k) := calc
  _ = ∑ m ∈ ((Icc 1 n).filter Nat.Prime).biUnion fun p ↦ image (p ^ ·) (Icc 1 (p.log n)),
        (ArithmeticFunction.vonMangoldt m : ℝ) * f m := by
    refine (sum_subset (fun q hq ↦ ?_) fun x hx ↦ ?_).symm
    · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
      obtain ⟨p, _, k, ⟨_, hk⟩, rfl⟩ := hq
      exact ⟨by grind, Nat.pow_le_of_le_log (by linarith) hk⟩
    · intro hnot
      refine mul_eq_zero_of_left ?_ _
      simp only [mem_biUnion, mem_filter, mem_Icc, mem_image, not_exists, not_and, and_imp] at hnot
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
      rintro ⟨p, k, hp, hk, rfl⟩
      simp only [mem_Icc] at hx
      have hpn : p ≤ n := (Nat.le_of_dvd (by lia) (dvd_pow_self p hk.ne')).trans hx.2
      exact hnot p hp.one_le hpn hp k (by lia) (Nat.le_log_of_pow_le hp.one_lt hx.2) rfl
  _ = ∑ p ∈ Icc 1 n with p.Prime, ∑ q ∈ image (fun k ↦ p ^ k) (Icc 1 (p.log n)),
        (ArithmeticFunction.vonMangoldt q : ℝ) * f q := by
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
  _ = ∑ p ∈ Nat.primesLE n, ∑ k ∈ Icc 1 (p.log n),
        (ArithmeticFunction.vonMangoldt (p ^ k) : ℝ) * f (p ^ k) := by
      refine sum_congr (Nat.primesLE_eq_filter_Icc_one n).symm fun p hp ↦ ?_
      exact sum_image fun a _ b _ hab ↦
        Nat.pow_right_injective (Nat.two_le_of_mem_primesLE hp) hab
  _ = _ := by
      refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by simp at hk; lia),
        ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
end ChenSections.UpperErrorTernary
end

section
namespace ChenSections.UpperMass
noncomputable section
open MeasureTheory
open scoped ENNReal
def sieveProduct {α : Type*} (g : α → ℝ) : List α → ℝ
  | [] => 1
  | p :: ps => (1 - g p) * sieveProduct g ps
def rosserMass {α : Type*} (g : α → ℝ) (passes : List α → α → Bool) :
    List α → List α → ℝ × ℝ
  | [], _ => (1, 1)
  | p :: ps, selected =>
    let skip := rosserMass g passes ps selected
    let take := rosserMass g passes ps (p :: selected)
    (skip.1 - (if passes selected p then g p * take.2 else 0),
      skip.2 - g p * take.1)
def rejectedMass {α : Type*} (g : α → ℝ) (passes : List α → α → Bool) :
    List α → List α → ℝ × ℝ
  | [], _ => (0, 0)
  | p :: ps, selected =>
    let skip := rejectedMass g passes ps selected
    let take := rejectedMass g passes ps (p :: selected)
    (skip.1 + (if passes selected p then g p * take.2 else g p * sieveProduct g ps),
      skip.2 + g p * take.1)
theorem firstRejectionDecomposition {α : Type*} (g : α → ℝ)
    (passes : List α → α → Bool) (ps : List α) (selected : List α) :
    (rosserMass g passes ps selected).1 - sieveProduct g ps =
        (rejectedMass g passes ps selected).1 ∧
      sieveProduct g ps - (rosserMass g passes ps selected).2 =
        (rejectedMass g passes ps selected).2 := by
  induction ps generalizing selected with
  | nil => simp [rosserMass, sieveProduct, rejectedMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    cases test : passes selected p <;>
      simp [rosserMass, sieveProduct, rejectedMass, test, ← upperSkip, ← lowerSkip,
        ← upperTake, ← lowerTake] <;>
      constructor <;> ring
theorem sieveProduct_nonneg {α : Type*} (g : α → ℝ) (hg : ∀ p, g p ≤ 1)
    (ps : List α) : 0 ≤ sieveProduct g ps := by
  induction ps with
  | nil => simp [sieveProduct]
  | cons p ps ih => exact mul_nonneg (sub_nonneg.mpr (hg p)) ih
theorem rejectedMass_nonneg {α : Type*} (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hg' : ∀ p, g p ≤ 1)
    (passes : List α → α → Bool) (ps selected : List α) :
    0 ≤ (rejectedMass g passes ps selected).1 ∧ 0 ≤ (rejectedMass g passes ps selected).2 := by
  induction ps generalizing selected with
  | nil => simp [rejectedMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    constructor
    · apply add_nonneg upperSkip
      split
      · exact mul_nonneg (hg p) lowerTake
      · exact mul_nonneg (hg p) (sieveProduct_nonneg g hg' ps)
    · exact add_nonneg lowerSkip (mul_nonneg (hg p) upperTake)
theorem rosserSandwich {α : Type*} (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hg' : ∀ p, g p ≤ 1)
    (passes : List α → α → Bool) (ps selected : List α) :
    (rosserMass g passes ps selected).2 ≤ sieveProduct g ps ∧
      sieveProduct g ps ≤ (rosserMass g passes ps selected).1 := by
  obtain ⟨upper, lower⟩ := firstRejectionDecomposition g passes ps selected
  obtain ⟨hupper, hlower⟩ := rejectedMass_nonneg g hg hg' passes ps selected
  exact ⟨sub_nonneg.mp (hlower.trans lower.ge), sub_nonneg.mp (hupper.trans upper.ge)⟩
theorem inverseSquareIntegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ x in u..v, (x ^ 2)⁻¹) = u⁻¹ - v⁻¹ := by
  have hn : (0 : ℝ) ∉ Set.uIcc u v := fun h => (not_le.mpr (lt_min hu hv)) h.1
  have h := integral_zpow (n := (-2 : ℤ)) (a := u) (b := v) (Or.inr ⟨by norm_num, hn⟩)
  norm_num at h
  linarith
theorem primeLabelDensityIntegral {J g : ℝ} (hJ : 0 < J) (hg : 0 < g) (hg' : g < 1) :
    (∫ τ in J..J / (1 - g), (J / g) * (τ ^ 2)⁻¹) = 1 := by
  rw [intervalIntegral.integral_const_mul, inverseSquareIntegral hJ (div_pos hJ (sub_pos.mpr hg'))]
  field_simp [ne_of_gt hJ, ne_of_gt hg, ne_of_gt (sub_pos.mpr hg')]
  ring
theorem primeLabelDensityBound {J g τ : ℝ} (hg : 0 < g) (hτ : 0 < τ) (hJτ : J ≤ τ) :
    g * ((J / g) * (τ ^ 2)⁻¹) ≤ τ⁻¹ := by
  have hcancel : g * ((J / g) * (τ ^ 2)⁻¹) = J / τ ^ 2 := by
    field_simp [hg.ne', hτ.ne']
  rw [hcancel, ← one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hτ) hτ).mpr
  nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hJτ)]
theorem singletonRejectionIntegral {s : ℝ} (hs : 0 < s) :
    (∫ v in min (s / 3) 1..1, (v ^ 2)⁻¹) = max (3 / s - 1) 0 := by
  rw [inverseSquareIntegral (lt_min (by linarith) zero_lt_one) zero_lt_one, inv_one]
  by_cases h : s ≤ 3
  · rw [min_eq_left (by linarith), max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by linarith)))]
    field_simp
  · rw [min_eq_right (by linarith), max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith)))]
    norm_num
theorem finiteUpperDelayBound {s B : ℝ} (hs : 1 ≤ s) (hB : max s 3 ≤ B)
    (F f : ℝ → ℝ) (hboundary : 1 ≤ F B)
    (hseed : s ≤ 3 → s * F s = 3 * F 3)
    (hcont : ContinuousOn (fun w => w * F w) (Set.Icc (max s 3) B))
    (hderiv : ∀ w ∈ Set.Ioo (max s 3) B,
      HasDerivAt (fun t => t * F t) (f (w - 1)) w)
    (hint : IntervalIntegrable (fun w => f (w - 1)) volume (max s 3) B) :
    s * max (3 / s - 1) 0 + (∫ w in max s 3..B, (1 - f (w - 1))) ≤ s * (F s - 1) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hcont hderiv hint
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, hFTC]
  have hBpos : 0 ≤ B := by linarith [(le_max_right s 3).trans hB]
  have hBterm := mul_nonneg hBpos (sub_nonneg.mpr hboundary)
  have hspos : 0 < s := by linarith
  by_cases h : s ≤ 3
  · have hscaled : s * (3 / s - 1) = 3 - s := by field_simp
    rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hspos).mpr (by linarith))),
      hscaled, max_eq_right h]
    nlinarith [hseed h]
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hspos).mpr (by linarith))),
      max_eq_left (le_of_not_ge h)]
    nlinarith
theorem finiteLowerDelayBound {s B : ℝ} (hs : 2 ≤ s) (hB : s ≤ B)
    (F f : ℝ → ℝ) (hboundary : f B ≤ 1)
    (hcont : ContinuousOn (fun w => w * f w) (Set.Icc s B))
    (hderiv : ∀ w ∈ Set.Ioo s B, HasDerivAt (fun t => t * f t) (F (w - 1)) w)
    (hint : IntervalIntegrable (fun w => F (w - 1)) volume s B) :
    (∫ w in s..B, (F (w - 1) - 1)) ≤ s * (1 - f s) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hcont hderiv hint
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, hFTC]
  have hBpos : 0 ≤ B := by linarith
  nlinarith [mul_nonneg hBpos (sub_nonneg.mpr hboundary)]
abbrev UpperDomain := {s : ℝ // 1 ≤ s}
abbrev LowerDomain := {s : ℝ // 2 ≤ s}
def upperDelay (f : LowerDomain → ℝ≥0∞) (s : UpperDomain) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (s : ℝ)) * ∫⁻ w : ℝ,
    if h : max (s : ℝ) 3 ≤ w then
      f ⟨w - 1, by have := (le_max_right (s : ℝ) 3).trans h; linarith⟩ else 0
def lowerDelay (f : UpperDomain → ℝ≥0∞) (s : LowerDomain) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (s : ℝ)) * ∫⁻ w : ℝ,
    if h : (s : ℝ) ≤ w then f ⟨w - 1, by have := s.property.trans h; linarith⟩ else 0
theorem upperDelay_mono : Monotone upperDelay := by
  intro f g h s
  unfold upperDelay
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  apply lintegral_mono
  intro w
  by_cases hw : max (s : ℝ) 3 ≤ w
  · simp only [hw, dite_true]
    apply h
  · simp [hw]
theorem lowerDelay_mono : Monotone lowerDelay := by
  intro f g h s
  unfold lowerDelay
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  apply lintegral_mono
  intro w
  by_cases hw : (s : ℝ) ≤ w
  · simp only [hw, dite_true]
    apply h
  · simp [hw]
def singletonGap (s : UpperDomain) : ℝ≥0∞ :=
  ENNReal.ofReal (max (3 / (s : ℝ) - 1) 0)
def parityTruncation : ℕ → (UpperDomain → ℝ≥0∞) × (LowerDomain → ℝ≥0∞)
  | 0 => (0, 0)
  | n + 1 =>
    (fun s => singletonGap s + upperDelay (parityTruncation n).2 s,
     fun s => lowerDelay (parityTruncation n).1 s)
theorem parityTruncation_le (upperBound : UpperDomain → ℝ≥0∞)
    (lowerBound : LowerDomain → ℝ≥0∞)
    (hupper : ∀ s, singletonGap s + upperDelay lowerBound s ≤ upperBound s)
    (hlower : ∀ s, lowerDelay upperBound s ≤ lowerBound s) (n : ℕ) :
    (parityTruncation n).1 ≤ upperBound ∧ (parityTruncation n).2 ≤ lowerBound := by
  induction n with
  | zero => exact ⟨fun _ => zero_le, fun _ => zero_le⟩
  | succ n ih =>
    exact ⟨fun s => (add_le_add le_rfl (upperDelay_mono ih.2 s)).trans (hupper s),
      fun s => (lowerDelay_mono ih.1 s).trans (hlower s)⟩
end
end ChenSections.UpperMass
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open Real Set MeasureTheory
def sieveConstant : ℝ := 2 * exp eulerMascheroniConstant
def profiles : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun s => sieveConstant / s, fun _ => 0)
  | n + 1 =>
    (fun s => (sieveConstant + ∫ t in (2 : ℝ)..max 2 (s - 1), (profiles n).2 t) / s,
     fun s => (∫ t in (1 : ℝ)..max 1 (s - 1), (profiles n).1 t) / s)
theorem profiles_stable (n : ℕ) (s : ℝ) (hs : s ≤ n + 2) :
    (profiles (n + 1)).1 s = (profiles n).1 s ∧
      (profiles (n + 1)).2 s = (profiles n).2 s := by
  induction n generalizing s with
  | zero =>
    have h₁ : s - 1 ≤ 1 := by norm_num at hs; linarith
    simp [profiles, max_eq_left h₁]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    push_cast at hs
    have h₂ : (∫ t in (2 : ℝ)..max 2 (s-1), (profiles (n+1)).2 t) =
        ∫ t in (2 : ℝ)..max 2 (s-1), (profiles n).2 t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (le_max_left _ _)] at ht
      exact (ih t (ht.2.trans (max_le (by linarith) (by linarith)))).2
    have h₁ : (∫ t in (1 : ℝ)..max 1 (s-1), (profiles (n+1)).1 t) =
        ∫ t in (1 : ℝ)..max 1 (s-1), (profiles n).1 t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (le_max_left _ _)] at ht
      exact (ih t (ht.2.trans (max_le (by linarith) (by linarith)))).1
    exact ⟨congrArg (fun x => (sieveConstant+x)/s) h₂, congrArg (fun x => x/s) h₁⟩
theorem profiles_agree {n k : ℕ} (hnk : n ≤ k) (s : ℝ) (hs : s ≤ n + 2) :
    (profiles k).1 s = (profiles n).1 s ∧ (profiles k).2 s = (profiles n).2 s := by
  induction k, hnk using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
    have hs' : s ≤ k + 2 := by linarith
    have h := profiles_stable k s hs'
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩
def upperFunction (s : ℝ) : ℝ := (profiles ⌈s⌉₊).1 s
def lowerFunction (s : ℝ) : ℝ := (profiles ⌈s⌉₊).2 s
theorem functions_eq_profiles (n : ℕ) (s : ℝ) (hs : s ≤ n + 2) :
    upperFunction s = (profiles n).1 s ∧ lowerFunction s = (profiles n).2 s := by
  rcases le_total n ⌈s⌉₊ with h | h
  · exact profiles_agree h s hs
  · have hceil := Nat.le_ceil s
    have h' := profiles_agree h s (by linarith)
    exact ⟨h'.1.symm, h'.2.symm⟩
theorem upper_initial {s : ℝ} (hs : s ∈ Icc 1 3) : s * upperFunction s = sieveConstant := by
  have h := (functions_eq_profiles 1 s (by norm_num; exact hs.2)).1
  have hp : 0 < s := by linarith [hs.1]
  rw [h]
  simp [profiles]
  field_simp
theorem lower_initial {s : ℝ} (hs : s ≤ 2) : lowerFunction s = 0 := by
  exact (functions_eq_profiles 0 s (by simpa using hs)).2
theorem upper_delay {s : ℝ} (hs : 3 ≤ s) :
    s * upperFunction s = sieveConstant + ∫ t in (2 : ℝ)..(s-1), lowerFunction t := by
  have hceil := Nat.le_ceil s
  have hprofile := (functions_eq_profiles (⌈s⌉₊+1) s (by push_cast; linarith)).1
  rw [hprofile]
  change s * ((sieveConstant + ∫ t in (2 : ℝ)..max 2 (s-1), (profiles ⌈s⌉₊).2 t) / s) = _
  rw [max_eq_right (by linarith)]
  have hcancel (v : ℝ) : s * (v/s) = v := by field_simp [show s ≠ 0 by linarith]
  rw [hcancel]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  exact (functions_eq_profiles ⌈s⌉₊ t (by linarith [ht.2])).2.symm
theorem lower_delay {s : ℝ} (hs : 2 ≤ s) :
    s * lowerFunction s = ∫ t in (1 : ℝ)..(s-1), upperFunction t := by
  have hceil := Nat.le_ceil s
  have hprofile := (functions_eq_profiles (⌈s⌉₊+1) s (by push_cast; linarith)).2
  rw [hprofile]
  change s * ((∫ t in (1 : ℝ)..max 1 (s-1), (profiles ⌈s⌉₊).1 t) / s) = _
  rw [max_eq_right (by linarith)]
  have hcancel (v : ℝ) : s * (v/s) = v := by field_simp [show s ≠ 0 by linarith]
  rw [hcancel]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  exact (functions_eq_profiles ⌈s⌉₊ t (by linarith [ht.2])).1.symm
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperPositivity
open Finset Real
private theorem logBounds {q x lo hi : ℝ} (k : ℕ)
    (hx : 0 ≤ x) (hx' : x < 1)
    (hq : q = 2 ^ k * ((1 + x) / (1 - x)))
    (hlo : lo < k * 0.6931471803 +
      2 * ∑ i ∈ range 8, x ^ (2 * i + 1) / (2 * i + 1))
    (hhi : k * 0.6931471808 + 2 *
      ((∑ i ∈ range 8, x ^ (2 * i + 1) / (2 * i + 1)) +
        x ^ 17 / (1 - x ^ 2)) < hi) :
    lo < log q ∧ log q < hi := by
  have h₁ := Real.sum_range_le_log_div hx hx' 8
  have h₂ := Real.log_div_le_sum_range_add hx hx' 8
  have h₃ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  have h₄ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  rw [hq, Real.log_mul (by positivity) hpos.ne', Real.log_pow]
  norm_num at h₂
  constructor <;> linarith
theorem scalar_logarithms :
    1.47648 < log (0.4786 / 0.089 - 1) ∧
    log ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3)) < 2.30706 ∧
    log ((1/3) / 0.089) < 1.32051 := by
  have h₁ : 1.47648 < log (0.4786 / 0.089 - 1) ∧
      log (0.4786 / 0.089 - 1) < 1.47649 := by
    apply logBounds (x := (((0.4786 / 0.089 - 1)/4-1)/((0.4786 / 0.089 - 1)/4+1))) 2 <;> norm_num [Finset.sum_range_succ]
  have h₂ : 2.30705 < log ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3)) ∧
      log ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3)) < 2.30706 := by
    apply logBounds (x := (((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3) - 8) /
               ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3) + 8))) 3 <;> norm_num [Finset.sum_range_succ]
  have h₃ : 1.32050 < log ((1/3) / 0.089) ∧ log ((1/3) / 0.089) < 1.32051 := by
    apply logBounds (x := (((1/3) / 0.089 - 2)/((1/3) / 0.089 + 2))) 1 <;> norm_num [Finset.sum_range_succ]
  exact ⟨h₁.1, h₂.2, h₃.2⟩
theorem switched_coefficient_neg (n : ℕ) (hn : 0 < n) :
    log 2 - (∑ j ∈ range n, (3 / 2 : ℝ) ^ (j + 1) / (j + 1)) < 0 := by
  have h := Finset.single_le_sum (f := fun j : ℕ => (3/2 : ℝ) ^ (j + 1) / (j + 1))
    (fun j _ => by positivity) (Finset.mem_range.mpr hn)
  norm_num at h
  linarith [Real.log_two_lt_d9]
noncomputable def switchedPolynomial (logTwo logRatio : ℝ) : ℝ :=
  logTwo * logRatio + ∑ i ∈ range 8,
    (logTwo - ∑ j ∈ range (i + 1), (3 / 2 : ℝ) ^ (j + 1) / (j + 1)) *
      (((1/3 : ℝ) ^ (i + 1) - (0.089 : ℝ) ^ (i + 1)) / (i + 1))
theorem switched_polynomial_bound :
    switchedPolynomial (log 2) (log ((1/3) / 0.089)) < 0.56071 := by
  have hratio := scalar_logarithms.2.2
  have hlog := Real.log_two_lt_d9
  have hf : log 2 * log ((1/3) / 0.089) ≤ 0.6931471808 * 1.32051 :=
    mul_le_mul hlog.le hratio.le (Real.log_nonneg (by norm_num)) (by norm_num)
  unfold switchedPolynomial
  norm_num [Finset.sum_range_succ] at *
  linarith
theorem quadrature_constants :
    (0.0320 : ℝ) < ((0.4786 / 0.089 - 4)^3 / 12) * (0.09115+0.05585) ∧
    ((0.4786 / 0.089 - 4 : ℝ)^3 / 60) * (0.45152 + 8*0.28559 + 0.22867) < 0.1292 := by
  constructor <;> norm_num
theorem endpoint_budgets :
    (11.2273 : ℝ) < (1-10^(-10 : ℤ)) * 2*1.78107 / 0.4786 * (1.47648 + 0.0320) ∧
    (1+2/4600 : ℝ)*(1+10^(-10 : ℤ))/(2*0.089*(1-10^(-15 : ℤ))) *
      (2*1.78108/(0.4786 / 0.089)*(2.30706+0.1292) +
       4*1.78108*0.089/(0.4786-1/3)/4600^2) < 9.0704 ∧
    (1+10^(-10 : ℤ) : ℝ)*1.78108/0.474 * 1.0001 * (1+4/4600) *
      (0.56071+2/4600^2 + (1.32051+2/4600^2)*(6*0.0001/4600+8/4600^2)) < 2.1090 ∧
    36*1.0001/(0.74*(0.0001/1.0001)*4600^3) +
      13*1.0001*4600^5/(0.74*(0.0001/1.0001))*(2:ℝ)^(-98:ℤ) < 0.000007 := by
  norm_num
theorem ap_error_on_halfline {L : ℝ} (hL : 4600 ≤ L) :
    0.2925/(0.74*√L) < 0.00583 := by
  have hs := Real.sq_sqrt (show 0 ≤ L by linarith)
  have h : 67.8 ≤ √L := by nlinarith [Real.sqrt_nonneg L]
  apply (div_lt_iff₀ (show 0 < 0.74 * √L by linarith)).2
  linarith
theorem halfline_margin {ratio m₀ m₁ m₂ ap switched residual : ℝ}
    (hsieve : m₀ - m₁ - m₂ - ap - switched - residual ≤ ratio)
    (h₀ : 11.2273 < m₀) (h₁ : m₁ ≤ 9.0704) (h₂ : m₂ ≤ 2.1090)
    (hap : ap ≤ 0.00583) (hsw : switched ≤ 0.000007)
    (hres : residual ≤ 0.0000003) : 0.0420627 < ratio := by linarith
noncomputable def logSlope (x : ℝ) : ℝ := if x = 0 then 1 else log (1+x)/x
noncomputable def sample (j H x : ℝ) : ℝ :=
  logSlope x/(2+x) *
    (logSlope ((H-x)/(3+x))/(3+x) + j*logSlope (H-x))
private theorem slope_bounds {a b x : ℝ} (hx : 0 < x)
    (h : a*x < log (1+x) ∧ log (1+x) < b*x) :
    a < logSlope x ∧ logSlope x < b := by
  simp only [logSlope, ite_eq_right hx.ne']
  exact ⟨(lt_div_iff₀ hx).2 h.1, (div_lt_iff₀ hx).2 h.2⟩
private theorem logSlope_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ logSlope x := by
  unfold logSlope
  split_ifs
  · norm_num
  · exact div_nonneg (log_nonneg (by linarith)) h
private theorem sample_le {a b c a' b' c' d e j : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hj : 0 ≤ j) :
    a/d * (b/e + j*c) ≤ a'/d * (b'/e + j*c') := by
  apply mul_le_mul (div_le_div_of_nonneg_right ha hd)
    (add_le_add (div_le_div_of_nonneg_right hb he) (mul_le_mul_of_nonneg_left hc hj))
    (by positivity)
  exact div_nonneg (ha₀.trans ha) hd
private theorem sample_two_sevenths : 0.09115 < sample 0 (0.4786 / 0.089 - 4) (1226/3115 : ℝ) := by
  have hx : 0.8432237 < logSlope (1226/3115 : ℝ) ∧ logSlope (1226/3115 : ℝ) < 0.8432240 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((1226/3115 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((1226/3115 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hb : 0.8780963 < logSlope (3065/10571 : ℝ) ∧ logSlope (3065/10571 : ℝ) < 0.8780966 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((3065/10571 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((3065/10571 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hc : 0.6962650 < logSlope (613/623 : ℝ) ∧ logSlope (613/623 : ℝ) < 0.6962653 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/623 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/623 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (1226/3115 : ℝ)) / (3 + (1226/3115 : ℝ)) = (3065/10571 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (1226/3115 : ℝ) = (613/623 : ℝ) by norm_num]
  calc
    _ < 0.8432237/(2+(1226/3115 : ℝ)) * (0.8780963/(3+(1226/3115 : ℝ)) + 0*0.6962650) := by norm_num
    _ ≤ _ := sample_le hx.1.le hb.1.le hc.1.le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
private theorem sample_five_sevenths : 0.05585 < sample 0 (0.4786 / 0.089 - 4) (613/623 : ℝ) := by
  have hx : 0.6962650 < logSlope (613/623 : ℝ) ∧ logSlope (613/623 : ℝ) < 0.6962653 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/623 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/623 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hb : 0.9536340 < logSlope (613/6205 : ℝ) ∧ logSlope (613/6205 : ℝ) < 0.9536343 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/6205 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/6205 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hc : 0.8432237 < logSlope (1226/3115 : ℝ) ∧ logSlope (1226/3115 : ℝ) < 0.8432240 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((1226/3115 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((1226/3115 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (613/623 : ℝ)) / (3 + (613/623 : ℝ)) = (613/6205 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (613/623 : ℝ) = (1226/3115 : ℝ) by norm_num]
  calc
    _ < 0.6962650/(2+(613/623 : ℝ)) * (0.9536340/(3+(613/623 : ℝ)) + 0*0.8432237) := by norm_num
    _ ≤ _ := sample_le hx.1.le hb.1.le hc.1.le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
private theorem sample_zero : sample 1 (0.4786 / 0.089 - 4) (0/1 : ℝ) < 0.45152 := by
  have hx : logSlope (0/1 : ℝ) = 1 := by norm_num [logSlope]
  have hb : 0.8229346 < logSlope (613/1335 : ℝ) ∧ logSlope (613/1335 : ℝ) < 0.8229349 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/1335 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/1335 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hc : 0.6287067 < logSlope (613/445 : ℝ) ∧ logSlope (613/445 : ℝ) < 0.6287070 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/445 : ℝ))) - 2 ^ (1 : ℕ)) / ((1 + ((613/445 : ℝ))) + 2 ^ (1 : ℕ)))) 1 <;> norm_num [Finset.sum_range_succ]
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (0/1 : ℝ)) / (3 + (0/1 : ℝ)) = (613/1335 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (0/1 : ℝ) = (613/445 : ℝ) by norm_num]
  calc
    _ ≤ 1/(2+(0/1 : ℝ)) * (0.8229349/(3+(0/1 : ℝ)) + 1*0.6287070) := by
      apply sample_le hx.le hb.2.le hc.2.le
      all_goals first | exact logSlope_nonneg (by norm_num) | norm_num
    _ < _ := by norm_num
private theorem sample_midpoint : sample 1 (0.4786 / 0.089 - 4) (613/890 : ℝ) < 0.28559 := by
  have hx : 0.7607784 < logSlope (613/890 : ℝ) ∧ logSlope (613/890 : ℝ) < 0.7607787 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/890 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/890 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hb : 0.9168445 < logSlope (613/3283 : ℝ) ∧ logSlope (613/3283 : ℝ) < 0.9168448 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/3283 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/3283 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  have hc : 0.7607784 < logSlope (613/890 : ℝ) ∧ logSlope (613/890 : ℝ) < 0.7607787 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/890 : ℝ))) - 2 ^ (0 : ℕ)) / ((1 + ((613/890 : ℝ))) + 2 ^ (0 : ℕ)))) 0 <;> norm_num [Finset.sum_range_succ]
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (613/890 : ℝ)) / (3 + (613/890 : ℝ)) = (613/3283 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (613/890 : ℝ) = (613/890 : ℝ) by norm_num]
  calc
    _ ≤ 0.7607787/(2+(613/890 : ℝ)) * (0.9168448/(3+(613/890 : ℝ)) + 1*0.7607787) := by
      apply sample_le hx.2.le hb.2.le hc.2.le
      all_goals first | exact logSlope_nonneg (by norm_num) | norm_num
    _ < _ := by norm_num
private theorem sample_right : sample 1 (0.4786 / 0.089 - 4) (613/445 : ℝ) < 0.22867 := by
  have hx : 0.6287067 < logSlope (613/445 : ℝ) ∧ logSlope (613/445 : ℝ) < 0.6287070 := by
    apply slope_bounds (by norm_num)
    apply logBounds (x := (((1 + ((613/445 : ℝ))) - 2 ^ (1 : ℕ)) / ((1 + ((613/445 : ℝ))) + 2 ^ (1 : ℕ)))) 1 <;> norm_num [Finset.sum_range_succ]
  have hb : logSlope (0/1 : ℝ) = 1 := by norm_num [logSlope]
  have hc : logSlope (0/1 : ℝ) = 1 := by norm_num [logSlope]
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (613/445 : ℝ)) / (3 + (613/445 : ℝ)) = (0/1 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (613/445 : ℝ) = (0/1 : ℝ) by norm_num]
  calc
    _ ≤ 0.6287070/(2+(613/445 : ℝ)) * (1/(3+(613/445 : ℝ)) + 1*1) := by
      apply sample_le hx.2.le hb.le hc.le
      all_goals first | exact logSlope_nonneg (by norm_num) | norm_num
    _ < _ := by norm_num
theorem five_point_integral_bounds {I₀ I₁ : ℝ}
    (lower : (0.4786 / 0.089 - 4)^3 / 12 *
      (sample 0 (0.4786 / 0.089 - 4) (2*(0.4786 / 0.089 - 4)/7) +
       sample 0 (0.4786 / 0.089 - 4) (5*(0.4786 / 0.089 - 4)/7)) ≤ I₀)
    (upper : I₁ ≤ (0.4786 / 0.089 - 4)^3 / 60 *
      (sample 1 (0.4786 / 0.089 - 4) 0 +
      8 * sample 1 (0.4786 / 0.089 - 4) ((0.4786 / 0.089 - 4)/2) +
      sample 1 (0.4786 / 0.089 - 4) (0.4786 / 0.089 - 4))) :
    0.0320 < I₀ ∧ I₁ < 0.1292 := by
  have h₁ := sample_two_sevenths
  have h₂ := sample_five_sevenths
  have h₃ := sample_zero
  have h₄ := sample_midpoint
  have h₅ := sample_right
  norm_num at h₁ h₂ h₃ h₄ h₅ lower upper
  constructor <;> linarith
theorem quadratic_weight_moment (n : ℕ) :
    (∫ x in (0:ℝ)..1, (3/2)*(1-x^2)*x^(2*n)) =
      3/((2*(n:ℝ)+1)*(2*n+3)) := by
  calc
    _ = (3/2) * ((∫ x in (0:ℝ)..1, x^(2*n)) -
           (∫ x in (0:ℝ)..1, x^(2*n+2))) := by
      rw [← intervalIntegral.integral_sub (f := fun x : ℝ => x^(2*n))
          (g := fun x : ℝ => x^(2*n+2))
          ((continuous_pow _).intervalIntegrable _ _)
          ((continuous_pow _).intervalIntegrable _ _),
          ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [pow_add]
      ring
    _ = _ := by
      simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
theorem quadrature_moment_sandwich (n : ℕ) :
    (9/49 : ℝ)^n ≤ 3/((2*(n:ℝ)+1)*(2*n+3)) ∧
    3/((2*(n:ℝ)+1)*(2*n+3)) ≤ (if n=0 then 1 else 1/5) := by
  constructor
  · induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      calc
        _ ≤ 3/((2*(n:ℝ)+1)*(2*n+3)) * (9/49) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ _ := by
          push_cast
          field_simp
          nlinarith [sq_nonneg (n:ℝ)]
  · cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (n:ℝ)]
end ChenSections.UpperPositivity
end

section
namespace ChenSections.UpperQuadrature
open Real Finset intervalIntegral
def height : ℚ := 613/445
def node (i : ℕ) : ℚ := i*height/24
private def logPolynomial (q : ℚ) : ℚ :=
  2 * ∑ i ∈ range 8, ((q-1)/(q+1))^(2*i+1)/(2*i+1)
private def logLower (q : ℚ) : ℚ := ⌊1000000 * logPolynomial q⌋ / 1000000
private def logUpper (q : ℚ) : ℚ := logLower q + 2/1000000
private theorem log_enclosure (q : ℚ) (h₁ : 1 ≤ q) (h₂ : q ≤ 2.4) :
    (logLower q : ℝ) ≤ log q ∧ log q ≤ (logUpper q : ℝ) := by
  let x : ℝ := ((q:ℝ)-1)/(q+1)
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast h₁
  have hq₂' : (q:ℝ) ≤ ((2.4:ℚ):ℝ) := Rat.cast_le.mpr h₂
  norm_num at hq₂'
  have hden : 0 < (q:ℝ)+1 := by linarith
  have hx : 0 ≤ x := div_nonneg (by linarith) hden.le
  have hx₂ : x ≤ 7/17 := (div_le_iff₀ hden).2 (by linarith)
  have hid : (1+x)/(1-x) = (q:ℝ) := by dsimp [x]; field_simp; ring
  have hl := Real.sum_range_le_log_div hx (by linarith : x < 1) 8
  have hu := Real.log_div_le_sum_range_add hx (by linarith : x < 1) 8
  rw [hid] at hl hu
  have htail : x^17/(1-x^2) ≤ (7/17)^17/(1-(7/17:ℝ)^2) := by
    gcongr
  have heq : (logPolynomial q : ℝ) =
      2 * ∑ i ∈ range 8, x^(2*i+1)/(2*i+1) := by
    unfold logPolynomial x; push_cast; rfl
  have hfloor₁ : (logLower q) ≤ logPolynomial q := by
    unfold logLower
    have h := Int.floor_le (1000000 * logPolynomial q)
    linarith
  have hfloor₂ : logPolynomial q < logLower q + 1/1000000 := by
    unfold logLower
    have h := Int.lt_floor_add_one (1000000*logPolynomial q)
    linarith
  have hlr : (logLower q : ℝ) ≤ (logPolynomial q : ℝ) := by exact_mod_cast hfloor₁
  have hur : (logPolynomial q : ℝ) < ((logLower q + 1/1000000 : ℚ):ℝ) :=
    Rat.cast_lt.mpr hfloor₂
  push_cast at hur
  rw [heq] at hlr hur
  norm_num at htail
  change _ ∧ _ ≤ ((logLower q + 2/1000000 : ℚ) : ℝ)
  push_cast
  constructor <;> linarith
private def lowerCubic (l r x : ℚ) : ℚ :=
  (logLower (1+l) + (x-l)/(1+r)) *
  (1/(2+l) - (x-l)/(2+l)^2) *
  (logLower ((3+height)/(3+r)) + (r-x)/(3+r))
private def upperCubic (l r x : ℚ) : ℚ :=
  (logUpper (1+l) + (x-l)/(1+l)) *
  (1/(2+l) - (x-l)/((2+l)*(2+r))) *
  (logUpper ((3+height)/(3+r)) + (r-x)/(3+l) +
    logUpper (1+height-r) + (r-x)/(1+height-r))
private def cellMass (f : ℚ → ℚ → ℚ → ℚ) (i : ℕ) : ℚ :=
  let l := node i
  let r := node (i+1)
  (r-l)/6 * (f l r l + 4*f l r ((l+r)/2) + f l r r)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem rational_grid_margins :
    (0.0320 : ℚ) < ∑ i ∈ range 24, cellMass lowerCubic i ∧
    (∑ i ∈ range 24, cellMass upperCubic i) < (0.1292 : ℚ) := by
  decide +kernel
private theorem cubic_integral (l r a b c d e f : ℝ) :
    (∫ x in l..r, (a*x+b)*(c*x+d)*(e*x+f)) =
      (r-l)/6 * ((a*l+b)*(c*l+d)*(e*l+f) +
        4*((a*((l+r)/2)+b)*(c*((l+r)/2)+d)*(e*((l+r)/2)+f)) +
        (a*r+b)*(c*r+d)*(e*r+f)) := by
  let P (x : ℝ) := a*c*e/4*x^4 + (a*c*f+a*d*e+b*c*e)/3*x^3 +
    (a*d*f+b*c*f+b*d*e)/2*x^2 + b*d*f*x
  have derivP (x : ℝ) : HasDerivAt P ((a*x+b)*(c*x+d)*(e*x+f)) x := by
    unfold P
    convert (((((hasDerivAt_pow 4 x).const_mul (a*c*e/4)).add
       ((hasDerivAt_pow 3 x).const_mul ((a*c*f+a*d*e+b*c*e)/3))).add
       ((hasDerivAt_pow 2 x).const_mul ((a*d*f+b*c*f+b*d*e)/2))).add
       ((hasDerivAt_id x).const_mul (b*d*f))) using 1 <;> first | rfl | ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => derivP x)
    (show IntervalIntegrable _ _ l r from (by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold P
  ring
private theorem logLower_nonneg (q : ℚ) (hq : 1 ≤ q) : 0 ≤ logLower q := by
  have hx : 0 ≤ (q-1)/(q+1) := div_nonneg (by linarith) (by linarith)
  have hp : 0 ≤ logPolynomial q := by
    unfold logPolynomial
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hf : 0 ≤ ⌊1000000*logPolynomial q⌋ := Int.floor_nonneg.mpr (by positivity)
  unfold logLower
  positivity
private theorem log_difference {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v-u)/v ≤ log v - log u ∧ log v - log u ≤ (v-u)/u := by
  have hv := hu.trans_le huv
  have a := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have b := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hu.ne' hv.ne'] at a
  rw [log_div hv.ne' hu.ne'] at b
  rw [sub_div, sub_div, div_self hv.ne', div_self hu.ne']
  constructor <;> linarith
noncomputable def integrand (j x : ℝ) : ℝ :=
  log (1+x) * (1/(2+x)) *
    (log ((3+(height:ℝ))/(3+x)) + j*log (1+(height:ℝ)-x))
private noncomputable def lowerCurve (l r : ℚ) (x : ℝ) : ℝ :=
  ((logLower (1+l):ℝ) + (x-l)/(1+r)) *
  (1/(2+l) - (x-l)/(2+l)^2) *
  ((logLower ((3+height)/(3+r)):ℝ) + (r-x)/(3+r))
private noncomputable def upperCurve (l r : ℚ) (x : ℝ) : ℝ :=
  ((logUpper (1+l):ℝ) + (x-l)/(1+l)) *
  (1/(2+l) - (x-l)/((2+l)*(2+r))) *
  ((logUpper ((3+height)/(3+r)):ℝ) + (r-x)/(3+l) +
    (logUpper (1+height-r):ℝ) + (r-x)/(1+(height:ℝ)-r))
private theorem lowerCurve_at (l r x : ℚ) :
    lowerCurve l r x = ((lowerCubic l r x):ℝ) := by
  unfold lowerCurve lowerCubic; push_cast; rfl
private theorem upperCurve_at (l r x : ℚ) :
    upperCurve l r x = ((upperCubic l r x):ℝ) := by
  unfold upperCurve upperCubic; push_cast; rfl
private theorem local_envelope (l r : ℚ) (hl : 0 ≤ l) (hr : r ≤ height)
    {x : ℝ} (hlx : (l:ℝ) ≤ x) (hxr : x ≤ (r:ℝ)) :
    lowerCurve l r x ≤ integrand 0 x ∧ integrand 1 x ≤ upperCurve l r x := by
  have hl' : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hlr' := hlx.trans hxr
  have hlr : l ≤ r := by exact_mod_cast hlr'
  have hr' : (r:ℝ) ≤ (height:ℝ) := Rat.cast_le.mpr hr
  have hh : (height:ℝ) < 1.4 := by norm_num [height]
  have hx : 0 ≤ x := hl'.trans hlx
  have h1 := log_enclosure (1+l) (by linarith) (by unfold height at hr; linarith)
  have h2q : 1 ≤ (3+height)/(3+r) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have h2 := log_enclosure _ h2q (by
    apply (div_le_iff₀ (by linarith)).2; unfold height; linarith)
  have h3 := log_enclosure (1+height-r) (by linarith) (by unfold height; linarith)
  push_cast at h1 h2 h3
  have hxlog := log_difference (u := 1+(l:ℝ)) (v := 1+x) (by linarith) (by linarith)
  have hrlog := log_difference (u := 3+x) (v := 3+(r:ℝ)) (by linarith) (by linarith)
  have htlog := log_difference (u := 1+(height:ℝ)-r) (v := 1+(height:ℝ)-x)
    (by linarith) (by linarith)
  have hL : (x-l)/(1+r) ≤ (x-l)/(1+x) := by gcongr
  have hM : (r-x)/(3+x) ≤ (r-x)/(3+l) := by gcongr
  have hrlogEq : log ((3+(height:ℝ))/(3+x)) =
      log ((3+(height:ℝ))/(3+r)) + log (3+(r:ℝ)) - log (3+x) := by
    rw [log_div (by linarith) (by linarith), log_div (by linarith) (by linarith)]
    ring
  have hxlog' : ((logLower (1+l):ℝ) + (x-l)/(1+r) ≤ log (1+x)) ∧
      (log (1+x) ≤ (logUpper (1+l):ℝ) + (x-l)/(1+l)) := by
    ring_nf at hxlog ⊢ hL
    constructor <;> linarith [h1.1, h1.2, hxlog.1, hxlog.2]
  have hrlog' : ((logLower ((3+height)/(3+r)):ℝ) + (r-x)/(3+r) ≤
        log ((3+(height:ℝ))/(3+x))) ∧
      (log ((3+(height:ℝ))/(3+x)) ≤ (logUpper ((3+height)/(3+r)):ℝ) + (r-x)/(3+l)) := by
    rw [hrlogEq]
    rw [show 3+(r:ℝ)-(3+x) = r-x by ring] at hrlog
    constructor <;> linarith [h2.1, h2.2, hrlog.1, hrlog.2]
  have htlog' : log (1+(height:ℝ)-x) ≤
      (logUpper (1+height-r):ℝ) + (r-x)/(1+(height:ℝ)-r) := by
    rw [show 1+(height:ℝ)-x-(1+height-r) = r-x by ring] at htlog
    linarith [h3.2, htlog.2]
  have hinv : 1/(2+x) = 1/(2+(l:ℝ)) - (x-l)/((2+l)*(2+x)) := by
    field_simp; ring
  have hLb : (x-l)/((2+(l:ℝ))*(2+x)) ≤ (x-l)/(2+l)^2 := by
    rw [sq]; gcongr
  have hUb : (x-l)/((2+(l:ℝ))*(2+r)) ≤ (x-l)/((2+l)*(2+x)) := by gcongr
  have hposL₁ : 0 ≤ (logLower (1+l):ℝ) + (x-l)/(1+r) := by
    have ha : 0 ≤ (logLower (1+l):ℝ) := Rat.cast_nonneg.mpr (logLower_nonneg _ (by linarith))
    exact add_nonneg ha (div_nonneg (by linarith) (by linarith))
  have hposL₂ : 0 ≤ 1/(2+(l:ℝ)) - (x-l)/(2+l)^2 := by
    apply sub_nonneg.mpr; apply (div_le_iff₀ (by positivity)).2
    rw [sq, ← mul_assoc, one_div_mul_cancel (by positivity : (2+(l:ℝ)) ≠ 0), one_mul]
    linarith
  have hposL₃ : 0 ≤ (logLower ((3+height)/(3+r)):ℝ) + (r-x)/(3+r) := by
    have ha : 0 ≤ (logLower ((3+height)/(3+r)):ℝ) := Rat.cast_nonneg.mpr (logLower_nonneg _ h2q)
    exact add_nonneg ha (div_nonneg (by linarith) (by linarith))
  have hposLog₁ := hposL₁.trans hxlog'.1
  have hposLog₃ := hposL₃.trans hrlog'.1
  have hposLog₄ : 0 ≤ log (1+(height:ℝ)-x) := log_nonneg (by linarith)
  unfold lowerCurve upperCurve integrand
  simp only [zero_mul, add_zero, one_mul]
  constructor
  · have ha := mul_le_mul hxlog'.1 (by linarith [hinv,hLb] :
          1/(2+(l:ℝ)) - (x-l)/(2+l)^2 ≤ 1/(2+x)) hposL₂ hposLog₁
    exact mul_le_mul ha hrlog'.1 hposL₃ (mul_nonneg hposLog₁ (by positivity))
  · have hb : 1/(2+x) ≤ 1/(2+(l:ℝ)) - (x-l)/((2+l)*(2+r)) := by linarith
    have ha := mul_le_mul hxlog'.2 hb (by positivity) (hposLog₁.trans hxlog'.2)
    have hU := add_le_add hrlog'.2 htlog'
    apply mul_le_mul ha (by linarith [hU]) (by positivity)
    exact (mul_nonneg hposLog₁ (by positivity)).trans ha
private theorem lower_curve_integral (l r : ℚ) :
    (∫ x in (l:ℝ)..(r:ℝ), lowerCurve l r x) =
      (((r-l)/6 * (lowerCubic l r l + 4*lowerCubic l r ((l+r)/2) +
        lowerCubic l r r) : ℚ):ℝ) := by
  push_cast
  rw [← lowerCurve_at, ← lowerCurve_at, ← lowerCurve_at]
  push_cast
  have hs := cubic_integral (l:ℝ) (r:ℝ) (1/(1+r))
    ((logLower (1+l):ℝ) - l/(1+r)) (-1/(2+l)^2) (1/(2+l)+l/(2+l)^2)
    (-1/(3+r)) ((logLower ((3+height)/(3+r)):ℝ) + r/(3+r))
  convert hs using 1
  · apply intervalIntegral.integral_congr
    intro x hx
    dsimp [lowerCurve]
    ring
  · unfold lowerCurve
    ring
private theorem upper_curve_integral (l r : ℚ) :
    (∫ x in (l:ℝ)..(r:ℝ), upperCurve l r x) =
      (((r-l)/6 * (upperCubic l r l + 4*upperCubic l r ((l+r)/2) +
        upperCubic l r r) : ℚ):ℝ) := by
  push_cast
  rw [← upperCurve_at, ← upperCurve_at, ← upperCurve_at]
  push_cast
  have hs := cubic_integral (l:ℝ) (r:ℝ) (1/(1+l))
    ((logUpper (1+l):ℝ) - l/(1+l)) (-1/((2+l)*(2+r)))
    (1/(2+l)+l/((2+l)*(2+r))) (-1/(3+l)-1/(1+(height:ℝ)-r))
    ((logUpper ((3+height)/(3+r)):ℝ) + r/(3+l) +
      (logUpper (1+height-r):ℝ) + r/(1+(height:ℝ)-r))
  convert hs using 1
  · apply intervalIntegral.integral_congr
    intro x hx
    dsimp [upperCurve]
    ring
  · unfold upperCurve
    ring
private theorem cell_continuity (j l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ (height:ℝ)) :
    IntervalIntegrable (integrand j) MeasureTheory.volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hlr]
  intro x hx
  have hx₁ := hx.1
  have hx₂ := hx.2
  unfold integrand
  have hh : (0:ℝ) ≤ (height:ℝ) := by norm_num [height]
  have hx₀ : 0 ≤ x := hl.trans hx₁
  have hp : (3+(height:ℝ))/(3+x) ≠ 0 := by positivity
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | positivity | linarith)
theorem log_integrals :
    0.0320 < (∫ x in (0:ℝ)..(height:ℝ), integrand 0 x) ∧
    (∫ x in (0:ℝ)..(height:ℝ), integrand 1 x) < 0.1292 := by
  have hnode (i : ℕ) (hi : i < 24) :
      0 ≤ node i ∧ node i ≤ node (i+1) ∧ node (i+1) ≤ height := by
    have hi' : (i:ℚ) ≤ 23 := by exact_mod_cast (show i ≤ 23 by omega)
    unfold node height
    push_cast
    have hi₀ : (0:ℚ) ≤ i := Nat.cast_nonneg i
    exact ⟨div_nonneg (mul_nonneg hi₀ (by norm_num)) (by norm_num),
      by linarith, by linarith⟩
  have hcont (j : ℝ) (i : ℕ) (hi : i < 24) :
      IntervalIntegrable (integrand j) MeasureTheory.volume
        ((node i : ℚ):ℝ) ((node (i+1) : ℚ):ℝ) := by
    rcases hnode i hi with ⟨a,b,c⟩
    apply cell_continuity <;> exact_mod_cast ‹_›
  have hcell₀ (i : ℕ) (hi : i < 24) :
      (cellMass lowerCubic i : ℝ) ≤ ∫ x in (node i : ℝ)..(node (i+1):ℝ), integrand 0 x := by
    rcases hnode i hi with ⟨a,b,c⟩
    unfold cellMass
    rw [← lower_curve_integral]
    apply intervalIntegral.integral_mono_on (Rat.cast_le.mpr b)
      (show IntervalIntegrable _ _ _ _ from (by unfold lowerCurve; fun_prop : Continuous _).intervalIntegrable _ _)
      (hcont 0 i hi)
    intro x hx
    exact (local_envelope _ _ a c hx.1 hx.2).1
  have hcell₁ (i : ℕ) (hi : i < 24) :
      (∫ x in (node i : ℝ)..(node (i+1):ℝ), integrand 1 x) ≤ (cellMass upperCubic i : ℝ) := by
    rcases hnode i hi with ⟨a,b,c⟩
    unfold cellMass
    rw [← upper_curve_integral]
    apply intervalIntegral.integral_mono_on (Rat.cast_le.mpr b) (hcont 1 i hi)
      (show IntervalIntegrable _ _ _ _ from (by unfold upperCurve; fun_prop : Continuous _).intervalIntegrable _ _)
    intro x hx
    exact (local_envelope _ _ a c hx.1 hx.2).2
  have hS₀ := Finset.sum_le_sum (s := range 24) fun i hi => hcell₀ i (mem_range.mp hi)
  have hS₁ := Finset.sum_le_sum (s := range 24) fun i hi => hcell₁ i (mem_range.mp hi)
  have htol₀ := Rat.cast_lt (K := ℝ) |>.mpr rational_grid_margins.1
  have htol₁ := Rat.cast_lt (K := ℝ) |>.mpr rational_grid_margins.2
  push_cast at htol₀ htol₁
  have hj₀ := intervalIntegral.sum_integral_adjacent_intervals (hcont 0)
  have hj₁ := intervalIntegral.sum_integral_adjacent_intervals (hcont 1)
  rw [hj₀] at hS₀
  rw [hj₁] at hS₁
  norm_num [node] at hS₀ hS₁ htol₀ htol₁ ⊢
  exact ⟨htol₀.trans_le hS₀, hS₁.trans_lt htol₁⟩
end ChenSections.UpperQuadrature
end

section
namespace ChenSections.UpperSupport
open scoped BigOperators
theorem at_most_two_large_factors (m : ℕ) (y : ℝ)
    (hsq : Squarefree m) (hy : 1 ≤ y) (hm : (m : ℝ) < y ^ 3) :
    (m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ))).card ≤ 2 := by
  classical
  by_contra! hcard
  have hpower : y ^ 3 ≤ y ^ (m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ))).card :=
    pow_le_pow_right₀ hy (by omega)
  have hprod : (∏ _p ∈ m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ)), y) ≤
      ∏ p ∈ m.primeFactors, (p : ℝ) := by
    apply Finset.prod_mono_of_subset_of_one_le₀ (Finset.filter_subset _ _)
    · intro p hp
      linarith
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp _
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Finset.prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq] at hprod
  exact (not_lt_of_ge (hpower.trans hprod)) hm
theorem one_small_forces_three (m : ℕ) (y : ℝ)
    (hsq : Squarefree m) (hy : 1 ≤ y) (hm : (m : ℝ) < y ^ 3)
    (hthree : 3 ≤ m.primeFactors.card)
    (hone : (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1) :
    m.primeFactors.card = 3 ∧
    (m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ))).card = 2 := by
  classical
  have hlarge := at_most_two_large_factors m y hsq hy hm
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := m.primeFactors) (fun p : ℕ => (p : ℝ) < y)
  simp only [not_lt] at hsplit
  omega
theorem switched_triple (m : ℕ) (z y : ℝ) (hsq : Squarefree m) (hy : 1 ≤ y)
    (hm : (m : ℝ) < y ^ 3) (hthree : 3 ≤ m.primeFactors.card)
    (hsift : ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hone : (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ z ≤ (q : ℝ) ∧
      (q : ℝ) < y ∧ y ≤ (r : ℝ) ∧ r < s ∧ m = q*r*s := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
  obtain ⟨r, s, hrs, hlarge⟩ := Finset.card_eq_two.mp
    (one_small_forces_three m y hsq hy hm hthree hone).2
  have hqmem : q ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) := by simp [hq]
  have hrmem : r ∈ m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ)) := by simp [hlarge]
  have hsmem : s ∈ m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ)) := by simp [hlarge]
  obtain ⟨hqm, hqy⟩ := Finset.mem_filter.mp hqmem
  obtain ⟨hrm, hyr⟩ := Finset.mem_filter.mp hrmem
  obtain ⟨hsm, hys⟩ := Finset.mem_filter.mp hsmem
  have hset : m.primeFactors = {q,r,s} := by
    ext p
    constructor
    · intro hp
      by_cases hl : (p : ℝ) < y
      · have hpm : p ∈ m.primeFactors.filter (fun n : ℕ => (n : ℝ) < y) :=
          Finset.mem_filter.mpr ⟨hp,hl⟩
        rw [hq, Finset.mem_singleton] at hpm
        simp [hpm]
      · have hpm : p ∈ m.primeFactors.filter (fun n : ℕ => y ≤ (n : ℝ)) :=
          Finset.mem_filter.mpr ⟨hp, le_of_not_gt hl⟩
        rw [hlarge] at hpm
        exact Finset.mem_insert_of_mem hpm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> assumption
  have hqr : q ≠ r := by rintro rfl; linarith
  have hqs : q ≠ s := by rintro rfl; linarith
  have hmprod : m = q*r*s := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hset]
    simp [hqr, hqs, hrs, mul_assoc]
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hrp := Nat.prime_of_mem_primeFactors hrm
  have hsp := Nat.prime_of_mem_primeFactors hsm
  rcases lt_or_gt_of_ne hrs with h | h
  · exact ⟨q,r,s,hqp,hrp,hsp,hsift q hqm,hqy,hyr,h,hmprod⟩
  · exact ⟨q,s,r,hqp,hsp,hrp,hsift q hqm,hqy,hys,h,by simpa [mul_comm, mul_assoc,
      mul_left_comm] using hmprod⟩
private theorem reciprocal_square_step (x : ℝ) (hx : 2 ≤ x) :
    1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hpos : 0 < x := by linarith
  have hpred : 0 < x - 1 := by linarith
  field_simp
  nlinarith
theorem reciprocal_square_telescope (k count : ℕ) (hk : 2 ≤ k) :
    (∑ j ∈ Finset.range count, 1 / ((k : ℝ) + j) ^ 2) ≤
      1 / ((k : ℝ) - 1) - 1 / ((k : ℝ) + count - 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  induction count with
  | zero => simp
  | succ count ih =>
    have hx : (2 : ℝ) ≤ (k : ℝ) + count := by
      have : (0 : ℝ) ≤ count := by positivity
      linarith
    have h := reciprocal_square_step ((k : ℝ) + count) hx
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rw [show (k : ℝ) + ((count : ℝ) + 1) - 1 = k + count by ring]
    linarith
theorem repeated_square_charge (N z : ℝ) (k count : ℕ) (hN : 0 ≤ N)
    (hz : 2 ≤ z) (hkz : z ≤ k) :
    N * (∑ j ∈ Finset.range count, 1 / ((k : ℝ) + j) ^ 2) ≤ 2 * N / z := by
  have hk' : (2 : ℝ) ≤ k := hz.trans hkz
  have hk : 2 ≤ k := by exact_mod_cast hk'
  have hcharge := reciprocal_square_telescope k count hk
  have hkpos : 0 < (k : ℝ) - 1 := by linarith
  have hlast : 0 ≤ 1 / ((k : ℝ) + count - 1) := by
    apply one_div_nonneg.mpr
    have : (0 : ℝ) ≤ count := by positivity
    linarith
  have hcompare : 1 / ((k : ℝ) - 1) ≤ 2 / z := by
    apply (div_le_div_iff₀ hkpos (by linarith : 0 < z)).2
    linarith
  calc
    _ ≤ N * (2 / z) := mul_le_mul_of_nonneg_left (by linarith) hN
    _ = _ := by ring
theorem nonsquarefree_survivor_count (N : ℕ) (z : ℝ) (hz : 2 ≤ z)
    (survivors : Finset ℕ) (hinterval : survivors ⊆ Finset.Icc 1 N)
    (hbad : ∀ m ∈ survivors, ¬ Squarefree m)
    (hsift : ∀ m ∈ survivors, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) :
    (survivors.card : ℝ) ≤ 2 * N / z := by
  classical
  let k := ⌈z⌉₊
  have hkz : z ≤ k := Nat.le_ceil z
  have hk : 2 ≤ k := by exact_mod_cast hz.trans hkz
  let block (j : ℕ) := (Finset.Icc 1 (N / (k + j)^2)).image
    (fun t : ℕ => (k + j)^2 * t)
  have hcover : survivors ⊆ (Finset.range (N+1)).biUnion block := by
    intro m hm
    have hmI := Finset.mem_Icc.mp (hinterval hm)
    obtain ⟨p, hprime, hdvd⟩ : ∃ p : ℕ, p.Prime ∧ p*p ∣ m := by
      by_contra! h
      exact hbad m hm (Nat.squarefree_iff_prime_squarefree.mpr h)
    have hpm : p ∣ m := (dvd_mul_right p p).trans hdvd
    have hpk : k ≤ p := Nat.ceil_le.mpr (hsift m hm p hprime hpm)
    have hpN : p ≤ N := (Nat.le_of_dvd hmI.1 hpm).trans hmI.2
    have hidx : k + (p - k) = p := by omega
    refine Finset.mem_biUnion.mpr ⟨p-k, Finset.mem_range.mpr (by omega), ?_⟩
    have hpSq : p^2 ∣ m := by simpa [pow_two] using hdvd
    obtain ⟨t, hmt⟩ := hpSq
    change m ∈ (Finset.Icc 1 (N / (k + (p-k))^2)).image _
    rw [hidx]
    apply Finset.mem_image.mpr
    refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · by_contra! h
      have ht : t = 0 := by omega
      simp [ht] at hmt
      omega
    · apply (Nat.le_div_iff_mul_le (pow_pos hprime.pos 2)).2
      simpa only [Nat.mul_comm t, ← hmt] using hmI.2
    · exact hmt.symm
  have hblock (j : ℕ) : (block j).card ≤ N / (k+j)^2 := by
    unfold block
    calc
      _ ≤ (Finset.Icc 1 (N / (k+j)^2)).card := Finset.card_image_le
      _ = _ := by simp [Nat.card_Icc]
  have hcard : survivors.card ≤ ∑ j ∈ Finset.range (N+1), N / (k+j)^2 := by
    calc
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Finset.range (N+1), (block j).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun j _ => hblock j
  have hcast : (survivors.card : ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (↑(N / (k+j)^2) : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ _ := hcast
    _ ≤ ∑ j ∈ Finset.range (N+1), (N : ℝ) * (1 / ((k : ℝ) + j)^2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_one_div]
      apply (le_div_iff₀ ?_).2
      · exact_mod_cast Nat.div_mul_le_self N ((k+j)^2)
      · have hj : 0 < k + j := by omega
        exact pow_pos (by exact_mod_cast hj) 2
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := repeated_square_charge N z k (N+1) (by positivity) hz hkz
noncomputable def siftedSwitchedTriples (N : ℕ) (z y : ℝ) :
    Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧
    y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < N ∧
    (t.1*t.2.1*t.2.2).Coprime N ∧
    ∀ p ∈ (N - t.1*t.2.1*t.2.2).primeFactors, p ∣ N ∨ y ≤ (p : ℝ)
theorem switched_survivor_count (N : ℕ) (z y : ℝ) (hy : 1 ≤ y)
    (hcube : (N : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < N)
    (hprime : ∀ m ∈ survivors, (N-m).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime N)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hspecial : ∀ m ∈ survivors, Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1 ∧ y ≤ (↑(N-m) : ℝ)) :
    survivors.card ≤ (siftedSwitchedTriples N z y).card := by
  classical
  have hcover : survivors ⊆ (siftedSwitchedTriples N z y).image
      (fun t => t.1*t.2.1*t.2.2) := by
    intro m hm
    have hmI := hinterval m hm
    obtain ⟨hsq, hthree, hone, hpbig⟩ := hspecial m hm
    have hmreal : (m : ℝ) < y^3 := lt_of_lt_of_le (by exact_mod_cast hmI.2) hcube
    obtain ⟨q,r,s,hq,hr,hs,hzq,hqy,hyr,hrs,hprod⟩ :=
      switched_triple m z y hsq hy hmreal hthree (hsift m hm) hone
    have hqN : q < N := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show q ∣ m from ⟨r*s, by rw [hprod]; ring⟩)) hmI.2
    have hrN : r < N := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show r ∣ m from ⟨q*s, by rw [hprod]; ring⟩)) hmI.2
    have hsN : s < N := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show s ∣ m by simp [hprod])) hmI.2
    refine Finset.mem_image.mpr ⟨(q,r,s), ?_, hprod.symm⟩
    unfold siftedSwitchedTriples
    apply Finset.mem_filter.mpr
    refine ⟨by simp [hqN, hrN, hsN], hq, hr, hs, hzq, hqy, hyr, hrs.le, ?_, ?_, ?_⟩
    · exact hprod ▸ hmI.2
    · exact hprod ▸ hcoprime m hm
    · change ∀ p ∈ (N-q*r*s).primeFactors, p ∣ N ∨ y ≤ (p : ℝ)
      rw [← hprod]
      intro p hp
      right
      have hpdiv := Nat.dvd_of_mem_primeFactors hp
      rcases (Nat.dvd_prime (hprime m hm)).mp hpdiv with h | h
      · have hh := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      · simpa [h] using hpbig
  exact (Finset.card_le_card hcover).trans Finset.card_image_le
private theorem small_complement_primes (N : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (survivors : Finset ℕ) (hinterval : ∀ m ∈ survivors, m < N)
    (hsmall : ∀ m ∈ survivors, (↑(N-m) : ℝ) < y) : (survivors.card : ℝ) ≤ y := by
  have hcard : survivors.card ≤ (Finset.Icc 1 ⌊y⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      change N-m ∈ Finset.Icc 1 ⌊y⌋₊
      refine Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hinterval m hm), ?_⟩
      exact Nat.le_floor (hsmall m hm).le
    · intro m hm n hn heq
      change N-m = N-n at heq
      have := hinterval m hm
      have := hinterval n hn
      omega
  simp [Nat.card_Icc] at hcard
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le hy)
theorem chen_sieve_count (N : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (N : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < N)
    (hprime : ∀ m ∈ survivors, (N-m).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime N)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)) :
    (survivors.card : ℝ)
      - (∑ m ∈ survivors, (↑(m.primeFactors.filter
          (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) / 2
      - (siftedSwitchedTriples N z y).card / 2 - 2*N/z - y - 1 ≤
    (↑(survivors.filter (fun m : ℕ => 2 ≤ m ∧ Squarefree m ∧
      m.primeFactors.card ≤ 2)).card : ℝ) := by
  classical
  let small (m : ℕ) := (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card
  let good (m : ℕ) : Prop := 2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2
  let switched (m : ℕ) : Prop := Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
    small m = 1 ∧ y ≤ (↑(N-m) : ℝ)
  have hcharge (m : ℕ) (hm : m ∈ survivors) :
      (1 : ℝ) - small m / 2 ≤
      (if good m then 1 else 0) + (if switched m then 1 else 0) / 2 +
      (if ¬ Squarefree m then 1 else 0) + (if (↑(N-m) : ℝ) < y then 1 else 0) +
      (if m = 1 then 1 else 0) := by
    have hs0 : (0 : ℝ) ≤ small m := by positivity
    by_cases hun : m = 1
    · simp only [ite_eq_left hun]
      split_ifs <;> linarith
    by_cases hs : Squarefree m
    · by_cases htwo : m.primeFactors.card ≤ 2
      · have hg : good m := ⟨by have := (hinterval m hm).1; omega, hs, htwo⟩
        simp only [ite_eq_left hg, ite_eq_right hun, ite_eq_right (not_not_intro hs)]
        split_ifs <;> linarith
      have hmreal : (m : ℝ) < y^3 :=
        lt_of_lt_of_le (by exact_mod_cast (hinterval m hm).2) hcube
      have hlarge := at_most_two_large_factors m y hs hy hmreal
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := m.primeFactors) (fun p : ℕ => (p : ℝ) < y)
      simp only [not_lt] at hsplit
      have hsmallPos : 1 ≤ small m := by unfold small; omega
      by_cases hone : small m = 1
      · by_cases hp : (↑(N-m) : ℝ) < y
        · simp only [hone, Nat.cast_one, ite_eq_left hp]; split_ifs <;> norm_num
        · have hsw : switched m := ⟨hs, by omega, hone, le_of_not_gt hp⟩
          simp only [hone, Nat.cast_one, ite_eq_left hsw]; split_ifs <;> norm_num
      · have htwoSmall : (2 : ℝ) ≤ small m := by
          exact_mod_cast (show 2 ≤ small m by omega)
        split_ifs <;> linarith
    · simp only [ite_eq_left hs]
      split_ifs <;> linarith
  have hi (P : ℕ → Prop) [DecidablePred P] :
      (∑ m ∈ survivors, if P m then (1:ℝ) else 0) = (survivors.filter P).card := by
    rw [← Finset.sum_filter]
    simp
  have hsum := Finset.sum_le_sum hcharge
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    hi, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hbad := nonsquarefree_survivor_count N z hz
    (survivors.filter (fun m => ¬ Squarefree m))
    (by intro m hm; have h := hinterval m (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
    (by intro m hm p hp hpd
        have h := (Finset.mem_filter.mp hm).1
        exact hsift m h p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(hinterval m h).1.ne'⟩))
  have hsw := switched_survivor_count N z y hy hcube (survivors.filter switched)
    (fun m hm => hinterval m (Finset.mem_filter.mp hm).1)
    (fun m hm => hprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hcoprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hsift m (Finset.mem_filter.mp hm).1)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hsw' : ((survivors.filter switched).card : ℝ) ≤
      (siftedSwitchedTriples N z y).card := by exact_mod_cast hsw
  have hshort := small_complement_primes N y (by linarith)
    (survivors.filter (fun m => (↑(N-m) : ℝ) < y))
    (fun m hm => (hinterval m (Finset.mem_filter.mp hm).1).2)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hunit : (survivors.filter (fun m => m = 1)).card ≤ 1 := by
    calc
      _ ≤ ({1} : Finset ℕ).card := Finset.card_le_card (by
        intro m hm; simpa using (Finset.mem_filter.mp hm).2)
      _ = _ := by simp
  have hunit' : (↑(survivors.filter (fun m => m = 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast hunit
  change (survivors.card : ℝ) - (∑ m ∈ survivors, (small m : ℝ)) / 2 -
    (siftedSwitchedTriples N z y).card / 2 - 2*N/z - y - 1 ≤ (survivors.filter good).card
  linarith only [hsum, hbad, hsw', hshort, hunit']
theorem divisor_double_count (survivors primes : Finset ℕ) :
    (∑ m ∈ survivors, (primes.filter (fun q : ℕ => q ∣ m)).card) =
    ∑ q ∈ primes, (survivors.filter (fun m : ℕ => q ∣ m)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
noncomputable def ordinarySurvivors (N : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 N).filter fun m => (N-m).Prime ∧ m.Coprime N ∧
    ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)
theorem mem_ordinarySurvivors (N m : ℕ) (z : ℝ) :
    m ∈ ordinarySurvivors N z ↔
      0 < m ∧ m < N ∧ (N-m).Prime ∧ ¬ (N-m) ∣ N ∧
      ∀ q ∈ m.primeFactors, ¬ q ∣ N → z ≤ (q:ℝ) := by
  classical
  have hcop (hm : m ≤ N) : m.Coprime N ↔ (N-m).Coprime N := by
    rw [← Nat.coprime_sub_self_right hm,
      ← Nat.coprime_sub_self_right (show N-m ≤ N by omega), Nat.sub_sub_self hm]
    exact Nat.coprime_comm
  simp only [ordinarySurvivors, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hpos,hm⟩, hp, hc, hs⟩
    exact ⟨hpos,hm,hp,hp.coprime_iff_not_dvd.mp ((hcop hm.le).mp hc),
      fun q hq _ => hs q hq⟩
  · rintro ⟨hpos,hm,hp,hnd,hs⟩
    have hc := (hcop hm.le).mpr (hp.coprime_iff_not_dvd.mpr hnd)
    refine ⟨⟨hpos,hm⟩,hp,hc,?_⟩
    intro q hq
    apply hs q hq
    intro hqN
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hqN
    change m.gcd N = 1 at hc
    rw [hc] at hdiv
    exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.dvd_one.mp hdiv)
noncomputable def mediumPrimes (N : ℕ) (z y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun p => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < y
theorem tail_chen (N : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (N : ℝ) ≤ y^3) :
    ((ordinarySurvivors N z).card : ℝ) -
      (∑ q ∈ mediumPrimes N z y,
        (↑((ordinarySurvivors N z).filter (fun m => q ∣ m)).card : ℝ)) / 2 -
      (siftedSwitchedTriples N z y).card / 2 - 2*N/z - y - 1 ≤
    (↑((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧
      Squarefree (N-p) ∧ (N-p).primeFactorsList.length ≤ 2)).card : ℝ) := by
  classical
  have hmem (m : ℕ) (hm : m ∈ ordinarySurvivors N z) :
      (0 < m ∧ m < N) ∧ (N-m).Prime ∧ m.Coprime N ∧
        ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := by
    simpa [ordinarySurvivors] using hm
  have h := chen_sieve_count N z y hz hy hcube (ordinarySurvivors N z)
    (fun m hm => (hmem m hm).1) (fun m hm => (hmem m hm).2.1)
    (fun m hm => (hmem m hm).2.2.1) (fun m hm => (hmem m hm).2.2.2)
  have hfactors (m : ℕ) (hm : m ∈ ordinarySurvivors N z) :
      m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) =
      (mediumPrimes N z y).filter (fun q => q ∣ m) := by
    ext q
    simp only [mediumPrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqm, hqy⟩
      obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
      have hqN := (Nat.le_of_dvd (hmem m hm).1.1 hqd).trans_lt (hmem m hm).1.2
      exact ⟨⟨hqN,hq,(hmem m hm).2.2.2 q hqm,hqy⟩,hqd⟩
    · rintro ⟨⟨_,hq,_,hqy⟩,hqd⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,(hmem m hm).1.1.ne'⟩,hqy⟩
  have htot : (∑ m ∈ ordinarySurvivors N z,
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card) =
      ∑ q ∈ mediumPrimes N z y, ((ordinarySurvivors N z).filter (fun m => q ∣ m)).card := by
    calc
      _ = ∑ m ∈ ordinarySurvivors N z,
          ((mediumPrimes N z y).filter (fun q => q ∣ m)).card :=
        Finset.sum_congr rfl (fun m hm => congrArg Finset.card (hfactors m hm))
      _ = _ := divisor_double_count _ _
  have htot' := congrArg (fun n : ℕ => (n : ℝ)) htot
  push_cast at htot'
  rw [show (∑ m ∈ ordinarySurvivors N z, (↑(m.primeFactors.filter
      (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) = _ from htot'] at h
  apply h.trans
  exact_mod_cast (show ((ordinarySurvivors N z).filter fun m : ℕ =>
      2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2).card ≤
      ((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧
        Squarefree (N-p) ∧ (N-p).primeFactorsList.length ≤ 2)).card by
    apply Finset.card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨hms,h2,hsq,hcard⟩ := Finset.mem_filter.mp hm
      obtain ⟨⟨hm0,hmN⟩,hpp,_,_⟩ := hmem m hms
      have hlength : m.primeFactors.card = m.primeFactorsList.length :=
        List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
      change N-m ∈ (Finset.range N).filter _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), hpp, ?_⟩
      rw [Nat.sub_sub_self hmN.le]
      exact ⟨h2,hsq,hlength ▸ hcard⟩
    · intro m hm n hn heq
      change N-m = N-n at heq
      have := (hmem m (Finset.mem_filter.mp hm).1).1
      have := (hmem n (Finset.mem_filter.mp hn).1).1
      omega)
theorem tail_cutoffs (N : ℕ) (hL : 4600 ≤ Real.log N) :
    2 ≤ (N : ℝ) ^ (0.089 : ℝ) ∧
    1 ≤ (N : ℝ) ^ (1/3 : ℝ) ∧ ((N : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = N := by
  have hpos : 0 < (N : ℝ) := by
    by_contra! hn
    have hz : (N : ℝ) = 0 := le_antisymm hn (by positivity)
    rw [hz, Real.log_zero] at hL
    linarith
  simp only [Real.rpow_def_of_pos hpos]
  refine ⟨?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (Real.log N * 0.089)]
  · linarith [Real.add_one_le_exp (Real.log N * (1/3))]
  · rw [← Real.exp_nat_mul]
    convert Real.exp_log hpos using 1
    norm_num
    ring
theorem label_from_error (logPrime lowerLabel loss : ℝ)
    (hlower : logPrime - loss - 0.0001 * logPrime ≤ lowerLabel) :
    0.9879 * logPrime - max (loss - 0.012 * logPrime) 0 ≤ lowerLabel := by
  have h := le_max_left (loss - 0.012 * logPrime) (0 : ℝ)
  linarith
theorem retained_last_label (prefixSum previous last level : ℝ) (hprev : 0 ≤ previous)
    (horder : last ≤ previous) (htest : prefixSum + 2 * previous < level) :
    prefixSum + last < level := by linarith
def passesPrefixTests (upper : Bool) (level : ℝ) : List ℝ → Prop
  | [] => True
  | last :: rest =>
      passesPrefixTests upper level rest ∧
        ((rest.length + 1) % 2 = (if upper then 1 else 0) →
          (last :: rest).sum + 2 * last < level)
theorem retained_prefix_sum (upper : Bool) (level : ℝ) (labels : List ℝ)
    (hlevel : 0 ≤ level)
    (hlabel : ∀ x ∈ labels, 0 ≤ x ∧ x ≤ level)
    (horder : labels.Pairwise (· ≤ ·))
    (hpass : passesPrefixTests upper level labels) : labels.sum ≤ level := by
  cases labels with
  | nil => simpa using hlevel
  | cons last rest =>
    cases rest with
    | nil => simpa using (hlabel last (by simp)).2
    | cons previous rest =>
      have hprevious := (hlabel previous (by simp)).1
      have hlast := (hlabel last (by simp)).1
      have hle : last ≤ previous :=
        (List.pairwise_cons.mp horder).1 previous (by simp)
      by_cases htest : ((previous :: rest).length + 1) % 2 =
          (if upper then 1 else 0)
      · linarith [hpass.2 htest]
      · have hprevtest : (rest.length + 1) % 2 = (if upper then 1 else 0) := by
          cases upper <;> simp at htest ⊢ <;> omega
        have h := retained_last_label ((previous :: rest).sum) previous last level
          hprevious hle (hpass.1.2 hprevtest)
        simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using h.le
theorem large_modulus_support (primes : Finset ℕ) (label loss : ℕ → ℝ)
    (level : ℝ)
    (hlabel : ∀ p ∈ primes, 0.9879 * Real.log p - max (loss p) 0 ≤ label p)
    (hloss : ∑ p ∈ primes, max (loss p) 0 ≤ 25)
    (hretain : ∑ p ∈ primes, label p ≤ level) :
    ∑ p ∈ primes, Real.log p ≤ (level + 25) / 0.9879 := by
  have hsum :
      0.9879 * (∑ p ∈ primes, Real.log p) ≤
      (∑ p ∈ primes, label p) + ∑ p ∈ primes, max (loss p) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun p hp => by linarith [hlabel p hp])
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.9879)).2
  linarith
private theorem divide_support_scale (x : ℝ) :
    x / 0.9879 = x * (10000 / 9879) := by
  rw [div_eq_mul_inv]
  congr 1
  norm_num
noncomputable def primeLabelLoss (x : ℝ) : ℝ :=
  0.44 * x ^ (-1/4 : ℝ) + 0.36 * x ^ (-1/2 : ℝ) +
    Real.log x / (x-2) - 0.012 * Real.log x
private theorem loss_rectangle (x a t c : ℝ) (ha : 2 < a) (hax : a ≤ x)
    (ht : 0 < t) (ht4 : t^4 ≤ a)
    (hlog : (1/(a-2) - 0.012) * Real.log x ≤ (1/(a-2) - 0.012) * c) :
    primeLabelLoss x ≤ 0.44 / t + 0.36 / t^2 + (1/(a-2) - 0.012) * c := by
  have hfour (e : ℝ) (he : e ≤ 0) : x ^ e ≤ t ^ ((4:ℝ)*e) := by
    rw [Real.rpow_mul ht.le, show t^(4:ℝ) = t^(4:ℕ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (ht4.trans hax) he
  have hquart := hfour (-1/4) (by norm_num)
  have hhalf := hfour (-1/2) (by norm_num)
  norm_num [Real.rpow_neg ht.le, one_div] at hquart hhalf
  have hden : 1 / (x-2) ≤ 1/(a-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hlogpos := Real.log_nonneg (show 1 ≤ x by linarith)
  have hweight := mul_le_mul_of_nonneg_right (sub_le_sub_right hden 0.012) hlogpos
  calc
    primeLabelLoss x =
        0.44 * x^(-1/4 : ℝ) + 0.36 * x^(-1/2 : ℝ) +
          (1/(x-2) - 0.012) * Real.log x := by unfold primeLabelLoss; ring
    _ ≤ 0.44*t⁻¹ + 0.36*(t^2)⁻¹ + (1/(a-2) - 0.012) * c := by
      apply add_le_add _ (hweight.trans hlog)
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [neg_div] using hquart
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [neg_div] using hhalf
    _ = _ := by ring
private theorem log_le_integer_of_upper {x : ℝ} (hx : 0 < x) (n : ℕ)
    (h : x ≤ (2.7 : ℝ)^n) : Real.log x ≤ n := by
  apply (Real.log_le_iff_le_exp hx).2
  calc
    _ ≤ _ := h
    _ ≤ (Real.exp 1)^n := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
private theorem integer_le_log_of_lower {x : ℝ} (hx : 0 < x) (n : ℕ)
    (h : (2.75 : ℝ)^n ≤ x) : (n:ℝ) ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le hx).2
  calc
    Real.exp n = (Real.exp 1)^n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (2.75 : ℝ)^n := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ _ := h
private def lossThousandths (p : ℕ) : ℕ :=
  if p < 23 then 0 else if p < 81 then 490 else if p < 256 then 192 else
    if p < 625 then 93 else if p < 1296 then 41 else if p < 2401 then 5 else 0
private theorem loss_le_thousandths (p : ℕ) (hp : 23 ≤ p) :
    max (primeLabelLoss p) 0 ≤ (lossThousandths p : ℝ) / 1000 := by
  have hp23 : (23 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  apply max_le
  · unfold lossThousandths
    rw [ite_eq_right (Nat.not_lt.mpr hp)]
    by_cases h81 : p < 81
    · rw [ite_eq_left h81]
      have hx : (p:ℝ) ≤ 81 := by exact_mod_cast h81.le
      have hlog := log_le_integer_of_upper hp0 5 (by norm_num; linarith)
      have h := loss_rectangle p 23 2 5 (by norm_num) hp23 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h81]
    have hp81 : (81 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h81
    by_cases h256 : p < 256
    · rw [ite_eq_left h256]
      have hx : (p:ℝ) ≤ 256 := by exact_mod_cast h256.le
      have hlog := log_le_integer_of_upper hp0 6 (by norm_num; linarith)
      have h := loss_rectangle p 81 3 6 (by norm_num) hp81 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h256]
    have hp256 : (256 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h256
    by_cases h625 : p < 625
    · rw [ite_eq_left h625]
      have hlog := integer_le_log_of_lower hp0 5 (by norm_num; linarith)
      have h := loss_rectangle p 256 4 5 (by norm_num) hp256 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonpos_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h625]
    have hp625 : (625 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h625
    by_cases h1296 : p < 1296
    · rw [ite_eq_left h1296]
      have hlog := integer_le_log_of_lower hp0 6 (by norm_num; linarith)
      have h := loss_rectangle p 625 5 6 (by norm_num) hp625 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonpos_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h1296]
    have hp1296 : (1296 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h1296
    by_cases h2401 : p < 2401
    · rw [ite_eq_left h2401]
      have hlog := integer_le_log_of_lower hp0 7 (by norm_num; linarith)
      have h := loss_rectangle p 1296 6 7 (by norm_num) hp1296 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonpos_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h2401]
    have hp2401 : (2401 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h2401
    have hlog := integer_le_log_of_lower hp0 7 (by norm_num; linarith)
    have h := loss_rectangle p 2401 7 7 (by norm_num) hp2401 (by norm_num) (by norm_num)
      (mul_le_mul_of_nonpos_left hlog (by norm_num))
    norm_num at h ⊢
    linarith
  · positivity
private def trialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
private def admissible (p : ℕ) : Bool :=
  trialDivisors.all fun d => p == d || p % d != 0
private theorem prime_admissible (p : ℕ) (hp : p.Prime) : admissible p = true := by
  unfold admissible
  apply List.all_eq_true.mpr
  intro d hd
  by_cases h : p = d
  · simp [h]
  · have hn : p % d ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h1 | h2
      · have hd2 : 2 ≤ d := by simp [trialDivisors] at hd; omega
        omega
      · exact h h2.symm
    simp [h, hn]
private def runningLoss (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => runningLoss start n +
      (if admissible (start+n) then lossThousandths (start+n) else 0)
private theorem runningLoss_sum (n : ℕ) :
    runningLoss 0 n =
      ∑ p ∈ Finset.range n, (if admissible p then lossThousandths p else 0) := by
  induction n with
  | zero => simp [runningLoss]
  | succ n ih =>
    simpa [runningLoss, Finset.sum_range_succ] using
      congrArg (fun t : ℕ => t + (if admissible n then lossThousandths n else 0)) ih
set_option maxRecDepth 18000 in
private theorem admissible_loss_numerator : runningLoss 0 2401 = 23255 := by
  decide +kernel
private theorem prime_loss_numerator :
    (∑ p ∈ (Finset.range 2401).filter Nat.Prime, lossThousandths p) ≤ 23255 := by
  calc
    _ ≤ ∑ p ∈ Finset.range 2401, (if admissible p then lossThousandths p else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p.Prime
      · simp [hp, prime_admissible p hp]
      · simp [hp]
    _ = runningLoss 0 2401 := (runningLoss_sum 2401).symm
    _ = _ := admissible_loss_numerator
theorem total_prime_label_loss (primes : Finset ℕ)
    (hs : ∀ p ∈ primes, p.Prime ∧ 23 ≤ p) :
    ∑ p ∈ primes, max (primeLabelLoss p) 0 ≤ 23.255 := by
  have hnum : ∑ p ∈ primes, lossThousandths p ≤ 23255 := by
    calc
      _ = ∑ p ∈ primes.filter (fun p => p < 2401), lossThousandths p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have hlarge : 2401 ≤ p := by simpa [hp] using hnot
        simp only [lossThousandths]
        split_ifs <;> omega
      _ ≤ ∑ p ∈ (Finset.range 2401).filter Nat.Prime, lossThousandths p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcut,(hs p hp').1⟩
        · intros; omega
      _ ≤ _ := prime_loss_numerator
  calc
    _ ≤ ∑ p ∈ primes, (lossThousandths p : ℝ) / 1000 :=
      Finset.sum_le_sum fun p hp => loss_le_thousandths p (hs p hp).2
    _ = (↑(∑ p ∈ primes, lossThousandths p) : ℝ) / 1000 := by
      rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ _ := by
      have hh : (↑(∑ p ∈ primes, lossThousandths p) : ℝ) ≤ 23255 := by exact_mod_cast hnum
      linarith
theorem label_from_prime_product (p J : ℝ) (hp : 2 < p) (hJ : 0 < J)
    (hprod : Real.log (Real.log p / J) ≤
      (0.44 * p ^ (-1/4 : ℝ) + 0.36 * p ^ (-1/2 : ℝ)) / Real.log p +
        0.0001 + 1/(p-2)) :
    0.9879 * Real.log p - max (primeLabelLoss p) 0 ≤ J := by
  have hlogp := Real.log_pos (show 1 < p by linarith)
  have hlogJ := Real.log_le_sub_one_of_pos (div_pos hJ hlogp)
  rw [Real.log_div hJ.ne' hlogp.ne'] at hlogJ
  rw [Real.log_div hlogp.ne' hJ.ne'] at hprod
  have h :
      1 - J / Real.log p ≤
      (0.44 * p ^ (-1/4 : ℝ) + 0.36 * p ^ (-1/2 : ℝ)) / Real.log p +
        0.0001 + 1/(p-2) := by linarith
  have hh := mul_le_mul_of_nonneg_right h hlogp.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hlogp.ne', add_mul, add_mul,
    div_mul_cancel₀ _ hlogp.ne'] at hh
  have hm : 0.44 * p ^ (-1/4 : ℝ) + 0.36 * p ^ (-1/2 : ℝ) +
      (1/(p-2))*Real.log p - 0.012*Real.log p ≤ max (primeLabelLoss p) 0 := by
    calc
      _ = primeLabelLoss p := by unfold primeLabelLoss; ring
      _ ≤ _ := le_max_left _ _
  linarith only [hh, hm]
theorem prime_product_endpoint_error (x : ℝ) (hx : 0 < x)
    (hlog : 409.4 ≤ Real.log x) :
    (0.48*x ^ (-1/4 : ℝ) + 0.36*x ^ (-1/2 : ℝ)) / Real.log x < 0.0001 := by
  have hx16 : (16:ℝ)^4 ≤ x := by
    by_contra! hh
    have hh' := Real.log_lt_log hx hh
    rw [Real.log_pow] at hh'
    have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    norm_num at hh' h16
    linarith
  have hh (e : ℝ) (he : e ≤ 0) : x ^ e ≤ (16:ℝ) ^ ((4:ℝ)*e) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 16),
      show (16:ℝ)^(4:ℝ) = (16:ℝ)^(4:ℕ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx16 he
  have hq := hh (-1/4) (by norm_num)
  have hs := hh (-1/2) (by norm_num)
  norm_num at hq hs
  apply (div_lt_iff₀ (by linarith : 0 < Real.log x)).2
  simp only [neg_div]
  linarith
theorem label_from_interval_product (p x product : ℝ) (hp : 2 < p) (hx : 0 < x)
    (hlog : 409.4 ≤ Real.log x) (hpos : 0 < product)
    (hinterval : Real.log product - Real.log (Real.log x / Real.log p) ≤
      (0.44*p ^ (-1/4 : ℝ) + 0.36*p ^ (-1/2 : ℝ)) / Real.log p +
      (0.48*x ^ (-1/4 : ℝ) + 0.36*x ^ (-1/2 : ℝ)) / Real.log x + 1/(p-2)) :
    0.9879 * Real.log p - max (primeLabelLoss p) 0 ≤ Real.log x / product := by
  have hxlog : 0 < Real.log x := by linarith
  have hplog : 0 < Real.log p := Real.log_pos (by linarith)
  apply label_from_prime_product p (Real.log x / product) hp (div_pos hxlog hpos)
  rw [Real.log_div hplog.ne' (div_ne_zero hxlog.ne' hpos.ne'),
    Real.log_div hxlog.ne' hpos.ne']
  rw [Real.log_div hxlog.ne' hplog.ne'] at hinterval
  linarith [prime_product_endpoint_error x hx hlog]
theorem prime_modulus_support (primes : Finset ℕ) (label : ℕ → ℝ) (level : ℝ)
    (hs : ∀ p ∈ primes, p.Prime ∧ 23 ≤ p)
    (hlabel : ∀ p ∈ primes, 0.9879 * Real.log p - max (primeLabelLoss p) 0 ≤ label p)
    (hretain : ∑ p ∈ primes, label p ≤ level) :
    ∑ p ∈ primes, Real.log p ≤ (level + 25) / 0.9879 :=
  large_modulus_support primes label (fun p => primeLabelLoss p) level hlabel
    ((total_prime_label_loss primes hs).trans (by norm_num)) hretain
theorem distinguished_prime_support (logLevel logPrime logModulus : ℝ)
    (hp : 0 ≤ logPrime)
    (h : logModulus ≤ (logLevel - logPrime + 25) / 0.9879 + 15.4) :
    logPrime + logModulus ≤ (logLevel + 25) / 0.9879 + 15.4 := by
  rw [divide_support_scale] at h ⊢
  linarith
theorem small_prime_support :
    Real.log (3 * 5 * 7 * 11 * 13 * 17 * 19) < 15.4 := by
  have hseries := Real.sum_le_exp_of_nonneg (x := (1.925 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hseries
  have hsmall : (6.852 : ℝ) ≤ Real.exp 1.925 := by linarith
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  calc
    (3 * 5 * 7 * 11 * 13 * 17 * 19 : ℝ) < 6.852 ^ 8 := by norm_num
    _ ≤ (Real.exp 1.925) ^ 8 := by gcongr
    _ = Real.exp 15.4 := by
      rw [← Real.exp_nat_mul]
      norm_num
private theorem log_4600_upper : Real.log 4600 < 8.44 := by
  have hseries := Real.sum_le_exp_of_nonneg (x := (2.11 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hseries
  have hsmall : (8.24 : ℝ) ≤ Real.exp 2.11 := by linarith
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4600)).2
  calc
    (4600 : ℝ) < 8.24 ^ 4 := by norm_num
    _ ≤ (Real.exp 2.11) ^ 4 := by gcongr
    _ = Real.exp 8.44 := by
      rw [← Real.exp_nat_mul]
      norm_num
theorem support_halfline (L : ℝ) (hL : 4600 ≤ L) :
    (0.4786 * L + 25) / 0.9879 + 15.4 < L / 2 - (7/2) * Real.log L - 1.2 ∧
    (0.474 * L + 25) / 0.9879 + 15.4 < L / 2 - 6 * Real.log L - 1.5 := by
  have hpos : 0 < L := by linarith
  have hlog := Real.log_le_sub_one_of_pos (x := L / 4600) (by positivity)
  rw [Real.log_div hpos.ne' (by norm_num)] at hlog
  constructor <;> rw [divide_support_scale] <;> linarith [log_4600_upper]
end ChenSections.UpperSupport
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def IntegratedPsiBound : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
def integerInterval (u v : ℝ) : Finset ℕ :=
  (Finset.range ⌈v⌉₊).filter (fun n : ℕ => u ≤ (n:ℝ))
def primeInterval (u v : ℝ) : Finset ℕ := (integerInterval u v).filter Nat.Prime
theorem mem_integerInterval {u v : ℝ} {n : ℕ} :
    n ∈ integerInterval u v ↔ u ≤ (n:ℝ) ∧ (n:ℝ) < v := by
  simp only [integerInterval, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, and_comm]
theorem mem_primeInterval {u v : ℝ} {n : ℕ} :
    n ∈ primeInterval u v ↔ n.Prime ∧ u ≤ (n:ℝ) ∧ (n:ℝ) < v := by
  simp only [primeInterval, Finset.mem_filter, mem_integerInterval]
  tauto
def harmonicErrorBudget (u v : ℝ) : ℝ :=
  (0.44*u^(-1/4:ℝ) + 0.36*u^(-1/2:ℝ)) / Real.log u +
  (0.48*v^(-1/4:ℝ) + 0.36*v^(-1/2:ℝ)) / Real.log v
end
end ChenSections.UpperSupportProof
end

section
open MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def tailCutoff (c B s : ℝ) : ℝ := min (max s c) B
theorem tailCutoff_mem (c B s : ℝ) (hcB : c ≤ B) : tailCutoff c B s ∈ Icc c B := by
  exact ⟨le_min (le_max_right _ _) hcB, min_le_right _ _⟩
theorem tailCutoff_monotone (c B : ℝ) : Monotone (tailCutoff c B) := by
  intro s t hst
  exact min_le_min (max_le_max hst le_rfl) le_rfl
theorem continuous_tailCutoff (c B : ℝ) : Continuous (tailCutoff c B) :=
  (continuous_id.max continuous_const).min continuous_const
noncomputable def continuousTail (c B : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in tailCutoff c B s..B, h t) / s
theorem continuousTail_eq_zero (c B : ℝ) (h : ℝ → ℝ) (s : ℝ) (hs : B ≤ s) :
    continuousTail c B h s = 0 := by
  have hm : B ≤ max s c := hs.trans (le_max_left _ _)
  simp [continuousTail, tailCutoff, min_eq_right hm]
theorem mul_continuousTail (c B : ℝ) (h : ℝ → ℝ) (s : ℝ) (hs : s ≠ 0) :
    s * continuousTail c B h s = ∫ t in tailCutoff c B s..B, h t := by
  unfold continuousTail
  field_simp
theorem continuousTail_nonneg (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hh : ∀ t ∈ Icc c B, 0 ≤ h t) (s : ℝ) (hs : 0 < s) :
    0 ≤ continuousTail c B h s := by
  apply div_nonneg _ hs.le
  apply intervalIntegral.integral_nonneg (tailCutoff_mem c B s hcB).2
  intro t ht
  exact hh t ⟨(tailCutoff_mem c B s hcB).1.trans ht.1, ht.2⟩
theorem continuousOn_continuousTail (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc c B)) : ContinuousOn (continuousTail c B h) (Ioi 0) := by
  have hi : IntegrableOn h (uIcc c B) := by
    rw [uIcc_of_le hcB]
    exact hh.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hcB] at hp
  have hcomp : ContinuousOn (fun s => ∫ t in tailCutoff c B s..B, h t) (Ioi 0) :=
    hp.comp (continuous_tailCutoff c B).continuousOn (fun s _ => tailCutoff_mem c B s hcB)
  exact hcomp.div continuousOn_id (fun s hs => ne_of_gt hs)
theorem antitoneOn_mul_continuousTail (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hhc : ContinuousOn h (Icc c B)) (hh : ∀ t ∈ Icc c B, 0 ≤ h t) :
    AntitoneOn (fun s => s * continuousTail c B h s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  rw [mul_continuousTail c B h s (ne_of_gt hs), mul_continuousTail c B h t (ne_of_gt ht)]
  have hsi := tailCutoff_mem c B s hcB
  have hti := tailCutoff_mem c B t hcB
  have hic : ContinuousOn h (Icc (tailCutoff c B s) B) :=
    hhc.mono (Icc_subset_Icc hsi.1 le_rfl)
  have hi : IntervalIntegrable h volume (tailCutoff c B s) B := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsi.2] using hic
  apply intervalIntegral.integral_mono_interval (tailCutoff_monotone c B hst) hti.2 le_rfl _ hi
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro x hx
  exact hh x ⟨hsi.1.trans hx.1.le, hx.2⟩
theorem antitoneOn_continuousTail (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hhc : ContinuousOn h (Icc c B)) (hh : ∀ t ∈ Icc c B, 0 ≤ h t) :
    AntitoneOn (continuousTail c B h) (Ioi 0) := by
  intro s hs t ht hst
  have hmul := antitoneOn_mul_continuousTail c B hcB h hhc hh hs ht hst
  have hn := continuousTail_nonneg c B hcB h hh s hs
  have hsn : 0 < s := hs
  nlinarith
end Chen.LinearSieve
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · 
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · 
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
theorem integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
theorem integral_log_mul_exp_neg_eq_neg_eulerMascheroni :
    (∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) = -Real.eulerMascheroniConstant := by
  rw [integral_log_mul_exp_neg_eq_deriv_Gamma, Real.eulerMascheroniConstant_eq_neg_deriv]
  ring
end Chen.LinearSieve
end

section
namespace TwinSections.BridgeAbel
open Real Finset MeasureTheory Set
open scoped Interval
noncomputable section
private theorem intervalIntegrable_unit_steps (g : ℝ → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hg : ∀ k ∈ Finset.Ico N₁ N₂, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    IntervalIntegrable g volume (N₁ : ℝ) (N₂ : ℝ) := by
  induction N₂, hN using Nat.le_induction with
  | base => exact IntervalIntegrable.refl
  | succ m hm ih =>
    have hprev : ∀ k ∈ Finset.Ico N₁ m, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      fun k hk => hg k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        by have := (Finset.mem_Ico.mp hk).2; omega⟩)
    exact (ih hprev).trans (hg m (Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩))
private theorem sum_integral_unit_steps (g : ℝ → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hg : ∀ k ∈ Finset.Ico N₁ N₂, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t) =
      ∫ t in (N₁ : ℝ)..(N₂ : ℝ), g t := by
  induction N₂, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hg_prev : ∀ k ∈ Finset.Ico N₁ m, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      fun k hk => hg k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        by have := (Finset.mem_Ico.mp hk).2; omega⟩)
    have hg_last : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      hg m (Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩)
    have hg_all := intervalIntegrable_unit_steps g hm hg_prev
    rw [Finset.sum_Ico_succ_top hm, ih hg_prev,
      intervalIntegral.integral_add_adjacent_intervals hg_all hg_last]
private theorem sum_Ioc_mul_abel (a : ℕ → ℝ) (f f' : ℝ → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hf_step : ∀ k ∈ Finset.Ico N₁ N₂,
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f' t = f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) :
    let A : ℕ → ℝ := fun n => ∑ j ∈ Finset.Icc 1 n, a j
    (∑ k ∈ Finset.Ioc N₁ N₂, a k * f (k : ℝ)) =
      A N₂ * f (N₂ : ℝ) - A N₁ * f (N₁ : ℝ) -
        ∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), A k * f' t := by
  intro A
  induction N₂, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hprev := ih (fun k hk => hf_step k (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1, by have := (Finset.mem_Ico.mp hk).2; omega⟩))
    have hlast := hf_step m (Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩)
    have hA_succ : A (m + 1) = A m + a (m + 1) := by
      dsimp [A]
      have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      ring
    rw [Finset.sum_Ioc_succ_top hm, hprev, Finset.sum_Ico_succ_top hm,
      intervalIntegral.integral_const_mul, hlast, hA_succ]
    ring
private theorem abs_integral_unit_le {k : ℕ} {h g : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (hg : IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (hle : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), |h t| ≤ g t) :
    |∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), h t| ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc |∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), h t|
      ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), |h t| :=
        intervalIntegral.abs_integral_le_integral_abs hk
    _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
        rw [intervalIntegral.integral_of_le hk, intervalIntegral.integral_of_le hk]
        apply MeasureTheory.integral_mono_ae
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk).mp hh.abs
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk).mp hg
        · have hae := MeasureTheory.Ioo_ae_eq_Ioc (μ := volume) (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
          have hmem : ∀ᵐ t ∂(volume.restrict (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ))),
              t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
            rw [← MeasureTheory.Measure.restrict_congr_set hae]
            exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
          filter_upwards [hmem] with t ht
          exact hle t ht
private theorem abel_error_bound (a : ℕ → ℝ) (M f f' g : ℝ → ℝ) (mainTerm : ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hf_int : ∀ k ∈ Finset.Ico N₁ N₂, IntervalIntegrable f' volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (hf_step : ∀ k ∈ Finset.Ico N₁ N₂,
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f' t = f ((k + 1 : ℕ) : ℝ) - f (k : ℝ))
    (hM_int : ∀ k ∈ Finset.Ico N₁ N₂,
      IntervalIntegrable (fun t => M t * f' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (hM_eq : (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), M t * f' t) =
      M (N₂ : ℝ) * f (N₂ : ℝ) - M (N₁ : ℝ) * f (N₁ : ℝ) - mainTerm)
    (hg_int : ∀ k ∈ Finset.Ico N₁ N₂, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (hle : ∀ k ∈ Finset.Ico N₁ N₂, ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      |((∑ j ∈ Finset.Icc 1 k, a j) - M t) * f' t| ≤ g t) :
    |(∑ k ∈ Finset.Ioc N₁ N₂, a k * f (k : ℝ)) - mainTerm| ≤
      |(∑ j ∈ Finset.Icc 1 N₂, a j) - M (N₂ : ℝ)| * |f (N₂ : ℝ)| +
      |(∑ j ∈ Finset.Icc 1 N₁, a j) - M (N₁ : ℝ)| * |f (N₁ : ℝ)| +
      ∫ t in (N₁ : ℝ)..(N₂ : ℝ), g t := by
  let A : ℕ → ℝ := fun n => ∑ j ∈ Finset.Icc 1 n, a j
  have h1 := sum_Ioc_mul_abel a f f' hN hf_step
  dsimp only at h1
  have hdiff_sum : (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t) =
      (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), A k * f' t) -
      (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), M t * f' t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hi1 : IntervalIntegrable (fun t => A k * f' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (hf_int k hk).const_mul (A k)
    have hi2 := hM_int k hk
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hident : (∑ k ∈ Finset.Ioc N₁ N₂, a k * f (k : ℝ)) - mainTerm =
      (A N₂ - M (N₂ : ℝ)) * f (N₂ : ℝ) - (A N₁ - M (N₁ : ℝ)) * f (N₁ : ℝ) -
        ∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t := by
    linarith [h1, hM_eq, hdiff_sum]
  have hsum_abs : |∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t| ≤
      ∫ t in (N₁ : ℝ)..(N₂ : ℝ), g t := by
    calc |∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t|
        ≤ ∑ k ∈ Finset.Ico N₁ N₂, |∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hint : IntervalIntegrable (fun t => (A k - M t) * f' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
            have := ((hf_int k hk).const_mul (A k)).sub (hM_int k hk)
            exact this.congr fun t _ => by ring
          exact abs_integral_unit_le hint (hg_int k hk) (hle k hk)
      _ = ∫ t in (N₁ : ℝ)..(N₂ : ℝ), g t := sum_integral_unit_steps g hN hg_int
  rw [hident]
  have htri1 : |(A N₂ - M (N₂ : ℝ)) * f (N₂ : ℝ) - (A N₁ - M (N₁ : ℝ)) * f (N₁ : ℝ) -
      ∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t| ≤
      |(A N₂ - M (N₂ : ℝ)) * f (N₂ : ℝ) - (A N₁ - M (N₁ : ℝ)) * f (N₁ : ℝ)| +
      |∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (A k - M t) * f' t| :=
    abs_sub _ _
  have htri2 : |(A N₂ - M (N₂ : ℝ)) * f (N₂ : ℝ) - (A N₁ - M (N₁ : ℝ)) * f (N₁ : ℝ)| ≤
      |(A N₂ - M (N₂ : ℝ)) * f (N₂ : ℝ)| + |(A N₁ - M (N₁ : ℝ)) * f (N₁ : ℝ)| :=
    abs_sub _ _
  rw [abs_mul, abs_mul] at htri2
  linarith
theorem integral_log_div_mul_sqrt {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, Real.log t / (t * Real.sqrt t)) =
      (2 * Real.log a + 4) / Real.sqrt a - (2 * Real.log b + 4) / Real.sqrt b := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => -(2 * Real.log s + 4) / Real.sqrt s) (Real.log t / (t * Real.sqrt t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsq0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hnum : HasDerivAt (fun s => -(2 * Real.log s + 4)) (-(2 * t⁻¹)) t := by
      have h1 := ((Real.hasDerivAt_log ht0.ne').const_mul 2).add_const 4
      exact h1.neg
    have hden : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa using Real.hasDerivAt_sqrt ht0.ne'
    have hq := hnum.div hden hsq0.ne'
    convert hq using 1
    field_simp [ht0.ne', hsq0.ne']
    rw [Real.sq_sqrt ht0.le]
    ring
  have hc : ContinuousOn (fun t => Real.log t / (t * Real.sqrt t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring
theorem log_div_sqrt_antitone {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    Real.log b / Real.sqrt b ≤ Real.log a / Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : Real.log (b / a) ≤ 2 * (Real.sqrt (b / a) - 1) := by
    have hsq : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb0 ha0)
    have h := Real.log_le_sub_one_of_pos hsq
    have hl : Real.log (Real.sqrt (b / a)) = Real.log (b / a) / 2 :=
      Real.log_sqrt (div_nonneg hb0.le ha0.le)
    linarith
  have hla2 : 2 ≤ Real.log a := by
    have h2 : Real.exp 2 ≤ 10 := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 2
        _ ≤ 10 := by norm_num
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 2) (h2.trans ha)
  have hdiv : Real.log b = Real.log a + Real.log (b / a) := by
    rw [Real.log_div hb0.ne' ha0.ne']; ring
  have hsq_div : Real.sqrt (b / a) = Real.sqrt b / Real.sqrt a := Real.sqrt_div hb0.le a
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hb0) (Real.sqrt_pos.mpr ha0)]
  rw [hsq_div] at h1
  have hmul : Real.sqrt a * Real.log (b / a) ≤ 2 * (Real.sqrt b - Real.sqrt a) := by
    have h := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg a)
    have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
    have heq : Real.sqrt a * (2 * (Real.sqrt b / Real.sqrt a - 1)) = 2 * (Real.sqrt b - Real.sqrt a) := by
      field_simp [hne]
    linarith
  have hsb : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have h2s : 2 * (Real.sqrt b - Real.sqrt a) ≤ Real.log a * (Real.sqrt b - Real.sqrt a) :=
    mul_le_mul_of_nonneg_right hla2 (sub_nonneg.mpr hsb)
  rw [hdiv]
  nlinarith [hmul, h2s]
private theorem floor_eq_of_Ioo {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    ⌊t⌋₊ = k := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1.le
  apply (Nat.floor_eq_iff ht0).mpr
  refine ⟨ht.1.le, ?_⟩
  simpa [Nat.cast_add, Nat.cast_one] using ht.2
private theorem log_log_shift {w : ℝ} {M : ℕ} (hM99 : (99 : ℝ) ≤ (M : ℝ))
    (hMw : (M : ℝ) < w) (hwM : w ≤ (M : ℝ) + 1) :
    0 ≤ Real.log (Real.log w) - Real.log (Real.log (M : ℝ)) ∧
    Real.log (Real.log w) - Real.log (Real.log (M : ℝ)) ≤ 1 / ((M : ℝ) * Real.log (M : ℝ)) := by
  have hM0 : 0 < (M : ℝ) := by linarith
  have hM1 : 1 < (M : ℝ) := by linarith
  have hlM : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hlw : Real.log (M : ℝ) ≤ Real.log w := Real.log_le_log hM0 hMw.le
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hlM hlw)
  · have h1 : Real.log w - Real.log (M : ℝ) ≤ 1 / (M : ℝ) := by
      rw [← Real.log_div (by linarith) hM0.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < w) hM0)
      have h2 : w / (M : ℝ) - 1 ≤ 1 / (M : ℝ) := by
        rw [div_sub_one hM0.ne', div_le_div_iff₀ hM0 hM0]
        nlinarith
      linarith
    rw [← Real.log_div (by linarith) hlM.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < Real.log w) hlM)
    have h2 : Real.log w / Real.log (M : ℝ) - 1 ≤ 1 / ((M : ℝ) * Real.log (M : ℝ)) := by
      rw [div_sub_one hlM.ne', div_le_div_iff₀ hlM (mul_pos hM0 hlM)]
      rw [le_div_iff₀ hM0] at h1
      nlinarith
    linarith
set_option maxHeartbeats 1600000 in
theorem weightedMangoldt_from_rh
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {u v : ℝ} (hu : 100 ≤ u) (huv : u ≤ v) :
    |(∑ n ∈ (Finset.range ⌈v⌉₊).filter (fun n : ℕ => u ≤ (n : ℝ)),
        ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)) -
      Real.log (Real.log v / Real.log u)| ≤
      (0.3 * Real.log u + 0.5) / Real.sqrt u := by
  let N₁ : ℕ := ⌈u⌉₊ - 1
  let N₂ : ℕ := ⌈v⌉₊ - 1
  have hu1 : 1 < u := by linarith
  have hv1 : 1 < v := by linarith
  have hN1_ge : 99 ≤ N₁ := by
    have : 100 ≤ ⌈u⌉₊ := by exact_mod_cast (show (100 : ℝ) ≤ ⌈u⌉₊ by linarith [Nat.le_ceil u])
    omega
  have hN1_le_N2 : N₁ ≤ N₂ := Nat.sub_le_sub_right (Nat.ceil_mono huv) 1
  have hN1_lt_u : (N₁ : ℝ) < u := by
    have h1 : 1 ≤ ⌈u⌉₊ := by omega
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ u by linarith)
    have hcast : (N₁ : ℝ) = (⌈u⌉₊ : ℝ) - 1 := by simp [N₁, Nat.cast_sub h1]
    linarith
  have hu_le_N1_add : u ≤ (N₁ : ℝ) + 1 := by
    have h1 : 1 ≤ ⌈u⌉₊ := by omega
    have hcast : (N₁ : ℝ) = (⌈u⌉₊ : ℝ) - 1 := by simp [N₁, Nat.cast_sub h1]
    linarith [Nat.le_ceil u]
  have hN2_lt_v : (N₂ : ℝ) < v := by
    have h1 : 1 ≤ ⌈v⌉₊ := by omega
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ v by linarith)
    have hcast : (N₂ : ℝ) = (⌈v⌉₊ : ℝ) - 1 := by simp [N₂, Nat.cast_sub h1]
    linarith
  have hv_le_N2_add : v ≤ (N₂ : ℝ) + 1 := by
    have h1 : 1 ≤ ⌈v⌉₊ := by omega
    have hcast : (N₂ : ℝ) = (⌈v⌉₊ : ℝ) - 1 := by simp [N₂, Nat.cast_sub h1]
    linarith [Nat.le_ceil v]
  have hN1_real : (99 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_ge
  have hN2_real : (99 : ℝ) ≤ (N₂ : ℝ) := hN1_real.trans (by exact_mod_cast hN1_le_N2)
  have hset : (Finset.range ⌈v⌉₊).filter (fun n : ℕ => u ≤ (n : ℝ)) = Finset.Ioc N₁ N₂ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    have hc1 : 1 ≤ ⌈u⌉₊ := by omega
    have hc2 : 1 ≤ ⌈v⌉₊ := by omega
    have hlt1 : N₁ < n ↔ ⌈u⌉₊ ≤ n := by omega
    have hle2 : n ≤ N₂ ↔ n < ⌈v⌉₊ := by omega
    rw [hlt1, hle2, Nat.ceil_le, and_comm]
  rw [hset]
  let f : ℝ → ℝ := fun t => 1 / (t * Real.log t)
  let f' : ℝ → ℝ := fun t => -(1 + 1 / Real.log t) / (t ^ 2 * Real.log t)
  have hf_deriv : ∀ t : ℝ, 1 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have h := (hasDerivAt_const t (1 : ℝ)).div
      ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)) (mul_ne_zero ht0 hl0)
    convert h using 1
    · rfl
    · simp only [f', Pi.mul_apply, id_eq]
      field_simp [ht0, hl0]
      ring
  have hf'_cont : ∀ k ∈ Finset.Ico N₁ N₂,
      ContinuousOn f' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Set.uIcc_of_le hk_le]
    intro t ht
    have hk99 : (99 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hN1_ge.trans (Finset.mem_Ico.mp hk).1)
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    exact ContinuousAt.continuousWithinAt (by unfold f'; fun_prop (disch := positivity))
  have hf_step : ∀ k ∈ Finset.Ico N₁ N₂,
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f' t = f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk99 : (99 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hN1_ge.trans (Finset.mem_Ico.mp hk).1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf_deriv t (by rw [Set.uIcc_of_le hk_le] at ht; linarith [ht.1]))
      (hf'_cont k hk).intervalIntegrable
  have hM_deriv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun s => 1 / Real.log s - Real.log (Real.log s)) (t * f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have h1 := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht0) hl0
    have h2 := (Real.hasDerivAt_log ht0).log hl0
    convert h1.sub h2 using 1
    simp only [f']
    field_simp [ht0, hl0]
    ring
  have hM_int : ∀ k ∈ Finset.Ico N₁ N₂,
      IntervalIntegrable (fun t => t * f' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    exact (continuousOn_id.mul (hf'_cont k hk)).intervalIntegrable
  have hM_eq : (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t * f' t) =
      (N₂ : ℝ) * f (N₂ : ℝ) - (N₁ : ℝ) * f (N₁ : ℝ) - Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) := by
    rw [sum_integral_unit_steps (fun t => t * f' t) hN1_le_N2 hM_int]
    have hle : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN1_le_N2
    have hcont : ContinuousOn (fun t => t * f' t) (Set.uIcc (N₁ : ℝ) (N₂ : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact ContinuousAt.continuousWithinAt (by unfold f'; fun_prop (disch := positivity))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hM_deriv t (by rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]))
      hcont.intervalIntegrable]
    have hN10 : (N₁ : ℝ) ≠ 0 := by linarith
    have hN20 : (N₂ : ℝ) ≠ 0 := by linarith
    have hl1 : Real.log (N₁ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hl2 : Real.log (N₂ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_div hl2 hl1]
    simp only [f]
    field_simp [hN10, hN20, hl1, hl2]
    ring
  let C : ℝ := (1 + 1 / Real.log (N₁ : ℝ)) / (8 * Real.pi)
  let g : ℝ → ℝ := fun t => C * (Real.log t / (t * Real.sqrt t))
  have hg_int : ∀ k ∈ Finset.Ico N₁ N₂, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk99 : (99 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hN1_ge.trans (Finset.mem_Ico.mp hk).1)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hk_le]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by unfold g; fun_prop (disch := positivity))
  have hle_g : ∀ k ∈ Finset.Ico N₁ N₂, ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      |((∑ j ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt j) - t) * f' t| ≤ g t := by
    intro k hk t ht
    have hk99 : (99 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hN1_ge.trans (Finset.mem_Ico.mp hk).1)
    have hN1_le_k : (N₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have ht73 : (73.2 : ℝ) ≤ t := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith [ht.1]
    have hfl : ⌊t⌋₊ = k := floor_eq_of_Ioo ht
    have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi hRH t ht73
    rw [hfl] at hpsi
    have hf'_neg : f' t ≤ 0 := by
      simp only [f']
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    rw [abs_mul, abs_of_nonpos hf'_neg]
    have hlog_mono : Real.log (N₁ : ℝ) ≤ Real.log t := Real.log_le_log (by linarith) (hN1_le_k.trans ht.1.le)
    have hinv_mono : 1 / Real.log t ≤ 1 / Real.log (N₁ : ℝ) :=
      one_div_le_one_div_of_le (Real.log_pos (by linarith)) hlog_mono
    have hfac : -f' t ≤ (1 + 1 / Real.log (N₁ : ℝ)) / (t ^ 2 * Real.log t) := by
      simp only [f']
      rw [neg_div, neg_neg]
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hsq0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    calc |(∑ j ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt j) - t| * (-f' t)
        ≤ (Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)) *
            ((1 + 1 / Real.log (N₁ : ℝ)) / (t ^ 2 * Real.log t)) :=
          mul_le_mul hpsi hfac (neg_nonneg.mpr hf'_neg) (by positivity)
      _ = g t := by
          simp only [g, C]
          field_simp [ht0.ne', hlt0, hsq0, Real.pi_ne_zero]
          nlinarith [hsq2]
  have hab := abel_error_bound ArithmeticFunction.vonMangoldt id f f' g
    (Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ))) hN1_le_N2
    (fun k hk => (hf'_cont k hk).intervalIntegrable) hf_step hM_int hM_eq hg_int hle_g
  have hsum_eq : (∑ k ∈ Finset.Ioc N₁ N₂, ArithmeticFunction.vonMangoldt k / ((k : ℝ) * Real.log k)) =
      ∑ k ∈ Finset.Ioc N₁ N₂, ArithmeticFunction.vonMangoldt k * f (k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => by simp only [f]; ring
  rw [hsum_eq]
  have hpsi_N1 := Conjectures.Goldbach.RhSchoenfeldPsi hRH (N₁ : ℝ) (by linarith)
  rw [Nat.floor_natCast] at hpsi_N1
  have hpsi_N2 := Conjectures.Goldbach.RhSchoenfeldPsi hRH (N₂ : ℝ) (by linarith)
  rw [Nat.floor_natCast] at hpsi_N2
  have hfN1 : |f (N₁ : ℝ)| = 1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) := by
    simp only [f]; exact abs_of_pos (by have := Real.log_pos (by linarith : (1 : ℝ) < N₁); positivity)
  have hfN2 : |f (N₂ : ℝ)| = 1 / ((N₂ : ℝ) * Real.log (N₂ : ℝ)) := by
    simp only [f]; exact abs_of_pos (by have := Real.log_pos (by linarith : (1 : ℝ) < N₂); positivity)
  have hterm1 : |(∑ j ∈ Finset.Icc 1 N₁, ArithmeticFunction.vonMangoldt j) - (N₁ : ℝ)| * |f (N₁ : ℝ)| ≤
      Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) := by
    rw [hfN1]
    have hnn1 : (0 : ℝ) ≤ 1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < N₁); positivity
    have h := mul_le_mul_of_nonneg_right hpsi_N1 hnn1
    have hsq2 : Real.sqrt (N₁ : ℝ) ^ 2 = (N₁ : ℝ) := Real.sq_sqrt (by linarith)
    have hl0 : Real.log (N₁ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hsq0 : Real.sqrt (N₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    refine h.trans_eq ?_
    field_simp [hl0, hsq0, (show (N₁ : ℝ) ≠ 0 by linarith), Real.pi_ne_zero]
    rw [hsq2]
  have hterm2 : |(∑ j ∈ Finset.Icc 1 N₂, ArithmeticFunction.vonMangoldt j) - (N₂ : ℝ)| * |f (N₂ : ℝ)| ≤
      Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) := by
    rw [hfN2]
    have hnn2 : (0 : ℝ) ≤ 1 / ((N₂ : ℝ) * Real.log (N₂ : ℝ)) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < N₂); positivity
    have h := mul_le_mul_of_nonneg_right hpsi_N2 hnn2
    have hsq2 : Real.sqrt (N₂ : ℝ) ^ 2 = (N₂ : ℝ) := Real.sq_sqrt (by linarith)
    have hl0 : Real.log (N₂ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hsq0 : Real.sqrt (N₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have heq : Real.sqrt (N₂ : ℝ) * (Real.log (N₂ : ℝ)) ^ 2 / (8 * Real.pi) * (1 / ((N₂ : ℝ) * Real.log (N₂ : ℝ))) =
        Real.log (N₂ : ℝ) / Real.sqrt (N₂ : ℝ) / (8 * Real.pi) := by
      field_simp [hl0, hsq0, (show (N₂ : ℝ) ≠ 0 by linarith), Real.pi_ne_zero]
      rw [hsq2]
    rw [heq] at h
    have hN12_real : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN1_le_N2
    have hanti := log_div_sqrt_antitone (by linarith : (10 : ℝ) ≤ (N₁ : ℝ)) hN12_real
    have hdiv := div_le_div_of_nonneg_right hanti (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
    refine (h.trans hdiv).trans_eq ?_
    ring
  have hint_g : (∫ t in (N₁ : ℝ)..(N₂ : ℝ), g t) ≤ C * ((2 * Real.log (N₁ : ℝ) + 4) / Real.sqrt (N₁ : ℝ)) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul,
      integral_log_div_mul_sqrt (by linarith) (by exact_mod_cast hN1_le_N2)]
    have hC0 : 0 ≤ C := by simp only [C]; have := Real.log_pos (by linarith : (1 : ℝ) < N₁); positivity
    have hnn : 0 ≤ (2 * Real.log (N₂ : ℝ) + 4) / Real.sqrt (N₂ : ℝ) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < N₂); positivity
    nlinarith
  have hs1 := log_log_shift hN1_real hN1_lt_u hu_le_N1_add
  have hs2 := log_log_shift hN2_real hN2_lt_v hv_le_N2_add
  have hlog_diff : |Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) - Real.log (Real.log v / Real.log u)| ≤
      1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) := by
    have hlN1 : Real.log (N₁ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlN2 : Real.log (N₂ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlu : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have hlv : Real.log v ≠ 0 := (Real.log_pos hv1).ne'
    rw [Real.log_div hlN2 hlN1, Real.log_div hlv hlu]
    have hmono : 1 / ((N₂ : ℝ) * Real.log (N₂ : ℝ)) ≤ 1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos (by linarith)))
      exact mul_le_mul (by exact_mod_cast hN1_le_N2)
        (Real.log_le_log (by linarith) (by exact_mod_cast hN1_le_N2))
        (Real.log_pos (by linarith)).le (by linarith)
    rw [abs_le]; constructor <;> linarith [hs1.1, hs1.2, hs2.1, hs2.2, hmono]
  have hpi24 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hlN1_ge4 : (4 : ℝ) ≤ Real.log (N₁ : ℝ) := by
    have he4 : Real.exp 4 ≤ 99 := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
        _ ≤ 99 := by norm_num
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (Real.exp_pos 4) (he4.trans hN1_real)
  have hC_le : C ≤ 0.06 := by
    simp only [C]
    have hinv : 1 / Real.log (N₁ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlN1_ge4
    calc (1 + 1 / Real.log (N₁ : ℝ)) / (8 * Real.pi)
        ≤ (1 + 1 / 4) / 24 := div_le_div₀ (by positivity) (by linarith) (by norm_num) hpi24
      _ ≤ 0.06 := by norm_num
  have hsq_ratio : Real.sqrt u ≤ 1.01 * Real.sqrt (N₁ : ℝ) := by
    have h : u ≤ (1.01 : ℝ) ^ 2 * (N₁ : ℝ) := by nlinarith [hu_le_N1_add, hN1_real]
    calc Real.sqrt u ≤ Real.sqrt ((1.01 : ℝ) ^ 2 * (N₁ : ℝ)) := Real.sqrt_le_sqrt h
      _ = 1.01 * Real.sqrt (N₁ : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlu_ge : Real.log (N₁ : ℝ) ≤ Real.log u := Real.log_le_log (by linarith) hN1_lt_u.le
  have hinv_N1 : 1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) ≤ 0.05 / Real.sqrt (N₁ : ℝ) := by
    have hsq_ge9 : (9 : ℝ) ≤ Real.sqrt (N₁ : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hsq2 : Real.sqrt (N₁ : ℝ) * Real.sqrt (N₁ : ℝ) = (N₁ : ℝ) := Real.mul_self_sqrt (by linarith)
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (Real.sqrt_pos.mpr (by linarith))]
    nlinarith
  have hcomb : 2 * (Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ))) +
      C * ((2 * Real.log (N₁ : ℝ) + 4) / Real.sqrt (N₁ : ℝ)) +
      1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) ≤ (0.3 * Real.log u + 0.5) / Real.sqrt u := by
    have hsqN1 : 0 < Real.sqrt (N₁ : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h1 : Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) ≤
        (0.042 * Real.log (N₁ : ℝ)) / Real.sqrt (N₁ : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsqN1]
      have hmul := mul_le_mul_of_nonneg_right hpi24 (mul_nonneg (by linarith : 0 ≤ Real.log (N₁ : ℝ)) hsqN1.le)
      nlinarith
    have h2 : C * ((2 * Real.log (N₁ : ℝ) + 4) / Real.sqrt (N₁ : ℝ)) ≤
        (0.06 * (2 * Real.log (N₁ : ℝ) + 4)) / Real.sqrt (N₁ : ℝ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by linarith)) hsqN1.le
    have h3 : (0.204 * Real.log (N₁ : ℝ) + 0.29) / Real.sqrt (N₁ : ℝ) ≤
        (0.3 * Real.log u + 0.5) / Real.sqrt u := by
      rw [div_le_div_iff₀ hsqN1 (Real.sqrt_pos.mpr (by linarith))]
      nlinarith [hsq_ratio, hlu_ge, hlN1_ge4, hsqN1]
    have hsum_num : 2 * ((0.042 * Real.log (N₁ : ℝ)) / Real.sqrt (N₁ : ℝ)) +
        (0.06 * (2 * Real.log (N₁ : ℝ) + 4)) / Real.sqrt (N₁ : ℝ) +
        0.05 / Real.sqrt (N₁ : ℝ) = (0.204 * Real.log (N₁ : ℝ) + 0.29) / Real.sqrt (N₁ : ℝ) := by
      ring
    linarith [h1, h2, hinv_N1, h3, hsum_num]
  have htri : |(∑ k ∈ Finset.Ioc N₁ N₂, ArithmeticFunction.vonMangoldt k * f (k : ℝ)) -
      Real.log (Real.log v / Real.log u)| ≤
      |(∑ k ∈ Finset.Ioc N₁ N₂, ArithmeticFunction.vonMangoldt k * f (k : ℝ)) -
        Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ))| +
      |Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) - Real.log (Real.log v / Real.log u)| := by
    have := abs_add_le
      ((∑ k ∈ Finset.Ioc N₁ N₂, ArithmeticFunction.vonMangoldt k * f (k : ℝ)) -
        Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)))
      (Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) - Real.log (Real.log v / Real.log u))
    simpa [sub_add_sub_cancel] using this
  simp only [id_eq] at hab
  linarith [htri, hab, hterm1, hterm2, hint_g, hlog_diff, hcomb]
set_option maxHeartbeats 1600000 in
theorem prime_harmonic_pi_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
    {p : ℕ} {x : ℝ} (hp : Real.exp 10 < (p : ℝ)) (hpx : (p : ℝ) < x) (hxlog : 409.4 ≤ Real.log x) :
    (∑ q ∈ ((Finset.range ⌈x⌉₊).filter (fun n : ℕ => (p : ℝ) ≤ (n : ℝ))).filter Nat.Prime,
        (1 : ℝ) / (q : ℝ)) -
      Real.log (Real.log x / Real.log (p : ℝ)) ≤ 0.011 := by
  have hexp10 : (22000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (22000 : ℝ) ≤ (2.71828 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hp_ge : 22000 ≤ p := by exact_mod_cast (show (22000 : ℝ) ≤ (p : ℝ) by linarith)
  let N₁ : ℕ := p - 1
  let N₂ : ℕ := ⌈x⌉₊ - 1
  have hN1_ge : 21999 ≤ N₁ := by omega
  have hN1_real : (21999 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_ge
  have hx_big : (10 : ℝ) ^ 30 ≤ x := by
    have h1 : (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100 := by norm_num
    have h2 : (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
    have h3 : (Real.exp 1) ^ 100 = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 100 ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
    have hx0 : 0 < x := by linarith
    rw [Real.exp_log hx0] at h4
    linarith
  have hN1_le_N2 : N₁ ≤ N₂ := by
    have hp_le_ceil : p ≤ ⌈x⌉₊ := Nat.le_ceil x |> fun h => by
      exact_mod_cast (show (p : ℝ) ≤ ⌈x⌉₊ by linarith)
    omega
  have hN2_real : (10 : ℝ) ^ 30 - 1 ≤ (N₂ : ℝ) := by
    have h1 : 1 ≤ ⌈x⌉₊ := by
      have : (2 : ℝ) ≤ ⌈x⌉₊ := by linarith [Nat.le_ceil x]
      exact_mod_cast (show (1 : ℝ) ≤ ⌈x⌉₊ by linarith)
    have hcast : (N₂ : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by simp [N₂, Nat.cast_sub h1]
    linarith [Nat.le_ceil x]
  have hN2_lt_x : (N₂ : ℝ) < x := by
    have h1 : 1 ≤ ⌈x⌉₊ := by omega
    have hcast : (N₂ : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by simp [N₂, Nat.cast_sub h1]
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)]
  have hx_le_N2_add : x ≤ (N₂ : ℝ) + 1 := by
    have h1 : 1 ≤ ⌈x⌉₊ := by omega
    have hcast : (N₂ : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by simp [N₂, Nat.cast_sub h1]
    linarith [Nat.le_ceil x]
  have hN1_lt_p : (N₁ : ℝ) < (p : ℝ) := by
    have hcast : (N₁ : ℝ) = (p : ℝ) - 1 := by simp [N₁, Nat.cast_sub (show 1 ≤ p by omega)]
    linarith
  have hp_le_N1_add : (p : ℝ) ≤ (N₁ : ℝ) + 1 := by
    have hcast : (N₁ : ℝ) = (p : ℝ) - 1 := by simp [N₁, Nat.cast_sub (show 1 ≤ p by omega)]
    linarith
  let a : ℕ → ℝ := fun k => if k.Prime then 1 else 0
  have hsum_eq : (∑ q ∈ ((Finset.range ⌈x⌉₊).filter (fun n : ℕ => (p : ℝ) ≤ (n : ℝ))).filter Nat.Prime,
        (1 : ℝ) / (q : ℝ)) = ∑ k ∈ Finset.Ioc N₁ N₂, a k * (1 / (k : ℝ)) := by
    have hset : ((Finset.range ⌈x⌉₊).filter (fun n : ℕ => (p : ℝ) ≤ (n : ℝ))).filter Nat.Prime =
        (Finset.Ioc N₁ N₂).filter Nat.Prime := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      have hc2 : 1 ≤ ⌈x⌉₊ := by omega
      have h1 : (p : ℝ) ≤ (n : ℝ) ↔ p ≤ n := Nat.cast_le
      rw [h1]; constructor <;> intro h <;> refine ⟨⟨by omega, by omega⟩, h.2⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by simp only [a]; split_ifs <;> ring
  rw [hsum_eq]
  have hA_eq : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, a j) =
      (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) := by
    intro n
    simp only [a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hj⟩, hjp⟩; exact ⟨by omega, hjp⟩
    · rintro ⟨hj, hjp⟩; exact ⟨⟨hjp.one_le, by omega⟩, hjp⟩
  let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  let M : ℝ → ℝ := fun t => (∫ s in (2 : ℝ)..t, 1 / Real.log s) + li2
  let f : ℝ → ℝ := fun t => 1 / t
  let f' : ℝ → ℝ := fun t => -1 / t ^ 2
  have hinvlog_cont : ∀ {b : ℝ}, 2 ≤ b → ContinuousOn (fun s => 1 / Real.log s) (Set.uIcc 2 b) := by
    intro b hb
    rw [Set.uIcc_of_le hb]
    intro s hs
    have hs1 : 1 < s := by linarith [hs.1]
    have hs0 : 0 < s := by linarith
    have hls : 0 < Real.log s := Real.log_pos hs1
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hM_deriv_pt : ∀ {t : ℝ}, 2 < t → HasDerivAt M (1 / Real.log t) t := by
    intro t ht
    have hint : IntervalIntegrable (fun s => 1 / Real.log s) volume 2 t :=
      (hinvlog_cont ht.le).intervalIntegrable
    have hcont : ContinuousAt (fun s => 1 / Real.log s) t := by
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      fun_prop (disch := positivity)
    have hsm : StronglyMeasurableAtFilter (fun s => 1 / Real.log s) (nhds t) volume :=
      (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
    have h1 := intervalIntegral.integral_hasDerivAt_right hint hsm hcont
    simpa [M] using h1.add_const li2
  have hf_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have h := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht.ne'
    convert h using 1
    · rfl
    · simp only [f', id_eq]; field_simp [ht.ne']; ring
  have hf'_cont : ∀ k ∈ Finset.Ico N₁ N₂,
      ContinuousOn f' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Set.uIcc_of_le hk_le]
    intro t ht
    have hk2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by have := (Finset.mem_Ico.mp hk).1; omega)
    have ht0 : 0 < t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by unfold f'; fun_prop (disch := positivity))
  have hf_step : ∀ k ∈ Finset.Ico N₁ N₂,
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f' t = f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by have := (Finset.mem_Ico.mp hk).1; omega)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf_deriv (by rw [Set.uIcc_of_le hk_le] at ht; linarith [ht.1]))
      (hf'_cont k hk).intervalIntegrable
  have hM_cont : ContinuousOn M (Set.uIcc (N₁ : ℝ) (N₂ : ℝ)) := by
    have hle : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN1_le_N2
    rw [Set.uIcc_of_le hle]
    intro t ht
    exact (hM_deriv_pt (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hM_int : ∀ k ∈ Finset.Ico N₁ N₂,
      IntervalIntegrable (fun t => M t * f' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hsub : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.uIcc (N₁ : ℝ) (N₂ : ℝ) := by
      rw [Set.uIcc_of_le hk_le, Set.uIcc_of_le (by exact_mod_cast hN1_le_N2)]
      exact Set.Icc_subset_Icc (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
        (by exact_mod_cast (show k + 1 ≤ N₂ by have := (Finset.mem_Ico.mp hk).2; omega))
    exact ((hM_cont.mono hsub).mul (hf'_cont k hk)).intervalIntegrable
  have hM_eq : (∑ k ∈ Finset.Ico N₁ N₂, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), M t * f' t) =
      M (N₂ : ℝ) * f (N₂ : ℝ) - M (N₁ : ℝ) * f (N₁ : ℝ) -
        Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) := by
    rw [sum_integral_unit_steps (fun t => M t * f' t) hN1_le_N2 hM_int]
    have hle : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN1_le_N2
    have hderiv : ∀ t ∈ Set.uIcc (N₁ : ℝ) (N₂ : ℝ),
        HasDerivAt (fun s => M s / s - Real.log (Real.log s)) (M t * f' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht2 : 2 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hl0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have h1 := (hM_deriv_pt ht2).div (hasDerivAt_id t) ht0
      have h2 := (Real.hasDerivAt_log ht0).log hl0
      convert h1.sub h2 using 1
      · ext s; simp [div_eq_mul_inv]
      · simp only [f', id_eq]; field_simp [ht0, hl0]; ring
    have hf'_all : ContinuousOn f' (Set.uIcc (N₁ : ℝ) (N₂ : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      exact ContinuousAt.continuousWithinAt (by unfold f'; fun_prop (disch := positivity))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hM_cont.mul hf'_all).intervalIntegrable]
    have hl1 : Real.log (N₁ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hl2 : Real.log (N₂ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_div hl2 hl1]
    simp only [f]; ring
  let g : ℝ → ℝ := fun t => (1 / (8 * Real.pi)) * (Real.log t / (t * Real.sqrt t))
  have hg_int : ∀ k ∈ Finset.Ico N₁ N₂, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by have := (Finset.mem_Ico.mp hk).1; omega)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hk_le]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by unfold g; fun_prop (disch := positivity))
  have hle_g : ∀ k ∈ Finset.Ico N₁ N₂, ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      |((∑ j ∈ Finset.Icc 1 k, a j) - M t) * f' t| ≤ g t := by
    intro k hk t ht
    have hk21 : (21999 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hN1_ge.trans (Finset.mem_Ico.mp hk).1)
    have ht0 : 0 < t := by linarith [ht.1]
    have hfl : ⌊t⌋₊ = k := floor_eq_of_Ioo ht
    have hpi := Conjectures.Goldbach.RhSchoenfeldPiAssembly hGRH t (by linarith [ht.1])
    rw [hfl] at hpi
    rw [hA_eq k]
    have hf'_abs : |f' t| = 1 / t ^ 2 := by
      simp only [f']; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    rw [abs_mul, hf'_abs]
    have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hsq0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    calc |(((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) - M t| * (1 / t ^ 2)
        ≤ (Real.sqrt t * Real.log t / (8 * Real.pi)) * (1 / t ^ 2) :=
          mul_le_mul_of_nonneg_right hpi (by positivity)
      _ = g t := by
          simp only [g]
          field_simp [ht0.ne', hsq0, Real.pi_ne_zero]
          rw [hsq2]; ring
  have hab := abel_error_bound a M f f' g
    (Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ))) hN1_le_N2
    (fun k hk => (hf'_cont k hk).intervalIntegrable) hf_step hM_int hM_eq hg_int hle_g
  have hpi_N1 := Conjectures.Goldbach.RhSchoenfeldPiAssembly hGRH (N₁ : ℝ) (by linarith)
  rw [Nat.floor_natCast] at hpi_N1
  have hpi_N2 := Conjectures.Goldbach.RhSchoenfeldPiAssembly hGRH (N₂ : ℝ) (by linarith)
  rw [Nat.floor_natCast] at hpi_N2
  have hterm1 : |(∑ j ∈ Finset.Icc 1 N₁, a j) - M (N₁ : ℝ)| * |f (N₁ : ℝ)| ≤
      Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) := by
    rw [hA_eq N₁]
    simp only [f, abs_of_pos (show (0 : ℝ) < 1 / (N₁ : ℝ) by positivity)]
    have h := mul_le_mul_of_nonneg_right hpi_N1 (show (0 : ℝ) ≤ 1 / (N₁ : ℝ) by positivity)
    have hsq2 : Real.sqrt (N₁ : ℝ) ^ 2 = (N₁ : ℝ) := Real.sq_sqrt (by linarith)
    have hsq0 : Real.sqrt (N₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    refine h.trans_eq ?_
    field_simp [hsq0, (show (N₁ : ℝ) ≠ 0 by linarith), Real.pi_ne_zero]
    rw [hsq2]; ring
  have hterm2 : |(∑ j ∈ Finset.Icc 1 N₂, a j) - M (N₂ : ℝ)| * |f (N₂ : ℝ)| ≤ 0.0001 := by
    rw [hA_eq N₂]
    simp only [f, abs_of_pos (show (0 : ℝ) < 1 / (N₂ : ℝ) by positivity)]
    have h := mul_le_mul_of_nonneg_right hpi_N2 (show (0 : ℝ) ≤ 1 / (N₂ : ℝ) by positivity)
    have hsq2 : Real.sqrt (N₂ : ℝ) ^ 2 = (N₂ : ℝ) := Real.sq_sqrt (by linarith)
    have hsq0 : Real.sqrt (N₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have heq : Real.sqrt (N₂ : ℝ) * Real.log (N₂ : ℝ) / (8 * Real.pi) * (1 / (N₂ : ℝ)) =
        Real.log (N₂ : ℝ) / Real.sqrt (N₂ : ℝ) / (8 * Real.pi) := by
      field_simp [hsq0, (show (N₂ : ℝ) ≠ 0 by linarith), Real.pi_ne_zero]
      rw [hsq2]; ring
    rw [heq] at h
    have hanti := log_div_sqrt_antitone (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 12) (by linarith : (10 : ℝ) ^ 12 ≤ (N₂ : ℝ))
    have hl12 : Real.log ((10 : ℝ) ^ 12) ≤ 30 := by
      have h10 : (10 : ℝ) ≤ Real.exp 2.5 := by
        have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5 : (100 : ℝ) ≤ Real.exp 5 := by
          calc (100 : ℝ) ≤ (2.71 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        have hsq : Real.exp 2.5 ^ 2 = Real.exp 5 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 2.5]
      have h := Real.log_le_log (by norm_num) h10
      rw [Real.log_exp] at h
      rw [Real.log_pow]; push_cast; linarith
    have hsq12 : Real.sqrt ((10 : ℝ) ^ 12) = (10 : ℝ) ^ 6 := by
      rw [show (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpi24 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    rw [hsq12] at hanti
    have h1 : Real.log (N₂ : ℝ) / Real.sqrt (N₂ : ℝ) ≤ 30 / (10 : ℝ) ^ 6 :=
      hanti.trans (div_le_div_of_nonneg_right hl12 (by norm_num))
    calc _ ≤ (Real.log (N₂ : ℝ) / Real.sqrt (N₂ : ℝ)) / (8 * Real.pi) := h
      _ ≤ (30 / (10 : ℝ) ^ 6) / 24 := div_le_div₀ (by positivity) h1 (by norm_num) hpi24
      _ ≤ 0.0001 := by norm_num
  have hint_g : (∫ t in (N₁ : ℝ)..(N₂ : ℝ), g t) ≤
      (2 * Real.log (N₁ : ℝ) + 4) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul,
      integral_log_div_mul_sqrt (by linarith) (by exact_mod_cast hN1_le_N2)]
    have hnn : 0 ≤ (2 * Real.log (N₂ : ℝ) + 4) / Real.sqrt (N₂ : ℝ) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < N₂); positivity
    have h1 : 1 / (8 * Real.pi) * ((2 * Real.log (N₁ : ℝ) + 4) / Real.sqrt (N₁ : ℝ) -
        (2 * Real.log (N₂ : ℝ) + 4) / Real.sqrt (N₂ : ℝ)) ≤
        1 / (8 * Real.pi) * ((2 * Real.log (N₁ : ℝ) + 4) / Real.sqrt (N₁ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h1.trans_eq (by ring)
  have hanti_N1 := log_div_sqrt_antitone (by norm_num : (10 : ℝ) ≤ 21999) hN1_real
  have hl_21999 : Real.log (21999 : ℝ) ≤ 10 := by
    calc Real.log (21999 : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) (by linarith)
      _ = 10 := Real.log_exp 10
  have hsq_21999 : (148 : ℝ) ≤ Real.sqrt 21999 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsq_N1 : (148 : ℝ) ≤ Real.sqrt (N₁ : ℝ) := hsq_21999.trans (Real.sqrt_le_sqrt hN1_real)
  have hlog_sq_N1 : Real.log (N₁ : ℝ) / Real.sqrt (N₁ : ℝ) ≤ 10 / 148 := by
    calc Real.log (N₁ : ℝ) / Real.sqrt (N₁ : ℝ)
        ≤ Real.log 21999 / Real.sqrt 21999 := hanti_N1
      _ ≤ 10 / 148 := div_le_div₀ (by norm_num) hl_21999 (by norm_num) hsq_21999
  have hpi24 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hmain_err : Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) +
      (2 * Real.log (N₁ : ℝ) + 4) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) ≤ 0.0098 := by
    have heq : Real.log (N₁ : ℝ) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) +
        (2 * Real.log (N₁ : ℝ) + 4) / (8 * Real.pi * Real.sqrt (N₁ : ℝ)) =
        (3 * (Real.log (N₁ : ℝ) / Real.sqrt (N₁ : ℝ)) + 4 / Real.sqrt (N₁ : ℝ)) / (8 * Real.pi) := by
      field_simp [(Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < N₁)).ne', Real.pi_ne_zero]; ring
    rw [heq]
    have h4 : 4 / Real.sqrt (N₁ : ℝ) ≤ 4 / 148 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_N1
    have hnum : 3 * (Real.log (N₁ : ℝ) / Real.sqrt (N₁ : ℝ)) + 4 / Real.sqrt (N₁ : ℝ) ≤ 34 / 148 := by
      linarith [hlog_sq_N1, h4]
    calc _ ≤ (34 / 148 : ℝ) / 24 := div_le_div₀ (by norm_num) hnum (by norm_num) hpi24
      _ ≤ 0.0098 := by norm_num
  have hs1 := log_log_shift (by linarith : (99 : ℝ) ≤ (N₁ : ℝ)) hN1_lt_p hp_le_N1_add
  have hs2 := log_log_shift (by linarith : (99 : ℝ) ≤ (N₂ : ℝ)) hN2_lt_x hx_le_N2_add
  have hlog_shift_ub : Real.log (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) -
      Real.log (Real.log x / Real.log (p : ℝ)) ≤ 0.0005 := by
    have hlN1 : Real.log (N₁ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlN2 : Real.log (N₂ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_div hlN2 hlN1, Real.log_div hlx hlp]
    have hlN1_ge1 : (1 : ℝ) ≤ Real.log (N₁ : ℝ) := by
      have : Real.exp 1 ≤ (N₁ : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have h1 : 1 / ((N₁ : ℝ) * Real.log (N₁ : ℝ)) ≤ 0.0005 := by
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      nlinarith
    linarith [hs1.1, hs1.2, hs2.1, hs2.2, h1]
  have hab_ub := (abs_le.mp hab).2
  linarith [hab_ub, hterm1, hterm2, hint_g, hmain_err, hlog_shift_ub]
end
end TwinSections.BridgeAbel
end

section
namespace ChenSections.UpperErrors
open scoped BigOperators
theorem reciprocal_square_step (b : ℝ) (hb : 0 < b) :
    1 / (b + 15)^2 ≤ 1 / (30*b) - 1 / (30*(b+30)) := by
  have h : 1 / (30*b) - 1 / (30*(b+30)) = 1 / (b*(b+30)) := by
    field_simp
    ring
  rw [h]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
theorem progression_tail (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (b + 30 * (j : ℝ) + 15)^2 ≤
      1 / (30*b) - 1 / (30*(b + 30*(k : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hs := reciprocal_square_step (b + 30*(k : ℝ)) (by positivity)
    have h : b + 30*((k : ℝ)+1) = b + 30*(k : ℝ) + 30 := by ring
    rw [h]
    linarith
theorem large_prime_residues {p : ℕ} (hp : Nat.Prime p) (h : 59 < p) :
    p % 30 ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ) := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have h5 : ¬ 5 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hm := Nat.mod_lt p (by decide : 0 < 30)
  interval_cases hres : p % 30 <;> omega
theorem eight_class_tail (k : ℕ) :
    ∑ r ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ),
      ∑ j ∈ Finset.range k, 1 / ((44+(r : ℝ)) + 30*(j : ℝ) + 15)^2 <
      0.00462 := by
  calc
    _ ≤ ∑ r ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ),
        1 / (30*(44+(r : ℝ))) := by
      apply Finset.sum_le_sum
      intro r _
      exact (progression_tail (44+(r : ℝ)) (by positivity) k).trans
        (sub_le_self _ (by positivity))
    _ < _ := by norm_num [Finset.sum_insert, Finset.sum_singleton]
theorem prime_square_tail (s : Finset ℕ) (K : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 59 < p ∧ p < K) :
    ∑ p ∈ s, 1 / ((p : ℝ)-1)^2 < 0.00462 := by
  let encode (p : ℕ) : ℕ × ℕ := (p % 30, p / 30 - 2)
  let residues : Finset ℕ := {1,7,11,13,17,19,23,29}
  let cost (i : ℕ × ℕ) : ℝ := 1 / ((44+(i.1 : ℝ)) + 30*(i.2 : ℝ) + 15)^2
  have decode (p : ℕ) (hp : 59 < p) :
      60 + (encode p).1 + 30*(encode p).2 = p := by
    simp only [encode]
    omega
  have majorize : ∑ p ∈ s, 1 / ((p : ℝ)-1)^2 ≤
      ∑ i ∈ residues ×ˢ Finset.range K, cost i := by
    apply Finset.sum_le_sum_of_injOn encode
    · intro p hp q hq he
      rw [← decode p (hs p hp).2.1, ← decode q (hs q hq).2.1, he]
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨p,hp,rfl⟩
      apply Finset.mem_product.mpr
      refine ⟨large_prime_residues (hs p hp).1 (hs p hp).2.1, Finset.mem_range.mpr ?_⟩
      change p/30 - 2 < K
      have := (hs p hp).2.2
      omega
    · intro p hp
      have h := congrArg (fun n : ℕ => (n : ℝ)) (decode p (hs p hp).2.1)
      push_cast at h
      have hc : ((44+((encode p).1 : ℝ)) + 30*((encode p).2 : ℝ) + 15) = (p : ℝ)-1 := by
        linarith
      simp only [cost, hc, le_refl]
    · intro i _ _
      dsimp [cost]
      positivity
  refine lt_of_le_of_lt majorize ?_
  rw [Finset.sum_product]
  exact eight_class_tail K
theorem first_sixteen_factors :
    (0.66234 : ℝ) <
      (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] : List ℕ).map
        (fun p => 1 - 1 / ((p : ℝ)-1)^2)).prod := by
  norm_num
theorem product_loss_bound {ι : Type*} (s : Finset ι) (loss : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ loss i) (hu : ∀ i ∈ s, loss i ≤ 1) :
    1 - ∑ i ∈ s, loss i ≤ ∏ i ∈ s, (1 - loss i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hlo := hl i (Finset.mem_insert_self i s)
    have hup := hu i (Finset.mem_insert_self i s)
    have hsum : 0 ≤ ∑ j ∈ s, loss j :=
      Finset.sum_nonneg (fun j hj => hl j (Finset.mem_insert_of_mem hj))
    have hind := ih (fun j hj => hl j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    exact le_trans (by nlinarith [mul_nonneg hlo hsum])
      (mul_le_mul_of_nonneg_left hind (sub_nonneg.mpr hup))
theorem singular_series_numerical_margin :
    (0.74 : ℝ) < 2 * 0.66234 * (1-0.00462) / 1.78108 := by norm_num
private def smallPrimes : Finset ℕ :=
  (Finset.range 60).filter (fun p => 2 < p ∧ Nat.Prime p)
private noncomputable def twinFactor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ)-1)^2
private lemma twinFactor_nonneg (p : ℕ) (hp : 2 < p) : 0 ≤ twinFactor p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  unfold twinFactor
  apply sub_nonneg.mpr
  apply (div_le_one (sq_pos_of_pos (by linarith))).2
  nlinarith [sq_nonneg ((p:ℝ)-2)]
private lemma through_fifty_nine :
    (0.66234 : ℝ) < ∏ p ∈ smallPrimes, twinFactor p := by
  have h : smallPrimes = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59} := by decide
  rw [h]
  norm_num [twinFactor, Finset.prod_insert, Finset.prod_singleton]
theorem odd_prime_partial_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    (0.66234 : ℝ)*(1-0.00462) ≤ ∏ p ∈ s, (1 - 1/((p:ℝ)-1)^2) := by
  let small := s.filter (fun p => p ≤ 59)
  let large := s.filter (fun p => 59 < p)
  have hunion : small ∪ large = s := by
    ext p
    by_cases hp : p ≤ 59
    · simp [small, large, hp, not_lt.mpr hp]
    · simp [small, large, hp, lt_of_not_ge hp]
  have hdisj : Disjoint small large := Finset.disjoint_left.mpr (by
    intro p hp hq
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hq).2)
  have hsmall : small ⊆ smallPrimes := by
    intro p hp
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hs p hmem).2, (hs p hmem).1⟩
  have hsmallprod : 0.66234 ≤ ∏ p ∈ small, twinFactor p :=
    through_fifty_nine.le.trans (Finset.prod_le_prod_of_subset_of_le_one₀ hsmall
      (fun p hp => twinFactor_nonneg p (Finset.mem_filter.mp hp).2.1)
      (fun p _ _ => sub_le_self _ (by positivity)))
  have hsum := prime_square_tail large (s.sup id + 1) (by
    intro p hp
    obtain ⟨hmem, hlo⟩ := Finset.mem_filter.mp hp
    exact ⟨(hs p hmem).1, hlo, Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)⟩)
  have hlargeprod : 1-0.00462 ≤ ∏ p ∈ large, twinFactor p := by
    refine le_trans (sub_le_sub_left hsum.le 1) (product_loss_bound _ _
      (fun _ _ => by positivity) ?_)
    exact fun p hp => sub_nonneg.mp (twinFactor_nonneg p (hs p (Finset.mem_filter.mp hp).1).2)
  change _ ≤ ∏ p ∈ s, twinFactor p
  rw [← hunion, Finset.prod_union hdisj]
  exact mul_le_mul hsmallprod hlargeprod (by norm_num) (by linarith)
theorem odd_prime_product_lower :
    (0.66234 : ℝ)*(1-0.00462) ≤
      ∏' p : Manuscript.OddPrime, (1-1/(((p.val:ℝ)-1)^2)) := by
  apply ge_of_tendsto Manuscript.oddPrime_product_converges.hasProd
  apply Filter.Eventually.of_forall
  intro s
  have hs := odd_prime_partial_product (s.image Subtype.val) (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property)
  rwa [Finset.prod_image (fun p _ q _ he => Subtype.ext he)] at hs
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem euler_constant_upper : Real.eulerMascheroniConstant < 0.5775 := by
  have hr : harmonic 2048 < (82021 / 10000 : ℚ) := by decide +kernel
  have hh := (Rat.cast_lt (K := ℝ)).2 hr
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh
  have hl : Real.log 2048 = 11*Real.log 2 := by
    rw [show (2048:ℝ) = 2^11 by norm_num, Real.log_pow]
    norm_num
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  simp only [Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, ite_false, Nat.cast_ofNat] at hg
  linarith [Real.log_two_gt_d9]
theorem exp_neg_euler_constant_lower : 0.56125 < Real.exp (-Real.eulerMascheroniConstant) := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.4225 : ℝ)) 7
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at he
  have hmono := Real.exp_le_exp.mpr (show 0.4225 ≤ 1-Real.eulerMascheroniConstant by
    linarith [euler_constant_upper])
  rw [sub_eq_add_neg, Real.exp_add] at hmono
  by_contra! hn
  have hp := mul_le_mul_of_nonneg_left hn (Real.exp_pos 1).le
  linarith [Real.exp_one_lt_d9]
theorem singularSeries_gt (N : ℕ) : 0.74 < Manuscript.singularSeries N := by
  have hf : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact (one_le_div (by linarith)).2 (by linarith)
  unfold Manuscript.singularSeries
  calc
    (0.74:ℝ) < 2*0.56125*(0.66234*(1-0.00462))*1 := by norm_num
    _ ≤ _ := by
      apply mul_le_mul _ hf (by norm_num) (mul_nonneg (by positivity) Manuscript.oddPrime_product_pos.le)
      apply mul_le_mul _ odd_prime_product_lower (by norm_num) (by positivity)
      linarith [exp_neg_euler_constant_lower]
noncomputable def qPlus (t : ℝ) : ℝ :=
  0.165 + 12.683/t + 254.980/t^2 + 2607.854/t^3 + 11605.056/t^4 +
    (1.314*t + 0.092*Real.log t + 60.883 + (8.250*Real.log t + 939.260)/t)
      / Real.exp (t/4)
theorem qPlus_envelope (t : ℝ) (ht : 400 ≤ t) :
    qPlus t ≤ 0.165 + 12.683/t + 254.980/t^2 + 2607.854/t^3
      + 11605.056/t^4 + 5184/t^2 := by
  have ht' : 0 < t := by linarith
  have hlog := Real.log_le_sub_one_of_pos ht'
  have hlast : (8.250*Real.log t + 939.260)/t ≤ 12 := by
    apply (div_le_iff₀ ht').2
    linarith
  have hnum : 1.314*t + 0.092*Real.log t + 60.883 + (8.250*Real.log t + 939.260)/t
      ≤ 3*t := by linarith
  have hpow : (t/12)^3 ≤ Real.exp (t/4) := by
    have h := Real.add_one_le_exp (t/12)
    have h' : t/12 ≤ Real.exp (t/12) := by linarith
    calc
      _ ≤ (Real.exp (t/12))^3 := by gcongr
      _ = Real.exp (t/4) := by
        rw [← Real.exp_nat_mul]
        norm_num
        ring_nf
  unfold qPlus
  apply add_le_add le_rfl
  calc
    _ ≤ (3*t) / Real.exp (t/4) := div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ ≤ (3*t) / (t/12)^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = 5184 / t^2 := by field_simp; ring
theorem qPlus_upper_range (t : ℝ) (ht : 4600 ≤ t) : qPlus t < 0.17 := by
  refine lt_of_le_of_lt (qPlus_envelope t (by linarith)) ?_
  calc
    _ ≤ (0.165 : ℝ) + 12.683/4600 + 254.980/4600^2 + 2607.854/4600^3
          + 11605.056/4600^4 + 5184/4600^2 := by gcongr
    _ < _ := by norm_num
theorem qPlus_switched_range (t : ℝ) (ht : 409.4 ≤ t) : qPlus t < 0.64 := by
  refine lt_of_le_of_lt (qPlus_envelope t (by linarith)) ?_
  calc
    _ ≤ (0.165 : ℝ) + 12.683/409.4 + 254.980/409.4^2 + 2607.854/409.4^3
          + 11605.056/409.4^4 + 5184/409.4^2 := by gcongr
    _ < _ := by norm_num
theorem progression_coefficient (t : ℝ) (ht : 4600 ≤ t) :
    qPlus t + 1 / (16*Real.pi) + 2 * Real.exp (-t/2) / Real.log 2 < 0.195 := by
  have hp : 1 / (16*Real.pi) ≤ 1/(16*3) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hl : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : 2301 ≤ Real.exp (t/2) := by linarith [Real.add_one_le_exp (t/2)]
  have hh : Real.exp (-t/2) ≤ (1:ℝ)/2301 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have ha : 2 * Real.exp (-t/2) / Real.log 2 ≤ 2*(1/2301)/0.5 := by
    gcongr
  linarith [qPlus_upper_range t ht]
theorem progression_budget (N L U : ℝ) (hN : 0 < N) (hL : 0 < L)
    (hU : 0.74 ≤ U) :
    (1 + 1/2) * (Real.sqrt N / (L^3 * Real.sqrt L)) *
        (0.195 * Real.sqrt N * L) / (U*N/L^2) ≤
      0.2925 / (0.74 * Real.sqrt L) := by
  have hU' : 0 < U := by linarith
  have hsL := Real.sqrt_pos.2 hL
  have h : (1 + 1/2) * (Real.sqrt N / (L^3 * Real.sqrt L)) *
        (0.195 * Real.sqrt N * L) / (U*N/L^2) = 0.2925 / (U * Real.sqrt L) := by
    field_simp [ne_of_gt hN, ne_of_gt hL, ne_of_gt hU', ne_of_gt hsL]
    ring_nf
    rw [Real.sq_sqrt hN.le]
  rw [h]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right hU hsL.le)
theorem dyadic_large_sieve_bound (X Y R : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : 0 < R) :
    Real.sqrt ((X+12*R^2)*(Y+12*R^2)*(X*Y)) / R ≤
      12*R*Real.sqrt (X*Y) + Real.sqrt 12*(Real.sqrt X+Real.sqrt Y)*Real.sqrt (X*Y)
        + X*Y/R := by
  have sqrtBound (u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt (u+12*R^2) ≤ Real.sqrt u + Real.sqrt 12*R := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12),
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg 12)) hR.le,
          congrArg (fun t : ℝ => t*R^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12))]
  have hxy : Real.sqrt X * Real.sqrt Y = Real.sqrt (X*Y) := (Real.sqrt_mul hX Y).symm
  rw [Real.sqrt_mul (by positivity : 0 ≤ (X+12*R^2)*(Y+12*R^2)),
      Real.sqrt_mul (by positivity : 0 ≤ X+12*R^2)]
  apply (div_le_iff₀ hR).2
  calc
    _ ≤ (Real.sqrt X + Real.sqrt 12*R)*(Real.sqrt Y + Real.sqrt 12*R)*Real.sqrt (X*Y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (sqrtBound X hX) (sqrtBound Y hY) (Real.sqrt_nonneg _)
          (by positivity)) (Real.sqrt_nonneg _)
    _ = (Real.sqrt X * Real.sqrt Y)*Real.sqrt (X*Y)
          + Real.sqrt 12*(Real.sqrt X+Real.sqrt Y)*Real.sqrt (X*Y)*R
          + (Real.sqrt 12)^2*R^2*Real.sqrt (X*Y) := by ring
    _ = _ := by
      rw [hxy, ← sq, Real.sq_sqrt (mul_nonneg hX hY),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
      field_simp
      ring
end ChenSections.UpperErrors
end

section
namespace TwinSections
open scoped BigOperators
noncomputable def twinCounted (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ 2 < p ∧
    Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2
def HasAtMostTwoPrimeFactors (n : ℕ) : Prop :=
  n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b
def TwinUpperProposition (L₀ : ℝ) : Prop :=
  ∀ x : ℝ, L₀ ≤ Real.log x →
    0.0059 * ChenSections.Manuscript.singularSeries 2 * x / (Real.log x)^2 <
      (twinCounted x).card
theorem mem_twinCounted {x : ℝ} {p : ℕ} :
    p ∈ twinCounted x ↔ p ≤ ⌊x⌋₊ ∧ p.Prime ∧ 2 < p ∧
      Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2 := by
  classical
  simp [twinCounted]
theorem prime_or_distinct_semiprime_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) :
    (p + 2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ p + 2 = q * r := by
  obtain ⟨_, _, _, hsq, hlen⟩ := mem_twinCounted.mp hp
  exact ChenSections.Manuscript.prime_or_distinct_semiprime (by omega) hsq hlen
theorem hasAtMostTwoPrimeFactors_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) :
    HasAtMostTwoPrimeFactors (p + 2) := by
  rcases prime_or_distinct_semiprime_of_mem hp with h | ⟨q, r, hq, hr, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, r, hq, hr, h⟩
theorem prime_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) : p.Prime :=
  (mem_twinCounted.mp hp).2.1
theorem le_of_mem {x : ℝ} {p : ℕ} (hp : p ∈ twinCounted x) (hx : 0 ≤ x) : (p : ℝ) ≤ x :=
  (Nat.cast_le.mpr (mem_twinCounted.mp hp).1).trans (Nat.floor_le hx)
end TwinSections
end

section
namespace ChenSections.SquarefreeCharacters
open DirichletCharacter
open ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section
def glue (m n : ℕ) : DirichletCharacter ℂ m × DirichletCharacter ℂ n →*
    DirichletCharacter ℂ (m*n) where
  toFun x := changeLevel (dvd_mul_right m n) x.1 * changeLevel (dvd_mul_left n m) x.2
  map_one' := by simp
  map_mul' x y := by simp [mul_mul_mul_comm]
private theorem leftConductorDvd {k : ℕ} [NeZero k] (χ ψ : DirichletCharacter ℂ k)
    (hc : χ.conductor.Coprime ψ.conductor) : χ.conductor ∣ (χ*ψ).conductor := by
  have hd := conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹
  simp only [mul_assoc, mul_inv_cancel, mul_one, conductor_inv] at hd
  apply hc.dvd_mul_right.mp
  exact hd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
theorem conductor_mul_of_coprime {k : ℕ} [NeZero k] (χ ψ : DirichletCharacter ℂ k)
    (hc : χ.conductor.Coprime ψ.conductor) :
    (χ*ψ).conductor = χ.conductor * ψ.conductor := by
  apply Nat.dvd_antisymm
  · rw [← hc.lcm_eq_mul]
    exact conductor_mul_dvd_lcm_conductor χ ψ
  · rw [← hc.lcm_eq_mul]
    exact Nat.lcm_dvd (leftConductorDvd χ ψ hc)
      (by simpa only [mul_comm ψ χ] using leftConductorDvd ψ χ hc.symm)
theorem conductor_glue {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    (glue m n (χ,ψ)).conductor = χ.conductor * ψ.conductor := by
  change (changeLevel _ χ * changeLevel _ ψ).conductor = _
  rw [conductor_mul_of_coprime, conductor_changeLevel, conductor_changeLevel]
  simp only [conductor_changeLevel]
  exact (hc.of_dvd_left χ.conductor_dvd_level).of_dvd_right ψ.conductor_dvd_level
theorem glue_isPrimitive_iff {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    (glue m n (χ,ψ)).IsPrimitive ↔ χ.IsPrimitive ∧ ψ.IsPrimitive := by
  simp only [isPrimitive_def, conductor_glue hc]
  constructor
  · intro he
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    have hχ := Nat.le_of_dvd hm χ.conductor_dvd_level
    have hψ := Nat.le_of_dvd hn ψ.conductor_dvd_level
    have heχ : χ.conductor = m := by
      by_contra h
      have hlt := (Nat.mul_le_mul_left χ.conductor hψ).trans_lt
        (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hχ h) hn)
      omega
    refine ⟨heχ, ?_⟩
    rw [heχ] at he
    exact Nat.eq_of_mul_eq_mul_left hm he
  · rintro ⟨h, h'⟩
    rw [h,h']
theorem glue_bijective {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    Function.Bijective (glue m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b hab
    have he : glue m n (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
    have hc' := conductor_glue hc (a*b⁻¹).1 (a*b⁻¹).2
    rw [show ((a*b⁻¹).1, (a*b⁻¹).2) = a*b⁻¹ from rfl, he, conductor_one] at hc'
    have hleft : (a*b⁻¹).1.conductor ∣ 1 := hc' ▸ dvd_mul_right _ _
    have hright : (a*b⁻¹).2.conductor ∣ 1 := hc' ▸ dvd_mul_left _ _
    apply mul_inv_eq_one.mp
    exact Prod.ext ((a*b⁻¹).1.eq_one_iff_conductor_eq_one.mpr (Nat.eq_one_of_dvd_one hleft))
      ((a*b⁻¹).2.eq_one_iff_conductor_eq_one.mpr (Nat.eq_one_of_dvd_one hright))
  · rw [Fintype.card_prod]
    simp only [← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_mul hc]
private theorem mem_primitiveFamily_iff {n : ℕ} (χ : DirichletCharacter ℂ n) :
    χ ∈ primitiveFamily n ↔ χ.IsPrimitive := by simp [primitiveFamily]
theorem primitiveFamily_image {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    ((primitiveFamily m) ×ˢ (primitiveFamily n)).image (glue m n) =
      primitiveFamily (m*n) := by
  classical
  ext χ
  constructor
  · rintro h
    obtain ⟨⟨ξ,η⟩, hξη, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, mem_primitiveFamily_iff] at hξη
    exact (mem_primitiveFamily_iff _).2 ((glue_isPrimitive_iff hc ξ η).2 hξη)
  · obtain ⟨⟨ξ,η⟩,rfl⟩ := (glue_bijective hc).surjective χ
    intro h
    have hξη := (glue_isPrimitive_iff hc ξ η).1 ((mem_primitiveFamily_iff _).1 h)
    exact Finset.mem_image.mpr ⟨(ξ,η), Finset.mem_product.mpr
      ⟨(mem_primitiveFamily_iff _).2 hξη.1,(mem_primitiveFamily_iff _).2 hξη.2⟩,rfl⟩
theorem glue_apply {m n : ℕ} (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (a : ℤ) (ha : IsCoprime a ((m*n : ℕ) : ℤ)) :
    glue m n (χ,ψ) (a : ZMod (m*n)) = χ (a : ZMod m) * ψ (a : ZMod n) := by
  change ((changeLevel (dvd_mul_right m n) χ * changeLevel (dvd_mul_left n m) ψ) :
    DirichletCharacter ℂ (m*n)) (a : ZMod (m*n)) = _
  rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' χ _ ha, changeLevel_eq_cast_of_dvd' ψ _ ha]
def primitiveInner (m : ℕ) (a b : ℤ) : ℂ :=
  (∑ χ ∈ primitiveFamily m, star (χ (a : ZMod m)) * χ (b : ZMod m)) / (m.totient : ℂ)
def familyInner {n : ℕ} (family : Finset (DirichletCharacter ℂ n)) (a b : ℤ) : ℂ :=
  (∑ χ ∈ family, star (χ (a : ZMod n)) * χ (b : ZMod n)) / (n.totient : ℂ)
theorem familyInner_glue {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (left : Finset (DirichletCharacter ℂ m)) (right : Finset (DirichletCharacter ℂ n)) (a b : ℤ)
    (ha : IsCoprime a ((m*n : ℕ) : ℤ)) (hb : IsCoprime b ((m*n : ℕ) : ℤ)) :
    familyInner ((left ×ˢ right).image (glue m n)) a b = familyInner left a b * familyInner right a b := by
  unfold familyInner
  rw [Finset.sum_image
    (fun _ _ _ _ h => (glue_bijective hc).injective h), Finset.sum_product]
  simp only [glue_apply _ _ a ha, glue_apply _ _ b hb, star_mul,
    Nat.totient_mul hc, Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  ring
theorem primitiveInner_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a b : ℤ)
    (ha : IsCoprime a ((m*n : ℕ) : ℤ)) (hb : IsCoprime b ((m*n : ℕ) : ℤ)) :
    primitiveInner (m*n) a b = primitiveInner m a b * primitiveInner n a b := by
  change familyInner (primitiveFamily _) _ _ = _
  rw [← primitiveFamily_image hc]
  exact familyInner_glue hc _ _ a b ha hb
private theorem primitiveInner_prime {p : ℕ} [hp : Fact p.Prime] (a b : ℤ)
    (ha : IsCoprime a (p : ℤ)) (hb : IsCoprime b (p : ℤ)) :
    primitiveInner p a b = (if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1) := by
  have hau : IsUnit (a : ZMod p) := (ZMod.unitOfIsCoprime a ha).isUnit
  have hbu : IsUnit (b : ZMod p) := (ZMod.unitOfIsCoprime b hb).isUnit
  unfold primitiveInner
  rw [Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_le, Nat.cast_one,
    primePrimitiveInner _ _ hau hbu]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
private theorem primitiveInner_one (a b : ℤ) : primitiveInner 1 a b = 1 := by
  have hf : primitiveFamily 1 = {1} := by
    ext χ
    rw [level_one χ]
    simp [mem_primitiveFamily_iff, isPrimitive_one_level_one]
  simp [primitiveInner, hf, Subsingleton.elim (a : ZMod 1) 1, Subsingleton.elim (b : ZMod 1) 1]
private theorem primitiveInner_prime_product (primes : Finset ℕ) (a b : ℤ) :
    (∀ p ∈ primes, p.Prime) →
    IsCoprime a ((∏ p ∈ primes, p : ℕ) : ℤ) →
    IsCoprime b ((∏ p ∈ primes, p : ℕ) : ℤ) →
    primitiveInner (∏ p ∈ primes, p) a b =
      ∏ p ∈ primes, ((if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1)) := by
  classical
  induction primes using Finset.induction_on with
  | empty => simp [primitiveInner_one]
  | @insert p primes hp ih =>
    intro hprime ha hb
    have hs : ∀ q ∈ primes, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    let : Fact p.Prime := ⟨hprime p (Finset.mem_insert_self _ _)⟩
    let : NeZero (∏ q ∈ primes, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero⟩
    have hc : p.Coprime (∏ q ∈ primes, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes Fact.out (hs q hq)).2 (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp] at ha hb
    rw [Finset.prod_insert hp, Finset.prod_insert hp, primitiveInner_mul hc a b ha hb]
    rw [Nat.cast_mul] at ha hb
    rw [primitiveInner_prime a b ha.of_mul_right_left hb.of_mul_right_left,
      ih hs ha.of_mul_right_right hb.of_mul_right_right]
theorem squarefreePrimitiveProjector {n : ℕ} (hn : Squarefree n) (a b : ℤ)
    (ha : IsCoprime a (n : ℤ)) (hb : IsCoprime b (n : ℤ)) :
    primitiveInner n a b =
      ∏ p ∈ n.primeFactors, ((if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1)) := by
  have prod := Nat.prod_primeFactors_of_squarefree hn
  have hp := primitiveInner_prime_product n.primeFactors a b
    (fun p h => Nat.prime_of_mem_primeFactors h)
  simpa only [prod] using hp (by simpa only [prod] using ha) (by simpa only [prod] using hb)
theorem allCharactersInner {n : ℕ} [NeZero n] (a b : ℤ) (ha : IsCoprime a (n : ℤ)) :
    familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) a b =
      if (n : ℤ) ∣ b-a then 1 else 0 := by
  have hau : IsUnit (a : ZMod n) := (ZMod.unitOfIsCoprime a ha).isUnit
  have hv (χ : DirichletCharacter ℂ n) : star (χ (a : ZMod n)) = χ (a : ZMod n)⁻¹ := by
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply_eq_inv']
    have hm : χ (a : ZMod n) * χ (a : ZMod n)⁻¹ = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ hau, map_one]
    have hne : χ (a : ZMod n) ≠ 0 := by intro hh; simp [hh] at hm
    calc
      _ = (χ (a : ZMod n))⁻¹ * (χ (a : ZMod n) * χ (a : ZMod n)⁻¹) := by rw [hm, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  unfold familyInner
  simp_rw [hv]
  rw [sum_char_inv_mul_char_eq ℂ hau]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hn : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))).ne'
  split_ifs <;> simp [hn]
theorem mixedSquarefreeProjector {v u : ℕ} [NeZero v] (hu : Squarefree u)
    (hvu : v.Coprime u) (a b : ℤ) (ha : IsCoprime a ((v*u : ℕ) : ℤ))
    (hb : IsCoprime b ((v*u : ℕ) : ℤ)) :
    familyInner (((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ primitiveFamily u).image
       (glue v u)) a b =
      (if (v : ℤ) ∣ b-a then 1 else 0) *
        ∏ p ∈ u.primeFactors, ((if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1)) := by
  let : NeZero u := ⟨hu.ne_zero⟩
  refine Eq.trans (congrArg (fun S => familyInner S a b) (by ext; simp))
    ((familyInner_glue hvu (Finset.univ : Finset (DirichletCharacter ℂ v)) (primitiveFamily u) a b ha hb).trans ?_)
  rw [Nat.cast_mul] at ha hb
  change familyInner Finset.univ a b * primitiveInner u a b = _
  rw [allCharactersInner a b ha.of_mul_right_left,
    squarefreePrimitiveProjector hu a b ha.of_mul_right_right hb.of_mul_right_right]
end
end ChenSections.SquarefreeCharacters
end

section
namespace ChenSections.SharedWindows
open Finset
noncomputable section
def localFactor (p a b : ℕ) : ℝ :=
  (if (p : ℤ) ∣ (b : ℤ) - a then (p : ℝ) - 2 else 1) / ((p : ℝ) - 1)
def density (u : ℕ) : ℝ := ∏ p ∈ u.primeFactors, ((p : ℝ)-2) / ((p : ℝ)-1)
def correction (u : ℕ) : ℝ := (∏ p ∈ u.primeFactors, (2 - 3/(p:ℝ))) / u.totient
def offDiagonal (window primes : Finset ℕ) (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ window, ∑ b ∈ window, if onCongruence m a b then
    (w a * w b) * ∏ p ∈ primes, localFactor p a b else 0
private theorem onCongruence_mul {p m a b : ℕ} (hc : m.Coprime p) :
    onCongruence (m*p) a b ↔ onCongruence m a b ∧ (p : ℤ) ∣ (b : ℤ) - a := by
  unfold onCongruence
  rw [Nat.cast_mul]
  constructor
  · rintro ⟨hab, hd⟩
    exact ⟨⟨hab, dvd_trans (dvd_mul_right _ _) hd⟩, dvd_trans (dvd_mul_left _ _) hd⟩
  · rintro ⟨⟨hab, h₁⟩, h₂⟩
    exact ⟨hab, (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd h₁ h₂⟩
private theorem offDiagonal_insert {window primes : Finset ℕ} {p m : ℕ} (w : ℕ → ℝ)
    (hp : p ∉ primes) (hc : m.Coprime p) :
    offDiagonal window (insert p primes) m w =
      (offDiagonal window primes m w + ((p:ℝ)-3)*offDiagonal window primes (m*p) w) /
        ((p:ℝ)-1) := by
  classical
  unfold offDiagonal
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.prod_insert hp]
  simp only [onCongruence_mul hc, localFactor]
  by_cases h : onCongruence m a b <;> by_cases hd : (p:ℤ) ∣ (b:ℤ)-a <;>
    simp [h, hd] <;> ring
theorem offDiagonal_le_product {window : Finset ℕ} (w : ℕ → ℝ) {B : ℝ}
    (hbase : ∀ m : ℕ, Odd m → offDiagonal window ∅ m w ≤ B/m)
    (primes : Finset ℕ) (m : ℕ) (hm : Odd m)
    (hp : ∀ p ∈ primes, p.Prime ∧ Odd p) (hc : ∀ p ∈ primes, m.Coprime p) :
    offDiagonal window primes m w ≤
      B / m * ∏ p ∈ primes, (2 - 3/(p:ℝ)) / ((p:ℝ)-1) := by
  classical
  induction primes using Finset.induction_on generalizing m with
  | empty => simpa using hbase m hm
  | @insert p s hps ih =>
    have hprime := (hp p (mem_insert_self _ _)).1
    have hodd := (hp p (mem_insert_self _ _)).2
    have hpn : 3 ≤ p := by
      obtain ⟨k,hk⟩ := hodd
      have := hprime.two_le
      omega
    have hp' : ∀ q ∈ s, q.Prime ∧ Odd q := fun q h => hp q (mem_insert_of_mem h)
    have hc' : ∀ q ∈ s, m.Coprime q := fun q h => hc q (mem_insert_of_mem h)
    have hcp := hc p (mem_insert_self _ _)
    have h₁ := ih m hm hp' hc'
    have h₂ := ih (m*p) (hm.mul hodd) hp' (fun q hq =>
      Nat.coprime_mul_iff_left.mpr ⟨hc' q hq,
        (Nat.coprime_primes hprime (hp' q hq).1).mpr fun he => hps (he ▸ hq)⟩)
    have hpos : (3:ℝ) ≤ p := by exact_mod_cast hpn
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hm0 : (m:ℝ) ≠ 0 := by
      obtain ⟨k,hk⟩ := hm
      exact_mod_cast (by omega : m ≠ 0)
    rw [offDiagonal_insert w hps hcp, Finset.prod_insert hps]
    apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by linarith))).trans_eq ?_
    push_cast
    field_simp [hp1]
    ring
private theorem totient_prime_product (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p:ℝ)-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hprime := hp p (mem_insert_self _ _)
    have hprime' : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hprime (hprime' q hq)).mpr fun he => hps (he ▸ hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hc,
      Nat.cast_mul, ih hprime', Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one]
theorem correction_product {u : ℕ} (hu : Squarefree u) :
    correction u = ∏ p ∈ u.primeFactors, (2-3/(p:ℝ))/((p:ℝ)-1) := by
  have h := totient_prime_product u.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hu] at h
  rw [correction, h, Finset.prod_div_distrib]
end
end ChenSections.SharedWindows
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators ComplexConjugate
theorem primitive_character_fourier {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (a : ZMod N) :
    additiveFourier χ a = (N : ℂ)⁻¹ * χ⁻¹ (-a) * gaussSum χ ZMod.stdAddChar := by
  rw [additiveFourier_apply]
  have heq : (∑ x : ZMod N, χ x * ZMod.stdAddChar (-(x * a))) =
      gaussSum χ ((ZMod.stdAddChar (N := N)).mulShift (-a)) := by
    simp only [gaussSum, AddChar.mulShift_apply]
    congr 1
    funext x
    rw [neg_mul, mul_comm a x]
  rw [heq, gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (-a)]
  ring
theorem primitive_gauss_norm_sq {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar (N := N))‖ ^ 2 = (N : ℝ) := by
  let E : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hE : 0 < E := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset (ZMod N)))
      (f := fun a => ‖χ a‖ ^ 2) (fun a _ => sq_nonneg ‖χ a‖) (Finset.mem_univ (1 : ZMod N))
    have h1 : (1 : ℝ) ≤ E := by simpa [E] using hh
    linarith
  have hinv : (∑ a : ZMod N, ‖χ⁻¹ (-a)‖ ^ 2) = E := by
    simp_rw [← MulChar.star_apply', norm_star]
    exact (Equiv.neg (ZMod N)).bijective.sum_comp (fun a => ‖χ a‖ ^ 2)
  have hfourier : (∑ a : ZMod N, ‖additiveFourier χ a‖ ^ 2) =
      (N : ℝ)⁻¹ ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 * E := by
    rw [← hinv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [primitive_character_fourier χ hχ a]
    simp only [Complex.norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    ring
  have heq := additiveFourier_energy χ
  rw [hfourier] at heq
  change E = (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 * E) at heq
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply mul_right_cancel₀ hE.ne'
  field_simp [hN] at heq
  nlinarith
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
noncomputable def cosecantRowWeight (t : ℝ) : ℝ :=
  1 / Real.sin (Real.pi * t) ^ 2 +
    2 * |Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2|
 theorem cosecantRowWeight_eq (x y : ℝ) :
    cosecantKernel x y ^ 2 + 2 * |cosecantKernel x y * cotangentKernel x y| =
      cosecantRowWeight (x - y) := by
  unfold cosecantKernel cotangentKernel cosecantRowWeight
  congr 1
  · ring
  · congr 2
    ring
 theorem cosecantRowWeight_shift (t : ℝ) (m : ℤ) :
    cosecantRowWeight (t - m) = cosecantRowWeight t := by
  have he : Real.pi * (t - m) = Real.pi * t - (m : ℝ) * Real.pi := by ring
  have hs : |Real.sin (Real.pi * (t - m))| = |Real.sin (Real.pi * t)| := by
    rw [he, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  have hc : |Real.cos (Real.pi * (t - m))| = |Real.cos (Real.pi * t)| := by
    rw [he, Real.cos_sub_int_mul_pi, abs_mul]
    simp
  have hs2 := congrArg (fun x : ℝ => x ^ 2) hs
  simp only [sq_abs] at hs2
  unfold cosecantRowWeight
  rw [hs2, abs_div, abs_div, hc]
 theorem cosecantRowWeight_abs (t : ℝ) : cosecantRowWeight |t| = cosecantRowWeight t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    simp [cosecantRowWeight, Real.sin_neg, Real.cos_neg]
 theorem cosecantRowWeight_bound (t d : ℝ) (m : ℤ)
    (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (he : |t - m| = d) :
    cosecantRowWeight t ≤ 3 / (Real.pi ^ 2 * d ^ 2) := by
  rw [← cosecantRowWeight_shift t m, ← cosecantRowWeight_abs, he]
  have hp : 0 < Real.pi * d := mul_pos Real.pi_pos hd
  have hh : Real.pi * d ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hb := sine_cosecant_majorant hp hh
  simpa only [cosecantRowWeight, mul_pow] using hb
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
noncomputable def sieveHalfPhase (t : ℝ) : ℂ :=
  Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)
@[simp] theorem sieveHalfPhase_zero : sieveHalfPhase 0 = 1 := by simp [sieveHalfPhase]
 theorem sieveHalfPhase_add (s t : ℝ) :
    sieveHalfPhase (s + t) = sieveHalfPhase s * sieveHalfPhase t := by
  simp only [sieveHalfPhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
@[simp] theorem sieveHalfPhase_norm (t : ℝ) : ‖sieveHalfPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
 theorem sieveHalfPhase_sine (t : ℝ) :
    (2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ) =
      sieveHalfPhase t - sieveHalfPhase (-t) := by
  unfold sieveHalfPhase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring
 theorem sieveHalfPhase_two_step (s t : ℝ) :
    ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) * sieveHalfPhase s =
      sieveHalfPhase (s + t) - sieveHalfPhase (s - t) := by
  rw [sieveHalfPhase_sine, sieveHalfPhase_add, sub_eq_add_neg s t, sieveHalfPhase_add]
  ring
 theorem sieve_geometric_kernel_mul (M : ℕ) (J t : ℝ) :
    ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) *
      (∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * t)) =
        sieveHalfPhase ((2 * (J + M) - 1) * t) - sieveHalfPhase ((2 * J - 1) * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hs := sieveHalfPhase_two_step (2 * (J + M) * t) t
    rw [show 2 * (J + (M : ℝ)) * t + t = (2 * (J + (M + 1 : ℕ)) - 1) * t by
      push_cast; ring,
      show 2 * (J + (M : ℝ)) * t - t = (2 * (J + M) - 1) * t by ring] at hs
    rw [hs]
    ring
 theorem sieve_geometric_kernel (M : ℕ) (J t : ℝ)
    (ht : Real.sin (Real.pi * t) ≠ 0) :
    (∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * t)) =
      ((sieveHalfPhase ((2 * (J + M) - 1) * t) - sieveHalfPhase ((2 * J - 1) * t)) /
        ((2 : ℂ) * Complex.I)) * (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
  have hs := sieve_geometric_kernel_mul M J t
  have htC : (Real.sin (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hfactor : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply (mul_left_cancel₀ (mul_ne_zero hfactor htC))
  rw [hs, div_eq_mul_inv]
  symm
  calc
    _ = (((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)⁻¹) *
        ((Real.sin (Real.pi * t) : ℂ) * (Real.sin (Real.pi * t) : ℂ)⁻¹) *
          (sieveHalfPhase ((2 * (J + M) - 1) * t) - sieveHalfPhase ((2 * J - 1) * t)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hfactor, mul_inv_cancel₀ htC]; ring
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def imaginaryKernelMatrix (h : ι → ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of (fun s t => Complex.I * (h s t : ℂ))
omit [Fintype ι] [DecidableEq ι] in
 theorem imaginaryKernelMatrix_hermitian (h : ι → ι → ℝ)
    (hskew : ∀ s t, h s t = -h t s) : (imaginaryKernelMatrix h).IsHermitian := by
  ext s t
  simp only [imaginaryKernelMatrix, conjTranspose_apply, Matrix.of_apply, map_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  rw [hskew t s]
  push_cast
  ring
 theorem imaginaryKernelMatrix_square_entry (h k : ι → ι → ℝ)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (hskew : ∀ i j, h i j = -h j i) (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) (s t : ι) :
    (imaginaryKernelMatrix h * imaginaryKernelMatrix h) s t =
      (if s = t then ((∑ r, h r s ^ 2 : ℝ) : ℂ) else 0) +
        (h s t : ℂ) * ((∑ r, k r s : ℝ) - ∑ r, k r t) +
          2 * (h s t : ℂ) * (k s t : ℂ) := by
  have he (r : ι) : imaginaryKernelMatrix h s r * imaginaryKernelMatrix h r t =
      ((h r s * h r t : ℝ) : ℂ) := by
    dsimp [imaginaryKernelMatrix]
    rw [hskew s r]
    push_cast
    calc
      _ = -(Complex.I * Complex.I) * ((h r s : ℂ) * (h r t : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [Matrix.mul_apply]
  simp_rw [he]
  rw [← Complex.ofReal_sum, skew_kernel_square_entry h k hdiag kdiag kskew htriple]
  push_cast
  by_cases hst : s = t <;> simp [hst]
 theorem imaginaryKernelMatrix_square (h k : ι → ι → ℝ)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (hskew : ∀ i j, h i j = -h j i) (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) :
    let A : Matrix ι ι ℂ := imaginaryKernelMatrix h
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun s => ((∑ r, k r s : ℝ) : ℂ))
    A * A = Matrix.diagonal (fun s => ((∑ r, h r s ^ 2 : ℝ) : ℂ)) -
      (Complex.I • (D * A - A * D) : Matrix ι ι ℂ) +
        (2 : ℂ) • Matrix.of (fun s t => ((h s t * k s t : ℝ) : ℂ)) := by
  dsimp only
  ext s t
  rw [imaginaryKernelMatrix_square_entry h k hdiag kdiag hskew kskew htriple]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    imaginaryKernelMatrix, Matrix.of_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul,
    ]
  ring_nf
  simp only [Complex.I_sq]
  ring
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
 theorem hermitian_norm_bound {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (B : ℝ) (hB : 0 ≤ B) (heig : ∀ i, |hA.eigenvalues i| ≤ B) : ‖A‖ ≤ B := by
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs] using heig i
 theorem matrix_quadratic_norm_bound (A : Matrix ι ι ℂ) (B : ℝ)
    (hB : ‖A‖ ≤ B) (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ B * ∑ i, ‖u i‖ ^ 2 := by
  let v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let w : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (A *ᵥ u)
  have hinner : inner ℂ v w = star u ⬝ᵥ (A *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hv : ‖v‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  have hw : ‖w‖ ≤ B * ‖v‖ := (Matrix.l2_opNorm_mulVec A v).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  rw [← hinner]
  calc
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (B * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg v)
    _ = B * ∑ i, ‖u i‖ ^ 2 := by rw [← hv]; ring
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
 theorem positive_set_inverse_squares (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  classical
  let e := S.orderEmbOfFin rfl
  have he (i : Fin S.card) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  have hg (i j : Fin S.card) (hij : i < j) : δ ≤ e j - e i := by
    have hij' : e i < e j := e.strictMono hij
    have hh := hsep (e j) (he j) (e i) (he i) (ne_of_gt hij')
    rwa [abs_of_pos (sub_pos.mpr hij')] at hh
  have hh := ordered_separated_inverse_squares (fun i => e i) δ hδ
    (fun i => hfirst _ (he i)) hg
  have hs : (∑ x ∈ S, 1 / x ^ 2) = ∑ i : Fin S.card, 1 / (e i) ^ 2 := by
    conv_lhs => rw [← S.image_orderEmbOfFin_univ rfl]
    rw [Finset.sum_image]
    exact fun i _ j _ hij => e.injective hij
  rwa [hs]
 theorem separated_set_inverse_squares (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ |x|)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  let P := S.filter (fun x => 0 < x)
  let N := S.filter (fun x => ¬0 < x)
  let R := N.image (fun x => -x)
  have hP := positive_set_inverse_squares P δ hδ
    (fun x hx => by
      have h := Finset.mem_filter.mp hx
      simpa only [abs_of_pos h.2] using hfirst x h.1)
    (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
  have hRfirst (x : ℝ) (hx : x ∈ R) : δ ≤ x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := Finset.mem_filter.mp hy
    simpa only [abs_of_nonpos (le_of_not_gt hy'.2)] using hfirst y hy'.1
  have hRsep (x : ℝ) (hx : x ∈ R) (y : ℝ) (hy : y ∈ R) (hxy : x ≠ y) : δ ≤ |x - y| := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (fun hab => hxy (congrArg Neg.neg hab))
    simpa only [neg_sub_neg, abs_sub_comm] using hh
  have hR := positive_set_inverse_squares R δ hδ hRfirst hRsep
  have hsum : (∑ x ∈ P, 1 / x ^ 2) + (∑ x ∈ N, 1 / x ^ 2) = ∑ x ∈ S, 1 / x ^ 2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have he : (∑ x ∈ R, 1 / x ^ 2) = ∑ x ∈ N, 1 / x ^ 2 := by
    rw [Finset.sum_image]
    · simp
    · exact fun _ _ _ _ hab => neg_injective hab
  rw [he] at hR
  rw [← hsum]
  have hid : Real.pi ^ 2 / (3 * δ ^ 2) = 2 * (Real.pi ^ 2 / (6 * δ ^ 2)) := by ring
  rw [hid]
  linarith
end Ostmann
end OAI
end

section
namespace ChenSections.UpperLabels
noncomputable section
open MeasureTheory
open scoped ENNReal
def endpoint (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => endpoint g i * (1 - g i)
def window (g : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioc (endpoint g (i + 1)) (endpoint g i)
theorem endpoint_pos (g : ℕ → ℝ) (hg : ∀ i, g i < 1) (i : ℕ) : 0 < endpoint g i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos ih (sub_pos.mpr (hg i))
theorem endpoint_antitone (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1) :
    Antitone (endpoint g) := by
  apply antitone_nat_of_succ_le
  intro i
  change endpoint g i * (1 - g i) ≤ endpoint g i
  nlinarith [mul_pos (endpoint_pos g hg' i) (hg i)]
theorem uniqueWindow (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    {i j : ℕ} {t : ℝ} (hi : t ∈ window g i) (hj : t ∈ window g j) : i = j := by
  have hanti := endpoint_antitone g hg hg'
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt.mpr (hj.2.trans (hanti h))) hi.1)
  · exact h
  · exact False.elim ((not_lt.mpr (hi.2.trans (hanti h))) hj.1)
def density (g : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((endpoint g (i + 1) / g i) / t ^ 2)
def labelMeasure (g : ℕ → ℝ) (i : ℕ) : Measure ℝ :=
  (volume.restrict (window g i)).withDensity (density g i)
theorem labelMeasure_univ (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (i : ℕ) : labelMeasure g i Set.univ = 1 := by
  have hp := endpoint_pos g hg' (i + 1)
  have hgi := hg i
  have hstep := endpoint_antitone g hg hg' (Nat.le_succ i)
  have hquot : endpoint g (i + 1) / (1 - g i) = endpoint g i := by
    change endpoint g i * (1 - g i) / (1 - g i) = endpoint g i
    field_simp [(sub_pos.mpr (hg' i)).ne']
  have hmass := UpperMass.primeLabelDensityIntegral hp hgi (hg' i)
  rw [hquot, intervalIntegral.integral_of_le hstep] at hmass
  have hc : ContinuousOn (fun t : ℝ => (endpoint g (i + 1) / g i) / t ^ 2)
      (Set.Icc (endpoint g (i + 1)) (endpoint g i)) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero 2 (hp.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => (endpoint g (i + 1) / g i) / t ^ 2)
      (window g i) volume := hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (window g i)]
      (fun t : ℝ => (endpoint g (i + 1) / g i) / t ^ 2) := by
    apply ae_of_all
    intro t
    exact div_nonneg (div_nonneg hp.le hgi.le) (sq_nonneg t)
  unfold labelMeasure density
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  suffices h : ∫ t in window g i, endpoint g (i + 1) / g i / t ^ 2 = 1 by simp [h]
  simpa only [window, div_eq_mul_inv] using hmass
def rejected (s : ℝ) : Set (ℝ × ℝ) := {z | s ≤ z.1 + 3 * z.2}
def rejectedBox (g : ℕ → ℝ) (s : ℝ) (ij : ℕ × ℕ) : Set (ℝ × ℝ) :=
  rejected s ∩ (window g ij.1 ×ˢ window g ij.2)
def rejectionSimplex (s : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ z.2 < z.1 ∧ z.1 ≤ 1 ∧ s ≤ z.1 + 3 * z.2}
def simplexKernel (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (z.1 * z.2 ^ 2))
theorem measurable_rejected (s : ℝ) : MeasurableSet (rejected s) := by
  apply measurableSet_le measurable_const
  fun_prop
theorem measurable_rejectedBox (g : ℕ → ℝ) (s : ℝ) (ij : ℕ × ℕ) :
    MeasurableSet (rejectedBox g s ij) :=
  (measurable_rejected s).inter (measurableSet_Ioc.prod measurableSet_Ioc)
theorem probabilityOfRejection (g : ℕ → ℝ) (s : ℝ) (i j : ℕ) :
    ((labelMeasure g i).prod (labelMeasure g j)) (rejected s) =
      ∫⁻ z in rejectedBox g s (i, j), density g i z.1 * density g j z.2
        ∂((volume : Measure ℝ).prod volume) := by
  have hm (k : ℕ) : Measurable (density g k) := by unfold density; fun_prop
  unfold labelMeasure
  rw [prod_withDensity (hm i) (hm j), withDensity_apply _ (measurable_rejected s),
    Measure.prod_restrict, Measure.restrict_restrict (measurable_rejected s)]
  rfl
theorem weightedPairDensity (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (i j : ℕ) {z : ℝ × ℝ} (hi : z.1 ∈ window g i) (hj : z.2 ∈ window g j) :
    ENNReal.ofReal (g i * g j / endpoint g (j + 1)) *
      (density g i z.1 * density g j z.2) ≤ simplexKernel z := by
  have hfirst := endpoint_pos g hg' (i + 1)
  have hlast := endpoint_pos g hg' (j + 1)
  have hx := hfirst.trans hi.1
  have hy := hlast.trans hj.1
  have hi' := hg i
  have hj' := hg j
  unfold density simplexKernel
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : g i * g j / endpoint g (j + 1) *
      ((endpoint g (i + 1) / g i / z.1 ^ 2) * (endpoint g (j + 1) / g j / z.2 ^ 2)) =
      endpoint g (i + 1) / (z.1 ^ 2 * z.2 ^ 2) := by
    field_simp [hi'.ne', hj'.ne', hlast.ne', hx.ne', hy.ne']
  rw [hcancel]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (mul_nonneg hx.le (sq_nonneg z.2)) (sub_nonneg.mpr hi.1.le)]
theorem weightedPairProbability_le (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (s : ℝ) (i j : ℕ) :
    ENNReal.ofReal (g i * g j / endpoint g (j + 1)) *
      ((labelMeasure g i).prod (labelMeasure g j)) (rejected s) ≤
      ∫⁻ z in rejectedBox g s (i, j), simplexKernel z ∂((volume : Measure ℝ).prod volume) := by
  rw [probabilityOfRejection, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurable_rejectedBox g s (i, j))
  intro z hz
  exact weightedPairDensity g hg hg' i j hz.2.1 hz.2.2
theorem finitePairRejections_le (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (s : ℝ) (pairs : Finset (ℕ × ℕ)) (horder : ∀ ij ∈ pairs, ij.1 < ij.2) :
    (∑ ij ∈ pairs, ENNReal.ofReal (g ij.1 * g ij.2 / endpoint g (ij.2 + 1)) *
      ((labelMeasure g ij.1).prod (labelMeasure g ij.2)) (rejected s)) ≤
      ∫⁻ z in rejectionSimplex s, simplexKernel z ∂((volume : Measure ℝ).prod volume) := by
  have hdisj : Set.PairwiseDisjoint (↑pairs) (rejectedBox g s) := by
    intro ij _ kl _ hne
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    exact hne (Prod.ext (uniqueWindow g hg hg' h₁.2.1 h₂.2.1)
      (uniqueWindow g hg hg' h₁.2.2 h₂.2.2))
  calc
    _ ≤ ∑ ij ∈ pairs, ∫⁻ z in rejectedBox g s ij, simplexKernel z
            ∂((volume : Measure ℝ).prod volume) :=
      Finset.sum_le_sum fun ij _ => weightedPairProbability_le g hg hg' s ij.1 ij.2
    _ = ∫⁻ z in ⋃ ij ∈ pairs, rejectedBox g s ij, simplexKernel z
            ∂((volume : Measure ℝ).prod volume) :=
      (lintegral_biUnion_finset hdisj (fun ij _ => measurable_rejectedBox g s ij) _).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      intro z hz
      obtain ⟨ij, hij, hbox⟩ := Set.mem_iUnion₂.mp hz
      have hanti := endpoint_antitone g hg hg'
      exact ⟨(endpoint_pos g hg' _).trans hbox.2.2.1,
        (hbox.2.2.2.trans (hanti (horder ij hij))).trans_lt hbox.2.1.1,
        hbox.2.1.2.trans (hanti (Nat.zero_le _)), hbox.1⟩
end
end ChenSections.UpperLabels
end

section
namespace ChenSections.UpperDecay
open Real
theorem power_exp_bound (k : ℕ) {c x₀ x : ℝ}
    (h₀ : 0 < x₀) (hx : x₀ ≤ x) (hdecay : (k : ℝ) ≤ c*x₀) :
    x^k * exp (-c*x) ≤ x₀^k * exp (-c*x₀) := by
  have hlin : x/x₀ ≤ exp (x/x₀-1) := by linarith [add_one_le_exp (x/x₀-1)]
  have he : (k:ℝ)*(x/x₀-1) ≤ c*(x-x₀) := by
    rw [show (k:ℝ)*(x/x₀-1) = ((k:ℝ)/x₀)*(x-x₀) by field_simp]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h₀).2 hdecay) (by linarith)
  have hp : (x/x₀)^k ≤ exp (c*(x-x₀)) := by
    calc
      _ ≤ exp (x/x₀-1)^k := pow_le_pow_left₀ (div_nonneg (h₀.le.trans hx) h₀.le) hlin _
      _ = exp ((k:ℝ)*(x/x₀-1)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr he
  rw [div_pow, div_le_iff₀ (pow_pos h₀ _)] at hp
  calc
    _ ≤ (exp (c*(x-x₀))*x₀^k) * exp (-c*x) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = x₀^k * (exp (c*(x-x₀)) * exp (-c*x)) := by ring
    _ = _ := by rw [←exp_add]; congr 2; ring
private theorem exp_bound_at_cutoff :
    exp (-(0.089/6)*4600) ≤ (2:ℝ)^(-98:ℤ) := by
  calc
    _ ≤ exp (-((98:ℕ)*log 2)) := by apply exp_le_exp.mpr; norm_num; linarith [log_two_lt_d9]
    _ = _ := by rw [exp_neg, exp_nat_mul, exp_log (by norm_num)]; norm_num
private theorem block_log_lower : (0.0001/1.0001 : ℝ) ≤ log 1.0001 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (1.0001:ℝ)⁻¹)
  rw [log_inv] at h
  norm_num at h ⊢
  linarith
theorem switched_remainder (L : ℝ) (hL : 4600 ≤ L) :
    36*√(1.0001:ℝ) / (0.74*log 1.0001*L^3) +
      13*1.0001*L^5 / (0.74*log 1.0001)*exp (-0.089*L/6) < 0.000007 := by
  have hlog₀ : (0:ℝ) < log 1.0001 := log_pos (by norm_num)
  have hs : √(1.0001:ℝ) ≤ 1.0001 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1.0001)]
  have hL₀ : 0 ≤ L := by linarith
  have h₁ : 36*√(1.0001:ℝ)/(0.74*log 1.0001*L^3) ≤
      36*1.0001/(0.74*(0.0001/1.0001)*4600^3) := by
    gcongr
    exact block_log_lower
  have hdec := power_exp_bound 5 (c := 0.089/6) (by norm_num : (0:ℝ)<4600) hL (by norm_num)
  have h₂ : L^5 * exp (-0.089*L/6) ≤ 4600^5*(2:ℝ)^(-98:ℤ) := by
    rw [show -0.089*L/6 = -(0.089/6)*L by ring]
    exact hdec.trans (mul_le_mul_of_nonneg_left exp_bound_at_cutoff (by norm_num))
  have h₃ : 13*1.0001/(0.74*log 1.0001) ≤ 13*1.0001/(0.74*(0.0001/1.0001)) := by
    gcongr
    exact block_log_lower
  calc
    _ = 36*√(1.0001:ℝ)/(0.74*log 1.0001*L^3) +
        (13*1.0001/(0.74*log 1.0001))*(L^5*exp (-0.089*L/6)) := by ring
    _ ≤ 36*1.0001/(0.74*(0.0001/1.0001)*4600^3) +
       (13*1.0001/(0.74*(0.0001/1.0001)))*(4600^5*(2:ℝ)^(-98:ℤ)) :=
      (add_le_add h₁ (mul_le_mul h₃ h₂ (by positivity) (by norm_num)))
    _ < _ := by norm_num
theorem residual (L : ℝ) (hL : 4600 ≤ L) :
    L^2*(2*exp (-0.089*L) + exp (-(1-1/3)*L) + exp (-L))/0.74 < 0.0000003 := by
  have hL₀ : 0 ≤ L := by linarith
  have hdec := power_exp_bound 2 (c := 0.089/6) (by norm_num : (0:ℝ)<4600) hL (by norm_num)
  have h₂ : L^2*exp (-(0.089/6)*L) ≤ 4600^2*(2:ℝ)^(-98:ℤ) :=
    hdec.trans (mul_le_mul_of_nonneg_left exp_bound_at_cutoff (by norm_num))
  have ha : exp (-0.089*L) ≤ exp (-(0.089/6)*L) := exp_le_exp.mpr (by linarith)
  have hb : exp (-(1-1/3)*L) ≤ exp (-(0.089/6)*L) := exp_le_exp.mpr (by linarith)
  have hc : exp (-L) ≤ exp (-(0.089/6)*L) := exp_le_exp.mpr (by linarith)
  apply (div_lt_iff₀ (by norm_num)).2
  calc
    _ ≤ L^2*(4*exp (-(0.089/6)*L)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 4*(L^2*exp (-(0.089/6)*L)) := by ring
    _ ≤ 4*(4600^2*(2:ℝ)^(-98:ℤ)) := mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ < _ := by norm_num
noncomputable def lowerMain (eGamma I₀ : ℝ) : ℝ :=
  (1-10^(-10:ℤ))*2*eGamma/0.4786 *
    (log (0.4786/0.089-1) + I₀)
noncomputable def ordinaryMain (L eGamma I₁ : ℝ) : ℝ :=
  (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ))) *
    (2*eGamma/(0.4786/0.089) *
      (log ((0.4786/0.089-1)*(1/3)/(0.4786-1/3)) + I₁) +
      4*eGamma*0.089/(0.4786-1/3)/L^2)
noncomputable def switchedMain (L eGamma c : ℝ) : ℝ :=
  (1+10^(-10:ℤ))*eGamma/0.474*1.0001*(1+4/L) *
    (c+2/L^2 + (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L + 8/L^2))
theorem uniform_main_budget {L eGamma I₀ I₁ c : ℝ} (hL : 4600 ≤ L)
    (heLo : 1.78107 ≤ eGamma) (heHi : eGamma ≤ 1.78108)
    (h₀ : 0.0320 ≤ I₀) (h₁ : I₁ ≤ 0.1292) (hc : c ≤ 0.56071) :
    11.2273 < lowerMain eGamma I₀ ∧ ordinaryMain L eGamma I₁ < 9.0704 ∧
    switchedMain L eGamma c < 2.1090 := by
  have hLpos : 0 < L := by linarith
  have hePos : 0 < eGamma := by linarith
  obtain ⟨hlog₀,hlog₁,hlog₂⟩ := UpperPositivity.scalar_logarithms
  obtain ⟨hnum₀,hnum₁,hnum₂,_⟩ := UpperPositivity.endpoint_budgets
  have hLsq : (4600:ℝ)^2 ≤ L^2 := pow_le_pow_left₀ (by norm_num) hL 2
  have h₂L : 2/L^2 ≤ 2/(4600:ℝ)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hLsq
  have h₄L : 4/L ≤ 4/(4600:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have h₆L : 6*log 1.0001/L ≤ 6*0.0001/4600 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)
    have h1 : 6 * log 1.0001 ≤ 6 * 0.0001 := by linarith
    exact (div_le_div_of_nonneg_right h1 hLpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL)
  have h₈L : 8/L^2 ≤ 8/(4600:ℝ)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hLsq
  constructor
  · apply hnum₀.trans_le
    unfold lowerMain
    have hc1 : (0:ℝ) ≤ (1 - 10 ^ (-10 : ℤ)) * 2 := by norm_num
    have hmul1 : (1 - 10 ^ (-10 : ℤ)) * 2 * 1.78107 / 0.4786 ≤
        (1 - 10 ^ (-10 : ℤ)) * 2 * eGamma / 0.4786 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heLo hc1) (by norm_num)
    have hadd1 : (1.47648 : ℝ) + 0.0320 ≤ log (0.4786 / 0.089 - 1) + I₀ := by linarith
    exact mul_le_mul hmul1 hadd1 (by norm_num)
      (div_nonneg (mul_nonneg hc1 hePos.le) (by norm_num))
  constructor
  · unfold ordinaryMain
    apply lt_of_le_of_lt _ hnum₁
    have hs :
        2*eGamma/(0.4786/0.089)*(log ((0.4786/0.089-1)*(1/3)/(0.4786-1/3))+I₁)
          ≤ 2*1.78108/(0.4786/0.089)*(2.30706+0.1292) := by
      calc
        _ ≤ 2*eGamma/(0.4786/0.089)*(2.30706+0.1292) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by norm_num)) (by norm_num)
    have ht : 4*eGamma*0.089/(0.4786-1/3)/L^2 ≤
        4*1.78108*0.089/(0.4786-1/3)/4600^2 := by
      have hnum : 4 * eGamma * 0.089 / (0.4786 - 1 / 3) ≤ 4 * 1.78108 * 0.089 / (0.4786 - 1 / 3) :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg L)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hLsq)
    calc
      _ ≤ (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ))) *
            (2*1.78108/(0.4786/0.089)*(2.30706+0.1292) +
              4*1.78108*0.089/(0.4786-1/3)/4600^2) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hs ht)
        apply div_nonneg (by positivity) (by norm_num)
      _ ≤ _ := by
        have h2L : 2 / L ≤ 2 / (4600 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
        have hfac : (1 + 2 / L) * (1 + 10 ^ (-10 : ℤ)) / (2 * 0.089 * (1 - 10 ^ (-15 : ℤ))) ≤
            (1 + 2 / 4600) * (1 + 10 ^ (-10 : ℤ)) / (2 * 0.089 * (1 - 10 ^ (-15 : ℤ))) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) (by norm_num)
        exact mul_le_mul_of_nonneg_right hfac (by norm_num)
  · unfold switchedMain
    apply lt_of_le_of_lt _ hnum₂
    have hu : (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2) ≤
        (1.32051+2/4600^2)*(6*0.0001/4600+8/4600^2) := by
      apply mul_le_mul (add_le_add hlog₂.le h₂L) (add_le_add h₆L h₈L)
      · have : 0 ≤ log 1.0001 := log_nonneg (by norm_num)
        positivity
      · norm_num
    calc
      _ ≤ (1+10^(-10:ℤ))*eGamma/0.474*1.0001*(1+4/L) *
          (0.56071+2/4600^2+(1.32051+2/4600^2)*(6*0.0001/4600+8/4600^2)) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc h₂L) hu)
        positivity
      _ ≤ _ := by
        have hpre : (1 + 10 ^ (-10 : ℤ)) * eGamma / 0.474 * 1.0001 ≤
            (1 + 10 ^ (-10 : ℤ)) * 1.78108 / 0.474 * 1.0001 := by
          have hc1 : (0:ℝ) ≤ 1 + 10 ^ (-10 : ℤ) := by norm_num
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heHi hc1) (by norm_num))
            (by norm_num)
        have hpre2 : (1 + 10 ^ (-10 : ℤ)) * eGamma / 0.474 * 1.0001 * (1 + 4 / L) ≤
            (1 + 10 ^ (-10 : ℤ)) * 1.78108 / 0.474 * 1.0001 * (1 + 4 / 4600) :=
          mul_le_mul hpre (by linarith) (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right hpre2 (by norm_num)
end ChenSections.UpperDecay
end

section
namespace ChenSections.UpperSieveIntegrals
open Real Set intervalIntegral MeasureTheory
open UpperQuadrature (height integrand)
noncomputable def primitive (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, log (1+t)/(2+t)
private theorem primitive_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt primitive (log (1+x)/(2+x)) x := by
  apply integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht' : 0 ≤ t := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · exact (show Measurable (fun t : ℝ => log (1+t)/(2+t)) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  · fun_prop (disch := positivity)
theorem delay_correction (j : ℝ) :
    (∫ x in (0:ℝ)..(height:ℝ), primitive x * (1/(3+x) + j/(1+(height:ℝ)-x))) =
      ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
  let v (x : ℝ) := log (3+x) - log (3+(height:ℝ)) - j*log (1+(height:ℝ)-x)
  have hh : 0 ≤ (height:ℝ) := by norm_num [height]
  have hv {x : ℝ} (hx : x ∈ uIcc 0 (height:ℝ)) :
      HasDerivAt v (1/(3+x) + j/(1+(height:ℝ)-x)) x := by
    rw [uIcc_of_le hh] at hx
    have h₁ := hx.1
    have h₂ := hx.2
    unfold v
    convert (((((hasDerivAt_id x).const_add 3).log (by dsimp; positivity)).sub_const _).sub
      (((((hasDerivAt_id x).const_sub (1+(height:ℝ))).log
         (by dsimp; linarith))).const_mul j)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hu {x : ℝ} (hx : x ∈ uIcc 0 (height:ℝ)) := primitive_deriv
    (x := x) ((uIcc_of_le hh ▸ hx : x ∈ Icc 0 (height:ℝ))).1
  have hi := integral_mul_deriv_eq_deriv_mul (u := primitive) (v := v)
    (a := 0) (b := (height:ℝ)) (fun _ hx => hu hx) (fun _ hx => hv hx)
  have hA : IntervalIntegrable (fun x : ℝ => log (1+x)/(2+x)) volume 0 (height:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    intro x hx
    have h₁ := hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hB : IntervalIntegrable (fun x : ℝ => 1/(3+x) + j/(1+(height:ℝ)-x)) volume 0 (height:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    intro x hx
    have h₁ := hx.1
    have h₂ := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := linarith)
  specialize hi hA hB
  have hvH : v (height:ℝ) = 0 := by simp [v]
  have h0 : primitive 0 = 0 := by simp [primitive]
  rw [hvH, h0, mul_zero, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg] at hi
  refine hi.trans (intervalIntegral.integral_congr fun x hx => ?_)
  rw [uIcc_of_le hh] at hx
  have h₁ := hx.1
  unfold v integrand
  rw [log_div (by positivity) (by positivity)]
  ring
noncomputable def sieveParameter : ℝ := 0.4786/0.089
noncomputable def upperProfile (r : ℝ) : ℝ := 1 + primitive (max (r-3) 0)
private theorem profile_continuous : Continuous upperProfile := by
  apply continuous_iff_continuousAt.2
  intro r
  have hp := (primitive_deriv (le_max_right (r-3) 0)).continuousAt
  exact continuousAt_const.add (ContinuousAt.comp (f := fun x : ℝ => max (x-3) 0)
    (x := r) hp (by fun_prop))
private theorem weight_integrable (j l r : ℝ) (hl : 0 < l) (hlr : l ≤ r)
    (hr : r < sieveParameter) :
    IntervalIntegrable (fun x => (1/x + j/(sieveParameter-x))) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlr]
  intro x hx
  have h₁ := hx.1
  have h₂ := hx.2
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := linarith)
theorem integrated_profile (j b : ℝ) (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) :
    (∫ r in b..(sieveParameter-1), upperProfile r * (1/r + j/(sieveParameter-r))) =
      log ((sieveParameter-1)/b) + j*log (sieveParameter-b) +
        ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
  have hs : 4 < sieveParameter := by norm_num [sieveParameter]
  have hh : 0 ≤ (height:ℝ) := by norm_num [height]
  have hPH : 3 + (height:ℝ) = sieveParameter - 1 := by norm_num [height,sieveParameter]
  let w := fun r : ℝ => 1/r + j/(sieveParameter-r)
  have iw {l r : ℝ} (a : 0 < l) (b' : l ≤ r) (c : r < sieveParameter) :
      IntervalIntegrable w volume l r := weight_integrable j l r a b' c
  let extra := fun r : ℝ => (upperProfile r - 1)*w r
  have ix {l r : ℝ} (a : 0 < l) (b' : l ≤ r) (c : r < sieveParameter) :
      IntervalIntegrable extra volume l r :=
    (iw a b' c).continuousOn_mul (profile_continuous.sub continuous_const).continuousOn
  have hzero : (∫ r in b..3, extra r) = 0 := by
    calc
      _ = (∫ _ in b..(3:ℝ), (0:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb₃] at hx
        have hx₃ : x-3 ≤ 0 := by linarith [hx.2]
        simp [extra, upperProfile, max_eq_right hx₃, primitive]
      _ = _ := by simp
  have hrest : (∫ r in (3:ℝ)..(sieveParameter-1), extra r) =
        ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
    have hc := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := (height:ℝ)) extra 3
    rw [add_zero, hPH] at hc
    rw [←hc, ←delay_correction]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hh] at hx
    have ht : sieveParameter - (3+x) = 1+(height:ℝ)-x := by linarith
    simp [extra,upperProfile,w,ht,max_eq_left hx.1]
  have hext : (∫ r in b..(sieveParameter-1), extra r) =
        ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
    rw [←integral_add_adjacent_intervals (ix (by linarith) hb₃ (by linarith))
      (ix (by norm_num) (by linarith) (by linarith)), hzero, zero_add, hrest]
  have hbase : (∫ r in b..(sieveParameter-1), w r) =
      log ((sieveParameter-1)/b) + j*log (sieveParameter-b) := by
    have hI₁ : IntervalIntegrable (fun x : ℝ => 1/x) volume b (sieveParameter-1) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      intro x hx; have h₁ := hx.1; apply ContinuousAt.continuousWithinAt
      fun_prop (disch := linarith)
    have hI₂ : IntervalIntegrable (fun x : ℝ => 1/(sieveParameter-x)) volume b (sieveParameter-1) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      intro x hx; have h₂ := hx.2; apply ContinuousAt.continuousWithinAt
      fun_prop (disch := linarith)
    have hid : ∀ x : ℝ, w x = 1/x + j*(1/(sieveParameter-x)) := by intro x; dsimp [w]; ring
    simp_rw [hid]
    rw [intervalIntegral.integral_add hI₁ (hI₂.const_mul j), intervalIntegral.integral_const_mul,
      integral_one_div_of_pos (by linarith) (by linarith)]
    have hc := intervalIntegral.integral_comp_sub_left (a := b) (b := sieveParameter-1)
      (fun x : ℝ => 1/x) sieveParameter
    rw [show sieveParameter-(sieveParameter-1) = 1 by ring,
      integral_one_div_of_pos (by norm_num) (by linarith), div_one] at hc
    rw [hc]
  calc
    _ = ∫ r in b..(sieveParameter-1), w r + extra r := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [extra,w]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (iw (by linarith) (by linarith) (by linarith))
        (ix (by linarith) (by linarith) (by linarith)), hbase, hext]
theorem upper_profile_integral :
    sieveParameter * (∫ u in (0.089:ℝ)..(1/3:ℝ),
      upperProfile ((0.4786-u)/0.089) / ((0.4786-u)/0.089) / u) =
      log ((sieveParameter-1)*(1/3)/(0.4786-1/3)) +
        ∫ x in (0:ℝ)..(height:ℝ), integrand 1 x := by
  let b : ℝ := (0.4786-1/3)/0.089
  let h (r : ℝ) := upperProfile r * (1/r + 1/(sieveParameter-r))
  have transformed := intervalIntegral.integral_comp_mul_add (a := (0.089:ℝ)) (b := (1/3:ℝ)) h
    (c := -(1/0.089:ℝ)) (by norm_num) sieveParameter
  have he₁ : -(1/0.089:ℝ)*0.089+sieveParameter = sieveParameter-1 := by ring
  have he₂ : -(1/0.089:ℝ)*(1/3)+sieveParameter = b := by norm_num [sieveParameter,b]
  rw [he₁,he₂,smul_eq_mul,integral_symm (a:=b) (b:=sieveParameter-1)] at transformed
  have firstEq :
      sieveParameter * (∫ u in (0.089:ℝ)..(1/3:ℝ),
          upperProfile ((0.4786-u)/0.089) / ((0.4786-u)/0.089) / u) =
      (1/0.089:ℝ) * (∫ u in (0.089:ℝ)..(1/3:ℝ), h (-(1/0.089)*u+sieveParameter)) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have hl := hu.1
    have hh := hu.2
    have hdiff : 0 < 0.4786-u := by linarith
    have hr : 0 < (0.4786-u)/0.089 := div_pos hdiff (by norm_num)
    have he : -(1/0.089:ℝ)*u+sieveParameter = (0.4786-u)/0.089 := by unfold sieveParameter; ring
    have he' : sieveParameter-(0.4786-u)/0.089 = u/0.089 := by unfold sieveParameter; ring
    dsimp only
    unfold h
    rw [he,he']
    have hu' : 0 < u := by linarith
    unfold sieveParameter
    field_simp [ne_of_gt hr, ne_of_gt hu', ne_of_gt hdiff]
    ring
  rw [firstEq,transformed]
  have result := integrated_profile 1 b (by norm_num [b]) (by norm_num [b])
  rw [one_mul, ←log_mul (by norm_num [b,sieveParameter]) (by norm_num [b,sieveParameter])] at result
  have hlog : (sieveParameter-1)/b * (sieveParameter-b) =
      (sieveParameter-1)*(1/3)/(0.4786-1/3) := by norm_num [sieveParameter,b]
  rw [hlog] at result
  simpa only [h, ←mul_assoc, mul_neg, neg_mul, inv_neg, neg_neg,
    mul_inv_cancel₀ (by norm_num : (1/0.089:ℝ) ≠ 0), one_mul] using result
theorem sieve_integral_identities (F f : ℝ → ℝ) (eGamma : ℝ) (hE : 0 < eGamma)
    (hF : ∀ r ∈ Icc 1 (sieveParameter-1),
      r*F r = 2*eGamma*upperProfile r)
    (hf : sieveParameter*f sieveParameter =
      ∫ r in (1:ℝ)..(sieveParameter-1), F r) :
    sieveParameter*f sieveParameter/(2*eGamma) =
        log (sieveParameter-1) + (∫ x in (0:ℝ)..(height:ℝ), integrand 0 x) ∧
    sieveParameter/(2*eGamma)*(∫ u in (0.089:ℝ)..(1/3:ℝ), F ((0.4786-u)/0.089)/u) =
        log ((sieveParameter-1)*(1/3)/(0.4786-1/3)) +
          (∫ x in (0:ℝ)..(height:ℝ), integrand 1 x) := by
  have hs : 4 < sieveParameter := by norm_num [sieveParameter]
  constructor
  · rw [hf, div_eq_inv_mul, ←intervalIntegral.integral_const_mul]
    have h := integrated_profile 0 1 (by norm_num) (by norm_num)
    simp only [div_one, zero_mul, add_zero, zero_div] at h
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hr := hF x hx
    have hx' : x ≠ 0 := by linarith [hx.1]
    field_simp
    linarith
  · refine Eq.trans ?_ upper_profile_integral
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have hl := hu.1
    have hh := hu.2
    have ht : (0.4786-u)/0.089 ∈ Icc 1 (sieveParameter-1) := by
      constructor <;> norm_num [sieveParameter] <;> linarith
    have hr := hF _ ht
    have hrpos : (0.4786-u)/0.089 ≠ 0 := by linarith [ht.1]
    have hu' : u ≠ 0 := by linarith
    have hre : F ((0.4786-u)/0.089) = 2*eGamma*upperProfile ((0.4786-u)/0.089) /
        ((0.4786-u)/0.089) := (eq_div_iff hrpos).2 (by linarith)
    dsimp only
    rw [hre]
    field_simp
theorem profile_of_delay_equations (F f : ℝ → ℝ) (eGamma : ℝ)
    (initial : ∀ r ∈ Icc (1:ℝ) 3, r*F r = 2*eGamma)
    (lowerDelay : ∀ y ∈ Icc (2:ℝ) 4, y*f y = ∫ x in 1..(y-1), F x)
    (upperDelay : ∀ r ∈ Icc 3 (sieveParameter-1),
      r*F r = 2*eGamma + ∫ u in 2..(r-1), f u) :
    ∀ r ∈ Icc 1 (sieveParameter-1), r*F r = 2*eGamma*upperProfile r := by
  have hLow {y : ℝ} (hy : y ∈ Icc 2 4) :
      f y = 2*eGamma*log (y-1)/y := by
    have h₂ := hy.1
    have h₄ := hy.2
    apply (eq_div_iff (by linarith : y ≠ 0)).2
    rw [mul_comm, lowerDelay _ hy]
    calc
      _ = ∫ x in (1:ℝ)..(y-1), 2*eGamma*(1/x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        have hF := initial x ⟨hx.1, by linarith [hx.2]⟩
        dsimp only
        field_simp [show x ≠ 0 by linarith [hx.1]]
        linarith
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos
                            (by norm_num) (by linarith), div_one]
  intro r hr
  by_cases h : r ≤ 3
  · simpa [upperProfile, primitive, max_eq_right (show r-3 ≤ 0 by linarith)]
      using initial r ⟨hr.1,h⟩
  · have h₃ : 3 ≤ r := le_of_not_ge h
    have h₅ : r ≤ 5 := hr.2.trans (by norm_num [sieveParameter])
    rw [upperDelay _ ⟨h₃,hr.2⟩]
    have shift := integral_comp_add_left (a := (0:ℝ)) (b := r-3) f 2
    rw [add_zero,show 2+(r-3) = r-1 by ring] at shift
    rw [←shift]
    have hcorrect : (∫ x in (0:ℝ)..(r-3), f (2+x)) = 2*eGamma * primitive (r-3) := by
      unfold primitive
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      dsimp only
      rw [hLow (y := 2+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩,
          show 2+x-1=1+x by ring]
      ring
    rw [hcorrect]
    simp [upperProfile,max_eq_left (show 0 ≤ r-3 by linarith)]
    ring
end ChenSections.UpperSieveIntegrals
end

section
namespace ChenSections.UpperBranchRect
open Real Finset UpperSupport
open scoped Classical
noncomputable def rectPairs (N : ℕ) (Z Y y : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range N) ×ˢ (range N)).filter fun v =>
    v.1.Prime ∧ Z ≤ (v.1:ℝ) ∧ (v.1:ℝ) < Y ∧ (v.2:ℝ) ≤ N/Z ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y ≤ (r:ℝ) ∧ r ≤ s ∧ v.2=r*s
noncomputable def blockIndex (z : ℝ) (q : ℕ) : ℕ := ⌊log ((q:ℝ)/z)/log 1.0001⌋₊
noncomputable def blockStart (z : ℝ) (i : ℕ) : ℝ := z*exp ((i:ℝ)*log 1.0001)
noncomputable def blockEnd (z y : ℝ) (i : ℕ) : ℝ := min (1.0001 * blockStart z i) y
theorem block_contains {z y : ℝ} {q : ℕ} (hz : 0 < z) (hlo : z ≤ q) (hhi : (q:ℝ) < y) :
    blockStart z (blockIndex z q) ≤ (q:ℝ) ∧ (q:ℝ) < blockEnd z y (blockIndex z q) := by
  have hq : 0 < (q:ℝ) := hz.trans_le hlo
  have hlog : 0 < log 1.0001 := log_pos (by norm_num)
  have hratio : 1 ≤ (q:ℝ)/z := (le_div_iff₀ hz).mpr (by linarith)
  have hfloor := Nat.floor_le (div_nonneg (log_nonneg hratio) hlog.le)
  have hceil := Nat.lt_floor_add_one (log ((q:ℝ)/z)/log 1.0001)
  change (blockIndex z q:ℝ) ≤ _ at hfloor
  change _ < (blockIndex z q:ℝ) + 1 at hceil
  have ha := exp_le_exp.mpr ((le_div_iff₀ hlog).mp hfloor)
  have hb := exp_lt_exp.mpr ((div_lt_iff₀ hlog).mp hceil)
  rw [exp_log (div_pos hq hz)] at ha hb
  rw [add_mul,one_mul,exp_add,exp_log (by norm_num)] at hb
  constructor
  · unfold blockStart
    simpa only [mul_comm z] using (le_div_iff₀ hz).mp ha
  · apply lt_min _ hhi
    unfold blockStart
    calc
      (q:ℝ) < (exp ((blockIndex z q:ℝ)*log 1.0001)*1.0001)*z := (div_lt_iff₀ hz).mp hb
      _ = _ := by ring
private theorem ordered_products_eq {r s r' s' : ℕ}
    (hr : r.Prime) (_hs : s.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hrs : r ≤ s) (hrs' : r' ≤ s') (he : r*s=r'*s') : r=r' ∧ s=s' := by
  have hd : r ∣ r'*s' := he ▸ dvd_mul_right r s
  rcases hr.dvd_mul.mp hd with ha | hb
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hr').mp ha
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr.pos he⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hs').mp hb
    rw [mul_comm r' r] at he
    have h' := Nat.eq_of_mul_eq_mul_left hr.pos he
    omega
def rectKeep (N : ℕ) (P : Finset ℕ) (v : ℕ × ℕ) : Prop :=
  ∀ p ∈ P, ¬Nat.ModEq p (v.1*v.2) N
noncomputable def rectSifted (N : ℕ) (Z Y y : ℝ) (P : Finset ℕ) :=
  (rectPairs N Z Y y).filter (rectKeep N P)
noncomputable def rectColumn (N : ℕ) (Z Y y : ℝ) (d : ℕ) :=
  (rectPairs N Z Y y).filter (fun v => Nat.ModEq d (v.1*v.2) N)
noncomputable def occupied (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (mediumPrimes N z y).image (blockIndex z)
theorem switch_into_rectangles (N : ℕ) {z y : ℝ} (hz : 0 < z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p ∣ N) :
    (siftedSwitchedTriples N z y).card ≤ ∑ i ∈ occupied N z y,
      (rectSifted N (blockStart z i) (blockEnd z y i) y P).card := by
  classical
  rw [← Finset.card_sigma]
  let encode (t : ℕ × ℕ × ℕ) : (i : ℕ) × (ℕ × ℕ) :=
    ⟨blockIndex z t.1,t.1,t.2.1*t.2.2⟩
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨q,r,s⟩ ht
    obtain ⟨hdom,hq,hr,hs,hqz,hqy,hry,hrs,hprod,hcop,hkeep⟩ := Finset.mem_filter.mp ht
    obtain ⟨hqN,_⟩ := Finset.mem_product.mp hdom
    have hm : q ∈ mediumPrimes N z y := Finset.mem_filter.mpr ⟨hqN,hq,hqz,hqy⟩
    have hrpos := hr.pos
    have hspos := hs.pos
    have hqp := hq.pos
    change q*r*s < N at hprod
    have hn : r*s < N := by nlinarith [Nat.one_le_iff_ne_zero.mpr hqp.ne',Nat.mul_le_mul_right (r*s) (show 1≤q by omega)]
    have hblk := block_contains hz hqz hqy
    have hZ : 0 < blockStart z (blockIndex z q) := mul_pos hz (exp_pos _)
    have hnr : (↑(r*s) : ℝ) ≤ N/blockStart z (blockIndex z q) := by
      apply (le_div_iff₀ hZ).mpr
      calc
        _ ≤ (r*s:ℕ)*(q:ℝ) := mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ ≤ _ := by exact_mod_cast (show (r*s)*q ≤ N by nlinarith)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_image.mpr ⟨q,hm,rfl⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hqN,Finset.mem_range.mpr hn⟩,hq,hblk.1,hblk.2,hnr,r,s,hr,hs,hry,hrs,rfl⟩
    · intro p hp hcong
      obtain ⟨hpr,hpy,hnd⟩ := hP p hp
      change Nat.ModEq p (q*(r*s)) N at hcong
      rw [←Nat.mul_assoc] at hcong
      have hdiv := (Nat.modEq_iff_dvd' hprod.le).mp hcong
      rcases hkeep p (Nat.mem_primeFactors.mpr ⟨hpr,hdiv,(Nat.sub_pos_of_lt hprod).ne'⟩) with a|a
      · exact hnd a
      · exact (not_lt_of_ge a) hpy
  · rintro ⟨q,r,s⟩ ht ⟨q',r',s'⟩ ht' he
    obtain ⟨_,_,hr,hs,_,_,_,hrs,_⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,_,hr',hs',_,_,_,hrs',_⟩ := Finset.mem_filter.mp ht'
    have same := congrArg (fun t : (i : ℕ) × (ℕ × ℕ) => t.2) he
    have hq := congrArg Prod.fst same
    have hn := congrArg Prod.snd same
    change q=q' at hq
    change r*s=r'*s' at hn
    obtain ⟨rfl,rfl⟩ := ordered_products_eq hr hs hr' hs' hrs hrs' hn
    subst q'
    rfl
theorem occupied_card (N : ℕ) (L : ℝ) (hL : 4600 ≤ L) :
    ((occupied N (exp (0.089*L)) (exp (L/3))).card:ℝ) ≤ L/log 1.0001 := by
  classical
  have he : 0 < log 1.0001 := log_pos (by norm_num)
  have he₁ : log 1.0001 ≤ 0.0001 := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)
    linarith
  let H := ⌊L/log 1.0001⌋₊
  have hi (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) : i+1 ≤ H := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,_,hz,hy⟩ := Finset.mem_filter.mp hq
    have hq₀ : 0 < (q:ℝ) := (exp_pos _).trans_le hz
    have hx := log_lt_log hq₀ hy
    rw [log_exp] at hx
    have hstart : 1 ≤ (q:ℝ)/exp (0.089*L) := (le_div_iff₀ (exp_pos _)).mpr (by simpa using hz)
    have hfloor := Nat.floor_le (div_nonneg (log_nonneg hstart) he.le)
    change (blockIndex _ q:ℝ) ≤ _ at hfloor
    rw [log_div hq₀.ne' (exp_pos _).ne',log_exp] at hfloor
    have hs := (le_div_iff₀ he).mp hfloor
    apply Nat.le_floor
    push_cast
    apply (le_div_iff₀ he).mpr
    nlinarith
  have hc : (occupied N (exp (0.089*L)) (exp (L/3))).card ≤ H := by
    have hmap : Set.MapsTo Nat.succ (↑(occupied N (exp (0.089*L)) (exp (L/3)))) (↑(Icc 1 H)) :=
      fun i h => Finset.mem_Icc.mpr ⟨by omega,hi i h⟩
    simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn _ hmap Nat.succ_injective.injOn
  exact (show ((occupied N (exp (0.089*L)) (exp (L/3))).card:ℝ) ≤ H by exact_mod_cast hc).trans
    (Nat.floor_le (div_nonneg (by linarith) he.le))
theorem block_area {N z y : ℝ} (hN : 0 ≤ N) (hz : 0 < z) (i : ℕ) :
    N/blockStart z i * blockEnd z y i ≤ 1.0001*N := by
  have hZ : 0 < blockStart z i := mul_pos hz (exp_pos _)
  calc
    _ ≤ N/blockStart z i * (1.0001*blockStart z i) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hN hZ.le)
    _ = _ := by field_simp
end ChenSections.UpperBranchRect
end

section
namespace TwinSections
open scoped BigOperators
noncomputable def twinSurvivors (X : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 X).filter fun m => (m - 2).Prime ∧ m.Coprime 2 ∧
    ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)
noncomputable def twinSwitchedTriples (X : ℕ) (z y : ℝ) :
    Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range X) ×ˢ ((Finset.range X) ×ˢ (Finset.range X))).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧
    y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < X ∧
    (t.1*t.2.1*t.2.2).Coprime 2 ∧
    ∀ p ∈ (t.1*t.2.1*t.2.2 - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ)
noncomputable def twinCountedNat (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun p => p.Prime ∧ 2 < p ∧ p + 2 < X ∧
    Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2
end TwinSections
end

section
namespace ChenSections.UpperErrorTheta
open Real Finset UpperSupportProof
theorem log_vs_quarter {x : ℝ} (hx : 0 < x) (hlog : 120 ≤ log x) :
    1000*log x ≤ x^(1/4:ℝ) := by
  have h1 : 8000 ≤ exp (log x/8) := by
    calc
      (8000:ℝ) ≤ 2^13 := by norm_num
      _ ≤ (exp 1)^13 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 13 := by rw [←exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have h2 : log x/8 ≤ exp (log x/8) := by linarith [add_one_le_exp (log x/8)]
  have h := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
  rw [rpow_def_of_pos hx,show log x*(1/4) = log x/8+log x/8 by ring,exp_add]
  linarith only [h]
theorem theta_from_integratedPsi (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x)
    (hlog : 120 ≤ log x) : |Chebyshev.theta x-x| ≤ x/(100*log x) := by
  have hxlarge : 100 ≤ x := by linarith [log_le_sub_one_of_pos hx]
  have hx1 : 1 ≤ x := by linarith
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hne
    simpa [DirichletCharacter.LFunction_modOne_eq] using hpsi 1 1 s hs (Or.inr hne)
  have hpsi_bd := Conjectures.Goldbach.RhSchoenfeldPsi hRH x (by linarith : (73.2 : ℝ) ≤ x)
  have hpsi_eq : Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    congr 1
  rw [← hpsi_eq] at hpsi_bd
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have hquarter := log_vs_quarter hx hlog
  have hsqrt : sqrt x * x^(1/4:ℝ) = x^(3/4:ℝ) := by
    rw [sqrt_eq_rpow,←rpow_add hx]; norm_num
  have hS := mul_le_mul_of_nonneg_left (show log x ≤ x^(1/4:ℝ) by linarith) (sqrt_nonneg x)
  rw [hsqrt] at hS
  have hlog2 : (log x)^2 ≤ 64 * x^(1/4:ℝ) := by
    have h1 : log x / 8 ≤ exp (log x / 8) := by linarith [add_one_le_exp (log x / 8)]
    have h2 : (log x / 8)^2 ≤ (exp (log x / 8))^2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : (exp (log x / 8))^2 = x^(1/4:ℝ) := by
      rw [sq, ← exp_add, rpow_def_of_pos hx]; congr 1; ring
    linarith
  have hpsi_34 : |Chebyshev.psi x - x| ≤ 3 * x^(3/4:ℝ) := by
    have hpi24 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : sqrt x * (log x)^2 ≤ sqrt x * (64 * x^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog2 (sqrt_nonneg x)
    have h2 : sqrt x * (64 * x^(1/4:ℝ)) = 64 * x^(3/4:ℝ) := by rw [← hsqrt]; ring
    have h3 : sqrt x * (log x)^2 / (8 * Real.pi) ≤ (64 * x^(3/4:ℝ)) / 24 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hpi24
    have h34_nn : 0 ≤ x^(3/4:ℝ) := Real.rpow_nonneg hx.le _
    linarith
  have hab : |Chebyshev.theta x - x| ≤ 6 * x^(3/4:ℝ) := by
    have htri : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
      have := abs_sub (Chebyshev.psi x - x) (Chebyshev.psi x - Chebyshev.theta x)
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using this
    linarith [htri, hpsi_34, hθ, hS, Real.rpow_nonneg hx.le (3/4:ℝ)]
  apply hab.trans
  apply (le_div_iff₀ (by linarith : 0<100*log x)).mpr
  have hp34 := Real.rpow_nonneg hx.le (3/4:ℝ)
  have h := mul_le_mul_of_nonneg_right hquarter hp34
  have hprod : x^(1/4:ℝ)*x^(3/4:ℝ)=x := by rw [←rpow_add hx]; norm_num
  rw [hprod] at h
  nlinarith only [h, mul_nonneg (by linarith : 0≤log x) hp34]
end ChenSections.UpperErrorTheta
end

section
open MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def rosserContinuousCutoff (n : ℕ) : ℝ := if Even n then 2 else 3
theorem rosserContinuousCutoff_bounds (n : ℕ) :
    2 ≤ rosserContinuousCutoff n ∧ rosserContinuousCutoff n ≤ 3 := by
  unfold rosserContinuousCutoff
  split_ifs <;> norm_num
noncomputable def rosserContinuousTerm : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => continuousTail 0 3 (fun _ => 1)
  | n + 2 => continuousTail (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)
      (fun t => rosserContinuousTerm (n + 1) (t - 1))
theorem rosserContinuousTerm_one (s : ℝ) (hs : 0 < s) :
    rosserContinuousTerm 1 s = max (3 - s) 0 / s := by
  simp only [rosserContinuousTerm, continuousTail, tailCutoff, max_eq_left hs.le,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  congr 1
  by_cases hs3 : s ≤ 3
  · rw [min_eq_left hs3, max_eq_left (by linarith)]
  · rw [min_eq_right (le_of_not_ge hs3), max_eq_right (by linarith)]
    ring
theorem rosserContinuousTerm_properties (n : ℕ) :
    ContinuousOn (rosserContinuousTerm n) (Ioi 0) ∧
      (∀ s ∈ Ioi 0, 0 ≤ rosserContinuousTerm n s) ∧
      AntitoneOn (rosserContinuousTerm n) (Ioi 0) ∧
      AntitoneOn (fun s => s * rosserContinuousTerm n s) (Ioi 0) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨continuousOn_const, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ => by simp [rosserContinuousTerm]⟩
  | one =>
    exact ⟨continuousOn_continuousTail 0 3 (by norm_num) _ continuousOn_const,
      fun s hs => continuousTail_nonneg 0 3 (by norm_num) _ (by intro; norm_num) s hs,
      antitoneOn_continuousTail 0 3 (by norm_num) _ continuousOn_const (by intro; norm_num),
      antitoneOn_mul_continuousTail 0 3 (by norm_num) _ continuousOn_const (by intro; norm_num)⟩
  | more n _ ih =>
    have hc := rosserContinuousCutoff_bounds (n + 2)
    have hcB : rosserContinuousCutoff (n + 2) ≤ (n : ℝ) + 4 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have hm : MapsTo (fun t : ℝ => t - 1)
        (Icc (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)) (Ioi 0) := by
      intro t ht
      change 0 < t - 1
      linarith [ht.1]
    have hcont : ContinuousOn (fun t => rosserContinuousTerm (n + 1) (t - 1))
        (Icc (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)) :=
      ih.1.comp (continuousOn_id.sub continuousOn_const) hm
    have hnonneg : ∀ t ∈ Icc (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4),
        0 ≤ rosserContinuousTerm (n + 1) (t - 1) := fun t ht => ih.2.1 _ (hm ht)
    exact ⟨continuousOn_continuousTail _ _ hcB _ hcont,
      fun s hs => continuousTail_nonneg _ _ hcB _ hnonneg s hs,
      antitoneOn_continuousTail _ _ hcB _ hcont hnonneg,
      antitoneOn_mul_continuousTail _ _ hcB _ hcont hnonneg⟩
theorem continuousOn_rosserContinuousTerm (n : ℕ) :
    ContinuousOn (rosserContinuousTerm n) (Ioi 0) := (rosserContinuousTerm_properties n).1
theorem rosserContinuousTerm_nonneg (n : ℕ) (s : ℝ) (hs : 0 < s) :
    0 ≤ rosserContinuousTerm n s := (rosserContinuousTerm_properties n).2.1 s hs
theorem antitoneOn_rosserContinuousTerm (n : ℕ) :
    AntitoneOn (rosserContinuousTerm n) (Ioi 0) := (rosserContinuousTerm_properties n).2.2.1
theorem antitoneOn_mul_rosserContinuousTerm (n : ℕ) :
    AntitoneOn (fun s => s * rosserContinuousTerm n s) (Ioi 0) :=
  (rosserContinuousTerm_properties n).2.2.2
theorem rosserContinuousTerm_eq_zero (n : ℕ) (s : ℝ) (hs : (n : ℝ) + 2 ≤ s) :
    rosserContinuousTerm n s = 0 := by
  rcases n with _ | (_ | n)
  · rfl
  · exact continuousTail_eq_zero 0 3 _ s (by norm_num at hs ⊢; exact hs)
  · exact continuousTail_eq_zero _ _ _ s (by push_cast at hs; linarith)
end Chen.LinearSieve
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
noncomputable def exponentialIntegral (t : ℝ) : ℝ :=
  ∫ u in Ioi t, Real.exp (-u) / u
theorem integrableOn_exponentialIntegral (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u => Real.exp (-u) / u) (Ioi t) := by
  apply ((integrableOn_exp_neg_Ioi t).div_const t).mono'
  · exact (Real.measurable_exp.comp measurable_neg |>.div measurable_id).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans ht hu
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hu0)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht hu.le
theorem exponentialIntegral_log_identity (t : ℝ) (ht : 0 < t) :
    exponentialIntegral t = -Real.exp (-t) * Real.log t +
      ∫ u in Ioi t, Real.log u * Real.exp (-u) := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  have hi : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi t) :=
    integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi ht.le)
  have hzero : Tendsto (fun u : ℝ => Real.exp (-u) * Real.log u)
      (𝓝[>] t) (𝓝 (Real.exp (-t) * Real.log t)) :=
    ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      (Real.continuousAt_log ht.ne')).tendsto.mono_left inf_le_left
  have hinfty : Tendsto (fun u : ℝ => Real.exp (-u) * Real.log u) atTop (𝓝 0) := by
    have hlog : (fun u : ℝ => Real.log u) =O[atTop] (fun u => u) :=
      Real.isLittleO_log_id_atTop.isBigO
    have hexp : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one, neg_one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 (by norm_num)
    have ho := hlog.mul (Asymptotics.isBigO_refl (fun u : ℝ => Real.exp (-u)) atTop)
    simpa only [mul_comm] using ho.trans_tendsto hexp
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun u : ℝ => Real.exp (-u)) (u' := fun u => -Real.exp (-u))
    (v := Real.log) (v' := fun u => 1 / u)
    (fun u _ => hd u) (fun u hu => by simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt (lt_trans ht hu)))
    (by simpa only [Pi.mul_def, mul_one_div] using integrableOn_exponentialIntegral t ht)
    (by simpa only [Pi.mul_def, Pi.neg_def, neg_mul, mul_comm] using hi.neg)
    hzero hinfty
  simp only [mul_one_div, neg_mul, integral_neg, zero_sub] at h
  unfold exponentialIntegral
  simpa only [sub_neg_eq_add, mul_comm, neg_mul] using h
theorem tendsto_one_sub_exp_neg_mul_log_zero :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t)) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ => -(Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, neg_zero] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1)).neg
  apply squeeze_zero_norm' ?_ hlog
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
  have ht0 : 0 < t := ht
  have he : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le)]
  have he' : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hl : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1.le
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos he hl)]
  nlinarith [mul_le_mul_of_nonpos_right he' hl]
theorem tendsto_exponentialIntegral_add_log :
    Tendsto (fun t => exponentialIntegral t + Real.log t)
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have htail := integrableOn_log_mul_exp_neg.continuousWithinAt_Ici_primitive_Ioi
  have ht : Tendsto (fun t : ℝ => ∫ u in Ioi t, Real.log u * Real.exp (-u))
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
    rw [← integral_log_mul_exp_neg_eq_neg_eulerMascheroni]
    exact htail.mono Ioi_subset_Ici_self
  have h := tendsto_one_sub_exp_neg_mul_log_zero.add ht
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [exponentialIntegral_log_identity t ht]
  ring
end Chen.LinearSieve
end

section
namespace ChenSections.UpperProduct
open scoped BigOperators
noncomputable section
def primesBelow (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈x⌉₊).filter Nat.Prime
theorem mem_primesBelow {p : ℕ} {x : ℝ} :
    p ∈ primesBelow x ↔ p.Prime ∧ (p:ℝ) < x := by
  simp only [primesBelow, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto
def oddPrimesBelow (x : ℝ) : Finset ℕ := (primesBelow x).filter (fun p => 2 < p)
def sieveFactor (p : ℕ) : ℝ := 1 - 1/((p:ℝ)-1)
def mertensFactor (p : ℕ) : ℝ := 1 - 1/(p:ℝ)
def twinFactor (p : ℕ) : ℝ := 1 - 1/((p:ℝ)-1)^2
def sieveProduct (N : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ (primesBelow x).filter (fun p => ¬ p ∣ N), sieveFactor p
def finiteTwinProduct (x : ℝ) : ℝ := ∏ p ∈ oddPrimesBelow x, twinFactor p
def infiniteTwinProduct : ℝ := ∏' p : Manuscript.OddPrime, twinFactor p.val
def largeDivisorProduct (N : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ (p:ℝ)), sieveFactor p
theorem sieveFactor_eq {p : ℕ} (hp : 2 < p) :
    sieveFactor p = mertensFactor p * twinFactor p := by
  have hr : (2:ℝ) < p := by exact_mod_cast hp
  unfold sieveFactor mertensFactor twinFactor
  field_simp [ne_of_gt (by linarith : 0 < (p:ℝ)-1), ne_of_gt (by linarith : 0 < (p:ℝ))]
  ring
private lemma sieveFactor_pos {p : ℕ} (hp : 2 < p) : 0 < sieveFactor p := by
  have hr : (2:ℝ) < p := by exact_mod_cast hp
  unfold sieveFactor
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).2 (by linarith)
private lemma transfer_factors (S D : Finset ℕ) :
    (∏ p ∈ S \ D, sieveFactor p) * (∏ p ∈ D, sieveFactor p) =
      (∏ p ∈ S, sieveFactor p) * (∏ p ∈ D \ S, sieveFactor p) := by
  have h1 : Disjoint (S \ D) D := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
  have h2 : Disjoint S (D \ S) := Finset.disjoint_left.mpr (fun _ hs hd => (Finset.mem_sdiff.mp hd).2 hs)
  rw [← Finset.prod_union h1, ← Finset.prod_union h2]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto
theorem ordinary_product_factorization (N : ℕ) (x : ℝ)
    (hN : N ≠ 0) (heven : Even N) (hx : 2 < x) :
    sieveProduct N x * Real.log x / Manuscript.singularSeries N =
      (Real.exp Real.eulerMascheroniConstant * Real.log x *
          ∏ p ∈ primesBelow x, mertensFactor p) *
        (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x := by
  let S := oddPrimesBelow x
  let D := N.primeFactors.filter (fun p => 2 < p)
  have hmemD (p : ℕ) : p ∈ D ↔ p.Prime ∧ p ∣ N ∧ 2 < p := by
    simp only [D, Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hN]
    tauto
  have hmemS (p : ℕ) : p ∈ S ↔ p.Prime ∧ (p:ℝ) < x ∧ 2 < p := by
    simp only [S, oddPrimesBelow, Finset.mem_filter, mem_primesBelow]
    tauto
  have htwo : 2 ∣ N := even_iff_two_dvd.mp heven
  have hsurv : (primesBelow x).filter (fun p => ¬ p ∣ N) = S \ D := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_primesBelow, hmemD, hmemS]
    by_cases h : p = 2
    · subst p; simp [htwo]
    · by_cases hp : p.Prime
      · have := hp.two_le
        have hodd : 2 < p := by omega
        simp [hp, hodd]
      · simp [hp]
  have hlarge : D \ S = N.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ (p:ℝ)) := by
    ext p
    simp only [Finset.mem_sdiff, hmemD, hmemS, Finset.mem_filter,
      Nat.mem_primeFactors_of_ne_zero hN]
    by_cases h : (p:ℝ) < x
    · simp [h, not_le.mpr h]; tauto
    · simp [h, le_of_not_gt h]; tauto
  have hmertens : (∏ p ∈ primesBelow x, mertensFactor p) =
      (1/2) * ∏ p ∈ S, mertensFactor p := by
    have heq : primesBelow x = insert 2 S := by
      ext p
      simp only [mem_primesBelow, Finset.mem_insert, hmemS]
      by_cases h : p = 2
      · subst p
        simp [Nat.prime_two, hx]
      · constructor
        · rintro ⟨hp,hpx⟩
          exact Or.inr ⟨hp,hpx,by have := hp.two_le; omega⟩
        · rintro (heq | ⟨hp,hpx,_⟩)
          · contradiction
          · exact ⟨hp,hpx⟩
    have ht : 2 ∉ S := by simp [hmemS]
    rw [heq, Finset.prod_insert ht]
    norm_num [mertensFactor]
  have heuler : (∏ p ∈ S, sieveFactor p) =
      (∏ p ∈ S, mertensFactor p) * finiteTwinProduct x := by
    change _ = (∏ p ∈ S, mertensFactor p) * ∏ p ∈ S, twinFactor p
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => sieveFactor_eq ((hmemS p).mp hp).2.2)
  have hinv : (∏ p ∈ D, ((p:ℝ)-1)/((p:ℝ)-2)) = (∏ p ∈ D, sieveFactor p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hr : (2:ℝ) < p := by exact_mod_cast ((hmemD p).mp hp).2.2
    unfold sieveFactor
    have h : 1-1/((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) := by
      field_simp [ne_of_gt (by linarith : 0 < (p:ℝ)-1)]
      ring
    rw [h, inv_div]
  have hseries : Manuscript.singularSeries N =
      2 * (Real.exp Real.eulerMascheroniConstant)⁻¹ * infiniteTwinProduct *
      (∏ p ∈ D, sieveFactor p)⁻¹ := by
    unfold Manuscript.singularSeries
    rw [Real.exp_neg, ← hinv]
    rfl
  have hv : 0 < ∏ p ∈ D, sieveFactor p :=
    Finset.prod_pos (fun p hp => sieveFactor_pos ((hmemD p).mp hp).2.2)
  have hc : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have hl : (∏ p ∈ D \ S, sieveFactor p) = largeDivisorProduct N x := by rw [hlarge]; rfl
  unfold sieveProduct
  rw [hsurv, hseries, hmertens]
  calc
    _ = ((∏ p ∈ S \ D, sieveFactor p)*(∏ p ∈ D, sieveFactor p)) *
        (Real.exp Real.eulerMascheroniConstant * Real.log x / (2*infiniteTwinProduct)) := by
      field_simp [ne_of_gt hv, ne_of_gt hc, Real.exp_ne_zero]
    _ = _ := by rw [transfer_factors, heuler, hl]; ring
theorem largeDivisorProduct_deviation (N : ℕ) (x : ℝ) (hx : 2 < x) :
    |largeDivisorProduct N x - 1| ≤ N.primeFactors.card / (x-1) := by
  let D := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ (p:ℝ))
  have hp (p : ℕ) (hp : p ∈ D) : 2 < p ∧ x ≤ (p:ℝ) := (Finset.mem_filter.mp hp).2
  have hD : D ⊆ N.primeFactors := Finset.filter_subset _ _
  have hsum : ∑ p ∈ D, 1/((p:ℝ)-1) ≤ N.primeFactors.card / (x-1) := by
    calc
      _ ≤ ∑ _p ∈ D, 1/(x-1) := Finset.sum_le_sum (fun p h =>
        one_div_le_one_div_of_le (by linarith) (by linarith [(hp p h).2]))
      _ = D.card / (x-1) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hD) (by linarith)
  have hl := UpperErrors.product_loss_bound D (fun p => 1/((p:ℝ)-1)) (fun p h =>
    one_div_nonneg.mpr (by linarith [(hp p h).2])) (fun p h =>
      (div_le_one (by linarith [(hp p h).2])).2 (by linarith [(hp p h).2]))
  have hu : (∏ p ∈ D, sieveFactor p) ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun p h => (sieveFactor_pos (hp p h).1).le
    · exact fun p h => sub_le_self _ (one_div_nonneg.mpr (by linarith [(hp p h).2]))
  change |(∏ p ∈ D, sieveFactor p) - 1| ≤ _
  rw [abs_of_nonpos (by linarith)]
  change 1 - ∑ p ∈ D, 1/((p:ℝ)-1) ≤ ∏ p ∈ D, sieveFactor p at hl
  linarith
private lemma twinFactor_pos {p : ℕ} (hp : 2 < p) : 0 < twinFactor p := by
  have hr : (2:ℝ) < p := by exact_mod_cast hp
  unfold twinFactor
  apply sub_pos.mpr
  apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
  nlinarith [sq_nonneg ((p:ℝ)-2)]
private lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 :=
  sub_le_self _ (by positivity)
theorem integer_twin_product (m k : ℕ) (hm : 2 < m) :
    ∏ p ∈ Finset.Ico m (m+k), twinFactor p =
      (((m:ℝ)-2)/((m:ℝ)-1)) * (((m:ℝ)+k-1)/((m:ℝ)+k-2)) := by
  have hr : (2:ℝ) < m := by exact_mod_cast hm
  induction k with
  | zero =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, add_zero]
    field_simp [ne_of_gt (by linarith : 0 < (m:ℝ)-1), ne_of_gt (by linarith : 0 < (m:ℝ)-2)]
  | succ k ih =>
    rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega), ih]
    unfold twinFactor
    push_cast
    have hk : (0:ℝ) ≤ k := by positivity
    field_simp [ne_of_gt (by linarith : 0 < (m:ℝ)-1),
      ne_of_gt (by linarith : 0 < (m:ℝ)+k-1), ne_of_gt (by linarith : 0 < (m:ℝ)+k-2),
      ne_of_gt (by linarith : 0 < (m:ℝ)+(k+1)-2)]
    ring
private lemma tail_lower (t : Finset ℕ) (x : ℝ) (hx : 2 < x)
    (ht : ∀ p ∈ t, x ≤ (p:ℝ)) :
    (x-2)/(x-1) ≤ ∏ p ∈ t, twinFactor p := by
  let m := ⌈x⌉₊
  let k := t.sup id + 1
  have hxm : x ≤ (m:ℝ) := Nat.le_ceil x
  have hmR : (2:ℝ) < m := hx.trans_le hxm
  have hm : 2 < m := by exact_mod_cast hmR
  have hsub : t ⊆ Finset.Ico m (m+k) := by
    intro p hp
    refine Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (ht p hp), ?_⟩
    have : p ≤ t.sup id := Finset.le_sup (f := id) hp
    dsimp [k]; omega
  calc
    (x-2)/(x-1) ≤ ((m:ℝ)-2)/((m:ℝ)-1) :=
      (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)
    _ ≤ ((m:ℝ)-2)/((m:ℝ)-1) * (((m:ℝ)+k-1)/((m:ℝ)+k-2)) := by
      have hk : (0:ℝ) ≤ k := by positivity
      apply le_mul_of_one_le_right (div_nonneg (by linarith) (by linarith))
      exact (one_le_div (by linarith)).2 (by linarith)
    _ = _ := (integer_twin_product m k hm).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp => (twinFactor_pos (lt_of_lt_of_le hm (Finset.mem_Ico.mp hp).1)).le)
      (fun p _ _ => twinFactor_le_one p)
theorem twinProduct_ratio (x : ℝ) (hx : 2 < x) :
    1 ≤ finiteTwinProduct x / infiniteTwinProduct ∧
      finiteTwinProduct x / infiniteTwinProduct ≤ 1 + 1/(x-2) := by
  classical
  have hc : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have hfront : 0 ≤ finiteTwinProduct x := Finset.prod_nonneg
    (fun p hp => (twinFactor_pos (Finset.mem_filter.mp hp).2).le)
  have hsmall (p : ℕ) (hp : p ∈ oddPrimesBelow x) : p.Prime ∧ 2 < p :=
    ⟨(mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hb : ∀ᶠ s : Finset Manuscript.OddPrime in Filter.atTop,
      finiteTwinProduct x * ((x-2)/(x-1)) ≤ ∏ p ∈ s, twinFactor p.val ∧
        (∏ p ∈ s, twinFactor p.val) ≤ finiteTwinProduct x := by
    apply Filter.eventually_atTop.2
    refine ⟨(oddPrimesBelow x).subtype (fun p => p.Prime ∧ 2 < p), ?_⟩
    intro s hs
    let naturals := s.image Subtype.val
    have hinc : oddPrimesBelow x ⊆ naturals := by
      intro p hp
      exact Finset.mem_image.mpr ⟨⟨p,hsmall p hp⟩, hs (Finset.mem_subtype.mpr hp),rfl⟩
    let tail := naturals \ oddPrimesBelow x
    have hpodd (p : ℕ) (hp : p ∈ naturals) : p.Prime ∧ 2 < p := by
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    have htail (p : ℕ) (hp : p ∈ tail) : x ≤ (p:ℝ) := by
      obtain ⟨hn,hs'⟩ := Finset.mem_sdiff.mp hp
      by_contra! hlt
      exact hs' (Finset.mem_filter.mpr ⟨mem_primesBelow.mpr ⟨(hpodd p hn).1,hlt⟩,
        (hpodd p hn).2⟩)
    have split : (∏ p ∈ s, twinFactor p.val) =
        finiteTwinProduct x * ∏ p ∈ tail, twinFactor p := by
      have heq : (∏ p ∈ naturals, twinFactor p) = ∏ p ∈ s, twinFactor p.val :=
        Finset.prod_image (fun p _ q _ h => Subtype.ext h)
      rw [← heq, mul_comm]
      exact (Finset.prod_sdiff (f := twinFactor) hinc).symm
    rw [split]
    constructor
    · exact mul_le_mul_of_nonneg_left (tail_lower tail x hx htail) hfront
    · apply mul_le_of_le_one_right hfront
      apply Finset.prod_le_one₀
      · exact fun p hp => (twinFactor_pos (hpodd p (Finset.mem_sdiff.mp hp).1).2).le
      · exact fun p _ => twinFactor_le_one p
  have hprod : Filter.Tendsto (fun s : Finset Manuscript.OddPrime => ∏ p ∈ s, twinFactor p.val)
      Filter.atTop (nhds infiniteTwinProduct) := Manuscript.oddPrime_product_converges.hasProd
  have hlow := ge_of_tendsto hprod (hb.mono (fun _ h => h.1))
  have hhigh := le_of_tendsto hprod (hb.mono (fun _ h => h.2))
  refine ⟨(one_le_div hc).mpr hhigh, (div_le_iff₀ hc).mpr ?_⟩
  rw [← mul_div_assoc] at hlow
  calc
    finiteTwinProduct x ≤ (infiniteTwinProduct*(x-1))/(x-2) :=
      (le_div_iff₀ (by linarith)).2 ((div_le_iff₀ (by linarith)).1 hlow)
    _ = _ := by field_simp [ne_of_gt (by linarith : 0 < x-2)]; ring
theorem primeFactors_card_le (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have hpower : 2^N.primeFactors.card ≤ N := by
    calc
      2^N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have hpowR : (2:ℝ)^N.primeFactors.card ≤ N := by exact_mod_cast hpower
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h := mul_le_mul_of_nonneg_left (show (0.5:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) N.primeFactors.card)
  linarith
theorem sqrt_above_log (x : ℝ) (hx : 0 < x) (ht : 400 ≤ Real.log x) :
    10^11*Real.log x ≤ Real.sqrt x := by
  have htpos : 0 < Real.log x := by linarith
  have h : (400/24:ℝ)^11 ≤ (Real.log x/24)^11 := by gcongr
  have ha : Real.log x/24 ≤ Real.exp (Real.log x/24) := by
    linarith [Real.add_one_le_exp (Real.log x/24)]
  calc
    _ ≤ (400/24)^11 * (Real.log x/24) := by norm_num; linarith
    _ ≤ (Real.log x/24)^11 * (Real.log x/24) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (Real.log x/24)^12 := by ring
    _ ≤ (Real.exp (Real.log x/24))^12 := by gcongr
    _ = Real.exp (Real.log x / 2) := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; congr 1; ring
theorem ordinary_product_bounds_of_absolute (N : ℕ) (x : ℝ) (hN : N ≠ 0) (heven : Even N)
    (hL : 4600 ≤ Real.log N) (hx : 0 < x) (hxL : 0.089 * Real.log N ≤ Real.log x)
    (hMertens : |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤ 1/10^11) :
    (1-1/10^10) * Manuscript.singularSeries N / Real.log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10) * Manuscript.singularSeries N / Real.log x := by
  have ht : 400 ≤ Real.log x := by linarith
  have htpos : 0 < Real.log x := by linarith
  have hs := sqrt_above_log x hx ht
  have hsq := Real.sq_sqrt hx.le
  have hbig : 10^14 * Real.log x ≤ x := by
    have h := mul_le_mul hs (show 1000 ≤ Real.sqrt x by linarith) (by norm_num)
      (Real.sqrt_nonneg x)
    nlinarith
  have hxr : 2 < x := by linarith
  let M := Real.exp Real.eulerMascheroniConstant * Real.log x * ∏ p ∈ primesBelow x, mertensFactor p
  have hmo : |M-1| ≤ 1/10^11 := hMertens
  have hcr := twinProduct_ratio x hxr
  have hcu : finiteTwinProduct x / infiniteTwinProduct ≤ 1+1/10^11 := by
    refine hcr.2.trans (add_le_add le_rfl ?_)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hdo : |largeDivisorProduct N x-1| ≤ 1/10^11 := by
    refine (largeDivisorProduct_deviation N x hxr).trans ((div_le_iff₀ (by linarith)).2 ?_)
    have hc := primeFactors_card_le N hN
    linarith
  obtain ⟨hml,hmu⟩ := abs_le.mp hmo
  obtain ⟨hdl,hdu⟩ := abs_le.mp hdo
  have hMpos : 0 ≤ M := by linarith
  have hCpos : 0 ≤ finiteTwinProduct x / infiniteTwinProduct := by linarith [hcr.1]
  have hDpos : 0 ≤ largeDivisorProduct N x := by linarith
  have hl : (1-1/10^11) * 1 * (1-1/10^11) ≤
      M * (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x :=
    mul_le_mul (mul_le_mul (by linarith) hcr.1 (by norm_num) hMpos)
      (by linarith) (by norm_num) (mul_nonneg hMpos hCpos)
  have hu : M * (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x ≤
      (1+1/10^11)*(1+1/10^11)*(1+1/10^11) :=
    mul_le_mul (mul_le_mul (by linarith) hcu hCpos (by norm_num))
      (by linarith) hDpos (by norm_num)
  have heq := ordinary_product_factorization N x hN heven hxr
  change _ = M * (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x at heq
  rw [← heq] at hl hu
  have hU := Manuscript.singularSeries_pos N
  constructor
  · exact (div_le_iff₀ htpos).2 ((le_div_iff₀ hU).1 (le_trans (by norm_num) hl))
  · exact (le_div_iff₀ htpos).2 ((div_le_iff₀ hU).1 (le_trans hu (by norm_num)))
theorem ordinary_product_bounds_of_mertens (N : ℕ) (x : ℝ) (hN : N ≠ 0) (heven : Even N)
    (hL : 4600 ≤ Real.log N) (hx : 0 < x) (hxL : 0.089 * Real.log N ≤ Real.log x)
    (hMertens : |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤
        3 * Real.log x / (8 * Real.pi * Real.sqrt x)) :
    (1-1/10^10) * Manuscript.singularSeries N / Real.log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10) * Manuscript.singularSeries N / Real.log x := by
  apply ordinary_product_bounds_of_absolute N x hN heven hL hx hxL
  have hs := sqrt_above_log x hx (by linarith)
  refine hMertens.trans ((div_le_iff₀ (by positivity)).2 ?_)
  have h := mul_le_mul_of_nonneg_right (show 3 ≤ Real.pi from Real.pi_gt_three.le)
    (Real.sqrt_nonneg x)
  norm_num at *
  linarith
def primesAtMost (y : ℝ) : Finset ℕ :=
  (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime
def LeeNosalMertensEstimate : Prop :=
  ∀ y : ℝ, 23.8 ≤ y →
    |Real.exp Real.eulerMascheroniConstant * Real.log y *
        (∏ p ∈ primesAtMost y, mertensFactor p) - 1| ≤
      3 * Real.log y / (8 * Real.pi * Real.sqrt y)
theorem strict_mertens_of_closed (hM : LeeNosalMertensEstimate) {x : ℝ} (hx : 23.8 < x) :
    |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤
      3 * Real.log x / (8 * Real.pi * Real.sqrt x) := by
  have hxpos : 0 < x := by linarith
  let last := ⌈x⌉₊-1
  have hlast : (last:ℝ) < x := by
    apply Nat.lt_ceil.mp
    have h : 0 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hxpos)
    dsimp [last]
    omega
  let P := ∏ p ∈ primesBelow x, mertensFactor p
  have hA : ContinuousAt (fun y : ℝ =>
      |Real.exp Real.eulerMascheroniConstant * Real.log y * P - 1|) x :=
    (((continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).mul continuousAt_const).sub
      continuousAt_const).abs
  have hB : ContinuousAt (fun y : ℝ => 3 * Real.log y / (8 * Real.pi * Real.sqrt y)) x :=
    (continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt) (by positivity)
  apply le_of_tendsto_of_tendsto (hA.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x)))
    (hB.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hlast).filter_mono nhdsWithin_le_nhds] with y hy hmin hlast'
  have hyx : y < x := hy
  have hypos : 0 ≤ y := by linarith
  have hsets : primesAtMost y = primesBelow x := by
    ext p
    simp only [primesAtMost, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hypos, mem_primesBelow]
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨hp,h.trans_lt hyx⟩
    · rintro ⟨hp,hpx⟩
      have hpc : p < ⌈x⌉₊ := Nat.lt_ceil.mpr hpx
      have hpl : p ≤ last := by dsimp [last]; omega
      exact ⟨(by exact_mod_cast hpl : (p:ℝ) ≤ last).trans hlast'.le,hp⟩
  have h := hM y hmin.le
  rwa [hsets] at h
theorem ordinary_product_bounds (hM : LeeNosalMertensEstimate) (N : ℕ) (x : ℝ)
    (hN : N ≠ 0) (heven : Even N) (hL : 4600 ≤ Real.log N) (hx : 0 < x)
    (hxL : 0.089 * Real.log N ≤ Real.log x) :
    (1-1/10^10) * Manuscript.singularSeries N / Real.log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10) * Manuscript.singularSeries N / Real.log x := by
  apply ordinary_product_bounds_of_mertens N x hN heven hL hx hxL
  apply strict_mertens_of_closed hM
  have := Real.log_le_sub_one_of_pos hx
  linarith
end
end ChenSections.UpperProduct
end

section
namespace ChenSections.TailConductor
open Finset DirichletCharacter ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section
def induce (r d : ℕ) (χ : DirichletCharacter ℂ r) : DirichletCharacter ℂ d :=
  if h : r ∣ d then changeLevel h χ else 1
private theorem conductor_fiber {r d : ℕ} [NeZero d] (hr : r ∣ d) (hr1 : r ≠ 1) :
    (primitiveFamily r).image (induce r d) =
      (Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => χ.conductor = r) := by
  classical
  ext χ
  constructor
  · rintro h
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp h
    have hprim : ψ.IsPrimitive := by simpa [primitiveFamily] using hψ
    have he : (induce r d ψ).conductor = r := by
      simp only [induce, dite_eq_left hr, conductor_changeLevel]
      exact hprim
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun hh => by rw [hh, conductor_one] at he; exact hr1 he.symm,
      mem_univ _⟩, he⟩
  · rintro h
    have he := (mem_filter.mp h).2
    subst r
    refine mem_image.mpr ⟨χ.primitiveCharacter, ?_, ?_⟩
    · simpa [primitiveFamily] using χ.primitiveCharacter_isPrimitive
    · simp [induce, χ.conductor_dvd_level, changeLevel_primitiveCharacter]
theorem sum_by_conductor {d : ℕ} [NeZero d] (value : DirichletCharacter ℂ d → ℝ) :
    (∑ χ ∈ Finset.univ.erase 1, value χ) =
      ∑ r ∈ d.divisors.erase 1, ∑ ξ ∈ primitiveFamily r, value (induce r d ξ) := by
  classical
  calc
    _ = ∑ χ ∈ Finset.univ.erase 1, ∑ r ∈ d.divisors.erase 1,
          if χ.conductor = r then value χ else 0 := by
      apply sum_congr rfl; intro χ hχ
      have hc : χ.conductor ∈ d.divisors.erase 1 := mem_erase.mpr
        ⟨fun he => (mem_erase.mp hχ).1 (χ.eq_one_iff_conductor_eq_one.mpr he),
          Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne d⟩⟩
      simp [hc]
    _ = ∑ r ∈ d.divisors.erase 1, ∑ χ ∈ Finset.univ.erase 1,
          if χ.conductor = r then value χ else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl; intro r hr
      have hd := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
      rw [← Finset.sum_filter, ← conductor_fiber hd (mem_erase.mp hr).1, Finset.sum_image]
      intro χ hχ ψ hψ he
      apply changeLevel_injective hd
      simpa [induce, hd] using he
theorem induce_apply {r s : ℕ} (χ : DirichletCharacter ℂ r) (a : ℤ) :
    induce r (r*s) χ (a : ZMod (r*s)) =
      if IsCoprime a (s:ℤ) then χ (a : ZMod r) else 0 := by
  have hr : r ∣ r*s := dvd_mul_right _ _
  simp only [induce, dite_eq_left hr]
  by_cases hu : IsCoprime a ((r*s:ℕ):ℤ)
  · have hs := hu
    rw [Nat.cast_mul] at hs
    rw [ite_eq_left hs.of_mul_right_right, changeLevel_eq_cast_of_dvd' _ _ hu]
  · have hnu : ¬IsUnit (a : ZMod (r*s)) := by
      simpa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm] using hu
    rw [MulChar.map_nonunit _ hnu]
    split_ifs with hs
    · have hnr : ¬IsCoprime a (r:ℤ) := fun h => hu (by rw [Nat.cast_mul]; exact h.mul_right hs)
      have hnu' : ¬IsUnit (a : ZMod r) := by
        simpa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm] using hnr
      rw [χ.map_nonunit hnu']
    · rfl
def column {ι : Type*} {r : ℕ} (indices : Finset ι) (index : ι → ℤ)
    (weight : ι → ℂ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ i ∈ indices, weight i * χ ((index i : ℤ) : ZMod r)
def mask {ι : Type*} (s : ℕ) (index : ι → ℤ) (weight : ι → ℂ) (i : ι) : ℂ :=
  if IsCoprime (index i) (s:ℤ) then weight i else 0
theorem induced_column {ι : Type*} {r s : ℕ} (indices : Finset ι) (index : ι → ℤ)
    (weight : ι → ℂ) (χ : DirichletCharacter ℂ r) :
    column indices index weight (induce r (r*s) χ) =
      column indices index (mask s index weight) χ := by
  unfold column
  apply sum_congr rfl; intro i hi
  rw [induce_apply]
  by_cases h : IsCoprime (index i) (s:ℤ) <;> simp [mask, h]
def cofactors (H : ℕ) := (Icc 1 H).filter fun n : ℕ => Squarefree n ∧ Odd n
def conductors (H s : ℕ) := (Icc 2 (H/s)).filter fun r : ℕ => Squarefree r
private theorem regroup_divisors (H : ℕ) (moduli : Finset ℕ)
    (hm : ∀ d ∈ moduli, Squarefree d ∧ Odd d ∧ d ≤ H)
    (cost : ℕ → ℕ → ℝ) (hcost : ∀ s r, 0 ≤ cost s r) :
    (∑ d ∈ moduli, ∑ r ∈ d.divisors.erase 1, cost (d/r) r) ≤
      ∑ s ∈ cofactors H, ∑ r ∈ conductors H s, cost s r := by
  classical
  let domain := moduli.sigma fun d => d.divisors.erase 1
  let target := (cofactors H).sigma (conductors H)
  let f (x : (Σ _ : ℕ, ℕ)) : (Σ _ : ℕ, ℕ) := ⟨x.1/x.2, x.2⟩
  have hmul (x : Σ _ : ℕ, ℕ) (hx : x ∈ domain) : (x.1 / x.2) * x.2 = x.1 :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_erase.mp (mem_sigma.mp hx).2).2)
  have hmap : domain.image f ⊆ target := by
    intro y hy
    obtain ⟨⟨d,r⟩,hdr,rfl⟩ := mem_image.mp hy
    obtain ⟨hd,hr⟩ := mem_sigma.mp hdr
    have ⟨hsq,ho,hH⟩ := hm d hd
    have hrd := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
    have hpr := Nat.pos_of_mem_divisors (mem_erase.mp hr).2
    change 0 < r at hpr
    have hr1 : r ≠ 1 := (mem_erase.mp hr).1
    have hgt : 2 ≤ r := by omega
    have hc : d/r ∣ d := ⟨r,(Nat.div_mul_cancel hrd).symm⟩
    have hd0 := Nat.pos_of_ne_zero hsq.ne_zero
    have hc0 : 0 < d/r := Nat.div_pos (Nat.le_of_dvd hd0 hrd) hpr
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hc0,(Nat.div_le_self _ _).trans hH⟩,
      hsq.squarefree_of_dvd hc, ho.of_dvd_nat hc⟩, ?_⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hgt, (Nat.le_div_iff_mul_le hc0).mpr ?_⟩,
      hsq.squarefree_of_dvd hrd⟩
    rwa [mul_comm, Nat.div_mul_cancel hrd]
  have hinj : Set.InjOn f (↑domain : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨d,r⟩ hd ⟨e,t⟩ he h
    have ht : r=t := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
    subst t
    have hde : d/r=e/r := congrArg Sigma.fst h
    have hd' : d/r*r=d := hmul ⟨d,r⟩ hd
    have he' : e/r*r=e := hmul ⟨e,r⟩ he
    rw [hde, he'] at hd'
    cases hd'; rfl
  calc
    _ = ∑ x ∈ domain, cost (x.1/x.2) x.2 := sum_sigma' .. 
    _ = ∑ y ∈ domain.image f, cost y.1 y.2 := by rw [Finset.sum_image hinj]
    _ ≤ ∑ y ∈ target, cost y.1 y.2 := Finset.sum_le_sum_of_subset_of_nonneg hmap
      (fun y _ _ => hcost _ _)
    _ = _ := (sum_sigma' ..).symm
def primitiveColumnCost {ι κ : Type*} (left : Finset ι) (right : Finset κ)
    (x : ι → ℤ) (y : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ) (s r : ℕ) : ℝ :=
  (∑ χ ∈ primitiveFamily r, ‖column left x (mask s x a) χ‖ * ‖column right y (mask s y b) χ‖)
      / r.totient / s.totient
theorem nonprincipal_to_primitive {ι κ : Type*} (left : Finset ι) (right : Finset κ)
    (x : ι → ℤ) (y : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ)
    (H : ℕ) (moduli : Finset ℕ) (hm : ∀ d ∈ moduli, Squarefree d ∧ Odd d ∧ d ≤ H) :
    (∑ d ∈ moduli, (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
      ‖column left x a χ‖ * ‖column right y b χ‖) / (d.totient:ℝ)) ≤
      ∑ s ∈ cofactors H, ∑ r ∈ conductors H s, primitiveColumnCost left right x y a b s r := by
  classical
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun d hd => ?_)))
    (regroup_divisors H moduli hm (primitiveColumnCost left right x y a b)
      (fun s r => by unfold primitiveColumnCost; positivity))
  let : NeZero d := ⟨(hm d hd).1.ne_zero⟩
  refine Eq.trans (congrArg (· / (d.totient : ℝ))
    ((Finset.sum_congr (by ext; simp) (fun _ _ => rfl)).trans
      (sum_by_conductor (d := d) (fun χ => ‖column left x a χ‖ * ‖column right y b χ‖)))) ?_
  rw [sum_div]
  apply sum_congr rfl
  intro r hr
  have hrd := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
  have hpr := Nat.pos_of_mem_divisors (mem_erase.mp hr).2
  have hsq := (hm d hd).1
  obtain ⟨s,rfl⟩ := hrd
  have hc := Nat.coprime_of_squarefree_mul hsq
  rw [Nat.totient_mul hc, Nat.cast_mul, Nat.mul_div_cancel_left _ hpr]
  simp only [induced_column, primitiveColumnCost, div_div]
end
end ChenSections.TailConductor
end

section
namespace ChenSections.TailHarmonic
open Finset Real
noncomputable section
def primeWeight (p : ℕ) : ℝ := 1/((p:ℝ)*((p:ℝ)-1))
private theorem primeWeight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeWeight p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
private theorem consecutive_weight (a k : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Ico a (a+k), primeWeight n = 1/((a:ℝ)-1) - 1/((a:ℝ)+k-1) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih, primeWeight]
    push_cast
    have hk : 0 ≤ (k:ℝ) := by positivity
    have h₁ : (a:ℝ)+k-1 ≠ 0 := by linarith
    have h₂ : (a:ℝ)+k ≠ 0 := by linarith
    have h₃ : (a:ℝ)+ (k+1)-1 ≠ 0 := by linarith
    field_simp
    ring
private theorem finite_weight_le (s : Finset ℕ) {a : ℕ} (ha : 2 ≤ a)
    (hs : ∀ n ∈ s, a ≤ n) : ∑ n ∈ s, primeWeight n ≤ 1/((a:ℝ)-1) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [sum_empty]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    exact div_nonneg zero_le_one (by linarith)
  · let b := s.max' hne + 1
    have hsub : s ⊆ Ico a (a+b) := fun n hn => mem_Ico.mpr ⟨hs n hn, by
      have := s.le_max' n hn
      dsimp [b]; omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ =>
      primeWeight_nonneg (ha.trans (mem_Ico.mp hn).1))).trans ?_
    rw [consecutive_weight _ _ ha]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    have : 0 ≤ (b:ℝ) := by positivity
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
theorem finite_euler_product (s : Finset ℕ) {a : ℕ} (ha : 2 ≤ a)
    (hs : ∀ p ∈ s, a ≤ p) :
    ∏ p ∈ s, (1 + primeWeight p) ≤ Real.exp (1/((a:ℝ)-1)) := by
  calc
    _ ≤ ∏ p ∈ s, Real.exp (primeWeight p) := by
      exact Finset.prod_le_prod₀ (fun p h => by have := primeWeight_nonneg (ha.trans (hs p h)); positivity)
        (fun p _ => by linarith [Real.add_one_le_exp (primeWeight p)])
    _ = Real.exp (∑ p ∈ s, primeWeight p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (finite_weight_le s ha hs)
private theorem sqfree_totient {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  have h' : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    have h0 := Nat.pos_of_ne_zero hn.ne_zero
    exact Nat.eq_of_mul_eq_mul_right h0 (by simpa [mul_comm] using h)
  rw [h', Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
private theorem sqfree_weight {n : ℕ} (hn : Squarefree n) :
    1/((n:ℝ)*n.totient) = ∏ p ∈ n.primeFactors, primeWeight p := by
  have hnum : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hn).symm
  rw [sqfree_totient hn, hnum, ← Finset.prod_mul_distrib]
  unfold primeWeight
  calc
    _ = (∏ _p ∈ n.primeFactors, (1:ℝ)) / ∏ p ∈ n.primeFactors, (p:ℝ)*((p:ℝ)-1) := by simp
    _ = _ := (Finset.prod_div_distrib (fun _ : ℕ => (1:ℝ)) (fun p : ℕ => (p:ℝ)*((p:ℝ)-1))).symm
theorem squarefree_weight_lt_three (s : Finset ℕ) (hs : ∀ n ∈ s, Squarefree n) :
    (∑ n ∈ s, 1/((n:ℝ)*n.totient)) < 3 := by
  classical
  let primes := s.biUnion Nat.primeFactors
  have hp : ∀ p ∈ primes, p.Prime := by
    intro p h
    obtain ⟨n,_,hn⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors hn
  have ht : s.image Nat.primeFactors ⊆ primes.powerset := by
    intro t ht
    rcases mem_image.mp ht with ⟨n,hn,rfl⟩
    exact mem_powerset.mpr fun p h => mem_biUnion.mpr ⟨n,hn,h⟩
  calc
    _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, primeWeight p := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun n hn => sqfree_weight (hs n hn)
      · intro n hn m hm h
        simpa only [Nat.prod_primeFactors_of_squarefree (hs n hn),
          Nat.prod_primeFactors_of_squarefree (hs m hm)] using
          congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) h
    _ ≤ ∑ t ∈ primes.powerset, ∏ p ∈ t, primeWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg ht fun t h _ => Finset.prod_nonneg fun p h' =>
        primeWeight_nonneg (hp p (mem_powerset.mp h h')).two_le
    _ = ∏ p ∈ primes, (1+primeWeight p) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (1/((2:ℝ)-1)) := finite_euler_product primes (a := 2) (by decide)
      (fun p h => (hp p h).two_le)
    _ < 3 := by norm_num; linarith [Real.exp_one_lt_d9]
private theorem odd_harmonic {H : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, Odd n ∧ n ≤ H) :
    (∑ n ∈ s, 1/(n:ℝ)) ≤ 1 + (1 + Real.log H)/2 := by
  classical
  let t := s.erase 1
  have h₁ : (∑ n ∈ s, 1/(n:ℝ)) ≤ 1 + ∑ n ∈ t, 1/(n:ℝ) := by
    by_cases h : 1 ∈ s
    · rw [← Finset.sum_erase_add _ _ h]
      simp only [Nat.cast_one, div_one]
      dsimp [t]; linarith
    · simp [t, Finset.erase_eq_of_notMem h]
  have hodd (n : ℕ) (hn : n ∈ t) := (hs n (mem_erase.mp hn).2).1
  have hhalf (n : ℕ) (hn : n ∈ t) : 1 ≤ n/2 := by
    rcases hodd n hn with ⟨k,hk⟩
    have := (mem_erase.mp hn).1
    omega
  have hsub : t.image (fun n => n/2) ⊆ Icc 1 H := by
    intro j hj
    rcases mem_image.mp hj with ⟨n,hn,rfl⟩
    exact mem_Icc.mpr ⟨hhalf n hn, (Nat.div_le_self _ _).trans (hs n (mem_erase.mp hn).2).2⟩
  have hle : ∑ n ∈ t, 1/(n:ℝ) ≤ (∑ j ∈ Icc 1 H, 1/(j:ℝ))/2 := by
    calc
      _ ≤ ∑ n ∈ t, (1/((n/2 : ℕ) : ℝ))/2 := by
        apply sum_le_sum; intro n hn
        have hp : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast hhalf n hn
        have hpn : (0:ℝ) < n := by
          obtain ⟨k,hk⟩ := hodd n hn
          exact_mod_cast (by omega : 0 < n)
        have hmul : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
        rw [div_div]
        apply (div_le_div_iff₀ hpn (by positivity)).mpr
        linarith
      _ = (∑ j ∈ t.image (fun n : ℕ => (n/2:ℕ)), 1/(j:ℝ))/2 := by
        rw [sum_div, sum_image]
        intro a ha b hb he
        change a/2 = b/2 at he
        obtain ⟨i,hi⟩ := hodd a ha
        obtain ⟨j,hj⟩ := hodd b hb
        omega
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1/(n:ℝ))
          hsub (fun _ _ _ => by positivity)
  have hh := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [one_div] at hle h₁ ⊢
  linarith
private theorem odd_multiple_harmonic {H d : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Odd n ∧ n ≤ H ∧ d ∣ n) :
    ∑ n ∈ s, 1/(n:ℝ) ≤ (1 + (1 + Real.log H)/2) / d := by
  classical
  have hmul (n : ℕ) (hn : n ∈ s) : n/d*d=n := Nat.div_mul_cancel (hs n hn).2.2
  have h := odd_harmonic (s.image fun n => n/d) (H := H) (by
    intro j hj
    rcases mem_image.mp hj with ⟨n,hn,rfl⟩
    exact ⟨(hs n hn).1.of_dvd_nat ⟨d,(hmul n hn).symm⟩, (Nat.div_le_self _ _).trans (hs n hn).2.1⟩)
  have he : (∑ n ∈ s, 1/(n:ℝ)) =
      (∑ j ∈ s.image (fun n => n/d), 1/(j:ℝ))/d := by
    rw [sum_div, sum_image]
    · apply sum_congr rfl; intro n hn
      rw [div_div, ← Nat.cast_mul, hmul n hn]
    · intro a ha b hb hab
      change a/d = b/d at hab
      rw [← hmul a ha, ← hmul b hb, hab]
  rw [he]
  exact div_le_div_of_nonneg_right h (by positivity)
private def divisorWeight (p : ℕ) : ℝ := 1/((p:ℝ)-1)
private theorem divisor_expand {n : ℕ} (hn : Squarefree n) :
    1/(n.totient:ℝ) =
      (1/(n:ℝ)) * ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, divisorWeight p := by
  rw [← Finset.prod_one_add]
  have hnum : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hn).symm
  rw [sqfree_totient hn, hnum]
  simp only [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  unfold divisorWeight
  field_simp; ring
theorem odd_reciprocal_totient {H : ℕ} (hH : 10 ≤ Real.log H) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Squarefree n ∧ Odd n ∧ n ≤ H) :
    (∑ n ∈ s, 1/(n.totient:ℝ)) ≤ 1.1 * Real.log H := by
  classical
  let primes := s.biUnion Nat.primeFactors
  have hp (p : ℕ) (h : p ∈ primes) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp h
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd := (hs n hn).2.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rcases hodd with ⟨k,hk⟩
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hsub (n : ℕ) (hn : n ∈ s) : n.primeFactors ⊆ primes :=
    fun p h => mem_biUnion.mpr ⟨n,hn,h⟩
  let Hodd := 1 + (1 + Real.log H)/2
  have hHodd : 0 ≤ Hodd := by dsimp [Hodd]; linarith
  calc
    _ = ∑ n ∈ s, ∑ t ∈ primes.powerset, if t ⊆ n.primeFactors then
        (∏ p ∈ t, divisorWeight p) * (1/(n:ℝ)) else 0 := by
      apply sum_congr rfl; intro n hn
      rw [divisor_expand (hs n hn).1, ← sum_filter]
      have hf : primes.powerset.filter (fun t => t ⊆ n.primeFactors) = n.primeFactors.powerset := by
        ext t
        simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        exact fun h => h.trans (hsub n hn)
      rw [hf, ← sum_mul, mul_comm]
    _ = ∑ t ∈ primes.powerset, (∏ p ∈ t, divisorWeight p) *
      (∑ n ∈ s.filter (fun n : ℕ => t ⊆ n.primeFactors), 1/(n:ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl; intro t ht
      rw [mul_sum, sum_filter]
    _ ≤ ∑ t ∈ primes.powerset, (∏ p ∈ t, divisorWeight p) * (Hodd/(∏ p ∈ t, p : ℕ)) := by
      apply sum_le_sum; intro t ht
      have hb := mem_powerset.mp ht
      apply mul_le_mul_of_nonneg_left
      · apply odd_multiple_harmonic (Finset.prod_pos fun p h => (hp p (hb h)).1.pos)
        intro n hn
        obtain ⟨hns,htn⟩ := mem_filter.mp hn
        exact ⟨(hs n hns).2.1, (hs n hns).2.2, (Finset.prod_dvd_prod_of_subset _ _ _ htn).trans
          n.prod_primeFactors_dvd⟩
      · exact Finset.prod_nonneg fun p h => by
          have hi : (3:ℝ) ≤ p := by exact_mod_cast (hp p (hb h)).2
          exact div_nonneg zero_le_one (by linarith)
    _ = Hodd * ∏ p ∈ primes, (1+primeWeight p) := by
      rw [prod_one_add, mul_sum]
      apply sum_congr rfl; intro t ht
      rw [Nat.cast_prod]
      have he : (∏ p ∈ t, divisorWeight p)/(∏ p ∈ t, (p:ℝ)) = ∏ p ∈ t, primeWeight p := by
        rw [← prod_div_distrib]
        apply prod_congr rfl; intro p hp
        unfold divisorWeight primeWeight
        rw [div_div, mul_comm]
      rw [← he]; ring
    _ ≤ Hodd * Real.exp (1/((3:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left (finite_euler_product primes (a := 3) (by decide)
        (fun p h => (hp p h).2)) hHodd
    _ ≤ _ := by
      have he : Real.exp (1/((3:ℝ)-1)) ≤ 1.65 := by
        have hj := Real.exp_bound' (x := (1/2:ℝ)) (by norm_num) (by norm_num) (n := 7) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hj ⊢
        linarith
      have hh := mul_le_mul_of_nonneg_left he hHodd
      dsimp [Hodd] at hh ⊢
      linarith
end
end ChenSections.TailHarmonic
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators Classical
 theorem sum_units_eq_sum_ite {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, f u) = ∑ x : ZMod q, if IsUnit x then f x else 0 := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, f x := by
      apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      · intro u _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact u.isUnit
      · intro u _ v _ huv
        exact Units.val_injective huv
      · intro x hx
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨u, Finset.mem_univ _, hu⟩
      · intro _ _
        rfl
    _ = _ := by rw [Finset.sum_filter]
 theorem primitive_unit_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (a : ZMod q) :
    (∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((u : ZMod q) * a)) =
      χ⁻¹ a * gaussSum χ ZMod.stdAddChar := by
  rw [sum_units_eq_sum_ite (fun x : ZMod q => χ x * ZMod.stdAddChar (x * a))]
  have he : (∑ x : ZMod q, if IsUnit x then χ x * ZMod.stdAddChar (x * a) else 0) =
      ∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, χ.map_nonunit hx, zero_mul]
  rw [he]
  have hg := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ a
  simpa only [gaussSum, AddChar.mulShift_apply, mul_comm a] using hg
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem complex_diagonal_quadratic (d : ι → ℝ) (u : ι → ℂ) :
    star u ⬝ᵥ ((Matrix.diagonal (fun s => (d s : ℂ))) *ᵥ u) =
      ((∑ s, d s * ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro s _
  rw [show star (u s) * ((d s : ℂ) * u s) = (d s : ℂ) * (star (u s) * u s) by ring,
    Complex.star_def, Complex.conj_mul']
omit [DecidableEq ι] in
 theorem complex_self_quadratic (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ s, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro s _
  simpa only [Complex.star_def] using Complex.conj_mul' (u s)
 theorem kernel_eigenvalue_bound (h k : ι → ι → ℝ)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (hskew : ∀ i j, h i j = -h j i) (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t))
    (B μ : ℝ) (hrow : ∀ s, (∑ r, h r s ^ 2) + 2 * ∑ r, |h s r * k s r| ≤ B)
    (u : ι → ℂ) (hu : 0 < ∑ s, ‖u s‖ ^ 2)
    (heig : imaginaryKernelMatrix h *ᵥ u = (μ : ℂ) • u) : μ ^ 2 ≤ B := by
  let A := imaginaryKernelMatrix h
  let D := Matrix.diagonal (fun s => ((∑ r, k r s : ℝ) : ℂ))
  let V : Matrix ι ι ℂ := Matrix.of (fun s t => ((h s t * k s t : ℝ) : ℂ))
  have hA : A.IsHermitian := imaginaryKernelMatrix_hermitian h hskew
  have hcomm := hermitian_eigenvector_commutator hA D u μ heig
  have hsq : star u ⬝ᵥ ((A * A) *ᵥ u) =
      ((μ ^ 2 * ∑ s, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul, dotProduct_smul,
      complex_self_quadratic]
    push_cast
    simp only [smul_eq_mul, pow_two]
  have hidentity := imaginaryKernelMatrix_square h k hdiag kdiag hskew kskew htriple
  change A * A = Matrix.diagonal (fun s => ((∑ r, h r s ^ 2 : ℝ) : ℂ)) -
    Complex.I • (D * A - A * D) + (2 : ℂ) • V at hidentity
  rw [hidentity, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, hcomm, smul_zero, sub_zero, smul_mulVec, dotProduct_smul,
    complex_diagonal_quadratic] at hsq
  have hreal := congrArg Complex.re hsq
  have htwo (z : ℂ) : ((2 : ℂ) • z).re = 2 * z.re := by simp [smul_eq_mul, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, htwo] at hreal
  have hsym : ∀ s t, h s t * k s t = h t s * k t s := by
    intro s t
    rw [hskew s t, kskew s t]
    ring
  have hv := real_symmetric_quadratic_upper (fun s t => h s t * k s t) hsym u
  have hvr : (star u ⬝ᵥ (V *ᵥ u)).re ≤
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |h s t * k s t| :=
    (Complex.re_le_norm _).trans hv
  have hsum : (∑ s, (∑ r, h r s ^ 2) * ‖u s‖ ^ 2) +
      2 * (∑ s, ‖u s‖ ^ 2 * ∑ r, |h s r * k s r|) ≤
        B * ∑ s, ‖u s‖ ^ 2 := by
    calc
      _ = ∑ s, ‖u s‖ ^ 2 * ((∑ r, h r s ^ 2) + 2 * ∑ r, |h s r * k s r|) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro s _
          ring
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ ≤ ∑ s, ‖u s‖ ^ 2 * B := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hrow s) (sq_nonneg _))
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hfinal : μ ^ 2 * (∑ s, ‖u s‖ ^ 2) ≤ B * (∑ s, ‖u s‖ ^ 2) := by
    nlinarith
  exact (mul_le_mul_iff_left₀ hu).mp hfinal
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
noncomputable def centeredCircleRemainder (t : ℝ) : ℝ := t - (⌊t + 1 / 2⌋ : ℤ)
def CircleSeparated {ι : Type*} (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ s t, s ≠ t → ∀ m : ℤ, δ ≤ |x s - x t - m|
 theorem centeredCircleRemainder_bounds (t : ℝ) :
    -(1 / 2) ≤ centeredCircleRemainder t ∧ centeredCircleRemainder t < 1 / 2 := by
  have hl := Int.floor_le (t + 1 / 2)
  have hu := Int.lt_floor_add_one (t + 1 / 2)
  dsimp [centeredCircleRemainder]
  constructor <;> linarith
 theorem circleSeparated_sine_ne_zero {ι : Type*} (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hx : CircleSeparated x δ) {s t : ι} (hst : s ≠ t) :
    Real.sin (Real.pi * (x s - x t)) ≠ 0 := by
  intro hz
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
  have he : x s - x t - (m : ℝ) = 0 := by nlinarith [Real.pi_pos]
  have hh := hx s t hst m
  rw [he, abs_zero] at hh
  linarith
 theorem circleSeparated_remainders {ι : Type*} (x : ι → ℝ) (δ : ℝ)
    (hx : CircleSeparated x δ) (center s t : ι) (hst : s ≠ t) :
    δ ≤ |centeredCircleRemainder (x s - x center) -
      centeredCircleRemainder (x t - x center)| := by
  have hh := hx s t hst (⌊x s - x center + 1 / 2⌋ - ⌊x t - x center + 1 / 2⌋)
  push_cast at hh
  convert hh using 1; congr 1; dsimp [centeredCircleRemainder]; ring
 theorem circleSeparated_inverse_square_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ) (center : ι) :
    (∑ s ∈ Finset.univ.erase center,
      1 / centeredCircleRemainder (x s - x center) ^ 2) ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  let F := Finset.univ.erase center
  let r := fun s => centeredCircleRemainder (x s - x center)
  let S := F.image r
  have hfirst (s : ι) (hs : s ∈ F) : δ ≤ |r s| :=
    hx s center (Finset.mem_erase.mp hs).1 ⌊x s - x center + 1 / 2⌋
  have hinj : Set.InjOn r F := by
    intro s hs t ht he
    by_contra hst
    have hb := circleSeparated_remainders x δ hx center s t hst
    change δ ≤ |r s - r t| at hb
    rw [he, sub_self, abs_zero] at hb
    linarith
  have hb := separated_set_inverse_squares S δ hδ (by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact hfirst s hs) (by
    intro y hy z hz hyz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact circleSeparated_remainders x δ hx center s t (fun hst => hyz (congrArg r hst)))
  have he : (∑ y ∈ S, 1 / y ^ 2) = ∑ s ∈ F, 1 / (r s) ^ 2 := by
    exact Finset.sum_image hinj
  rwa [he] at hb
end Ostmann
end OAI
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set UpperLabels
open scoped ENNReal
private def realDensity (g : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  (endpoint g (k+1) / g k) / t^2
private theorem density_nonneg (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (k : ℕ) (t : ℝ) : 0 ≤ realDensity g k t :=
  div_nonneg (div_nonneg (endpoint_pos g hg' _).le (hg k).le) (sq_nonneg t)
private theorem density_integrable (g : ℕ → ℝ) (hg' : ∀ i, g i < 1) (k : ℕ) :
    Integrable (realDensity g k) (volume.restrict (window g k)) := by
  have hc : ContinuousOn (realDensity g k) (Icc (endpoint g (k+1)) (endpoint g k)) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero _ ((endpoint_pos g hg' _).trans_le ht.1).ne'
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
private theorem ofReal_prod {ι : Type*} (I : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ I, f i) = ∏ i ∈ I, ENNReal.ofReal (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.prod_insert hi, ENNReal.ofReal_mul (hf i), ih]
private theorem realProdMono {ι : Type*} (I : Finset ι) {f h : ι → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hfh : ∀ k, f k ≤ h k) : (∏ k ∈ I, f k) ≤ ∏ k ∈ I, h k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact mul_le_mul (hfh i) ih (Finset.prod_nonneg fun k _ => hf k) ((hf i).trans (hfh i))
theorem labelProductMeasure {d : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (a : Fin d → ℕ) :
    Measure.pi (fun k => labelMeasure g (a k)) =
      ((volume : Measure (Fin d → ℝ)).restrict (univ.pi (fun k => window g (a k)))).withDensity
        (fun x => ENNReal.ofReal (∏ k, realDensity g (a k) (x k))) := by
  classical
  let (k : Fin d) : IsProbabilityMeasure (labelMeasure g (a k)) :=
    ⟨labelMeasure_univ g hg hg' (a k)⟩
  change Measure.pi _ = ((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict _).withDensity _
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro B hB
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB), Measure.restrict_pi_pi]
  have hint (k : Fin d) : Integrable (realDensity g (a k))
      ((volume.restrict (window g (a k))).restrict (B k)) := (density_integrable g hg' _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ (fun x => Finset.prod_nonneg fun k _ => density_nonneg g hg hg' _ _)),
    integral_fintype_prod_eq_prod, ofReal_prod _ _
      (fun k => integral_nonneg (density_nonneg g hg hg' (a k)))]
  apply Finset.prod_congr rfl
  intro k _
  rw [ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all _ (density_nonneg g hg hg' _))]
  exact (withDensity_apply _ (hB k)).symm
def prefixTest {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  (∑ k ∈ Finset.Iic j, x k) + 2*x j
def firstRejection (n : ℕ) (s : ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | s ≤ prefixTest x (Fin.last n)} ∩
    ⋂ j : Fin (n+1), if j < Fin.last n ∧ j.val % 2 = n % 2 then
      {x | prefixTest x j < s} else univ
theorem measurable_firstRejection (n : ℕ) (s : ℝ) : MeasurableSet (firstRejection n s) := by
  have hm (j : Fin (n+1)) : Measurable (fun x : Fin (n+1) → ℝ => prefixTest x j) := by
    unfold prefixTest
    fun_prop
  refine (measurableSet_le measurable_const (hm _)).inter (MeasurableSet.iInter fun j => ?_)
  split
  · exact measurableSet_lt (hm j) measurable_const
  · exact MeasurableSet.univ
def prefixBox {n : ℕ} (g : ℕ → ℝ) (a : Fin (n+1) → ℕ) : Set (Fin (n+1) → ℝ) :=
  univ.pi (fun k => window g (a k))
def prefixSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {x | StrictAnti x ∧ (∀ k, 0 < x k) ∧ (∀ k, x k ≤ 1)}
def prefixKernel {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ k : Fin n, (x k.castSucc)⁻¹) * (x (Fin.last n)^2)⁻¹)
def prefixCoefficient {n : ℕ} (g : ℕ → ℝ) (a : Fin (n+1) → ℕ) : ℝ :=
  (∏ k : Fin n, g (a k.castSucc)) * (g (a (Fin.last n)) / endpoint g (a (Fin.last n)+1))
theorem prefixDensity_le {n : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (a : Fin (n+1) → ℕ) (x : Fin (n+1) → ℝ) (hx : x ∈ prefixBox g a) :
    ENNReal.ofReal (prefixCoefficient g a) * ENNReal.ofReal (∏ k, realDensity g (a k) (x k))
      ≤ prefixKernel x := by
  have hw (k : Fin (n+1)) := hx k (Set.mem_univ k)
  have hp (k : Fin (n+1)) := (endpoint_pos g hg' _).trans (hw k).1
  have hc : 0 ≤ prefixCoefficient g a := mul_nonneg
    (Finset.prod_nonneg fun k _ => (hg _).le) (div_nonneg (hg _).le (endpoint_pos g hg' _).le)
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hlast : g (a (Fin.last n)) / endpoint g (a (Fin.last n)+1) *
      realDensity g (a (Fin.last n)) (x (Fin.last n)) = (x (Fin.last n)^2)⁻¹ := by
    unfold realDensity
    field_simp [(endpoint_pos g hg' _).ne', (hg _).ne', (hp _).ne']
  have hi (k : Fin n) :
      g (a k.castSucc) * realDensity g (a k.castSucc) (x k.castSucc) ≤ (x k.castSucc)⁻¹ := by
    simpa only [realDensity, div_eq_mul_inv] using
      UpperMass.primeLabelDensityBound (hg _) (hp k.castSucc) (hw k.castSucc).1.le
  calc
    _ = (∏ k : Fin n, g (a k.castSucc) * realDensity g (a k.castSucc) (x k.castSucc)) *
          (g (a (Fin.last n)) / endpoint g (a (Fin.last n)+1) *
            realDensity g (a (Fin.last n)) (x (Fin.last n))) := by
      rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      unfold prefixCoefficient
      ring
    _ ≤ _ := by
      rw [hlast]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sq_nonneg _))
      exact realProdMono Finset.univ (fun k => mul_nonneg (hg _).le (density_nonneg g hg hg' _ _)) hi
theorem finitePrefixRejections_le {n : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (tuples : Finset (Fin (n+1) → ℕ))
    (hord : ∀ a ∈ tuples, StrictMono a) :
    (∑ a ∈ tuples, ENNReal.ofReal (prefixCoefficient g a) *
      (Measure.pi (fun k => labelMeasure g (a k))) (firstRejection n s)) ≤
      ∫⁻ x in firstRejection n s ∩ prefixSimplex n, prefixKernel x := by
  classical
  let boxes := fun a : Fin (n+1) → ℕ => firstRejection n s ∩ prefixBox g a
  have hm (a : Fin (n+1) → ℕ) : MeasurableSet (boxes a) :=
    (measurable_firstRejection n s).inter (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
  have hbox (a : Fin (n+1) → ℕ) :
      ENNReal.ofReal (prefixCoefficient g a) * (Measure.pi (fun k => labelMeasure g (a k)))
        (firstRejection n s) ≤ ∫⁻ x in boxes a, prefixKernel x := by
    rw [labelProductMeasure g hg hg', withDensity_apply _ (measurable_firstRejection n s),
      Measure.restrict_restrict (measurable_firstRejection n s),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (hm a) (fun x hx => prefixDensity_le g hg hg' a x hx.2)
  have hd : Set.PairwiseDisjoint (↑tuples) boxes := by
    intro a _ b _ hne
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hne (funext fun k => uniqueWindow g hg hg' (ha.2 k (mem_univ k)) (hb.2 k (mem_univ k)))
  calc
    _ ≤ ∑ a ∈ tuples, ∫⁻ x in boxes a, prefixKernel x := Finset.sum_le_sum (fun a _ => hbox a)
    _ = ∫⁻ x in ⋃ a ∈ tuples, boxes a, prefixKernel x :=
      (lintegral_biUnion_finset hd (fun a _ => hm a) _).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      intro x hx
      obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp hx
      have hw (k : Fin (n+1)) := hb.2 k (mem_univ k)
      have hanti := endpoint_antitone g hg hg'
      exact ⟨hb.1, fun i j hij => ((hw j).2.trans (hanti (hord a ha hij))).trans_lt (hw i).1,
        fun k => (endpoint_pos g hg' _).trans (hw k).1,
        fun k => (hw k).2.trans (hanti (Nat.zero_le _))⟩
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperBranchMass
open Real UpperMassProof UpperSieveIntegrals
open UpperQuadrature (height integrand)
theorem sieve_profile {r : ℝ} (hr : r ∈ Set.Icc 1 (sieveParameter-1)) :
    r*upperFunction r = sieveConstant*upperProfile r :=
  profile_of_delay_equations _ _ (exp eulerMascheroniConstant)
    (fun _ hu => upper_initial hu) (fun _ hu => lower_delay hu.1)
    (fun _ hu => upper_delay hu.1) r hr
theorem function_integrals :
    sieveParameter*lowerFunction sieveParameter/(2*exp eulerMascheroniConstant) =
      log (sieveParameter-1) + (∫ x in (0:ℝ)..(height:ℝ), integrand 0 x) ∧
    sieveParameter/(2*exp eulerMascheroniConstant)*
      (∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) =
      log ((sieveParameter-1)*(1/3)/(0.4786-1/3)) +
        (∫ x in (0:ℝ)..(height:ℝ), integrand 1 x) :=
  sieve_integral_identities _ _ _ (exp_pos _) (fun _ h => sieve_profile h)
    (lower_delay (by norm_num [sieveParameter]))
theorem main_budgets (L : ℝ) (hL : 4600 ≤ L) :
    11.2273 < (1-10^(-10:ℤ))/0.089*lowerFunction (0.4786/0.089) ∧
    (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ))) *
       ((∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) +
          2*upperFunction ((0.4786-1/3)/0.089)/L^2) < 9.0704 ∧
    (1+10^(-10:ℤ))*upperFunction (0.474/(1/3))/(2*(1/3))*1.0001*(1+4/L) *
       ((∫ u in (0.089:ℝ)..(1/3:ℝ), log (2-3*u)/(u*(1-u))) + 2/L^2 +
         (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)) < 2.1090 := by
  have hswitch := lt_of_le_of_lt (SwitchedIntegral.integral_le_eight_terms (by norm_num)
    (by norm_num) (le_refl (1/3 : ℝ))) UpperPositivity.switched_polynomial_bound
  obtain ⟨h0,h1,h2⟩ := UpperDecay.uniform_main_budget hL EulerGamma.exp_gamma_bounds.1.le
    EulerGamma.exp_gamma_bounds.2.le UpperQuadrature.log_integrals.1.le
    UpperQuadrature.log_integrals.2.le hswitch.le
  obtain ⟨hI₀,hI₁⟩ := function_integrals
  have hF₁ := upper_initial (s := (0.4786-1/3)/0.089) (by constructor <;> norm_num)
  have hF₂ := upper_initial (s := 0.474/(1/3)) (by constructor <;> norm_num)
  unfold sieveConstant at hF₁ hF₂
  unfold sieveParameter at hI₀ hI₁
  have hE := exp_pos eulerMascheroniConstant
  have hL₀ : 0 < L := by linarith
  unfold UpperDecay.lowerMain at h0
  unfold UpperDecay.ordinaryMain at h1
  unfold UpperDecay.switchedMain at h2
  rw [←hI₀] at h0
  rw [←hI₁] at h1
  constructor
  · convert h0 using 1
    field_simp
  constructor
  · convert h1 using 1
    congr 1
    have e : 2*upperFunction ((0.4786-1/3)/0.089) =
        4*exp eulerMascheroniConstant*0.089/(0.4786-1/3) := by
      norm_num at hF₁ ⊢
      linarith only [hF₁]
    rw [e]
    field_simp
  · convert h2 using 1
    have e : upperFunction (0.474/(1/3))/(2*(1/3)) = exp eulerMascheroniConstant/0.474 :=
      by norm_num at hF₂ ⊢; linarith only [hF₂]
    rw [show (1+(10:ℝ)^(-10:ℤ))*upperFunction (0.474/(1/3))/(2*(1/3)) =
          (1+10^(-10:ℤ))*(upperFunction (0.474/(1/3))/(2*(1/3))) by ring, e]
    ring
private theorem primitive_cont {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt primitive x := by
  suffices h : HasDerivAt primitive (log (1+x)/(2+x)) x from h.continuousAt
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht' := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · exact (show Measurable (fun t : ℝ => log (1+t)/(2+t)) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  · fun_prop (disch := positivity)
private theorem log_kernel_bounds (x : ℝ) (hx : 0 ≤ x) (hH : x ≤ 1.38) :
    (2/3.38^2)*x ≤ log (1+x)/(2+x) ∧ log (1+x)/(2+x) ≤ 0.26 := by
  have hden : 0 < 2+x := by linarith
  let v := x/(2+x)
  have hv : 0 ≤ v := div_nonneg hx hden.le
  have hv' : v < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hl := sum_range_le_log_div hv hv' 1
  have hrat : (1+v)/(1-v) = 1+x := by dsimp [v]; field_simp; ring
  rw [hrat] at hl
  simp at hl
  have hLog : 2*x/(2+x) ≤ log (1+x) := by
    calc
      _ = 2*v := by unfold v; ring
      _ ≤ 2*(2⁻¹*log (1+x)) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ = _ := by ring
  have h₁ : 0 < 1+x := by linarith
  have hentry : log (2.25:ℝ) < 0.811 := by
    rw [show (2.25:ℝ) = (3/2)^2 by norm_num, log_pow, log_div (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,log_three_lt_d9]
  have ht := log_le_sub_one_of_pos (div_pos h₁ (by norm_num : (0:ℝ)<2.25))
  rw [log_div h₁.ne' (by norm_num)] at ht
  constructor
  · apply (le_div_iff₀ hden).mpr
    apply le_trans _ hLog
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show (2+x)^2 ≤ 3.38^2 by nlinarith) hx]
  · apply (div_le_iff₀ hden).mpr
    norm_num at ht hentry hH ⊢
    linarith only [ht,hentry,hH]
private theorem primitive_integrable {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => log (1+t)/(2+t)) MeasureTheory.volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  intro t ht
  have ht' : 0 ≤ t := hx.trans ht.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)
private theorem primitive_lower {x : ℝ} (hx : 0 ≤ x) (hH : x ≤ 1.38) :
    x^2/3.38^2 ≤ primitive x := by
  have h := intervalIntegral.integral_mono_on hx
    (show IntervalIntegrable (fun t : ℝ => (2/3.38^2)*t) _ 0 x from
      (by fun_prop : Continuous _).intervalIntegrable _ _)
    (primitive_integrable le_rfl hx)
    (fun t ht => (log_kernel_bounds t ht.1 (ht.2.trans hH)).1)
  rw [intervalIntegral.integral_const_mul,integral_id] at h
  change _ ≤ ∫ t in (0:ℝ)..x, log (1+t)/(2+t)
  exact (by ring : x^2/3.38^2 = 2/3.38^2*((x^2-0^2)/2)) ▸ h
private theorem profile_ratio_anti {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1.38) :
    (1+primitive v)/(3+v) ≤ (1+primitive u)/(3+u) := by
  have hI := intervalIntegral.integral_mono_on h (primitive_integrable hu h) intervalIntegrable_const
    (fun t ht => (log_kernel_bounds t (hu.trans ht.1) (ht.2.trans hv)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI
  have hadd := intervalIntegral.integral_add_adjacent_intervals (primitive_integrable le_rfl hu)
    (primitive_integrable hu h)
  change primitive u + _ = primitive v at hadd
  have hStep : primitive v - primitive u ≤ 0.26*(v-u) := by linarith
  have hlarge : 0.26*(3+u) ≤ 1+primitive u := by
    have hlo := primitive_lower hu (h.trans hv)
    have hp := sq_nonneg (u-(0.26*3.38^2/2))
    norm_num at hlo hp ⊢
    nlinarith only [hlo,hp]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hStep (show 0 ≤ 3+u by linarith),
    mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr h)]
theorem upperFunction_nonneg {r : ℝ} (hr : r ∈ Set.Icc 1 (sieveParameter-1)) :
    0 ≤ upperFunction r := by
  have hH : max (r-3) 0 ≤ 1.38 := by unfold sieveParameter at hr; exact max_le (by linarith [hr.2]) (by norm_num)
  have hp := primitive_lower (le_max_right (r-3) 0) hH
  have hp' : 0 ≤ primitive (max (r-3) 0) := (div_nonneg (sq_nonneg _) (by norm_num)).trans hp
  have hP : 0 ≤ upperProfile r := by unfold upperProfile; linarith
  have hpos : 0 ≤ sieveConstant := by unfold sieveConstant; positivity
  have hmul := mul_nonneg hpos hP
  rw [←sieve_profile hr] at hmul
  exact nonneg_of_mul_nonneg_right hmul (by linarith [hr.1])
theorem upperFunction_anti : AntitoneOn upperFunction (Set.Icc 1 (sieveParameter-1)) := by
  intro r hr t ht hrt
  have hR := hr.1
  have hT := ht.1
  have hconst : 0 ≤ sieveConstant := by unfold sieveConstant; positivity
  have ratio (x : ℝ) (hx : x ∈ Set.Icc 1 (sieveParameter-1)) :
      upperFunction x = sieveConstant*(upperProfile x/x) := by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hc := sieve_profile hx
    field_simp; linarith
  rw [ratio r hr,ratio t ht]
  apply mul_le_mul_of_nonneg_left _ hconst
  have hcross (r t : ℝ) (h1 : 3 ≤ r) (h2 : r ≤ t) (h3 : t ≤ sieveParameter-1) :
      upperProfile t/t ≤ upperProfile r/r := by
    have h4 := profile_ratio_anti (u:=r-3) (v:=t-3) (by linarith) (by linarith)
      (by unfold sieveParameter at h3; linarith)
    simpa [upperProfile,max_eq_left (show 0 ≤ r-3 by linarith),
      max_eq_left (show 0 ≤ t-3 by linarith)] using h4
  by_cases h : 3 ≤ r
  · exact hcross _ _ h hrt ht.2
  · have hr' : upperProfile r = 1 := by simp [upperProfile, primitive, max_eq_right (by linarith : r-3 ≤ 0)]
    rw [hr']
    by_cases ht' : 3 ≤ t
    · calc
        _ ≤ upperProfile 3/3 := hcross _ _ le_rfl ht' ht.2
        _ ≤ 1/r := by simp [upperProfile,primitive]; gcongr; linarith
    · simp only [upperProfile,max_eq_right (by linarith : t-3 ≤ 0),primitive,intervalIntegral.integral_same,add_zero]
      gcongr
theorem upperFunction_cont : ContinuousOn upperFunction (Set.Icc 1 (sieveParameter-1)) := by
  have hp : Continuous upperProfile := by
    apply continuous_iff_continuousAt.2
    intro r
    exact continuousAt_const.add (ContinuousAt.comp (f := fun x : ℝ => max (x-3) 0) (x:=r)
      (primitive_cont (le_max_right (r-3) 0)) (by fun_prop))
  apply (show ContinuousOn (fun r:ℝ => sieveConstant*upperProfile r/r)
        (Set.Icc 1 (sieveParameter-1)) from
    ((continuousOn_const.mul hp.continuousOn).div continuousOn_id (fun x hx => by linarith [hx.1]))).congr
  intro x hx
  apply (eq_div_iff (by linarith [hx.1] : x≠0)).2
  linarith [sieve_profile hx]
end ChenSections.UpperBranchMass
end

section
namespace ChenSections.UpperBranchGeometry
open Real Finset UpperBranchRect
theorem modulus_level (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L) :
    10 ≤ log (⌊√N/L^6⌋₊ : ℝ) ∧ log (⌊√N/L^6⌋₊ : ℝ) ≤ L/2 := by
  have hL0 : 0 < L := by linarith
  have hr : log L ≤ L/24 := by
    have h := log_le_sub_one_of_pos (div_pos hL0 (by norm_num : (0:ℝ)<4600))
    rw [log_div hL0.ne' (by norm_num)] at h
    have hln : log (4600:ℝ) ≤ 13*log 2 := by
      calc
        _ ≤ log ((2:ℝ)^13) := log_le_log (by norm_num) (by norm_num)
        _ = _ := by rw [log_pow]; norm_num
    linarith [log_two_lt_d9]
  have he : √N/L^6=exp (L/2-6*log L) := by
    rw [exp_sub,show 6*log L=(6:ℕ)*log L by norm_num,exp_nat_mul,exp_log hL0]
    rw [←hlog,←log_sqrt hN.le,exp_log (sqrt_pos.mpr hN)]
  have hb : exp 10+1 ≤ √N/L^6 := by
    rw [he]
    calc
      _ ≤ exp (20:ℝ) := by
        rw [show (20:ℝ)=(2:ℕ)*10 by norm_num,exp_nat_mul]
        nlinarith [add_one_le_exp (10:ℝ),sq_nonneg (exp 10-1)]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hl : exp 10 ≤ (⌊√N/L^6⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (√(N:ℝ)/L^6)]
  have hpos := (exp_pos 10).trans_le hl
  have h1 := log_le_log (exp_pos 10) hl
  rw [log_exp] at h1
  refine ⟨h1,?_⟩
  have h6 : 1 ≤ L^6 := one_le_pow₀ (by linarith : 1 ≤ L)
  have hi := log_le_log hpos ((Nat.floor_le (by positivity : 0≤√(N:ℝ)/L^6)).trans
    (div_le_self (sqrt_nonneg _) h6))
  rwa [log_sqrt hN.le,hlog] at hi
theorem occupied_geometry (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    let Z := blockStart (exp (0.089*L)) i
    let Y := blockEnd (exp (0.089*L)) (exp (L/3)) i
    let X := (N:ℝ)/Z
    exp (0.089*L) ≤ Z ∧ Z < Y ∧ Y ≤ exp (L/3) ∧ Y ≤ X ∧
      0.089*L ≤ log Y ∧ log Y ≤ L ∧ exp (log Y/3) ≤ Z ∧ X*Y ≤ 1.0001*N := by
  intro Z Y X
  have hL0 : 0 < L := by linarith
  have he := exp_pos (0.089*L)
  have hz : exp (0.089*L) ≤ Z := le_mul_of_one_le_right he.le (one_le_exp (by positivity))
  have hZ := he.trans_le hz
  obtain ⟨q,hq,hindex⟩ := mem_image.mp hi
  obtain ⟨_,_,hqz,hqy⟩ := mem_filter.mp hq
  have hcontains := block_contains he hqz hqy
  rw [hindex] at hcontains
  have hZY : Z < Y := hcontains.1.trans_lt hcontains.2
  have hY := hZ.trans hZY
  have hy : Y ≤ exp (L/3) := min_le_right _ _
  have hXY : Y ≤ X := by
    apply (le_div_iff₀ hZ).mpr
    calc
      _ ≤ exp (L/3)*exp (L/3) := mul_le_mul hy (hZY.le.trans hy) hZ.le (exp_pos _).le
      _ = exp (L/3+L/3) := (exp_add ..).symm
      _ ≤ N := by rw [←exp_log hN,hlog]; apply exp_le_exp.mpr; linarith
  have hlo := log_le_log he hz
  have hlo' := log_le_log he (hz.trans hZY.le)
  have hhi := log_le_log hY hy
  rw [log_exp] at hlo hlo' hhi
  have hratio := log_le_log hY (min_le_left (1.0001*Z) (exp (L/3)))
  rw [log_mul (by norm_num) hZ.ne'] at hratio
  have hlog' : log 1.0001 ≤ 0.0001 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0001)]
  have hlevel : exp (log Y/3) ≤ Z := by
    rw [←exp_log hZ]; apply exp_le_exp.mpr; linarith only [hratio,hlog',hlo,hL]
  exact ⟨hz,hZY,hy,hXY,hlo',by linarith,hlevel,block_area hN.le he i⟩
end ChenSections.UpperBranchGeometry
end

section
namespace ChenSections.UpperBranchRectError
open Real Finset UpperBranchRect
theorem low_conductor_budget {X t H L : ℝ} (hX : 0 ≤ X) (hL : 4600 ≤ L)
    (ht : 0.089*L ≤ t) (ht' : 3*t ≤ L) (hH : 0 ≤ log H) (hH' : log H ≤ L/2) :
    1.1*X*log H*((2+10*exp (t/2)*t)*(exp (t/6))^2+
       2*log H*exp (t/6)) ≤ 6*(X*exp t)*L^2*exp (-0.089*L/6) := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hl : 2*log H ≤ L := by linarith
  have h1 : exp (t/6)^2 ≤ exp t*exp (-0.089*L/6) := by
    rw [←exp_nat_mul,←exp_add]; apply exp_le_exp.mpr; norm_num; linarith
  have h2 : exp (t/2)*exp (t/6)^2 ≤ exp t*exp (-0.089*L/6) := by
    rw [←exp_nat_mul,←exp_add,←exp_add]; apply exp_le_exp.mpr; norm_num; linarith
  have h3 : exp (t/6) ≤ exp t*exp (-0.089*L/6) := by
    rw [←exp_add]; apply exp_le_exp.mpr; linarith
  have hbr : (2+10*exp (t/2)*t)*exp (t/6)^2+2*log H*exp (t/6) ≤
      (2+(10/3)*L+L)*(exp t*exp (-0.089*L/6)) := by
    calc
      _ = 2*(exp (t/6)^2)+(10*t)*(exp (t/2)*exp (t/6)^2)+(2*log H)*exp (t/6) := by ring
      _ ≤ 2*(exp t*exp (-0.089*L/6))+((10/3)*L)*(exp t*exp (-0.089*L/6))+
        L*(exp t*exp (-0.089*L/6)) := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul (by linarith) h2 (by positivity) (by positivity)))
          (mul_le_mul hl h3 (exp_pos _).le hL0.le)
      _ = _ := by ring
  have hnum : 1.1*log H*(2+(10/3)*L+L) ≤ 6*L^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hH' (show 0≤2+(10/3)*L+L by positivity),
      mul_nonneg hL0.le (show 0≤L-1 by linarith)]
  calc
    _ ≤ 1.1*X*log H*((2+(10/3)*L+L)*(exp t*exp (-0.089*L/6))) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (1.1*log H*(2+(10/3)*L+L))*(X*exp t*exp (-0.089*L/6)) := by ring
    _ ≤ (6*L^2)*(X*exp t*exp (-0.089*L/6)) := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by ring
theorem high_conductor_budget {X t H L : ℝ} (hL : 4600 ≤ L)
    (ht : 0.089*L ≤ t) (hX : exp t ≤ X) (hH : 0 ≤ log H) (hH' : log H ≤ L/2) :
    (2*√12*(√X+√(exp t))*√(X*exp t))*(1.1*(log H)^2) +
      2.2*(X*exp t)*log H/exp (t/6) ≤ 18*(X*exp t)*L^2*exp (-0.089*L/6) := by
  have hX0 : 0 < X := (exp_pos _).trans_le hX
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hW : 0 ≤ X*exp t := by positivity
  have hsy : √(exp t) = exp (t/2) := by
    rw [←sqrt_sq (exp_pos (t/2)).le,←exp_nat_mul]; congr 2; ring
  have hs := sqrt_le_sqrt hX
  have he : exp (-(t/2)) ≤ exp (-0.089*L/6) := exp_le_exp.mpr (by linarith)
  have hxy : (√X+√(exp t))*√(X*exp t) ≤ 2*(X*exp t)*exp (-0.089*L/6) := by
    calc
      _ ≤ (2*√X)*√(X*exp t) := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
      _ = 2*X*exp (t/2) := by
        rw [sqrt_mul hX0.le,hsy,show 2*√X*(√X*exp (t/2))=2*(√X)^2*exp (t/2) by ring,sq_sqrt hX0.le]
      _ = 2*(X*exp t)*exp (-(t/2)) := by
        rw [show 2*(X*exp t)*exp (-(t/2))=2*X*(exp t*exp (-(t/2))) by ring,←exp_add]
        congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hs12 : √(12:ℝ) ≤ 4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤12)]
  have hH2 : (log H)^2 ≤ (L/2)^2 := by gcongr
  have h1 : 2*√12*(√X+√(exp t))*√(X*exp t)*(1.1*(log H)^2) ≤
      (2*4*(2*(X*exp t)*exp (-0.089*L/6)))*(1.1*(L/2)^2) := by
    rw [show 2*√12*(√X+√(exp t))*√(X*exp t)=
      (2*√12)*((√X+√(exp t))*√(X*exp t)) by ring]
    exact mul_le_mul (mul_le_mul (by linarith) hxy (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left hH2 (by norm_num)) (by positivity) (by positivity)
  have hR : 1/exp (t/6) ≤ exp (-0.089*L/6) := by
    rw [one_div,←exp_neg]; exact exp_le_exp.mpr (by linarith)
  have h2 : 2.2*(X*exp t)*log H/exp (t/6) ≤ 2.2*(X*exp t)*(L/2)*exp (-0.089*L/6) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hH' (by positivity)) hR (by positivity) (by positivity)
  apply (add_le_add h1 h2).trans
  have hn : 2*4*2*(1.1*(L/2)^2)+2.2*(L/2) ≤ 18*L^2 := by
    nlinarith only [mul_nonneg hL0.le (show 0≤L-1 by linarith)]
  convert mul_le_mul_of_nonneg_right hn (mul_nonneg hW (exp_pos (-0.089*L/6)).le) using 1 <;> ring
theorem total_remainder {N : ℕ} {L U : ℝ} (hN : 0 < (N:ℝ)) (hL : 4600 ≤ L) (hU : 0.74 ≤ U)
    (err : ℕ → ℝ) (hb : ∀ i ∈ occupied N (exp (0.089*L)) (exp (L/3)),
      err i ≤ 72*(√N/L^6)*√(1.0001*N) + 26*(1.0001*N)*L^2*exp (-0.089*L/6)) :
    (∑ i ∈ occupied N (exp (0.089*L)) (exp (L/3)), err i)/2 <
      0.000007*(U*N/L^2) := by
  let C := 72*(√N/L^6)*√(1.0001*N) + 26*(1.0001*N)*L^2*exp (-0.089*L/6)
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := by linarith
  have hlog : 0 < log 1.0001 := log_pos (by norm_num)
  have hsum := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hsum
  have hcard := occupied_card N L hL
  have hscale : 0 < 0.74*N/L^2 := by positivity
  have hcost := mul_lt_mul_of_pos_right (UpperDecay.switched_remainder L hL) hscale
  have hid : (L/log 1.0001*C)/2 =
      (36*√1.0001/(0.74*log 1.0001*L^3)+13*1.0001*L^5/(0.74*log 1.0001)*exp (-0.089*L/6))*
        (0.74*N/L^2) := by
    unfold C; rw [sqrt_mul (by norm_num : (0:ℝ)≤1.0001)]
    field_simp; ring_nf; rw [sq_sqrt hN.le]; ring
  calc
    _ ≤ (L/log 1.0001*C)/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact hsum.trans (mul_le_mul_of_nonneg_right hcard (show 0≤C by unfold C; positivity))
    _ = _ := hid
    _ < 0.000007*(0.74*N/L^2) := hcost
    _ ≤ _ := by gcongr
end ChenSections.UpperBranchRectError
end

section
namespace TwinSections
open scoped BigOperators
open ChenSections.UpperSupport
theorem mem_twinSurvivors (X m : ℕ) (z : ℝ) :
    m ∈ twinSurvivors X z ↔ (0 < m ∧ m < X) ∧ (m - 2).Prime ∧ m.Coprime 2 ∧
      ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := by
  classical
  simp [twinSurvivors]
theorem mem_twinSwitchedTriples_support (X : ℕ) (z y : ℝ) (t : ℕ × ℕ × ℕ) :
    t ∈ twinSwitchedTriples X z y ↔
      t ∈ (Finset.range X) ×ˢ ((Finset.range X) ×ˢ (Finset.range X)) ∧
      (t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧
      y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < X ∧
      (t.1*t.2.1*t.2.2).Coprime 2 ∧
      ∀ p ∈ (t.1*t.2.1*t.2.2 - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ)) := by
  unfold twinSwitchedTriples
  simp only [Finset.mem_filter]
theorem twin_switched_survivor_count (X : ℕ) (z y : ℝ) (hy : 1 ≤ y)
    (hcube : (X : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < X)
    (hprime : ∀ m ∈ survivors, (m - 2).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime 2)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hspecial : ∀ m ∈ survivors, Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1 ∧ y ≤ (↑(m - 2) : ℝ)) :
    survivors.card ≤ (twinSwitchedTriples X z y).card := by
  classical
  have hcover : survivors ⊆ (twinSwitchedTriples X z y).image
      (fun t => t.1*t.2.1*t.2.2) := by
    intro m hm
    have hmI := hinterval m hm
    obtain ⟨hsq, hthree, hone, hpbig⟩ := hspecial m hm
    have hmreal : (m : ℝ) < y^3 := lt_of_lt_of_le (by exact_mod_cast hmI.2) hcube
    obtain ⟨q,r,s,hq,hr,hs,hzq,hqy,hyr,hrs,hprod⟩ :=
      switched_triple m z y hsq hy hmreal hthree (hsift m hm) hone
    have hqN : q < X := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show q ∣ m from ⟨r*s, by rw [hprod]; ring⟩)) hmI.2
    have hrN : r < X := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show r ∣ m from ⟨q*s, by rw [hprod]; ring⟩)) hmI.2
    have hsN : s < X := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show s ∣ m by simp [hprod])) hmI.2
    refine Finset.mem_image.mpr ⟨(q,r,s), ?_, hprod.symm⟩
    rw [mem_twinSwitchedTriples_support]
    refine ⟨by simp [hqN, hrN, hsN], hq, hr, hs, hzq, hqy, hyr, hrs.le, ?_, ?_, ?_⟩
    · exact hprod ▸ hmI.2
    · exact hprod ▸ hcoprime m hm
    · change ∀ p ∈ (q*r*s - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ)
      rw [← hprod]
      intro p hp
      right
      have hpdiv := Nat.dvd_of_mem_primeFactors hp
      rcases (Nat.dvd_prime (hprime m hm)).mp hpdiv with h | h
      · have hh := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      · simpa [h] using hpbig
  exact (Finset.card_le_card hcover).trans Finset.card_image_le
theorem twin_small_complement_primes (y : ℝ) (hy : 0 ≤ y)
    (survivors : Finset ℕ) (hprime : ∀ m ∈ survivors, (m - 2).Prime)
    (hsmall : ∀ m ∈ survivors, (↑(m - 2) : ℝ) < y) : (survivors.card : ℝ) ≤ y := by
  have hcard : survivors.card ≤ (Finset.Icc 1 ⌊y⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun m => m - 2)
    · intro m hm
      change m - 2 ∈ Finset.Icc 1 ⌊y⌋₊
      refine Finset.mem_Icc.mpr ⟨(hprime m hm).one_le, ?_⟩
      exact Nat.le_floor (hsmall m hm).le
    · intro m hm n hn heq
      change m - 2 = n - 2 at heq
      have := (hprime m hm).two_le
      have := (hprime n hn).two_le
      omega
  simp [Nat.card_Icc] at hcard
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le hy)
theorem twin_chen_sieve_count (X : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (X : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < X)
    (hprime : ∀ m ∈ survivors, (m - 2).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime 2)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)) :
    (survivors.card : ℝ)
      - (∑ m ∈ survivors, (↑(m.primeFactors.filter
          (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) / 2
      - (twinSwitchedTriples X z y).card / 2 - 2*X/z - y - 1 ≤
    (↑(survivors.filter (fun m : ℕ => 2 ≤ m ∧ Squarefree m ∧
      m.primeFactors.card ≤ 2)).card : ℝ) := by
  classical
  let small (m : ℕ) := (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card
  let good (m : ℕ) : Prop := 2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2
  let switched (m : ℕ) : Prop := Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
    small m = 1 ∧ y ≤ (↑(m - 2) : ℝ)
  have hcharge (m : ℕ) (hm : m ∈ survivors) :
      (1 : ℝ) - small m / 2 ≤
      (if good m then 1 else 0) + (if switched m then 1 else 0) / 2 +
      (if ¬ Squarefree m then 1 else 0) + (if (↑(m - 2) : ℝ) < y then 1 else 0) +
      (if m = 1 then 1 else 0) := by
    have hs0 : (0 : ℝ) ≤ small m := by positivity
    by_cases hun : m = 1
    · simp only [ite_eq_left hun]
      split_ifs <;> linarith
    by_cases hs : Squarefree m
    · by_cases htwo : m.primeFactors.card ≤ 2
      · have hg : good m := ⟨by have := (hinterval m hm).1; omega, hs, htwo⟩
        simp only [ite_eq_left hg, ite_eq_right hun, ite_eq_right (not_not_intro hs)]
        split_ifs <;> linarith
      have hmreal : (m : ℝ) < y^3 :=
        lt_of_lt_of_le (by exact_mod_cast (hinterval m hm).2) hcube
      have hlarge := at_most_two_large_factors m y hs hy hmreal
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := m.primeFactors) (fun p : ℕ => (p : ℝ) < y)
      simp only [not_lt] at hsplit
      have hsmallPos : 1 ≤ small m := by unfold small; omega
      by_cases hone : small m = 1
      · by_cases hp : (↑(m - 2) : ℝ) < y
        · simp only [hone, Nat.cast_one, ite_eq_left hp]; split_ifs <;> norm_num
        · have hsw : switched m := ⟨hs, by omega, hone, le_of_not_gt hp⟩
          simp only [hone, Nat.cast_one, ite_eq_left hsw]; split_ifs <;> norm_num
      · have htwoSmall : (2 : ℝ) ≤ small m := by
          exact_mod_cast (show 2 ≤ small m by omega)
        split_ifs <;> linarith
    · simp only [ite_eq_left hs]
      split_ifs <;> linarith
  have hi (P : ℕ → Prop) [DecidablePred P] :
      (∑ m ∈ survivors, if P m then (1:ℝ) else 0) = (survivors.filter P).card := by
    rw [← Finset.sum_filter]
    simp
  have hsum := Finset.sum_le_sum hcharge
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    hi, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hbad := nonsquarefree_survivor_count X z hz
    (survivors.filter (fun m => ¬ Squarefree m))
    (by intro m hm; have h := hinterval m (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
    (by intro m hm p hp hpd
        have h := (Finset.mem_filter.mp hm).1
        exact hsift m h p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(hinterval m h).1.ne'⟩))
  have hsw := twin_switched_survivor_count X z y hy hcube (survivors.filter switched)
    (fun m hm => hinterval m (Finset.mem_filter.mp hm).1)
    (fun m hm => hprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hcoprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hsift m (Finset.mem_filter.mp hm).1)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hsw' : ((survivors.filter switched).card : ℝ) ≤
      (twinSwitchedTriples X z y).card := by exact_mod_cast hsw
  have hshort := twin_small_complement_primes y (by linarith)
    (survivors.filter (fun m => (↑(m - 2) : ℝ) < y))
    (fun m hm => hprime m (Finset.mem_filter.mp hm).1)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hunit : (survivors.filter (fun m => m = 1)).card ≤ 1 := by
    calc
      _ ≤ ({1} : Finset ℕ).card := Finset.card_le_card (by
        intro m hm; simpa using (Finset.mem_filter.mp hm).2)
      _ = _ := by simp
  have hunit' : (↑(survivors.filter (fun m => m = 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast hunit
  change (survivors.card : ℝ) - (∑ m ∈ survivors, (small m : ℝ)) / 2 -
    (twinSwitchedTriples X z y).card / 2 - 2*X/z - y - 1 ≤ (survivors.filter good).card
  linarith only [hsum, hbad, hsw', hshort, hunit']
theorem tail_twin (X : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (X : ℝ) ≤ y^3) :
    ((twinSurvivors X z).card : ℝ) -
      (∑ q ∈ mediumPrimes X z y,
        (↑((twinSurvivors X z).filter (fun m => q ∣ m)).card : ℝ)) / 2 -
      (twinSwitchedTriples X z y).card / 2 - 2*X/z - y - 1 ≤
    ((twinCountedNat X).card : ℝ) := by
  classical
  have hmem (m : ℕ) (hm : m ∈ twinSurvivors X z) :
      (0 < m ∧ m < X) ∧ (m - 2).Prime ∧ m.Coprime 2 ∧
        ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := (mem_twinSurvivors X m z).mp hm
  have h := twin_chen_sieve_count X z y hz hy hcube (twinSurvivors X z)
    (fun m hm => (hmem m hm).1) (fun m hm => (hmem m hm).2.1)
    (fun m hm => (hmem m hm).2.2.1) (fun m hm => (hmem m hm).2.2.2)
  have hfactors (m : ℕ) (hm : m ∈ twinSurvivors X z) :
      m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) =
      (mediumPrimes X z y).filter (fun q => q ∣ m) := by
    ext q
    simp only [mediumPrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqm, hqy⟩
      obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
      have hqN := (Nat.le_of_dvd (hmem m hm).1.1 hqd).trans_lt (hmem m hm).1.2
      exact ⟨⟨hqN,hq,(hmem m hm).2.2.2 q hqm,hqy⟩,hqd⟩
    · rintro ⟨⟨_,hq,_,hqy⟩,hqd⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,(hmem m hm).1.1.ne'⟩,hqy⟩
  have htot : (∑ m ∈ twinSurvivors X z,
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card) =
      ∑ q ∈ mediumPrimes X z y, ((twinSurvivors X z).filter (fun m => q ∣ m)).card := by
    calc
      _ = ∑ m ∈ twinSurvivors X z,
          ((mediumPrimes X z y).filter (fun q => q ∣ m)).card :=
        Finset.sum_congr rfl (fun m hm => congrArg Finset.card (hfactors m hm))
      _ = _ := divisor_double_count _ _
  have htot' := congrArg (fun n : ℕ => (n : ℝ)) htot
  push_cast at htot'
  rw [show (∑ m ∈ twinSurvivors X z, (↑(m.primeFactors.filter
      (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) = _ from htot'] at h
  apply h.trans
  exact_mod_cast (show ((twinSurvivors X z).filter fun m : ℕ =>
      2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2).card ≤
      (twinCountedNat X).card by
    apply Finset.card_le_card_of_injOn (fun m => m - 2)
    · intro m hm
      obtain ⟨hms,_,hsq,hcard⟩ := Finset.mem_filter.mp hm
      obtain ⟨⟨_,hmN⟩,hpp,hcop,_⟩ := hmem m hms
      have hlength : m.primeFactors.card = m.primeFactorsList.length :=
        List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
      have h2 := hpp.two_le
      have hne : m - 2 ≠ 2 := by
        intro he
        have hm4 : m = 4 := by omega
        subst hm4
        norm_num at hcop
      have hm2 : m - 2 + 2 = m := by omega
      change m - 2 ∈ twinCountedNat X
      unfold twinCountedNat
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), hpp, by omega, by omega, ?_⟩
      rw [hm2]
      exact ⟨hsq, hlength ▸ hcard⟩
    · intro m hm n hn heq
      change m - 2 = n - 2 at heq
      have := (hmem m (Finset.mem_filter.mp hm).1).2.1.two_le
      have := (hmem n (Finset.mem_filter.mp hn).1).2.1.two_le
      omega)
end TwinSections
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem continuousTail_eq_integral_of_zero (c B : ℝ) (h : ℝ → ℝ)
    (hzero : ∀ t, B ≤ t → h t = 0) (s : ℝ) (hs : c ≤ s) :
    continuousTail c B h s = (∫ t in s..B, h t) / s := by
  by_cases hsB : s ≤ B
  · simp [continuousTail, tailCutoff, max_eq_left hs, min_eq_left hsB]
  · rw [continuousTail_eq_zero c B h s (le_of_not_ge hsB)]
    have hI : (∫ t in B..s, h t) = 0 := by
      calc
        _ = ∫ _ in B..s, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (le_of_not_ge hsB)] at ht
          exact hzero t ht.1
        _ = 0 := by simp
    rw [intervalIntegral.integral_symm B s, hI]
    simp
theorem hasDerivAt_continuousTail (c B : ℝ) (hc : 0 ≤ c) (hcB : c ≤ B)
    (h : ℝ → ℝ) (hh : ContinuousOn h (Ici c)) (hzero : ∀ t, B ≤ t → h t = 0)
    (s : ℝ) (hs : c < s) :
    HasDerivAt (continuousTail c B h) (-(h s + continuousTail c B h s) / s) s := by
  have hs0 : 0 < s := hc.trans_lt hs
  have hi : IntervalIntegrable h volume s B := by
    apply ContinuousOn.intervalIntegrable
    apply hh.mono
    intro t ht
    exact (le_min hs.le hcB).trans ht.1
  have hcont : ContinuousAt h s := (hh s hs.le).continuousAt (Ici_mem_nhds hs)
  have hm : StronglyMeasurableAtFilter h (𝓝 s) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hh.mono Ioi_subset_Ici_self) s hs
  have hI := intervalIntegral.integral_hasDerivAt_left hi hm hcont
  have hquot : HasDerivAt (fun x => (∫ t in x..B, h t) / x)
      (-(h s + continuousTail c B h s) / s) s := by
    convert! hI.fun_div (hasDerivAt_id s) hs0.ne' using 1
    dsimp only [id_eq]
    rw [continuousTail_eq_integral_of_zero c B h hzero s hs.le]
    field_simp
    ring
  apply hquot.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with t ht
  exact continuousTail_eq_integral_of_zero c B h hzero t ht.le
theorem hasDerivAt_mul_continuousTail (c B : ℝ) (hc : 0 ≤ c) (hcB : c ≤ B)
    (h : ℝ → ℝ) (hh : ContinuousOn h (Ici c)) (hzero : ∀ t, B ≤ t → h t = 0)
    (s : ℝ) (hs : c < s) :
    HasDerivAt (fun s => s * continuousTail c B h s) (-h s) s := by
  have hs0 : s ≠ 0 := (hc.trans_lt hs).ne'
  convert! (hasDerivAt_id s).mul (hasDerivAt_continuousTail c B hc hcB h hh hzero s hs) using 1
  dsimp only [id_eq]
  field_simp
  ring
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchPairs
open Real Finset UpperBranchRect UpperSupportProof
noncomputable def smallerPrimes (N q : ℕ) (y : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun r => r.Prime ∧ y ≤ (r:ℝ) ∧ (q:ℝ)*r^2 ≤ 1.0001*N
private noncomputable def factors (y : ℝ) (n : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ t : ℕ×ℕ, t.1.Prime ∧ t.2.Prime ∧ y ≤ (t.1:ℝ) ∧ t.1 ≤ t.2 ∧ n=t.1*t.2
    then h.choose else (0,0)
private theorem factors_spec {y : ℝ} {n : ℕ}
    (h : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y ≤ (r:ℝ) ∧ r ≤ s ∧ n=r*s) :
    (factors y n).1.Prime ∧ (factors y n).2.Prime ∧ y ≤ ((factors y n).1:ℝ) ∧
      (factors y n).1 ≤ (factors y n).2 ∧ n=(factors y n).1*(factors y n).2 := by
  obtain ⟨r,s,hr,hs,hy,hle,hn⟩ := h
  have h' : ∃ t : ℕ×ℕ, t.1.Prime ∧ t.2.Prime ∧ y ≤ (t.1:ℝ) ∧ t.1 ≤ t.2 ∧ n=t.1*t.2 :=
    ⟨(r,s),hr,hs,hy,hle,hn⟩
  simp only [factors,dite_eq_left h']
  exact h'.choose_spec
private theorem block_separated {z y : ℝ} (hz : 0 < z) {i j : ℕ} (hij : i < j) :
    blockEnd z y i ≤ blockStart z j := by
  have hlog : 0 < log 1.0001 := log_pos (by norm_num)
  have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  refine (min_le_left _ _).trans ?_
  unfold blockStart
  have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcast hlog.le)
  rw [add_mul,one_mul,exp_add,exp_log (by norm_num)] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hz.le]
theorem count_by_prime_pairs (N : ℕ) {z y : ℝ} (hz : 0 < z) :
    (∑ i ∈ occupied N z y, (rectPairs N (blockStart z i) (blockEnd z y i) y).card) ≤
      ∑ q ∈ primeInterval z y, ∑ r ∈ smallerPrimes N q y,
        (UpperProduct.primesAtMost (1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ)))).card := by
  classical
  let A := (occupied N z y).sigma (fun i => rectPairs N (blockStart z i) (blockEnd z y i) y)
  let B := (primeInterval z y).sigma fun q => (smallerPrimes N q y).sigma fun r =>
    UpperProduct.primesAtMost (1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ)))
  let encode : ((i:ℕ) × (ℕ×ℕ)) → ((q:ℕ) × ((r:ℕ) × ℕ)) :=
    fun v => ⟨v.2.1,⟨(factors y v.2.2).1,(factors y v.2.2).2⟩⟩
  have hbound {i q n : ℕ} (h : (⟨i,(q,n)⟩ : (i:ℕ)×(ℕ×ℕ)) ∈ A) :
      blockStart z i ≤ (q:ℝ) ∧ (q:ℝ) < blockEnd z y i :=
    ⟨(mem_filter.mp (mem_sigma.mp h).2).2.2.1,(mem_filter.mp (mem_sigma.mp h).2).2.2.2.1⟩
  have hfac {i q n : ℕ} (h : (⟨i,(q,n)⟩ : (i:ℕ)×(ℕ×ℕ)) ∈ A) :
      n=(factors y n).1*(factors y n).2 :=
    (factors_spec (mem_filter.mp (mem_sigma.mp h).2).2.2.2.2.2).2.2.2.2
  have hcard : A.card ≤ B.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨i,q,n⟩ h
      obtain ⟨hmem,hq,hstart,hend,hn,hw⟩ := mem_filter.mp (mem_sigma.mp h).2
      obtain ⟨hr,hs,hy,hrs,hprod⟩ := factors_spec hw
      have hZ : 0 < blockStart z i := mul_pos hz (exp_pos _)
      have hzi : z ≤ blockStart z i :=
        le_mul_of_one_le_right hz.le (one_le_exp (by positivity))
      have hnN := mem_range.mp (mem_product.mp hmem).2
      have hrN : (factors y n).1 ≤ n :=
        (Nat.le_mul_of_pos_right _ hs.pos).trans hprod.ge
      have hqn : (q:ℝ)*n ≤ 1.0001*N := by
        have hqZ := hend.le.trans (min_le_left _ _)
        have hm := (le_div_iff₀ hZ).mp hn
        nlinarith only [mul_le_mul_of_nonneg_right hqZ (Nat.cast_nonneg n),hm]
      have hr₀ : (0:ℝ) < (factors y n).1 := by exact_mod_cast hr.pos
      have hq₀ : (0:ℝ) < q := by exact_mod_cast hq.pos
      have hRS : ((factors y n).1:ℝ) ≤ (factors y n).2 := by exact_mod_cast hrs
      have hn' := congrArg (fun m : ℕ => (m:ℝ)) hprod
      push_cast at hn'
      rw [hn'] at hqn
      apply mem_sigma.mpr
      refine ⟨mem_primeInterval.mpr ⟨hq,hzi.trans hstart,hend.trans_le (min_le_right _ _)⟩,
        mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((hrN.trans_lt hnN).trans (Nat.lt_succ_self _)),hr,hy,?_⟩,?_⟩⟩
      · nlinarith only [hqn,mul_le_mul_of_nonneg_left hRS (mul_nonneg hq₀.le hr₀.le)]
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),hs⟩
        exact (le_div_iff₀ (mul_pos hq₀ hr₀)).mpr (by nlinarith only [hqn])
    · rintro ⟨i,q,n⟩ hi ⟨j,q',n'⟩ hj he
      have hq := congrArg Sigma.fst he
      change q=q' at hq
      subst q'
      have hr := congrArg (fun t : (q:ℕ) × ((r:ℕ) × ℕ) => t.2.1) he
      have hs := congrArg (fun t : (q:ℕ) × ((r:ℕ) × ℕ) => t.2.2) he
      have hn : n=n' := by rw [hfac hi,hfac hj]; exact congrArg₂ (·*·) hr hs
      obtain ⟨hiz,hiy⟩ := hbound hi
      obtain ⟨hjz,hjy⟩ := hbound hj
      have hij : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · exact False.elim (not_lt_of_ge (block_separated hz h) (hjz.trans_lt hiy))
        · exact h
        · exact False.elim (not_lt_of_ge (block_separated hz h) (hiz.trans_lt hjy))
      subst i; subst n
      rfl
  simpa [A,B,card_sigma] using hcard
end ChenSections.UpperBranchPairs
end

section
namespace ChenSections.UpperErrorProof
def ordinaryPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N)
def progressionPrimes (N d : ℕ) : Finset ℕ :=
  (ordinaryPrimes N).filter (fun p => d ∣ N-p)
@[simp] theorem progressionPrimes_one (N : ℕ) :
    progressionPrimes N 1 = ordinaryPrimes N := by simp [progressionPrimes]
def fullPrimes (N : ℕ) : Finset ℕ := (Finset.range N).filter Nat.Prime
def fullProgressionPrimes (N d : ℕ) : Finset ℕ :=
  (fullPrimes N).filter (fun p => d ∣ N-p)
theorem progression_mem_iff {N d p : ℕ} :
    p ∈ fullProgressionPrimes N d ↔ p.Prime ∧ p < N ∧ p ≡ N [MOD d] := by
  simp only [fullProgressionPrimes, fullPrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hN,hp⟩,hd⟩
    exact ⟨hp,hN,(Nat.modEq_iff_dvd' hN.le).mpr hd⟩
  · rintro ⟨hp,hN,hd⟩
    exact ⟨⟨hN,hp⟩,(Nat.modEq_iff_dvd' hN.le).mp hd⟩
theorem deleted_prime_bound (s : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    (s.card : ℝ) - (s.filter (fun p => p.Coprime N)).card ≤ N.primeFactors.card := by
  have hs : s \ (s.filter (fun p => p.Coprime N)) ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hs,hnot⟩ := Finset.mem_sdiff.mp h
    have hprime := hp p hs
    have hn : ¬ p.Coprime N := fun hc => hnot (Finset.mem_filter.mpr ⟨hs,hc⟩)
    exact (Nat.mem_primeFactors_of_ne_zero hN).2 ⟨hprime,
      by simpa only [hprime.coprime_iff_not_dvd, not_not] using hn⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hcard
  have hle := Finset.card_le_card (Finset.filter_subset (fun p => p.Coprime N) s)
  have hcast : ((s.card - (s.filter (fun p => p.Coprime N)).card : ℕ) : ℝ) ≤
      N.primeFactors.card := by exact_mod_cast hcard
  rwa [Nat.cast_sub hle] at hcast
private theorem removed_ap (N d : ℕ) (hN : N ≠ 0) :
    |((progressionPrimes N d).card : ℝ) - (fullProgressionPrimes N d).card| ≤ N.primeFactors.card := by
  have heq : progressionPrimes N d =
      (fullProgressionPrimes N d).filter (fun p => p.Coprime N) := by
    ext p; simp [progressionPrimes,fullProgressionPrimes,ordinaryPrimes,fullPrimes]; tauto
  have hle := Finset.card_le_card (Finset.filter_subset (fun p => p.Coprime N) (fullProgressionPrimes N d))
  rw [heq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)),neg_sub]
  exact deleted_prime_bound _ hN (fun p h => (progression_mem_iff.mp h).1)
private theorem removed_all (N : ℕ) (hN : N ≠ 0) :
    |((ordinaryPrimes N).card : ℝ) - (fullPrimes N).card| ≤ N.primeFactors.card := by
  simpa [fullProgressionPrimes] using removed_ap N 1 hN
theorem progression_recenter {N d : ℕ} (hN : N ≠ 0) (hd : 2 ≤ d.totient)
    (center processError primeError : ℝ)
    (hap : |((fullProgressionPrimes N d).card : ℝ) - center / d.totient| ≤ processError)
    (hp : |((fullPrimes N).card : ℝ) - center| ≤ primeError) :
    |((progressionPrimes N d).card : ℝ) - (ordinaryPrimes N).card / (d.totient : ℝ)| ≤
      processError + primeError/2 + 2*N.primeFactors.card := by
  have hφ : (2:ℝ) ≤ d.totient := by exact_mod_cast hd
  have hpos : (0:ℝ) < d.totient := by linarith
  have hω := removed_all N hN
  have hωd := removed_ap N d hN
  have he : 0 ≤ primeError := (abs_nonneg _).trans hp
  have ha : |((ordinaryPrimes N).card : ℝ) - center| ≤ N.primeFactors.card + primeError :=
    (abs_sub_le _ ((fullPrimes N).card : ℝ) _).trans (add_le_add hω hp)
  have hb : |((progressionPrimes N d).card : ℝ) - center/d.totient| ≤
      N.primeFactors.card + processError :=
    (abs_sub_le _ ((fullProgressionPrimes N d).card : ℝ) _).trans (add_le_add hωd hap)
  have hc : |center / d.totient - (ordinaryPrimes N).card / d.totient| ≤
      ((N.primeFactors.card : ℝ) + primeError)/2 := by
    rw [← sub_div,abs_div,abs_of_pos hpos,abs_sub_comm]
    exact (div_le_div_of_nonneg_right ha hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hφ)
  exact (abs_sub_le _ (center / d.totient) _).trans ((add_le_add hb hc).trans (by
    have := Nat.cast_nonneg (α := ℝ) N.primeFactors.card; linarith))
theorem ordinary_ap_from_prime_estimates {N d : ℕ} (hN : N ≠ 0) (hd : 2 ≤ d.totient)
    (hL : 4600 ≤ Real.log N) (li : ℝ)
    (hap : |((fullProgressionPrimes N d).card : ℝ) - li / d.totient| ≤
      UpperErrors.qPlus (Real.log N) * Real.sqrt N * Real.log N)
    (hpi : |((fullPrimes N).card : ℝ)-li| ≤ Real.sqrt N * Real.log N / (8*Real.pi)) :
    |((progressionPrimes N d).card : ℝ) - (ordinaryPrimes N).card / d.totient| ≤
      0.195 * Real.sqrt N * Real.log N := by
  have hlog : 0 < Real.log N := by linarith
  have hr : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hψ := UpperErrors.qPlus_upper_range (Real.log N) hL
  have hs : 1000 ≤ Real.sqrt N := by
    have h := UpperProduct.sqrt_above_log (N:ℝ) hr (by linarith)
    linarith
  have hcount := UpperProduct.primeFactors_card_le N hN
  have hterm : UpperErrors.qPlus (Real.log N) * Real.sqrt N * Real.log N ≤
      0.17 * Real.sqrt N * Real.log N := by gcongr
  have hpid : Real.sqrt N * Real.log N / (8*Real.pi) / 2 ≤
      Real.sqrt N * Real.log N / 48 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 4 * Real.log N ≤ 0.004 * Real.sqrt N * Real.log N :=
    mul_le_mul_of_nonneg_right (by linarith) hlog.le
  refine (progression_recenter hN hd li _ _ hap hpi).trans ?_
  have hpos : 0 ≤ Real.sqrt N * Real.log N := by positivity
  linarith
end ChenSections.UpperErrorProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def weightedMangoldt (u v : ℝ) : ℝ :=
  ∑ n ∈ integerInterval u v, ArithmeticFunction.vonMangoldt n / ((n:ℝ) * Real.log n)
def reciprocalPrimeProduct (u v : ℝ) : ℝ :=
  ∏ p ∈ primeInterval u v, (UpperProduct.sieveFactor p)⁻¹
theorem strict_factor_pos (p : ℕ) (hp : 2 < (p:ℝ)) :
    0 < UpperProduct.sieveFactor p := by
  unfold UpperProduct.sieveFactor
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).2 (by linarith)
theorem reciprocalPrimeProduct_pos (u v : ℝ) (hu : 2 < u) :
    0 < reciprocalPrimeProduct u v := by
  unfold reciprocalPrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (strict_factor_pos p (hu.trans_le (mem_primeInterval.mp hp).2.1))
theorem prime_harmonic_le_mangoldt (u v : ℝ) (hu : 2 < u) :
    (∑ p ∈ primeInterval u v, 1/(p:ℝ)) ≤ weightedMangoldt u v := by
  calc
    _ = ∑ p ∈ primeInterval u v, ArithmeticFunction.vonMangoldt p /
        ((p:ℝ) * Real.log p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hm := mem_primeInterval.mp hp
      have hp1 : (1:ℝ) < p := by linarith [hm.2.1]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hm.1]
      field_simp [(Real.log_pos hp1).ne', (show (p:ℝ) ≠ 0 by linarith)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn _
      have hn1 : (1:ℝ) ≤ n := by linarith [(mem_integerInterval.mp hn).1]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (by positivity) (Real.log_nonneg hn1))
theorem odd_reciprocal_correction (s : Finset ℕ) :
    ∀ u : ℝ, 2 < u → (∀ p ∈ s, Odd p ∧ u ≤ (p:ℝ)) →
      (∑ p ∈ s, (1 / ((p:ℝ)-2) - 1/(p:ℝ))) ≤ 1/(u-2) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu hs
    rcases s.eq_empty_or_nonempty with he | hn
    · simpa [he] using (one_div_nonneg.mpr (show 0 ≤ u-2 by linarith))
    let p := s.min' hn
    have hp : p ∈ s := Finset.min'_mem _ _
    have hp2 := (hs p hp).2
    have hrest := ih (s.erase p) (Finset.erase_ssubset hp) ((p:ℝ)+2) (by linarith)
      (by
        intro q hq
        have ⟨hnq,hqs⟩ := Finset.mem_erase.mp hq
        refine ⟨(hs q hqs).1,?_⟩
        have hmin : p ≤ q := Finset.min'_le _ _ hqs
        obtain ⟨a,ha⟩ := (hs p hp).1
        obtain ⟨b,hb⟩ := (hs q hqs).1
        exact_mod_cast (show p+2 ≤ q by omega))
    rw [← Finset.sum_erase_add _ _ hp]
    rw [show (p:ℝ)+2-2=p by ring] at hrest
    have hrec : 1 / ((p:ℝ)-2) ≤ 1 / (u-2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
theorem log_reciprocal_sieve_factor (p : ℕ) (hp : 2 < (p:ℝ)) :
    Real.log (UpperProduct.sieveFactor p)⁻¹ ≤ 1 / ((p:ℝ)-2) := by
  have he : (UpperProduct.sieveFactor p)⁻¹ = 1 + 1 / ((p:ℝ)-2) := by
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hp2 : (p:ℝ)-2 ≠ 0 := by linarith
    unfold UpperProduct.sieveFactor
    rw [show 1 - 1 / ((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) by
      field_simp [hp1]; ring, inv_div]
    field_simp [hp2]
    ring
  rw [he]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/((p:ℝ)-2) by positivity)
  linarith
theorem prime_product_from_mangoldt (u v : ℝ) (hu : 23 ≤ u)
    (h : weightedMangoldt u v - Real.log (Real.log v / Real.log u) ≤
      harmonicErrorBudget u v) :
    Real.log (reciprocalPrimeProduct u v) - Real.log (Real.log v / Real.log u) ≤
      harmonicErrorBudget u v + 1 / (u-2) := by
  have hu2 : 2 < u := by linarith
  have hpair : ∀ p ∈ primeInterval u v, Odd p ∧ u ≤ (p:ℝ) := by
    intro p hp
    have hm := mem_primeInterval.mp hp
    have hp2 : (2:ℝ) < p := hu2.trans_le hm.2.1
    exact ⟨hm.1.odd_of_ne_two (by exact_mod_cast (ne_of_gt hp2)),hm.2.1⟩
  have htel := odd_reciprocal_correction (primeInterval u v) u hu2 hpair
  have hlog : Real.log (reciprocalPrimeProduct u v) ≤
      (∑ p ∈ primeInterval u v, 1/(p:ℝ)) +
      ∑ p ∈ primeInterval u v, (1/((p:ℝ)-2) - 1/(p:ℝ)) := by
    unfold reciprocalPrimeProduct
    rw [Real.log_prod (fun p hp => (inv_pos.mpr (strict_factor_pos p
      (hu2.trans_le (hpair p hp).2))).ne'), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    linarith [log_reciprocal_sieve_factor p (hu2.trans_le (hpair p hp).2)]
  linarith [prime_harmonic_le_mangoldt u v hu2]
end
end ChenSections.UpperSupportProof
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators ComplexConjugate
 theorem character_unit_gram {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ u * star (χ v)) =
      if u = v then (q.totient : ℂ) else 0 := by
  have hs (χ : DirichletCharacter ℂ q) : star (χ (v : ZMod q)) = χ ((v : ZMod q)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]
    rw [ZMod.inv_coe_unit]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ ((v : ZMod q)⁻¹) * χ u := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [hs χ, mul_comm]
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]
      congr 1
      exact propext ⟨fun h => (Units.val_injective h).symm,
        fun h => congrArg Units.val h.symm⟩
 theorem character_unit_parseval {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans (b := ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
    f u * star (f v) * (∑ χ : DirichletCharacter ℂ q, χ u * star (χ v)))
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [starRingEnd_apply]
    ring
  · simp_rw [character_unit_gram]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro u _
    simp only [starRingEnd_apply]
    ring
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators
 theorem finite_complex_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let V : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm v
  have hi : inner ℂ U V = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hh := pow_le_pow_left₀ (norm_nonneg (inner ℂ U V)) (norm_inner_le_norm U V) 2
  rw [hi, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  exact hh
 theorem finite_matrix_duality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : Matrix ι κ ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ b : ι → ℂ, (∑ j, ‖(Fᴴ *ᵥ b) j‖ ^ 2) ≤ K * ∑ i, ‖b i‖ ^ 2)
    (c : κ → ℂ) :
    (∑ i, ‖(F *ᵥ c) i‖ ^ 2) ≤ K * ∑ j, ‖c j‖ ^ 2 := by
  let b := F *ᵥ c
  have hE : 0 ≤ ∑ i, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC : 0 ≤ ∑ j, ‖c j‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hzero : (∑ i, ‖b i‖ ^ 2) = 0
  · change (∑ i, ‖b i‖ ^ 2) ≤ _
    rw [hzero]
    exact mul_nonneg hK hC
  have hEpos : 0 < ∑ i, ‖b i‖ ^ 2 := lt_of_le_of_ne hE (Ne.symm hzero)
  have hid : star (Fᴴ *ᵥ b) ⬝ᵥ c = star b ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hcauchy := finite_complex_cauchy_schwarz (Fᴴ *ᵥ b) c
  rw [hid, complex_self_quadratic, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hE] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right (hdual b) hC
  change (∑ i, ‖b i‖ ^ 2) ≤ _
  have hh : (∑ i, ‖b i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) ≤
      (K * ∑ j, ‖c j‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by nlinarith
  exact (mul_le_mul_iff_left₀ hEpos).mp hh
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
 theorem cosecant_row_sum_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ) (center : ι) :
    (∑ s, cosecantKernel (x s) (x center) ^ 2) +
        2 * ∑ s, |cosecantKernel (x center) (x s) * cotangentKernel (x center) (x s)| ≤
      1 / δ ^ 2 := by
  classical
  let F := Finset.univ.erase center
  let r := fun s => centeredCircleRemainder (x s - x center)
  have he (s : ι) : cosecantKernel (x center) (x s) * cotangentKernel (x center) (x s) =
      cosecantKernel (x s) (x center) * cotangentKernel (x s) (x center) := by
    rw [cosecantKernel_skew (x center) (x s), cotangentKernel_skew (x center) (x s)]
    ring
  have hsum : (∑ s, cosecantKernel (x s) (x center) ^ 2) +
      2 * ∑ s, |cosecantKernel (x center) (x s) * cotangentKernel (x center) (x s)| =
        ∑ s ∈ F, cosecantRowWeight (x s - x center) := by
    simp_rw [he]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [cosecantRowWeight_eq]
    apply (Finset.sum_erase_add _ _ (Finset.mem_univ center)).symm.trans ?_
    simp [cosecantRowWeight, F]
  have hb (s : ι) (hs : s ∈ F) :
      cosecantRowWeight (x s - x center) ≤ 3 / (Real.pi ^ 2 * (r s) ^ 2) := by
    have hd := hx s center (Finset.mem_erase.mp hs).1 ⌊x s - x center + 1 / 2⌋
    change δ ≤ |r s| at hd
    have hhalf : |r s| ≤ 1 / 2 := abs_le.mpr
      ⟨(centeredCircleRemainder_bounds _).1, (centeredCircleRemainder_bounds _).2.le⟩
    have hh := cosecantRowWeight_bound (x s - x center) |r s|
      ⌊x s - x center + 1 / 2⌋ (lt_of_lt_of_le hδ hd) hhalf rfl
    simpa only [sq_abs] using hh
  rw [hsum]
  calc
    _ ≤ ∑ s ∈ F, 3 / (Real.pi ^ 2 * (r s) ^ 2) := Finset.sum_le_sum hb
    _ = (3 / Real.pi ^ 2) * ∑ s ∈ F, 1 / (r s) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (circleSeparated_inverse_square_row x δ hδ hx center) (by positivity)
    _ = _ := by field_simp
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
 theorem reduced_fraction_cross_injective (q r h k : ℕ) (hq : 0 < q)
    (_hr : 0 < r) (hc : h.Coprime q) (kc : k.Coprime r) (he : h * r = k * q) :
    q = r ∧ h = k := by
  have hqr : q ∣ r := hc.symm.dvd_mul_left.mp (by rw [he]; exact dvd_mul_left q k)
  have hrq : r ∣ q := kc.symm.dvd_mul_left.mp (by rw [← he]; exact dvd_mul_left r h)
  have hqeq : q = r := Nat.dvd_antisymm hqr hrq
  refine ⟨hqeq, ?_⟩
  subst r
  exact Nat.eq_of_mul_eq_mul_right hq (by simpa only [mul_comm] using he)
 theorem reduced_fraction_circle_separation (Q q r h k : ℕ)
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (hh : h < q) (hk : k < r) (hc : h.Coprime q) (kc : k.Coprime r)
    (hne : (q, h) ≠ (r, k)) (m : ℤ) :
    1 / (Q : ℝ) ^ 2 ≤ |(h : ℝ) / q - (k : ℝ) / r - m| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hQR : (0 : ℝ) < Q := lt_of_lt_of_le hqR (by exact_mod_cast hqQ)
  let t : ℝ := (h : ℝ) / q - (k : ℝ) / r - m
  have ht : t ≠ 0 := by
    intro ht0
    have hhlo : 0 ≤ (h : ℝ) / q := by positivity
    have hklo : 0 ≤ (k : ℝ) / r := by positivity
    have hhhi : (h : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hh)
    have hkhi : (k : ℝ) / r < 1 := (div_lt_one hrR).mpr (by exact_mod_cast hk)
    have hmlo : (-1 : ℝ) < m := by dsimp [t] at ht0; linarith
    have hmhi : (m : ℝ) < 1 := by dsimp [t] at ht0; linarith
    have hm : m = 0 := by
      have hlo : (-1 : ℤ) < m := by exact_mod_cast hmlo
      have hhi : m < (1 : ℤ) := by exact_mod_cast hmhi
      omega
    have heR : (h : ℝ) * r = (k : ℝ) * q := by
      dsimp [t] at ht0
      rw [hm, Int.cast_zero, sub_zero, sub_eq_zero] at ht0
      exact (div_eq_div_iff hqR.ne' hrR.ne').mp ht0
    have heN : h * r = k * q := by exact_mod_cast heR
    obtain ⟨hqr, hhk⟩ := reduced_fraction_cross_injective q r h k hq hr hc kc heN
    exact hne (Prod.ext hqr hhk)
  let N : ℤ := (h : ℤ) * r - (k : ℤ) * q - m * q * r
  have hN : (N : ℝ) = (q : ℝ) * r * t := by
    dsimp [N, t]
    push_cast
    field_simp
  have hN0 : N ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero] at hN
    exact ht ((mul_eq_zero.mp hN.symm).resolve_left (mul_ne_zero hqR.ne' hrR.ne'))
  have hN1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
  have hN1R : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast hN1
  rw [hN, abs_mul, abs_mul, abs_of_pos hqR, abs_of_pos hrR] at hN1R
  have hprod : (q : ℝ) * r ≤ (Q : ℝ) ^ 2 := by
    have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hrQ' : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
    nlinarith
  have hhprod := mul_le_mul_of_nonneg_right hprod (abs_nonneg t)
  change 1 / (Q : ℝ) ^ 2 ≤ |t|
  apply (div_le_iff₀ (sq_pos_of_pos hQR)).mpr
  nlinarith
end Ostmann
end OAI
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set
open scoped ENNReal
theorem coordinateProjection {d n : ℕ} (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (a : Fin n → Fin d) (ha : Function.Injective a) :
    Measure.map (fun x : Fin d → ℝ => fun k => x (a k)) (Measure.pi μ) =
      Measure.pi (fun k => μ (a k)) := by
  classical
  symm
  apply Measure.pi_eq
  intro B hB
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hB)]
  let A := fun i : Fin d => if h : ∃ k, a k = i then B h.choose else univ
  have atImage (k : Fin n) : A (a k) = B k := by
    have h : ∃ j, a j = a k := ⟨k,rfl⟩
    simp only [A, dite_eq_left h]
    rw [ha h.choose_spec]
  have atOther (i : Fin d) (hi : i ∉ Finset.univ.image a) : A i = univ := by
    have h : ¬ ∃ k, a k=i := by simpa using hi
    simp [A,h]
  have hpre : (fun x : Fin d → ℝ => fun k => x (a k)) ⁻¹' univ.pi B = univ.pi A := by
    ext x
    constructor
    · intro hx i _
      by_cases h : ∃ k, a k = i
      · obtain ⟨k,rfl⟩ := h
        rw [atImage]
        exact hx k (mem_univ k)
      · simp [A,h]
    · intro hx k _
      simpa only [atImage] using hx (a k) (mem_univ _)
  rw [hpre, Measure.pi_pi]
  calc
    _ = ∏ i ∈ Finset.univ.image a, μ i (A i) :=
      (Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by simp [atOther i hi])).symm
    _ = _ := by rw [Finset.prod_image (fun _ _ _ _ h => ha h)]; simp only [atImage]
theorem cylinderIntegral {d : ℕ} {ι : Type*} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (I : Finset ι) (arity : ι → ℕ)
    (indices : ∀ i, Fin (arity i) → Fin d) (hinj : ∀ i ∈ I, Function.Injective (indices i))
    (weight : ι → ℝ≥0∞) (events : ∀ i, Set (Fin (arity i) → ℝ))
    (hm : ∀ i ∈ I, MeasurableSet (events i)) :
    (∫⁻ x : Fin d → ℝ, ∑ i ∈ I, weight i *
        (events i).indicator 1 (fun k => x (indices i k)) ∂(Measure.pi μ)) =
      ∑ i ∈ I, weight i * (Measure.pi (fun k => μ (indices i k))) (events i) := by
  classical
  have hproj (i : ι) : Measurable (fun x : Fin d → ℝ => fun k => x (indices i k)) := by fun_prop
  have hInd (i : ι) (hi : i ∈ I) : Measurable ((events i).indicator (1 : (Fin (arity i) → ℝ) → ℝ≥0∞)) :=
    (show Measurable (1 : (Fin (arity i) → ℝ) → ℝ≥0∞) from measurable_const).indicator (hm i hi)
  rw [lintegral_finsetSum I (f := fun i (x : Fin d → ℝ) =>
      weight i * (events i).indicator 1 (fun k => x (indices i k))) (fun i hi => measurable_const.mul
    ((hInd i hi).comp (hproj i)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul (weight i) (f := fun x : Fin d → ℝ =>
    (events i).indicator 1 (fun k => x (indices i k))) ((hInd i hi).comp (hproj i))]
  congr 1
  rw [← lintegral_map (f := (events i).indicator (1 : (Fin (arity i) → ℝ) → ℝ≥0∞))
    (hInd i hi) (hproj i),
    coordinateProjection μ _ (hinj i hi), lintegral_indicator_one (hm i hi)]
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set
open scoped ENNReal
theorem firstRejection_iff {n : ℕ} {s : ℝ} {x : Fin (n+1) → ℝ} :
    x ∈ firstRejection n s ↔ s ≤ prefixTest x (Fin.last n) ∧
      ∀ j < Fin.last n, j.val % 2 = n % 2 → prefixTest x j < s := by
  classical
  simp only [firstRejection, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · intro h
    refine ⟨h.1, fun j hj hp => ?_⟩
    simpa [hj, hp] using h.2 j
  · intro h
    refine ⟨h.1, fun j => ?_⟩
    split
    · rename_i hj
      exact h.2 j hj.1 hj.2
    · exact mem_univ _
private theorem sum_initial {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    ∑ k ∈ Finset.Iic j, x k = ∑ k, if k ≤ j then x k else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp
theorem prefixTest_zero {n : ℕ} (t : ℝ) (v : Fin n → ℝ) :
    prefixTest (Fin.cons t v) 0 = 3*t := by
  simp [prefixTest, sum_initial]
  ring
theorem prefixTest_scaled {n : ℕ} (t : ℝ) (v : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    prefixTest (Fin.cons t (fun k => t*v k)) j.succ = t*(1+prefixTest v j) := by
  simp only [prefixTest, sum_initial, Fin.sum_univ_succ (n := n+1), Fin.zero_le, ite_true,
    Fin.cons_zero, Fin.cons_succ, Fin.succ_le_succ_iff]
  have hsum : (∑ k, if k ≤ j then t*v k else 0) =
      t * (∑ k, if k ≤ j then v k else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp_all
  rw [hsum]
  ring
theorem firstRejection_cons_iff {n : ℕ} (s t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ) :
    Fin.cons t (fun k => t*v k) ∈ firstRejection (n+1) s ↔
      ((n+1)%2 = 0 → 3*t < s) ∧ v ∈ firstRejection n (s/t-1) := by
  rw [firstRejection_iff, firstRejection_iff]
  have hlast : Fin.last (n+1) = (Fin.last n).succ := rfl
  have hzero : (0 : Fin (n+2)) < Fin.last (n+1) := by
    change 0 < n+1
    omega
  rw [hlast, prefixTest_scaled]
  constructor
  · intro h
    refine ⟨fun hpar => ?_, ?_, ?_⟩
    · have hh := h.2 0 hzero (by simpa using hpar.symm)
      simpa only [prefixTest_zero] using hh
    · apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ ht).mpr
      nlinarith only [h.1]
    · intro j hj hp
      have hh := h.2 j.succ (Fin.succ_lt_succ_iff.mpr hj) (by
        change (j.val+1)%2=(n+1)%2
        omega)
      rw [prefixTest_scaled] at hh
      apply (lt_sub_iff_add_lt).mpr
      apply (lt_div_iff₀ ht).mpr
      nlinarith only [hh]
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := (div_le_iff₀ ht).mp ((sub_le_iff_le_add).mp h.2.1)
      nlinarith only [hh]
    · intro j
      induction j using Fin.cases with
      | zero =>
        intro _ hp
        rw [prefixTest_zero]
        exact h.1 (by simpa using hp.symm)
      | succ j =>
        intro hj hp
        rw [prefixTest_scaled]
        have hp' : j.val % 2 = n % 2 := by
          change (j.val+1) % 2 = (n+1) % 2 at hp
          omega
        have hh := h.2.2 j (Fin.succ_lt_succ_iff.mp hj) hp'
        have := (lt_div_iff₀ ht).mp ((lt_sub_iff_add_lt).mp hh)
        nlinarith only [this]
def orderedSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {v | Antitone v ∧ (∀ i, 0 < v i) ∧ (∀ i, v i ≤ 1)}
theorem strict_subset_ordered (n : ℕ) : prefixSimplex n ⊆ orderedSimplex n :=
  fun _ h => ⟨h.1.antitone, h.2⟩
theorem orderedSimplex_cons_iff {n : ℕ} (t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ) :
    Fin.cons t (fun i => t*v i) ∈ orderedSimplex (n+1) ↔ t ≤ 1 ∧ v ∈ orderedSimplex n := by
  constructor
  · intro h
    refine ⟨h.2.2 0, ?_, ?_, ?_⟩
    · intro i j hij
      exact (mul_le_mul_iff_right₀ ht).mp (h.1 (Fin.succ_le_succ_iff.mpr hij))
    · intro i
      exact (mul_pos_iff_of_pos_left ht).mp (h.2.1 i.succ)
    · intro i
      have hi : t*v i ≤ t := h.1 (Fin.zero_le i.succ)
      nlinarith only [hi, ht]
  · rintro ⟨ht', hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        intro j _
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          change t*v j ≤ t
          nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hv.2.2 j))]
      | succ i =>
        intro j
        induction j using Fin.cases with
        | zero => intro hij; simp at hij
        | succ j => intro hij; exact mul_le_mul_of_nonneg_left (hv.1 (Fin.succ_le_succ_iff.mp hij)) ht.le
    · intro i
      induction i using Fin.cases with
      | zero => exact ht
      | succ i => exact mul_pos ht (hv.2.1 i)
    · intro i
      induction i using Fin.cases with
      | zero => exact ht'
      | succ i =>
        change t * v i ≤ 1
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hv.2.2 i))]
theorem prefixKernel_scaled {n : ℕ} (t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ) :
    prefixKernel (Fin.cons t (fun k => t*v k)) =
      ENNReal.ofReal ((t⁻¹)^(n+3)) * prefixKernel v := by
  unfold prefixKernel
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Fin.prod_univ_succ]
  change t⁻¹ * (∏ i : Fin n, (t * v i.castSucc)⁻¹) * ((t * v (Fin.last n)) ^ 2)⁻¹ = _
  simp only [mul_inv_rev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow, inv_pow, pow_succ]
  ring
theorem measurable_orderedSimplex (n : ℕ) : MeasurableSet (orderedSimplex n) := by
  have hm : MeasurableSet {x : Fin (n+1) → ℝ | Antitone x} := by
    have heq : {x : Fin (n+1) → ℝ | Antitone x} =
        ⋂ (i : Fin (n+1)) (j : Fin (n+1)), if i ≤ j then {x | x j ≤ x i} else univ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter]
      constructor
      · intro h i j
        split
        · rename_i hle; exact h hle
        · exact mem_univ _
      · intro h i j hle
        simpa [hle] using h i j
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    split
    · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  change MeasurableSet ({x : Fin (n+1) → ℝ | Antitone x} ∩
    ({x | ∀ k, 0 < x k} ∩ {x | ∀ k, x k ≤ 1}))
  apply hm.inter
  simp only [ofPred_forall]
  exact (MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k) measurable_const)
def geometricIntegrand (n : ℕ) (s : ℝ) : (Fin (n+1) → ℝ) → ℝ≥0∞ :=
  (firstRejection n s ∩ orderedSimplex n).indicator prefixKernel
def geometricTerm (n : ℕ) (s : ℝ) : ℝ≥0∞ := ∫⁻ x, geometricIntegrand n s x
theorem measurable_geometricIntegrand (n : ℕ) (s : ℝ) : Measurable (geometricIntegrand n s) := by
  refine Measurable.indicator ?_ ((measurable_firstRejection n s).inter (measurable_orderedSimplex n))
  unfold prefixKernel
  fun_prop
theorem scaledIntegral {d : ℕ} (t : ℝ) (ht : 0 < t) (f : (Fin d → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f (t • x)) = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul t), Measure.map_addHaar_smul _ ht.ne',
    lintegral_smul_measure]
  simp [abs_of_pos (inv_pos.mpr (pow_pos ht d))]
theorem rescaledIntegrand {n : ℕ} (s t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ)
    (ht' : t ≤ 1) (hfirst : (n+1)%2=0 → 3*t < s) :
    geometricIntegrand (n+1) s (Fin.cons t (t • v)) =
      ENNReal.ofReal ((t⁻¹)^(n+3)) * geometricIntegrand n (s/t-1) v := by
  have he : Fin.cons t (t • v) ∈ firstRejection (n+1) s ∩ orderedSimplex (n+1) ↔
      v ∈ firstRejection n (s/t-1) ∩ orderedSimplex n := by
    change (Fin.cons t (fun k => t*v k) ∈ firstRejection (n+1) s ∧
        Fin.cons t (fun k => t*v k) ∈ orderedSimplex (n+1)) ↔ _
    rw [firstRejection_cons_iff s t ht, orderedSimplex_cons_iff t ht]
    change (((n+1)%2=0 → 3*t<s) ∧ v ∈ firstRejection n (s/t-1)) ∧
        (t≤1 ∧ v ∈ orderedSimplex n) ↔ v ∈ firstRejection n (s/t-1) ∧ v ∈ orderedSimplex n
    tauto
  unfold geometricIntegrand
  by_cases h : v ∈ firstRejection n (s/t-1) ∩ orderedSimplex n
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem h]
    exact prefixKernel_scaled t ht v
  · simp [indicator_of_notMem h, indicator_of_notMem (fun h' => h (he.mp h'))]
theorem slicedIntegral {n : ℕ} (s t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hfirst : (n+1)%2=0 → 3*t < s) :
    (∫⁻ v : Fin (n+1) → ℝ, geometricIntegrand (n+1) s (Fin.cons t v)) =
      ENNReal.ofReal ((t^2)⁻¹) * geometricTerm n (s/t-1) := by
  let f := fun v : Fin (n+1) → ℝ => geometricIntegrand (n+1) s (Fin.cons t v)
  have hf : Measurable f := by
    apply (measurable_geometricIntegrand _ _).comp
    apply Measurable.of_eval
    intro i
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have hsub := scaledIntegral t ht f hf
  have hscl : (∫⁻ v, f (t • v)) =
      ENNReal.ofReal ((t⁻¹)^(n+3)) * geometricTerm n (s/t-1) := by
    simp_rw [f, rescaledIntegrand s t ht _ ht' hfirst]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hone : ENNReal.ofReal (t^(n+1)) * ENNReal.ofReal ((t^(n+1))⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    simp [(pow_ne_zero _ ht.ne')]
  have hratio : ENNReal.ofReal (t^(n+1)) * ENNReal.ofReal ((t⁻¹)^(n+3)) =
      ENNReal.ofReal ((t^2)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show n+3=(n+1)+2 by omega, pow_add (t⁻¹) (n+1) 2, ← mul_assoc, inv_pow]
    simp [ht.ne', inv_pow]
  calc
    _ = ENNReal.ofReal (t^(n+1)) * ∫⁻ v, f (t • v) := by
      rw [hsub, ← mul_assoc, hone, one_mul]
    _ = _ := by rw [hscl, ← mul_assoc, hratio]
theorem firstCoordinateIntegral {n : ℕ} (s : ℝ) :
    geometricTerm (n+1) s = ∫⁻ t, ∫⁻ v : Fin (n+1) → ℝ,
      geometricIntegrand (n+1) s (Fin.cons t v) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).symm
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).symm
  have hmap := hp.lintegral_comp (measurable_geometricIntegrand (n+1) s)
  have he (p : ℝ × (Fin (n+1) → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change _ = geometricTerm (n+1) s at hmap
  rw [← hmap]
  change (∫⁻ p : ℝ × (Fin (n+1) → ℝ), geometricIntegrand (n+1) s (e p)
      ∂((volume : Measure ℝ).prod volume)) = _
  calc
    _ = ∫⁻ t, ∫⁻ v, geometricIntegrand (n+1) s (e (t,v)) :=
      lintegral_prod (fun p : ℝ × (Fin (n+1) → ℝ) => geometricIntegrand (n+1) s (e p))
        ((measurable_geometricIntegrand (n+1) s).comp e.measurable).aemeasurable
    _ = _ := by simp only [he]
def firstRange (n : ℕ) (s : ℝ) : Set ℝ :=
  {t | 0 < t ∧ t ≤ 1 ∧ ((n+1)%2=0 → 3*t < s)}
def levelRange (n : ℕ) (s : ℝ) : Set ℝ := {w | s ≤ w ∧ ((n+1)%2=0 → 3 < w)}
theorem measurable_firstRange (n : ℕ) (s : ℝ) : MeasurableSet (firstRange n s) := by
  by_cases hp : (n+1)%2=0
  · have h : firstRange n s = Ioc 0 1 ∩ {t | 3*t<s} := by
      ext t; simp [firstRange, hp, and_assoc]
    rw [h]
    exact measurableSet_Ioc.inter (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
  · have h : firstRange n s = Ioc 0 1 := by ext t; simp [firstRange, hp]
    rw [h]
    exact measurableSet_Ioc
theorem projection_in_firstRange {n : ℕ} {s t : ℝ} {v : Fin (n+1) → ℝ}
    (h : Fin.cons t v ∈ firstRejection (n+1) s ∩ orderedSimplex (n+1)) : t ∈ firstRange n s := by
  refine ⟨h.2.2.1 0, h.2.2.2 0, fun hp => ?_⟩
  have hz : (0 : Fin (n+2)) < Fin.last (n+1) := by change 0 < n+1; omega
  simpa only [prefixTest_zero] using
    (firstRejection_iff.mp h.1).2 0 hz (by simpa only [Fin.val_zero, Nat.zero_mod] using hp.symm)
theorem sliced_geometricTerm (n : ℕ) (s : ℝ) : geometricTerm (n+1) s =
    ∫⁻ t in firstRange n s, ENNReal.ofReal ((t^2)⁻¹) * geometricTerm n (s/t-1) := by
  rw [firstCoordinateIntegral, ← lintegral_indicator (measurable_firstRange n s)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ firstRange n s
  · rw [indicator_of_mem ht]
    exact slicedIntegral s t ht.1 ht.2.1 ht.2.2
  · rw [indicator_of_notMem ht]
    have hz (v : Fin (n+1) → ℝ) : geometricIntegrand (n+1) s (Fin.cons t v) = 0 :=
      indicator_of_notMem (fun h => ht (projection_in_firstRange h)) _
    simp only [hz, lintegral_zero]
theorem reciprocal_image (n : ℕ) (s : ℝ) (hs : 0 < s) :
    (fun t : ℝ => s/t) '' firstRange n s = levelRange n s := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · apply (le_div_iff₀ ht.1).mpr
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr ht.2.1)]
    · intro hp
      exact (lt_div_iff₀ ht.1).mpr (ht.2.2 hp)
  · intro hw
    have hwpos := hs.trans_le hw.1
    refine ⟨s/w, ⟨div_pos hs hwpos, (div_le_one hwpos).mpr hw.1, fun hp => ?_⟩, ?_⟩
    · have h := hw.2 hp
      have hmul := mul_lt_mul_of_pos_left h hs
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hwpos).mpr (by linarith)
    · field_simp
theorem geometricRecurrence (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal s * geometricTerm (n+1) s =
      ∫⁻ w in levelRange n s, geometricTerm n (w-1) := by
  have hder (t : ℝ) (ht : t ∈ firstRange n s) :
      HasDerivWithinAt (fun u : ℝ => s/u) (-s/t^2) (firstRange n s) t := by
    convert ((hasDerivAt_const t s).div (hasDerivAt_id' t) ht.1.ne').hasDerivWithinAt using 1
    ring
  have hinj : InjOn (fun t : ℝ => s/t) (firstRange n s) := by
    intro t ht u hu he
    have h : s*u = s*t := (div_eq_div_iff ht.1.ne' hu.1.ne').mp he
    exact (mul_left_cancel₀ hs.ne' h).symm
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul (measurable_firstRange n s)
    hder hinj (fun w => geometricTerm n (w-1))
  rw [reciprocal_image n s hs] at hchange
  rw [hchange, sliced_geometricTerm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le]
  congr 2
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))]
  ring
end
end ChenSections.UpperMassProof
end

section
open MeasureTheory Set
namespace Chen.LinearSieve
theorem continuousOn_shift_rosserContinuousTerm (n : ℕ) :
    ContinuousOn (fun s => rosserContinuousTerm n (s - 1)) (Ioi 1) := by
  apply (continuousOn_rosserContinuousTerm n).comp (continuousOn_id.sub continuousOn_const)
  intro s hs
  change 0 < s - 1
  exact sub_pos.mpr hs
theorem hasDerivAt_rosserContinuousTerm (n : ℕ) (s : ℝ)
    (hs : rosserContinuousCutoff (n + 2) < s) :
    HasDerivAt (rosserContinuousTerm (n + 2))
      (-(rosserContinuousTerm (n + 1) (s - 1) + rosserContinuousTerm (n + 2) s) / s) s := by
  have hc := rosserContinuousCutoff_bounds (n + 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcont : ContinuousOn (fun t => rosserContinuousTerm (n + 1) (t - 1))
      (Ici (rosserContinuousCutoff (n + 2))) := by
    apply (continuousOn_shift_rosserContinuousTerm (n + 1)).mono
    intro t ht
    change 1 < t
    linarith [show rosserContinuousCutoff (n + 2) ≤ t from ht]
  exact hasDerivAt_continuousTail _ _ (by linarith) (by linarith) _ hcont
    (fun t ht => rosserContinuousTerm_eq_zero (n + 1) (t - 1) (by push_cast; linarith)) s hs
theorem hasDerivAt_mul_rosserContinuousTerm (n : ℕ) (s : ℝ)
    (hs : rosserContinuousCutoff (n + 2) < s) :
    HasDerivAt (fun s => s * rosserContinuousTerm (n + 2) s)
      (-rosserContinuousTerm (n + 1) (s - 1)) s := by
  have hc := (rosserContinuousCutoff_bounds (n + 2)).1
  have hs0 : s ≠ 0 := by linarith
  convert! (hasDerivAt_id s).mul (hasDerivAt_rosserContinuousTerm n s hs) using 1
  dsimp only [id_eq]
  field_simp
  ring
theorem continuousOn_deriv_rosserContinuousTerm (n : ℕ) :
    ContinuousOn (deriv (rosserContinuousTerm (n + 2)))
      (Ioi (rosserContinuousCutoff (n + 2))) := by
  have hc := (rosserContinuousCutoff_bounds (n + 2)).1
  have hsub1 : Ioi (rosserContinuousCutoff (n + 2)) ⊆ Ioi 1 := by
    intro s hs
    change 1 < s
    linarith [show rosserContinuousCutoff (n + 2) < s from hs]
  have hsub0 : Ioi (rosserContinuousCutoff (n + 2)) ⊆ Ioi 0 := by
    intro s hs
    exact lt_trans zero_lt_one (show 1 < s from hsub1 hs)
  have hcont := (((continuousOn_shift_rosserContinuousTerm (n + 1)).mono hsub1).add
    ((continuousOn_rosserContinuousTerm (n + 2)).mono hsub0)).neg.div continuousOn_id
      (fun s hs => ne_of_gt (hsub0 hs))
  apply hcont.congr
  intro s hs
  exact (hasDerivAt_rosserContinuousTerm n s hs).deriv
theorem deriv_rosserContinuousTerm_nonpos (n : ℕ) (s : ℝ)
    (hs : rosserContinuousCutoff (n + 2) < s) :
    deriv (rosserContinuousTerm (n + 2)) s ≤ 0 := by
  have hc := (rosserContinuousCutoff_bounds (n + 2)).1
  have hs0 : 0 < s := by linarith
  rw [(hasDerivAt_rosserContinuousTerm n s hs).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ hs0.le
  exact neg_nonpos.mpr (add_nonneg
    (rosserContinuousTerm_nonneg (n + 1) (s - 1) (by linarith))
    (rosserContinuousTerm_nonneg (n + 2) s hs0))
theorem mul_rosserContinuousTerm_constant_below (n : ℕ) (s : ℝ)
    (hs0 : 0 < s) (hs : s ≤ rosserContinuousCutoff (n + 2)) :
    s * rosserContinuousTerm (n + 2) s = rosserContinuousCutoff (n + 2) *
      rosserContinuousTerm (n + 2) (rosserContinuousCutoff (n + 2)) := by
  have hc := rosserContinuousCutoff_bounds (n + 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  change s * continuousTail _ _ _ s = rosserContinuousCutoff (n + 2) * continuousTail _ _ _ _
  rw [mul_continuousTail _ _ _ _ hs0.ne', mul_continuousTail _ _ _ _ (by linarith)]
  simp only [tailCutoff, max_eq_right hs, max_self]
theorem antitoneOn_mul_shift_rosserContinuousTerm (n : ℕ) :
    AntitoneOn (fun s => s * rosserContinuousTerm n (s - 1)) (Ioi 1) := by
  intro s hs t ht hst
  have hs0 : 0 < s - 1 := sub_pos.mpr hs
  have ht0 : 0 < t - 1 := sub_pos.mpr ht
  have hst' : s - 1 ≤ t - 1 := sub_le_sub_right hst 1
  have hw : (t - 1) * rosserContinuousTerm n (t - 1) ≤ (s - 1) * rosserContinuousTerm n (s - 1) :=
    antitoneOn_mul_rosserContinuousTerm n hs0 ht0 hst'
  have hf : rosserContinuousTerm n (t - 1) ≤ rosserContinuousTerm n (s - 1) :=
    antitoneOn_rosserContinuousTerm n hs0 ht0 hst'
  linarith
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchProof
open Finset Real UpperSupport UpperErrorProof
open scoped Classical
noncomputable def sievePrimes (N : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter fun p => p.Prime ∧ (p:ℝ) < x ∧ ¬ p ∣ N
def survives (P : Finset ℕ) (m : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ m
noncomputable def column {α : Type*} (A : Finset α) (test : α → ℕ → Prop) (d : ℕ) : ℝ := by
  classical exact Nat.cast ((A.filter (fun m => test m d)).card)
noncomputable def divisorWeight (D : Finset ℕ) (w : ℕ → ℝ) (test : ℕ → Prop) : ℝ := by
  classical exact ∑ d ∈ D, if test d then w d else 0
theorem sum_of_divisor_columns {α : Type*} (A : Finset α) (test : α → ℕ → Prop)
    (D : Finset ℕ) (w : ℕ → ℝ) :
    ∑ m ∈ A, divisorWeight D w (test m) = ∑ d ∈ D, w d * column A test d := by
  classical
  unfold divisorWeight column
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul,mul_comm]
theorem ordinary_survivor_criterion {N p : ℕ} (hp : p ∈ ordinaryPrimes N) (x : ℝ) :
    N-p ∈ ordinarySurvivors N x ↔ survives (sievePrimes N x) (N-p) := by
  classical
  obtain ⟨hpN,hp',hcop⟩ := Finset.mem_filter.mp hp
  have hpLt := Finset.mem_range.mp hpN
  have hm : 0 < N-p := Nat.sub_pos_of_lt hpLt
  have hmLt : N-p < N := by have := hp'.pos; omega
  rw [mem_ordinarySurvivors]
  have hsub : N-(N-p) = p := Nat.sub_sub_self hpLt.le
  rw [hsub]
  have hnot := hp'.coprime_iff_not_dvd.mp hcop
  simp only [hm,hmLt,hp',hnot,not_false_eq_true,true_and]
  constructor
  · intro h q hq hd
    obtain ⟨_,hprime,hlt,hnd⟩ := Finset.mem_filter.mp hq
    exact (not_lt_of_ge (h q (Nat.mem_primeFactors.mpr ⟨hprime,hd,hm.ne'⟩) hnd)) hlt
  · intro h q hq hnd
    by_contra! hlt
    have hdiv := Nat.dvd_of_mem_primeFactors hq
    have hqLt := lt_of_le_of_lt (Nat.le_of_dvd hm hdiv) hmLt
    exact h q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqLt,Nat.prime_of_mem_primeFactors hq,hlt,hnd⟩) hdiv
noncomputable def siftedProgression (N d : ℕ) (z : ℝ) : Finset ℕ := by
  classical exact (progressionPrimes N d).filter (fun p => survives (sievePrimes N z) (N-p))
theorem sifted_card (N q : ℕ) (z : ℝ) :
    (siftedProgression N q z).card =
      ((ordinarySurvivors N z).filter (fun m => q ∣ m)).card := by
  classical
  apply Finset.card_bij (fun p _ => N-p)
  · intro p hp
    obtain ⟨hprog,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hord,hq⟩ := Finset.mem_filter.mp hprog
    exact Finset.mem_filter.mpr ⟨(ordinary_survivor_criterion hord z).2 hs,hq⟩
  · intro p hp p' hp' h
    have hl (u) (hu : u ∈ siftedProgression N q z) : u < N :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    have := hl _ hp; have := hl _ hp'; omega
  · intro m hm
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm0,hmN,hp,hnd,_⟩ := (mem_ordinarySurvivors N m z).1 hs
    have hback : N-(N-m) = m := Nat.sub_sub_self hmN.le
    have hord : N-m ∈ ordinaryPrimes N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp,hp.coprime_iff_not_dvd.mpr hnd⟩
    refine ⟨N-m,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hord,by rwa [hback]⟩,?_⟩,hback⟩
    exact (ordinary_survivor_criterion hord z).1 (by rwa [hback])
theorem progression_empty_of_prime_dvd {N q : ℕ} (hq : q.Prime) (hd : q ∣ N) :
    progressionPrimes N q = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ho,hm⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr,hp',hcop⟩ := Finset.mem_filter.mp ho
  have hpLt := Finset.mem_range.mp hr
  have hqp : q ∣ p := by
    rw [←Nat.sub_sub_self hpLt.le]
    exact Nat.dvd_sub hd hm
  have : q ∣ 1 := by simpa [Nat.Coprime.gcd_eq_one hcop] using Nat.dvd_gcd hqp hd
  exact hq.ne_one (Nat.dvd_one.mp this)
theorem ordinary_column (N q d : ℕ) (hcop : q.Coprime d) :
    column (progressionPrimes N q) (fun p m => m ∣ N-p) d =
      ((progressionPrimes N (q*d)).card : ℝ) := by
  classical
  unfold column progressionPrimes
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ))
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp,hq⟩,hd⟩
    exact ⟨hp,hcop.mul_dvd_of_dvd_of_dvd hq hd⟩
  · rintro ⟨hp,hprod⟩
    exact ⟨⟨hp,(dvd_mul_right q d).trans hprod⟩,(dvd_mul_left d q).trans hprod⟩
theorem centered_column_error (D : Finset ℕ) (w count center : ℕ → ℝ)
    (B : ℝ) (_hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (he : ∀ d ∈ D, |count d-center d| ≤ B) :
    |(∑ d ∈ D, w d*count d) - ∑ d ∈ D, w d*center d| ≤ D.card*B := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ D, |w d*count d-w d*center d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, B := Finset.sum_le_sum fun d hd => by
      rw [←mul_sub,abs_mul]
      exact (mul_le_mul (hw d hd) (he d hd) (abs_nonneg _) zero_le_one).trans (by simp)
    _ = _ := by simp [nsmul_eq_mul]
theorem density_column (q d : ℕ) (h : q.Coprime d) (size : ℝ) :
    size/(Nat.totient (q*d):ℝ) = size/(Nat.totient q:ℝ)/(Nat.totient d:ℝ) := by
  rw [Nat.totient_mul h,Nat.cast_mul]
  ring
theorem large_prime_unique {q₁ q₂ d₁ d₂ : ℕ} {z : ℝ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hz : z ≤ (q₁:ℝ))
    (hsmall : ∀ p, p.Prime → p ∣ d₂ → (p:ℝ) < z)
    (h : q₁*d₁ = q₂*d₂) : q₁ = q₂ ∧ d₁ = d₂ := by
  have hd : q₁ ∣ q₂*d₂ := h ▸ dvd_mul_right q₁ d₁
  obtain hq | hd₂ := hq₁.dvd_mul.mp hd
  · have he := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hq
    subst q₂
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hq₁.pos h⟩
  · exact ((not_lt_of_ge hz) (hsmall _ hq₁ hd₂)).elim
theorem count_distinct_outer_moduli (Q : Finset ℕ) (D : ℕ → Finset ℕ)
    (H : ℕ) (z : ℝ) (hq : ∀ q ∈ Q, q.Prime ∧ z ≤ (q:ℝ))
    (hs : ∀ q ∈ Q, ∀ d ∈ D q, ∀ p, p.Prime → p ∣ d → (p:ℝ) < z)
    (hr : ∀ q ∈ Q, ∀ d ∈ D q, 1 ≤ q*d ∧ q*d ≤ H) :
    (∑ q ∈ Q, (D q).card) ≤ H := by
  classical
  rw [← Finset.card_sigma]
  let S := Q.sigma D
  have himg : Set.MapsTo (fun v : (q : ℕ) × ℕ => v.1*v.2) (↑S) (↑(Icc 1 H)) := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp hv
    exact Finset.mem_Icc.mpr (hr _ h₁ _ h₂)
  have hinj : Set.InjOn (fun v : (q : ℕ) × ℕ => v.1*v.2) (↑S) := by
    rintro ⟨q,d⟩ hv ⟨p,k⟩ hw heq
    obtain ⟨hq',hd⟩ := Finset.mem_sigma.mp hv
    obtain ⟨hp',hk⟩ := Finset.mem_sigma.mp hw
    obtain ⟨rfl,rfl⟩ := large_prime_unique (hq q hq').1 (hq p hp').1 (hq q hq').2
      (hs p hp' k hk) heq
    rfl
  simpa [S,Nat.card_Icc] using Finset.card_le_card_of_injOn _ himg hinj
private theorem sum_keep (N q : ℕ) (z : ℝ) :
    (∑ p ∈ progressionPrimes N q, if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) =
    (siftedProgression N q z).card := by
  classical
  rw [← Finset.sum_filter]
  simp [siftedProgression]
theorem ordinary_modulus_expansion (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) :
    ∑ p ∈ progressionPrimes N q, divisorWeight D w (fun d => d ∣ N-p) =
      ∑ d ∈ D, w d * ((progressionPrimes N (q*d)).card:ℝ) := by
  rw [sum_of_divisor_columns]
  exact Finset.sum_congr rfl fun d hd => by rw [ordinary_column N q d (hcop d hd)]
private theorem ordinary_center_sum (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) :
    (∑ d ∈ D, w d * (((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ))) =
      ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d:ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [density_column q d (hcop d hd)]
  ring
theorem ordinary_expansion_error (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((progressionPrimes N (q*d)).card:ℝ) -
        ((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ)| ≤ B) :
    |(∑ p ∈ progressionPrimes N q, divisorWeight D w (fun d => d ∣ N-p)) -
      ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d:ℝ))| ≤ D.card*B := by
  rw [ordinary_modulus_expansion _ _ _ _ hcop, ← ordinary_center_sum _ _ _ _ hcop]
  exact centered_column_error _ _ _ _ _ hb hw hap
theorem ordinary_sieve_lower (N q : ℕ) (z : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((progressionPrimes N (q*d)).card:ℝ) -
        ((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ)| ≤ B)
    (hpoint : ∀ p ∈ progressionPrimes N q, divisorWeight D w (fun d => d ∣ N-p) ≤
        if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) :
    ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
      (∑ d ∈ D, w d / (Nat.totient d:ℝ)) - D.card*B ≤
      (siftedProgression N q z).card := by
  have he := (abs_le.mp (ordinary_expansion_error N q D w B hcop hb hw hap)).1
  have hs := Finset.sum_le_sum hpoint
  rw [sum_keep] at hs
  linarith
theorem ordinary_sieve_upper (N q : ℕ) (z : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((progressionPrimes N (q*d)).card:ℝ) -
        ((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ)| ≤ B)
    (hpoint : ∀ p ∈ progressionPrimes N q,
        (if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) ≤
        divisorWeight D w (fun d => d ∣ N-p)) :
    ((siftedProgression N q z).card:ℝ) ≤
    ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
      (∑ d ∈ D, w d / (Nat.totient d:ℝ)) + D.card*B := by
  have he := (abs_le.mp (ordinary_expansion_error N q D w B hcop hb hw hap)).2
  have hs := Finset.sum_le_sum hpoint
  rw [sum_keep] at hs
  linarith
end ChenSections.UpperBranchProof
end

section
namespace ChenSections.UpperErrorPrimeCount
open Real Finset MeasureTheory UpperSupportProof UpperErrorTheta UpperProduct UpperErrorProof
open scoped Interval
private noncomputable def integrand (t : ℝ) := Chebyshev.theta t / (t*log t^2)
private theorem integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable integrand volume a b := by
  have h : ContinuousOn (fun t : ℝ => (t*log t^2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog : 0 < log t := log_pos (by linarith [ht.1])
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  unfold integrand
  simpa only [div_eq_mul_inv] using (Chebyshev.theta_mono.intervalIntegrable
    (μ := volume) (a := a) (b := b)).mul_continuousOn h
private theorem small_initial {x : ℝ} (hx : 0 < x) (hlog : 1400 ≤ log x) :
    4*exp (0.9*log x) ≤ 0.01*x/(log x)^2 := by
  have h1 : (800:ℝ) ≤ exp (log x/40) := by
    calc
      _ ≤ 2^10 := by norm_num
      _ ≤ (exp 1)^10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 10 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have h2 : log x/40 ≤ exp (log x/40) := by linarith [add_one_le_exp (log x/40)]
  have h := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
  rw [←exp_add,show log x/40 + log x/40 = log x/20 by ring] at h
  have h' : 20*log x ≤ exp (log x/20) := by linarith only [h]
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 20*log x) h' 2
  rw [sq (exp _),←exp_add,show log x/20 + log x/20 = 0.1*log x by ring] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (exp_pos (0.9*log x)).le
  rw [←exp_add,show 0.9*log x+0.1*log x=log x by ring,exp_log hx] at hmul
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
  nlinarith only [hmul]
private theorem theta_relative (hpsi : IntegratedPsiBound) {t : ℝ} (ht : 0 < t) (hl : 120 ≤ log t) :
    0.99*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ 1.01*t := by
  have hb := abs_le.mp (theta_from_integratedPsi hpsi ht hl)
  have hs : t/(100*log t) ≤ t/100 := div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith)
  constructor <;> linarith [hb.1,hb.2]
private theorem integral_upper (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x) (hxlog : 1400 ≤ log x) :
    (∫ t in 2..x, integrand t) ≤ 1.27*x/(log x)^2 := by
  let a := exp (0.9*log x)
  have ha : 2 ≤ a := by dsimp [a]; linarith [add_one_le_exp (0.9*log x)]
  have hax : a ≤ x := (le_log_iff_exp_le hx).mp (by linarith)
  have hxlog0 : 0 < log x := by linarith
  have hlo : (∫ t in 2..a, integrand t) ≤ 4*a := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) ha (integrable le_rfl ha)
      (g:=fun _ => (4:ℝ)) intervalIntegrable_const (fun t ht => ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul] at h
      linarith only [h]
    · have ht0 : 0 < t := by linarith [ht.1]
      have hθ := Chebyshev.theta_le_log4_mul_x ht0.le
      have hlog : log 2 ≤ log t := log_le_log (by norm_num) ht.1
      have h2 := log_two_gt_d9
      have h4 : log 4 < 1.4 := by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith [log_two_lt_d9]
      have hs : (0.6:ℝ)^2 ≤ log t^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      unfold integrand
      apply (div_le_iff₀ (mul_pos ht0 (sq_pos_of_pos (by linarith)))).mpr
      exact hθ.trans (by nlinarith [mul_le_mul_of_nonneg_right h4.le ht0.le,
        mul_le_mul_of_nonneg_left hs ht0.le])
  have hhi : (∫ t in a..x, integrand t) ≤ 1.25*x/log x^2 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) hax (integrable ha hax)
      (g:=fun _ => 1.25/log x^2) intervalIntegrable_const (fun t ht => ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul] at h
      apply h.trans
      have := mul_le_mul_of_nonneg_right (by linarith : x-a≤x) (by positivity : 0 ≤ 1.25/log x^2)
      exact this.trans_eq (by ring)
    · have ht0 : 0 < t := by linarith [ht.1]
      have hl := log_le_log (show 0 < a by linarith) ht.1
      change log (exp _) ≤ _ at hl
      rw [log_exp] at hl
      have hθ := (theta_relative hpsi ht0 (by linarith)).2
      have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 0.9*log x) hl 2
      unfold integrand
      apply (div_le_div_iff₀ (mul_pos ht0 (sq_pos_of_pos (by linarith))) (sq_pos_of_pos hxlog0)).mpr
      have hC : 1.01 * log x^2 ≤ 1.25*log t^2 := by nlinarith only [hs,sq_nonneg (log x)]
      nlinarith only [mul_le_mul_of_nonneg_right hθ (sq_nonneg (log x)),
        mul_le_mul_of_nonneg_right hC ht0.le]
  rw [←intervalIntegral.integral_add_adjacent_intervals (integrable le_rfl ha) (integrable ha hax)]
  have hi := small_initial hx hxlog
  change 4*a ≤ _ at hi
  have hp : 0 ≤ x/log x^2 := by positivity
  simp only [mul_div_assoc] at hhi hi ⊢
  linarith only [hlo,hhi,hi,hp]
private theorem integral_lower (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x) (hxlog : 1400 ≤ log x) :
    0.49*x/log x^2 ≤ ∫ t in 2..x, integrand t := by
  have hx2 : 2 ≤ x/2 := by linarith [log_le_sub_one_of_pos hx]
  have hxx : x/2 ≤ x := by linarith
  have hlo : 0 ≤ ∫ t in 2..x/2, integrand t :=
    intervalIntegral.integral_nonneg hx2 (fun t ht => div_nonneg (Chebyshev.theta_nonneg _)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))
  have h := intervalIntegral.integral_mono_on (μ:=volume) hxx
    (f:=fun _ => 0.99/log x^2) intervalIntegrable_const (integrable hx2 hxx) (fun t ht => ?_)
  · rw [intervalIntegral.integral_const,smul_eq_mul] at h
    rw [←intervalIntegral.integral_add_adjacent_intervals (integrable le_rfl hx2) (integrable hx2 hxx)]
    have : 0 ≤ x/log x^2 := by positivity
    rw [show (x-x/2)*(0.99/log x^2)=0.495*(x/log x^2) by ring] at h
    rw [mul_div_assoc]
    linarith only [h,hlo,this]
  · have ht0 : 0 < t := by linarith [ht.1]
    have hlo' := log_le_log (by positivity : 0<x/2) ht.1
    rw [log_div hx.ne' (by norm_num)] at hlo'
    have htlog : 120 ≤ log t := by linarith [log_two_lt_d9]
    have hθ := (theta_relative hpsi ht0 htlog).1
    have hlog := log_le_log ht0 ht.2
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ log t) hlog 2
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (mul_pos ht0 (sq_pos_of_pos (by linarith)))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 0.99*t),
      mul_le_mul_of_nonneg_right hθ (sq_nonneg (log x))]
theorem prime_count_bounds (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x) (hlog : 1400 ≤ log x) :
    x/log x + 0.48*x/log x^2 ≤ ((primesAtMost x).card:ℝ) ∧
      ((primesAtMost x).card:ℝ) ≤ x/log x + 1.28*x/log x^2 := by
  have hcount : (primesAtMost x).card = Nat.primeCounting ⌊x⌋₊ := by
    simp [primesAtMost,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  have hπ := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith [log_le_sub_one_of_pos hx] : 2 ≤ x)
  have hθ := abs_le.mp (theta_from_integratedPsi hpsi hx (by linarith))
  have hlow := integral_lower hpsi hx hlog
  have hhigh := integral_upper hpsi hx hlog
  change _ = _ + ∫ t in 2..x, integrand t at hπ
  rw [hcount,hπ]
  have hpos : 0 < log x := by linarith
  have hscale : (x/(100*log x))/log x = 0.01*x/log x^2 := by ring
  have h1 := div_le_div_of_nonneg_right hθ.1 hpos.le
  have h2 := div_le_div_of_nonneg_right hθ.2 hpos.le
  rw [neg_div,hscale,sub_div] at h1
  rw [hscale,sub_div] at h2
  simp only [mul_div_assoc] at hlow hhigh h1 h2 ⊢
  constructor <;> linarith only [hlow,hhigh,h1,h2]
theorem prime_count_above_y (hpsi : IntegratedPsiBound) {L x : ℝ} (hL : 4600 ≤ L)
    (hx : exp (L/3) ≤ x) :
    ((primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x := by
  have hx0 := (exp_pos (L/3)).trans_le hx
  have hxlog := (le_log_iff_exp_le hx0).mpr hx
  apply (prime_count_bounds hpsi hx0 (by linarith)).2.trans
  have ht : 0 < log x := by linarith
  have hl : 0 < L := by linarith
  field_simp
  nlinarith only [show 1.28*L ≤ 4*log x by linarith]
theorem ordinary_card_bounds (hpsi : IntegratedPsiBound) (N : ℕ) (hL : 4600 ≤ log N) :
    N/log N ≤ ((ordinaryPrimes N).card:ℝ) ∧
      ((ordinaryPrimes N).card:ℝ) ≤ (1+2/log N)*N/log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log N := by linarith
  have h := prime_count_bounds hpsi hN (by linarith)
  have hc : (fullPrimes N).card ≤ (primesAtMost N).card ∧
      (primesAtMost N).card ≤ (fullPrimes N).card+1 := by
    simp only [primesAtMost, fullPrimes,Nat.floor_natCast,Finset.range_add_one,Finset.filter_insert]
    by_cases hp : N.Prime
    · simp only [hp,ite_true]
      exact ⟨card_le_card (subset_insert _ _), card_insert_le _ _⟩
    · simp [hp]
  have hd := deleted_prime_bound (fullPrimes N) hn (fun p hp => (mem_filter.mp hp).2)
  have he : ((fullPrimes N).filter (fun p => p.Coprime N)) = ordinaryPrimes N := by
    ext p
    simp only [ordinaryPrimes,fullPrimes,mem_filter,mem_range]
    tauto
  rw [he] at hd
  have hcard : (ordinaryPrimes N).card ≤ (fullPrimes N).card := by
    rw [←he]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hpcount : (primesAtMost N).card ≤ (fullPrimes N).card+(1:ℝ) := by exact_mod_cast hc.2
  have hqtr := log_vs_quarter hN (by linarith)
  have hfour := pow_le_pow_left₀ (by linarith : 0 ≤ 10*log N)
    (show 10*log N ≤ (N:ℝ)^(1/4:ℝ) by linarith) 4
  have hpow : ((N:ℝ)^(1/4:ℝ))^4 = N := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hN.le]
    norm_num
  rw [hpow] at hfour
  have hcost : 2*log N+1 ≤ 0.48*N/log N^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    nlinarith only [hfour,mul_nonneg (show 0 ≤ log N-1 by linarith)
      (pow_nonneg hlog.le 3),mul_nonneg (show 0 ≤ log N-1 by linarith) (sq_nonneg (log N))]
  constructor
  · linarith only [hpcount,hd,h.1,hcost,primeFactors_card_le N hn]
  · have hu : ((ordinaryPrimes N).card:ℝ) ≤ (primesAtMost N).card := by exact_mod_cast hcard.trans hc.1
    apply (hu.trans h.2).trans
    field_simp
    linarith
end ChenSections.UpperErrorPrimeCount
end

section
namespace ChenSections.UpperErrorMertensPowers
open Finset Real UpperErrorTernary UpperProduct UpperSupportProof
open scoped ArithmeticFunction.vonMangoldt
private theorem prime_power_sum_le (p K : ℕ) (hp : p.Prime) :
    (∑ k ∈ Icc 1 K, log p * (1/((((p^k : ℕ):ℝ))*log ((p^k : ℕ):ℝ)))) ≤
      log ((p:ℝ)/(p-1)) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := lt_trans zero_lt_one hp1
  have hpos := log_pos hp1
  have hy : |1/(p:ℝ)| < 1 := by
    rw [abs_of_pos (by positivity),div_lt_one hp0]
    exact hp1
  have hseries := Real.hasSum_pow_div_log_of_abs_lt_one hy
  have hs := hseries.summable.sum_le_tsum (range K) (by intros; positivity)
  rw [hseries.tsum_eq] at hs
  have he : log ((p:ℝ)/(p-1)) = -log (1-1/(p:ℝ)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  rw [he]
  have hset : Icc 1 K = Ioc 0 K := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  rw [hset]
  have heq (J : ℕ) : (∑ k ∈ Ioc 0 J, log p * (1 / (((p^k:ℕ):ℝ)*log ((p^k:ℕ):ℝ)))) =
      ∑ i ∈ range J, (1/(p:ℝ))^(i+1)/((i:ℝ)+1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le J),sum_range_succ,ih]
      congr 1
      simp only [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one,one_div_pow,
        Nat.cast_succ]
      have hJ : (0:ℝ) < J+1 := by positivity
      field_simp
  rw [heq]
  exact hs
theorem mangoldt_le_log_product (x : ℕ) :
    (∑ d ∈ Ioc 0 x, Λ d/((d:ℝ)*log d)) ≤
      ∑ p ∈ (Icc 1 x).filter Nat.Prime, log ((p:ℝ)/(p-1)) := by
  have hset : Ioc 0 x = Icc 1 x := by ext d; simp only [mem_Icc,mem_Ioc]; omega
  have h := sum_vonMangoldt_mul_eq x (fun d => 1/((d:ℝ)*log d))
  rw [← hset,Nat.primesLE_eq_filter_Icc_one] at h
  simp only [mul_one_div] at h
  rw [h]
  apply sum_le_sum
  intro p hp
  simpa only [mul_one_div] using prime_power_sum_le p (p.log x) (mem_filter.mp hp).2
theorem prime_power_remainder (x : ℕ) (hx : 4 ≤ x) :
    |(∑ p ∈ (Icc 1 x).filter Nat.Prime, log ((p:ℝ)/(p-1))) -
      ∑ d ∈ Ioc 0 x, Λ d/((d:ℝ)*log d)| ≤ 3/(Nat.sqrt x:ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (mangoldt_le_log_product x))]
  linarith only [logF_le x hx]
end ChenSections.UpperErrorMertensPowers
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
theorem mangoldt_harmonic_interval_tight (hpsi : IntegratedPsiBound) (u v : ℝ)
    (hu0 : 0 < u) (hlog : 400 ≤ Real.log u) (huv : u ≤ v) :
    |weightedMangoldt u v - Real.log (Real.log v / Real.log u)| ≤
      0.01 * u ^ (-1 / 4 : ℝ) / Real.log u := by
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hne
    simpa [DirichletCharacter.LFunction_modOne_eq] using hpsi 1 1 s hs (Or.inr hne)
  have hu100 : 100 ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
  have h := TwinSections.BridgeAbel.weightedMangoldt_from_rh hRH hu100 huv
  change |weightedMangoldt u v - Real.log (Real.log v / Real.log u)| ≤
    (0.3 * Real.log u + 0.5) / Real.sqrt u at h
  apply h.trans
  have h1 : (10 : ℝ) ^ 9 ≤ Real.exp (Real.log u / 12) := by
    have h2 : (10 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 30 := by norm_num
    have h3 : (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 30
    have h4 : (Real.exp 1) ^ 30 = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 : Real.exp 30 ≤ Real.exp (Real.log u / 12) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h2 : Real.log u / 12 ≤ Real.exp (Real.log u / 12) := by
    linarith [Real.add_one_le_exp (Real.log u / 12)]
  have h3 : (10 : ℝ) ^ 9 * (Real.log u / 12) ^ 2 ≤ u ^ (1 / 4 : ℝ) := by
    have hsq : (Real.log u / 12) ^ 2 ≤ (Real.exp (Real.log u / 12)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h2 2
    have hmul : (10 : ℝ) ^ 9 * (Real.log u / 12) ^ 2 ≤
        Real.exp (Real.log u / 12) * (Real.exp (Real.log u / 12)) ^ 2 :=
      mul_le_mul h1 hsq (sq_nonneg _) (Real.exp_pos _).le
    have heq : Real.exp (Real.log u / 12) * (Real.exp (Real.log u / 12)) ^ 2 = u ^ (1 / 4 : ℝ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hu0]
      congr 1; ring
    linarith
  have hq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hinv : u ^ (-1 / 4 : ℝ) = (u ^ (1 / 4 : ℝ))⁻¹ := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hu0.le]
  have hsqrt_eq : Real.sqrt u = u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0]; norm_num
  rw [hinv, hsqrt_eq, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (mul_pos hq_pos hq_pos) (mul_pos hq_pos (by linarith : 0 < Real.log u))]
  have hmain : (0.3 * Real.log u + 0.5) * Real.log u ≤ 0.01 * u ^ (1 / 4 : ℝ) := by
    nlinarith [h3]
  have hmul2 := mul_le_mul_of_nonneg_right hmain hq_pos.le
  nlinarith
theorem mangoldt_harmonic_interval_abs (hpsi : IntegratedPsiBound) (u v : ℝ)
    (hu0 : 0 < u) (hlog : 400 ≤ Real.log u) (huv : u ≤ v) :
    |weightedMangoldt u v - Real.log (Real.log v / Real.log u)| ≤
      2 * u ^ (-1 / 4 : ℝ) / Real.log u := by
  have h := mangoldt_harmonic_interval_tight hpsi u v hu0 hlog huv
  have hnn : 0 ≤ u ^ (-1 / 4 : ℝ) / Real.log u :=
    div_nonneg (Real.rpow_nonneg hu0.le _) (by linarith)
  rw [mul_div_assoc] at h ⊢
  linarith
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def smallPrimes : Finset ℕ := {3,5,7,11,13,17,19}
def realModulus (small large : Finset ℕ) : ℕ := (∏ p ∈ small, p) * ∏ p ∈ large, p
def primeLabelLeft (x : ℝ) (p : ℕ) : ℝ := Real.log x / reciprocalPrimeProduct p x
def primeLabelRight (x : ℝ) (p : ℕ) : ℝ := primeLabelLeft x p / UpperProduct.sieveFactor p
private theorem reciprocalFactor_one_le (r : ℕ) (hr : (2:ℝ) < r) :
    1 ≤ (UpperProduct.sieveFactor r)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (strict_factor_pos r hr)).2
  unfold UpperProduct.sieveFactor
  have : 0 ≤ 1/((r:ℝ)-1) := one_div_nonneg.mpr (by linarith)
  linarith
private theorem right_endpoint_formula (x : ℝ) (p : ℕ) (hp : p.Prime)
    (h2 : (2:ℝ) < p) (hpx : (p:ℝ) < x) :
    primeLabelRight x p = Real.log x /
      (∏ r ∈ (primeInterval p x).erase p, (UpperProduct.sieveFactor r)⁻¹) := by
  have hpin : p ∈ primeInterval p x := mem_primeInterval.mpr ⟨hp,le_rfl,hpx⟩
  unfold primeLabelRight primeLabelLeft reciprocalPrimeProduct
  rw [← Finset.prod_erase_mul _ _ hpin]
  have hs := (strict_factor_pos p h2).ne'
  field_simp
theorem ordered_prime_labels (x : ℝ) (p q : ℕ) (hp : p.Prime)
    (h2 : (2:ℝ) < p) (hpq : p < q) (hqx : (q:ℝ) < x) :
    primeLabelRight x p ≤ primeLabelLeft x q := by
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  rw [right_endpoint_formula x p hp h2 (hpq'.trans hqx)]
  unfold primeLabelLeft reciprocalPrimeProduct
  apply div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) ?_ ?_
  · apply Finset.prod_pos
    intro r hr
    exact inv_pos.mpr (strict_factor_pos r (by linarith [(mem_primeInterval.mp hr).2.1]))
  · apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro r hr
      obtain ⟨hrp,hqr,hrx⟩ := mem_primeInterval.mp hr
      have hrne : r ≠ p := by rintro rfl; linarith
      exact Finset.mem_erase.mpr ⟨hrne,mem_primeInterval.mpr ⟨hrp,by linarith,hrx⟩⟩
    · intro r hr
      exact (reciprocalFactor_one_le r (by linarith [(mem_primeInterval.mp hr).2.1])).trans'
        zero_le_one
    · intro r hr _
      exact reciprocalFactor_one_le r (h2.trans_le
        (mem_primeInterval.mp (Finset.mem_erase.mp hr).2).2.1)
theorem primeLabelRight_le_log (x : ℝ) (p : ℕ) (hp : p.Prime)
    (h2 : (2:ℝ) < p) (hpx : (p:ℝ) < x) : primeLabelRight x p ≤ Real.log x := by
  rw [right_endpoint_formula x p hp h2 hpx]
  have hone : 1 ≤ ∏ r ∈ (primeInterval p x).erase p, (UpperProduct.sieveFactor r)⁻¹ := by
    apply Finset.one_le_prod₀
    intro r hr
    exact reciprocalFactor_one_le r (h2.trans_le
      (mem_primeInterval.mp (Finset.mem_erase.mp hr).2).2.1)
  simpa using div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : 1 ≤ x))
    zero_lt_one hone
def TailPrimeProductEstimate : Prop :=
  ∀ (p : ℕ) (x : ℝ), p.Prime → 23 ≤ p → (p : ℝ) < x → 409.4 ≤ Real.log x →
    0.9879 * Real.log p - max (UpperSupport.primeLabelLoss p) 0 ≤ primeLabelLeft x p
theorem smallPrime_bounds {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 3 ≤ p ∧ p ≤ 19 := by
  simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem smallModulus_log (small : Finset ℕ) (hs : small ⊆ smallPrimes) :
    Real.log ((∏ p ∈ small, p : ℕ) : ℝ) < 15.4 := by
  have hle : (∏ p ∈ small, p) ≤ ∏ p ∈ smallPrimes, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le hs
    intro p hp _
    exact (smallPrime_bounds hp).1.one_le
  have htotal : (∏ p ∈ smallPrimes, p) = 3*5*7*11*13*17*19 := by decide
  rw [htotal] at hle
  have hpos : 0 < ∏ p ∈ small, p := Finset.prod_pos fun p hp => (smallPrime_bounds (hs hp)).1.pos
  exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)).trans_lt
    UpperSupport.small_prime_support
theorem retained_real_modulus (hprod : TailPrimeProductEstimate)
    (x level : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ level) :
    Real.log (realModulus small large : ℝ) ≤ (level+25)/0.9879+15.4 := by
  have hbound := UpperSupport.prime_modulus_support large label level
    (fun p hp => ⟨(hl p hp).1,(hl p hp).2.1⟩)
    (by
      intro p hp
      have hm := hl p hp
      exact (hprod p x hm.1 hm.2.1 hm.2.2 hx).trans (hlabel p hp))
    hretain
  have hspos : 0 < (∏ p ∈ small, p : ℕ) := Finset.prod_pos fun p hp =>
    (smallPrime_bounds (hs hp)).1.pos
  have hlpos : 0 < (∏ p ∈ large, p : ℕ) := Finset.prod_pos fun p hp => (hl p hp).1.pos
  unfold realModulus
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hspos.ne') (by exact_mod_cast hlpos.ne')]
  have hlog : Real.log ((∏ p ∈ large, p : ℕ) : ℝ) = ∑ p ∈ large, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hl p hp).1.ne_zero)]
  rw [hlog]
  linarith [smallModulus_log small hs]
theorem ordinary_support (hprod : TailPrimeProductEstimate)
    (L x : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hL : 4600 ≤ L) (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ 0.4786*L) :
    Real.log (realModulus small large : ℝ) < L/2 - (7/2)*Real.log L - 1.2 :=
  (retained_real_modulus hprod x _ small large label hx hs hl hlabel hretain).trans_lt
    (UpperSupport.support_halfline L hL).1
theorem switched_support (hprod : TailPrimeProductEstimate)
    (L x : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hL : 4600 ≤ L) (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ 0.474*L) :
    Real.log (realModulus small large : ℝ) < L/2 - 6*Real.log L - 1.5 :=
  (retained_real_modulus hprod x _ small large label hx hs hl hlabel hretain).trans_lt
    (UpperSupport.support_halfline L hL).2
theorem distinguished_support (hprod : TailPrimeProductEstimate)
    (L x : ℝ) (q : ℕ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hL : 4600 ≤ L) (hq : q.Prime) (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ 0.4786*L - Real.log q) :
    Real.log ((q * realModulus small large : ℕ) : ℝ) < L/2 - (7/2)*Real.log L - 1.2 := by
  have happ := retained_real_modulus hprod x _ small large label hx hs hl hlabel hretain
  have hm : 0 < realModulus small large := Nat.mul_pos
    (Finset.prod_pos fun p hp => (smallPrime_bounds (hs hp)).1.pos)
    (Finset.prod_pos fun p hp => (hl p hp).1.pos)
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hm.ne')]
  exact (UpperSupport.distinguished_prime_support _ _ _
    (Real.log_nonneg (by exact_mod_cast hq.one_le)) happ).trans_lt
    (UpperSupport.support_halfline L hL).1
private theorem prime_of_prod (q : ℕ) (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.ne_one] at hd
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hs p (by simp))).mp h with hbad | heq
      · exact (hq.ne_one hbad).elim
      · simp [heq]
    · exact Finset.mem_insert_of_mem (ih (fun a ha => hs a (Finset.mem_insert_of_mem ha)) h)
theorem factor_below_cutoff (x : ℝ) (small large : Finset ℕ)
    (hs : ∀ p ∈ small, p.Prime ∧ (p:ℝ) < x)
    (hl : ∀ p ∈ large, p.Prime ∧ (p:ℝ) < x)
    (r : ℕ) (hr : r.Prime) (hd : r ∣ realModulus small large) : (r:ℝ) < x := by
  rcases hr.dvd_mul.mp hd with h | h
  · exact (hs r (prime_of_prod r hr small (fun p hp => (hs p hp).1) h)).2
  · exact (hl r (prime_of_prod r hr large (fun p hp => (hl p hp).1) h)).2
theorem distinguished_prime_unique (x : ℝ) (q r : ℕ) (small large : Finset ℕ)
    (hq : q.Prime) (hr : r.Prime) (hrx : x ≤ (r:ℝ))
    (hs : ∀ p ∈ small, p.Prime ∧ (p:ℝ) < x)
    (hl : ∀ p ∈ large, p.Prime ∧ (p:ℝ) < x)
    (hd : r ∣ q * realModulus small large) : r = q := by
  rcases hr.dvd_mul.mp hd with h | h
  · rcases (Nat.dvd_prime hq).mp h with hone | heq
    · exact (hr.ne_one hone).elim
    · exact heq
  · exact (not_lt_of_ge hrx (factor_below_cutoff x small large hs hl r hr h)).elim
private theorem coprime_prod (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Coprime N) :
    (∏ p ∈ s, p).Coprime N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hs p (by simp)).mul_left (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)))
theorem actual_modulus_coprime (N : ℕ) (small large : Finset ℕ)
    (hs : ∀ p ∈ small, p.Prime ∧ ¬p ∣ N) (hl : ∀ p ∈ large, p.Prime ∧ ¬p ∣ N) :
    (realModulus small large).Coprime N :=
  (coprime_prod N small (fun p hp => (hs p hp).1.coprime_iff_not_dvd.mpr (hs p hp).2)).mul_left
    (coprime_prod N large (fun p hp => (hl p hp).1.coprime_iff_not_dvd.mpr (hl p hp).2))
theorem distinguished_representation_unique (x : ℝ) (q r : ℕ) (d small large : Finset ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqx : x ≤ (q:ℝ))
    (hs : ∀ p ∈ small, p.Prime ∧ (p:ℝ) < x)
    (hl : ∀ p ∈ large, p.Prime ∧ (p:ℝ) < x)
    (heq : q * (∏ p ∈ d, p) = r * realModulus small large) :
    q = r ∧ (∏ p ∈ d, p) = realModulus small large := by
  have hd : q ∣ r * realModulus small large := ⟨_, heq.symm⟩
  have hqr := distinguished_prime_unique x r q small large hr hq hqx hs hl hd
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq.pos heq⟩
theorem branch_parameters (N : ℕ) (hL : 4600 ≤ Real.log N) :
    let z := (N:ℝ)^(0.089:ℝ)
    let y := (N:ℝ)^(1/3:ℝ)
    409.4 ≤ Real.log z ∧ 409.4 ≤ Real.log y ∧
    Real.log z ≤ 0.4786 * Real.log N ∧ Real.log y ≤ 0.474 * Real.log N ∧
    ∀ q : ℕ, q.Prime → (q:ℝ) < y → Real.log z ≤ 0.4786 * Real.log N - Real.log q := by
  have hn : 0 < (N:ℝ) := by
    by_contra! h
    have hzero : (N:ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.log_zero] at hL
    linarith
  dsimp only
  rw [Real.log_rpow hn,Real.log_rpow hn]
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  intro q hq hqy
  have hl := Real.log_lt_log (by exact_mod_cast hq.pos) hqy
  rw [Real.log_rpow hn] at hl
  linarith
theorem modulus_below_H (N m : ℕ) (k slack : ℝ) (hL : 4600 ≤ Real.log N)
    (hslack : 0 ≤ slack)
    (hm : Real.log m < Real.log N / 2 - k * Real.log (Real.log N) - slack) :
    (m:ℝ) < Real.sqrt N / (Real.log N)^k := by
  have hn : 0 < (N:ℝ) := by
    by_contra! h
    have hzero : (N:ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.log_zero] at hL
    linarith
  have hlog : 0 < Real.log N := by linarith
  have hsqrt := Real.sqrt_pos.mpr hn
  have hrpow := Real.rpow_pos_of_pos hlog k
  by_cases hz : m = 0
  · subst m
    simpa using div_pos hsqrt hrpow
  · apply (Real.log_lt_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hz) (div_pos hsqrt hrpow)).mp
    rw [Real.log_div hsqrt.ne' hrpow.ne',Real.log_sqrt hn.le,Real.log_rpow hlog]
    linarith
end
end ChenSections.UpperSupportProof
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators ComplexConjugate
 theorem primitive_inverse_energy {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ.IsPrimitive)
    (c : ι → ℂ) (a : ι → ZMod q) :
    (q : ℝ) * ∑ χ ∈ S, ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ,
        ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  let f : (ZMod q)ˣ → ℂ := fun u => ∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)
  have hid (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      (q : ℝ) * ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2 = ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2 := by
    have hg : (∑ u : (ZMod q)ˣ, χ u * f u) =
        (∑ j, c j * χ⁻¹ (a j)) * gaussSum χ ZMod.stdAddChar := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ j, c j * ∑ u : (ZMod q)ˣ,
            χ u * ZMod.stdAddChar ((u : ZMod q) * a j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro u _
          ring
        _ = _ := by
          simp_rw [primitive_unit_gauss χ hχ]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [hg, norm_mul, mul_pow, primitive_gauss_norm_sq χ hχ, mul_comm]
  calc
    _ = ∑ χ ∈ S, ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun χ hχ => hid χ (hS χ hχ))
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = _ := character_unit_parseval f
 theorem primitive_inverse_energy_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ.IsPrimitive)
    (c : ι → ℂ) (a : ι → ZMod q) :
    (∑ χ ∈ S, ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2) ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  have ht : q.totient ≤ q := Nat.totient_le q
  have h := primitive_inverse_energy S hS c a
  have he : 0 ≤ ∑ u : (ZMod q)ˣ,
      ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_iff_right₀ hq).mp
    (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) he))
 theorem primitive_character_energy_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ.IsPrimitive)
    (c : ι → ℂ) (a : ι → ZMod q) :
    (∑ χ ∈ S, ‖∑ j, c j * χ (a j)‖ ^ 2) ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j, star (c j) *
        ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  have h := primitive_inverse_energy_le S hS (fun j => star (c j)) a
  have hn (χ : DirichletCharacter ℂ q) :
      ‖∑ j, star (c j) * χ⁻¹ (a j)‖ = ‖∑ j, c j * χ (a j)‖ := by
    calc
      _ = ‖star (∑ j, c j * χ (a j))‖ := by
        congr 1
        simp only [star_sum, star_mul, MulChar.star_apply', mul_comm]
      _ = _ := norm_star _
  simpa only [hn] using h
end Ostmann
end OAI
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def cosecantMatrix (x : ι → ℝ) : Matrix ι ι ℂ :=
  imaginaryKernelMatrix (fun s t => cosecantKernel (x s) (x t))
omit [Fintype ι] [DecidableEq ι] in
 theorem cosecantMatrix_hermitian (x : ι → ℝ) : (cosecantMatrix x).IsHermitian :=
  imaginaryKernelMatrix_hermitian _ (fun _ _ => cosecantKernel_skew _ _)
 theorem cosecant_eigenvalue_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (μ : ℝ) (u : ι → ℂ)
    (hu : 0 < ∑ s, ‖u s‖ ^ 2) (heig : cosecantMatrix x *ᵥ u = (μ : ℂ) • u) :
    μ ^ 2 ≤ 1 / δ ^ 2 := by
  exact kernel_eigenvalue_bound
    (fun s t => cosecantKernel (x s) (x t))
    (fun s t => cotangentKernel (x s) (x t))
    (fun _ => cosecantKernel_self _) (fun _ => cotangentKernel_self _)
    (fun _ _ => cosecantKernel_skew _ _) (fun _ _ => cotangentKernel_skew _ _)
    (fun r s t hrs hrt hst => cosecantKernel_triple _ _ _
      (circleSeparated_sine_ne_zero x δ hδ hx hrs)
      (circleSeparated_sine_ne_zero x δ hδ hx hrt)
      (circleSeparated_sine_ne_zero x δ hδ hx hst))
    (1 / δ ^ 2) μ (cosecant_row_sum_bound x δ hδ hx) u hu heig
 theorem cosecantMatrix_norm_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) : ‖cosecantMatrix x‖ ≤ 1 / δ := by
  apply hermitian_norm_bound (cosecantMatrix_hermitian x) (1 / δ) (by positivity)
  intro i
  let hA := cosecantMatrix_hermitian x
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hu : 0 < ∑ s, ‖(hA.eigenvectorBasis i) s‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, hnorm]
    norm_num
  have hb := cosecant_eigenvalue_bound x δ hδ hx (hA.eigenvalues i)
    (hA.eigenvectorBasis i) hu (hA.mulVec_eigenvectorBasis i)
  have hinv : 0 < 1 / δ := by positivity
  have heq : 1 / δ ^ 2 = (1 / δ) ^ 2 := by ring
  rw [heq] at hb
  nlinarith [sq_abs (hA.eigenvalues i), abs_nonneg (hA.eigenvalues i)]
 theorem cosecant_hilbert_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (u : ι → ℂ) :
    ‖∑ s, ∑ t, star (u s) * (cosecantKernel (x s) (x t) : ℂ) * u t‖ ≤
      (1 / δ) * ∑ s, ‖u s‖ ^ 2 := by
  have hb := matrix_quadratic_norm_bound (cosecantMatrix x) (1 / δ)
    (cosecantMatrix_norm_bound x δ hδ hx) u
  have he : star u ⬝ᵥ (cosecantMatrix x *ᵥ u) =
      Complex.I * (∑ s, ∑ t, star (u s) * (cosecantKernel (x s) (x t) : ℂ) * u t) := by
    simp only [dotProduct, mulVec, Pi.star_apply, cosecantMatrix, imaginaryKernelMatrix,
      Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [he, norm_mul, Complex.norm_I, one_mul] at hb
  exact hb
end Ostmann
end OAI
end

section
open Finset MeasureTheory Set Filter
namespace Chen.LinearSieve
noncomputable def upperContinuousPartial (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), rosserContinuousTerm (2 * k + 1) s
noncomputable def lowerContinuousPartial (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ range N, rosserContinuousTerm (2 * k + 2) s
theorem upperContinuousPartial_succ (N : ℕ) (s : ℝ) :
    upperContinuousPartial (N + 1) s = upperContinuousPartial N s +
      rosserContinuousTerm (2 * N + 3) s := by
  simp only [upperContinuousPartial, sum_range_succ]
  congr 1
theorem lowerContinuousPartial_succ (N : ℕ) (s : ℝ) :
    lowerContinuousPartial (N + 1) s = lowerContinuousPartial N s +
      rosserContinuousTerm (2 * N + 2) s := sum_range_succ _ _
theorem continuousOn_upperContinuousPartial (N : ℕ) :
    ContinuousOn (upperContinuousPartial N) (Ioi 0) := by
  exact continuousOn_finsetSum _ (fun k _ => continuousOn_rosserContinuousTerm (2 * k + 1))
theorem continuousOn_lowerContinuousPartial (N : ℕ) :
    ContinuousOn (lowerContinuousPartial N) (Ioi 0) := by
  exact continuousOn_finsetSum _ (fun k _ => continuousOn_rosserContinuousTerm (2 * k + 2))
theorem upperContinuousPartial_nonneg (N : ℕ) (s : ℝ) (hs : 0 < s) :
    0 ≤ upperContinuousPartial N s :=
  sum_nonneg (fun k _ => rosserContinuousTerm_nonneg (2 * k + 1) s hs)
theorem lowerContinuousPartial_nonneg (N : ℕ) (s : ℝ) (hs : 0 < s) :
    0 ≤ lowerContinuousPartial N s :=
  sum_nonneg (fun k _ => rosserContinuousTerm_nonneg (2 * k + 2) s hs)
theorem monotone_upperContinuousPartial (s : ℝ) (hs : 0 < s) :
    Monotone (fun N => upperContinuousPartial N s) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [upperContinuousPartial_succ]
  exact le_add_of_nonneg_right (rosserContinuousTerm_nonneg _ s hs)
theorem monotone_lowerContinuousPartial (s : ℝ) (hs : 0 < s) :
    Monotone (fun N => lowerContinuousPartial N s) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [lowerContinuousPartial_succ]
  exact le_add_of_nonneg_right (rosserContinuousTerm_nonneg _ s hs)
theorem antitoneOn_mul_upperContinuousPartial (N : ℕ) :
    AntitoneOn (fun s => s * upperContinuousPartial N s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp [upperContinuousPartial]
  rw [mul_sum, mul_sum]
  exact sum_le_sum (fun k _ => antitoneOn_mul_rosserContinuousTerm (2 * k + 1) hs ht hst)
theorem antitoneOn_mul_lowerContinuousPartial (N : ℕ) :
    AntitoneOn (fun s => s * lowerContinuousPartial N s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp [lowerContinuousPartial]
  rw [mul_sum, mul_sum]
  exact sum_le_sum (fun k _ => antitoneOn_mul_rosserContinuousTerm (2 * k + 2) hs ht hst)
theorem hasDerivAt_mul_lowerContinuousPartial (N : ℕ) (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun s => s * lowerContinuousPartial (N + 1) s)
      (-upperContinuousPartial N (s - 1)) s := by
  have hd : ∀ k ∈ range (N + 1),
      HasDerivAt (fun s => s * rosserContinuousTerm (2 * k + 2) s)
        (-rosserContinuousTerm (2 * k + 1) (s - 1)) s := by
    intro k _
    apply hasDerivAt_mul_rosserContinuousTerm (2 * k) s
    simpa [rosserContinuousCutoff, Nat.even_add, Nat.even_mul] using hs
  convert! HasDerivAt.sum hd using 1
  · funext x
    simp only [lowerContinuousPartial, mul_sum, Finset.sum_apply]
  · simp [upperContinuousPartial]
theorem hasDerivAt_mul_upperContinuousPartial (N : ℕ) (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun s => s * upperContinuousPartial N s)
      (-lowerContinuousPartial N (s - 1)) s := by
  induction N with
  | zero =>
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
    simp only [lowerContinuousPartial, range_zero, sum_empty, neg_zero]
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hs] with t ht
    simp [upperContinuousPartial, rosserContinuousTerm_eq_zero 1 t (by norm_num; linarith)]
  | succ N ih =>
    have hc : rosserContinuousCutoff (2 * N + 1 + 2) < s := by
      simpa [rosserContinuousCutoff, Nat.even_add, Nat.even_mul] using hs
    have hd := hasDerivAt_mul_rosserContinuousTerm (2 * N + 1) s hc
    convert! ih.add hd using 1
    · funext x
      rw [upperContinuousPartial_succ]
      have hn : 2 * N + 1 + 2 = 2 * N + 3 := by omega
      rw [hn]
      dsimp only [Pi.add_apply]
      ring
    · rw [lowerContinuousPartial_succ]
      have hn : 2 * N + 1 + 1 = 2 * N + 2 := by omega
      rw [hn]
      ring
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchWeights
open Real Finset UpperBranchProof UpperBranchRect UpperSupport UpperErrorProof
open scoped Classical
structure DivisorRow where
  divisors : Finset ℕ
  coefficient : ℕ → ℝ
noncomputable def DivisorRow.mass (R : DivisorRow) : ℝ :=
  ∑ d ∈ R.divisors, R.coefficient d / (Nat.totient d:ℝ)
noncomputable def DivisorRow.value (R : DivisorRow) (m : ℕ) :=
  divisorWeight R.divisors R.coefficient (fun d => d ∣ m)
def DivisorRow.bounded (R : DivisorRow) : Prop := ∀ d ∈ R.divisors, |R.coefficient d| ≤ 1
noncomputable def outerPrimes (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (mediumPrimes N z y).filter (fun q => ¬q ∣ N)
private theorem outer_sum (N : ℕ) (z y : ℝ) :
    (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q ∣ m)).card:ℝ)) =
      ∑ q ∈ outerPrimes N z y, ((siftedProgression N q z).card:ℝ) := by
  classical
  simp_rw [←sifted_card]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hn
  have hprime := (Finset.mem_filter.mp hq).2.1
  have hdiv : q ∣ N := by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hq,h⟩)
  simp [siftedProgression,progression_empty_of_prime_dvd hprime hdiv]
theorem ordinary_difference (N H : ℕ) (z y B : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow)
    (hb : 0 ≤ B) (hR : R.bounded) (hT : ∀ q ∈ outerPrimes N z y, (T q).bounded)
    (hRsup : ∀ d ∈ R.divisors, d ∈ Icc 1 H ∧ d.Coprime N)
    (hTsup : ∀ q ∈ outerPrimes N z y, ∀ d ∈ (T q).divisors,
      q*d ∈ Icc 1 H ∧ (q*d).Coprime N ∧ q.Coprime d ∧
      ∀ p, p.Prime → p ∣ d → (p:ℝ) < z)
    (hap : ∀ d ∈ Icc 1 H, d.Coprime N →
      |((progressionPrimes N d).card:ℝ) - ((ordinaryPrimes N).card:ℝ)/(Nat.totient d:ℝ)| ≤ B)
    (hlo : ∀ p ∈ ordinaryPrimes N, R.value (N-p) ≤
        if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0)
    (hup : ∀ q ∈ outerPrimes N z y, ∀ p ∈ progressionPrimes N q,
      (if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) ≤ (T q).value (N-p)) :
    ((ordinaryPrimes N).card:ℝ)*R.mass -
      (∑ q ∈ outerPrimes N z y, (((ordinaryPrimes N).card:ℝ)/(q.totient:ℝ))*(T q).mass)/2 -
      (3/2)*(H:ℝ)*B ≤
      ((ordinarySurvivors N z).card:ℝ) -
      (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hlow := ordinary_sieve_lower N 1 z R.divisors R.coefficient B
    (fun _ _ => Nat.coprime_one_left _) hb hR
    (fun d hd => by simpa only [one_mul] using hap _ (hRsup _ hd).1 (hRsup _ hd).2)
    (by simpa only [progressionPrimes_one,DivisorRow.value] using hlo)
  rw [sifted_card] at hlow
  simp at hlow
  have hupper (q : ℕ) (hq : q ∈ outerPrimes N z y) :=
    ordinary_sieve_upper N q z (T q).divisors (T q).coefficient B
      (fun d hd => (hTsup q hq d hd).2.2.1) hb (hT _ hq)
      (fun d hd => hap _ (hTsup q hq d hd).1 (hTsup q hq d hd).2.1) (hup _ hq)
  have hcounts : (∑ q ∈ outerPrimes N z y,(T q).divisors.card) ≤ H :=
    count_distinct_outer_moduli _ _ H z
      (fun q hq => by
        obtain ⟨_,hp,hz,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
        exact ⟨hp,hz⟩)
      (fun q hq d hd => (hTsup q hq d hd).2.2.2)
      (fun q hq d hd => Finset.mem_Icc.mp (hTsup q hq d hd).1)
  have hcounts' := Nat.cast_le (α := ℝ) |>.mpr hcounts
  push_cast at hcounts'
  have hRcount : R.divisors.card ≤ H := by
    simpa [Nat.card_Icc] using Finset.card_le_card (show R.divisors ⊆ Icc 1 H from fun d hd => (hRsup _ hd).1)
  have hRcount' : (R.divisors.card:ℝ) ≤ H := by exact_mod_cast hRcount
  have hU := Finset.sum_le_sum hupper
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hU
  rw [outer_sum]
  unfold DivisorRow.mass
  linarith only [hlow, hU, mul_le_mul_of_nonneg_right hcounts' hb,
     mul_le_mul_of_nonneg_right hRcount' hb]
theorem switched_charge (N : ℕ) (z y : ℝ) (hz : 0 < z) (P : Finset ℕ) (R : DivisorRow)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p∣N) (hR : R.bounded)
    (hpoint : ∀ i ∈ occupied N z y, ∀ v ∈ rectPairs N (blockStart z i) (blockEnd z y i) y,
      (if rectKeep N P v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) N)) :
    ((siftedSwitchedTriples N z y).card:ℝ) ≤
      R.mass * (∑ i ∈ occupied N z y, ((rectPairs N (blockStart z i) (blockEnd z y i) y).card:ℝ)) +
      ∑ i ∈ occupied N z y, ∑ d ∈ R.divisors,
        |((rectColumn N (blockStart z i) (blockEnd z y i) y d).card:ℝ) -
         ((rectPairs N (blockStart z i) (blockEnd z y i) y).card:ℝ)/(d.totient:ℝ)| := by
  classical
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (switch_into_rectangles N hz P hP)
  push_cast at hcard
  apply hcard.trans
  rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let A := rectPairs N (blockStart z i) (blockEnd z y i) y
  let dtest := fun (v : ℕ × ℕ) d => Nat.ModEq d (v.1*v.2) N
  have hsum := Finset.sum_le_sum (hpoint i hi)
  have hcols := sum_of_divisor_columns A dtest R.divisors R.coefficient
  have hleft : (∑ v ∈ A, if rectKeep N P v then (1:ℝ) else 0) =
      ((rectSifted N (blockStart z i) (blockEnd z y i) y P).card:ℝ) := by
    rw [←Finset.sum_filter]; simp [rectSifted,A]
  rw [hleft,hcols] at hsum
  apply hsum.trans
  unfold DivisorRow.mass
  rw [Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hcol : column A dtest d = ((rectColumn N (blockStart z i) (blockEnd z y i) y d).card:ℝ) := by
    unfold column rectColumn A dtest
    congr 2
    ext v
    simp
  rw [←hcol]
  change _ ≤ R.coefficient d/(d.totient:ℝ)*A.card + |column A dtest d - (A.card:ℝ)/(d.totient:ℝ)|
  have h := mul_le_mul_of_nonneg_right (hR _ hd) (abs_nonneg (column A dtest d - (A.card:ℝ)/(d.totient:ℝ)))
  rw [←abs_mul,one_mul] at h
  have bound := (le_abs_self _).trans h
  calc
    _ = R.coefficient d/(d.totient:ℝ)*A.card +
        R.coefficient d*(column A dtest d - (A.card:ℝ)/(d.totient:ℝ)) := by ring
    _ ≤ _ := add_le_add le_rfl bound
end ChenSections.UpperBranchWeights
end

section
namespace ChenSections.UpperErrorMertensLimit
open Finset Filter Real UpperSupportProof
open scoped Topology
theorem weightedMangoldt_split {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    weightedMangoldt 1 v = weightedMangoldt 1 u + weightedMangoldt u v := by
  have heq : integerInterval 1 v = integerInterval 1 u ∪ integerInterval u v := by
    ext n
    simp only [Finset.mem_union, mem_integerInterval]
    constructor
    · intro hn
      rcases lt_or_ge (n:ℝ) u with h | h
      · exact Or.inl ⟨hn.1,h⟩
      · exact Or.inr ⟨h,hn.2⟩
    · rintro (h | h)
      · exact ⟨h.1,h.2.trans_le huv⟩
      · exact ⟨hu.trans h.1,h.2⟩
  have hdis : Disjoint (integerInterval 1 u) (integerInterval u v) := by
    refine Finset.disjoint_left.mpr (fun n hl hr => ?_)
    exact (mem_integerInterval.mp hl).2.not_ge (mem_integerInterval.mp hr).1
  simp only [weightedMangoldt, heq, Finset.sum_union hdis]
theorem mangoldt_limit : Tendsto (fun n : ℕ =>
    weightedMangoldt 1 ((n:ℝ)+1/2) - log (log ((n:ℝ)+1/2)))
      atTop (𝓝 eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hE := (Asymptotics.isLittleO_one_iff _).mp TernaryGoldbach.PNTMertens.E₂Λ.bound'
  have hlim := (tendsto_const_nhds (x := eulerMascheroniConstant)).add (hE.comp ht)
  rw [add_zero] at hlim
  apply hlim.congr (fun n => ?_)
  have hf : ⌊(n:ℝ)+1/2⌋₊ = n := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  have hset : integerInterval 1 ((n:ℝ)+1/2) = Ioc 0 n := by
    ext m
    simp only [mem_integerInterval,Finset.mem_Ioc]
    by_cases h : m ≤ n
    · have hr : (m:ℝ) ≤ n := by exact_mod_cast h
      constructor
      · rintro ⟨ha,_⟩
        exact ⟨by exact_mod_cast ha,h⟩
      · rintro ⟨ha,_⟩
        exact ⟨by exact_mod_cast ha,by linarith⟩
    · have hr : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      constructor <;> rintro ⟨ha,hb⟩ <;> linarith
  have hs := TernaryGoldbach.PNTMertens.sum_mangoldt_div_log_eq ((n:ℝ)+1/2)
  rw [hf] at hs
  simp only [weightedMangoldt,hset,Function.comp_apply]
  linarith only [hs]
theorem mangoldt_from_interval {u E : ℝ} (hu : 23 ≤ u)
    (h : ∀ v : ℝ, u ≤ v → |weightedMangoldt u v - log (log v/log u)| ≤ E) :
    |weightedMangoldt 1 u - log (log u) - eulerMascheroniConstant| ≤ E := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hu' : 0 < log u := Real.log_pos (by linarith)
  have hlim := (mangoldt_limit.sub_const (weightedMangoldt 1 u-log (log u))).abs
  have bound : ∀ᶠ n : ℕ in atTop, |(weightedMangoldt 1 ((n:ℝ)+1/2) - log (log ((n:ℝ)+1/2))) -
      (weightedMangoldt 1 u-log (log u))| ≤ E := by
    filter_upwards [ht.eventually_ge_atTop u] with n hn
    have hv : 0 < log ((n:ℝ)+1/2) := log_pos (by linarith)
    have he := h _ hn
    rw [Real.log_div hv.ne' hu'.ne'] at he
    rw [weightedMangoldt_split (by linarith : 1≤u) hn]
    convert he using 2
    ring
  have hh := le_of_tendsto hlim bound
  simpa only [abs_sub_comm] using hh
theorem mangoldt_from_integratedPsi (hpsi : IntegratedPsiBound) {u : ℝ} (hu : 0 < u) (hlog : 400 ≤ log u) :
    |weightedMangoldt 1 u - log (log u) - eulerMascheroniConstant| ≤
      2*u^(-1/4:ℝ)/log u :=
  mangoldt_from_interval (by linarith [Real.log_le_sub_one_of_pos hu])
    (fun v hv => mangoldt_harmonic_interval_abs hpsi u v hu hlog hv)
end ChenSections.UpperErrorMertensLimit
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def sortedPrimes (x : ℝ) : List ℕ := (primeInterval 23 x).sort (· ≥ ·)
def primeAt (x : ℝ) (i : ℕ) : ℕ :=
  if h : i < (sortedPrimes x).length then (sortedPrimes x)[i] else 3
def indexedDensity (x : ℝ) (i : ℕ) : ℝ := 1/((primeAt x i : ℝ)-1)
theorem primeAt_mem (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    primeAt x i ∈ primeInterval 23 x := by
  rw [primeAt,dite_eq_left hi]
  exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (l:=sortedPrimes x) hi)
theorem primeAt_descends (x : ℝ) (i j : ℕ)
    (hj : j < (sortedPrimes x).length) (hij : i < j) : primeAt x j < primeAt x i := by
  have hs : (sortedPrimes x).Pairwise (· > ·) := (primeInterval 23 x).sortedGT_sort.pairwise
  have hi := hij.trans hj
  simpa [primeAt,hi,hj] using (List.pairwise_iff_getElem.mp hs i j hi hj hij)
theorem primeAt_all (x : ℝ) (p : ℕ) (hp : p ∈ primeInterval 23 x) :
    ∃ i < (sortedPrimes x).length, primeAt x i = p := by
  have hm : p ∈ sortedPrimes x := by simpa [sortedPrimes] using hp
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i,hi,by simpa [primeAt,hi] using he⟩
theorem indexed_density_range (x : ℝ) (i : ℕ) :
    0 < indexedDensity x i ∧ indexedDensity x i < 1 := by
  by_cases hi : i < (sortedPrimes x).length
  · have hp := (mem_primeInterval.mp (primeAt_mem x i hi)).2.1
    unfold indexedDensity
    exact ⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
  · norm_num [indexedDensity,primeAt,hi]
theorem initial_prime_segment (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    (Finset.range (i+1)).image (primeAt x) = primeInterval (primeAt x i) x := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hpr,_,hpx⟩ := mem_primeInterval.mp (primeAt_mem x j (hji.trans_lt hi))
    refine mem_primeInterval.mpr ⟨hpr,?_,hpx⟩
    rcases lt_or_eq_of_le hji with h | rfl
    · exact_mod_cast (primeAt_descends x j i hi h).le
    · exact le_rfl
  · intro hp
    obtain ⟨hpp,hpi,hpx⟩ := mem_primeInterval.mp hp
    have hp23 := (mem_primeInterval.mp (primeAt_mem x i hi)).2.1.trans hpi
    obtain ⟨j,hj,rfl⟩ := primeAt_all x p (mem_primeInterval.mpr ⟨hpp,hp23,hpx⟩)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_,rfl⟩
    by_contra! h
    have hij : i < j := by omega
    have hlt : (primeAt x j : ℝ) < primeAt x i := by
      exact_mod_cast primeAt_descends x i j hj hij
    linarith
theorem indexed_endpoint_eq_product (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    UpperLabels.endpoint (indexedDensity x) (i+1) =
      ∏ p ∈ primeInterval (primeAt x i) x, UpperProduct.sieveFactor p := by
  have hE (k : ℕ) : UpperLabels.endpoint (indexedDensity x) k =
      ∏ j ∈ Finset.range k, UpperProduct.sieveFactor (primeAt x j) := by
    induction k with
    | zero => simp [UpperLabels.endpoint]
    | succ k ih =>
      simp [UpperLabels.endpoint,Finset.prod_range_succ,ih,indexedDensity,
        UpperProduct.sieveFactor,mul_comm]
  rw [hE, ← initial_prime_segment x i hi, Finset.prod_image]
  intro a ha b hb he
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hba
  · exact (primeAt_descends x a b (by omega) hab).ne he.symm
  · exact (primeAt_descends x b a (by omega) hba).ne he
theorem indexed_endpoint_eq_label (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    UpperLabels.endpoint (indexedDensity x) (i+1) * Real.log x =
      primeLabelLeft x (primeAt x i) := by
  rw [indexed_endpoint_eq_product x i hi]
  unfold primeLabelLeft reciprocalPrimeProduct
  rw [Finset.prod_inv_distrib]
  simp [div_eq_mul_inv,mul_comm]
theorem indexed_endpoint_eq_right (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    UpperLabels.endpoint (indexedDensity x) i * Real.log x = primeLabelRight x (primeAt x i) := by
  rw [primeLabelRight, ← indexed_endpoint_eq_label x i hi, UpperLabels.endpoint]
  have h : 0 < UpperProduct.sieveFactor (primeAt x i) :=
    sub_pos.mpr (indexed_density_range x i).2
  change _ = UpperLabels.endpoint (indexedDensity x) i *
      UpperProduct.sieveFactor (primeAt x i) * Real.log x / UpperProduct.sieveFactor (primeAt x i)
  field_simp [h.ne']
theorem indexed_window_iff (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length)
    (hx : 1 < x) (t : ℝ) :
    t ∈ UpperLabels.window (indexedDensity x) i ↔
      t * Real.log x ∈ Set.Ioc (primeLabelLeft x (primeAt x i)) (primeLabelRight x (primeAt x i)) := by
  rw [← indexed_endpoint_eq_label x i hi, ← indexed_endpoint_eq_right x i hi]
  simp only [UpperLabels.window,Set.mem_Ioc,mul_lt_mul_iff_left₀ (Real.log_pos hx),
    mul_le_mul_iff_left₀ (Real.log_pos hx)]
theorem eligible_product_le_endpoint (N : ℕ) (x : ℝ) (i : ℕ)
    (hi : i < (sortedPrimes x).length) :
    (∏ p ∈ (primeInterval (primeAt x i) x).filter (fun p => ¬p ∣ N),
      (UpperProduct.sieveFactor p)⁻¹) ≤ (UpperLabels.endpoint (indexedDensity x) (i+1))⁻¹ := by
  rw [indexed_endpoint_eq_product x i hi, ← Finset.prod_inv_distrib]
  have hp23 := (mem_primeInterval.mp (primeAt_mem x i hi)).2.1
  have hpos (p : ℕ) (hp : p ∈ primeInterval (primeAt x i) x) :
      0 < UpperProduct.sieveFactor p := strict_factor_pos p (by linarith [(mem_primeInterval.mp hp).2.1])
  apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
  · intro p hp
    exact (inv_pos.mpr (hpos p (Finset.mem_filter.mp hp).1)).le
  · intro p hp _
    rw [← one_div]
    apply (le_div_iff₀ (hpos p hp)).2
    have hp2 : (2:ℝ) < p := by linarith [(mem_primeInterval.mp hp).2.1]
    unfold UpperProduct.sieveFactor
    have : 0 ≤ 1/((p:ℝ)-1) := one_div_nonneg.mpr (by linarith)
    linarith
theorem eligible_prefix_weight_le (N : ℕ) (x : ℝ) (n : ℕ) (a : Fin (n+1) → ℕ)
    (hi : a (Fin.last n) < (sortedPrimes x).length) :
    (∏ k, indexedDensity x (a k)) *
      (∏ p ∈ (primeInterval (primeAt x (a (Fin.last n))) x).filter (fun p => ¬p ∣ N),
        (UpperProduct.sieveFactor p)⁻¹) ≤
      (∏ k, indexedDensity x (a k)) / UpperLabels.endpoint (indexedDensity x) (a (Fin.last n)+1) := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (eligible_product_le_endpoint N x _ hi)
    (Finset.prod_nonneg (fun k _ => (indexed_density_range x (a k)).1.le))
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def retainedWords (passes : List ℕ → ℕ → Bool) : Bool → List ℕ → List ℕ → List (List ℕ)
  | _, [], _ => [[]]
  | upper, p :: ps, selected =>
      retainedWords passes upper ps selected ++
      if !upper || passes selected p then
        (retainedWords passes (!upper) ps (p::selected)).map (List.cons p) else []
def firstRejectedWords (passes : List ℕ → ℕ → Bool) :
    Bool → List ℕ → List ℕ → List (List ℕ × List ℕ)
  | _, [], _ => []
  | upper, p :: ps, selected =>
      firstRejectedWords passes upper ps selected ++
      if !upper || passes selected p then
        (firstRejectedWords passes (!upper) ps (p::selected)).map (fun w => (p::w.1,w.2))
      else [([p],ps)]
def signedMass (g : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map (fun p => -(g p))).prod
def firstRejectedMass (g : ℕ → ℝ) (w : List ℕ × List ℕ) : ℝ :=
  (w.1.map g).prod * UpperMass.sieveProduct g w.2
private theorem signedSum_cons (g : ℕ → ℝ) (p : ℕ) (ws : List (List ℕ)) :
    ((ws.map (List.cons p)).map (signedMass g)).sum =
      -(g p) * (ws.map (signedMass g)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    change -(g p) * (w.map (fun n => -(g n))).prod + _ = _
    unfold signedMass
    ring
private theorem rejectedSum_cons (g : ℕ → ℝ) (p : ℕ) (ws : List (List ℕ × List ℕ)) :
    ((ws.map (fun w => (p::w.1,w.2))).map (firstRejectedMass g)).sum =
      g p * (ws.map (firstRejectedMass g)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold firstRejectedMass
    simp only [List.map_cons, List.prod_cons]
    ring
theorem retainedWords_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps selected : List ℕ) :
    ((retainedWords passes upper ps selected).map (signedMass g)).sum =
      if upper then (UpperMass.rosserMass g passes ps selected).1
      else (UpperMass.rosserMass g passes ps selected).2 := by
  induction ps generalizing upper selected with
  | nil => cases upper <;> simp [retainedWords, signedMass, UpperMass.rosserMass]
  | cons p ps ih =>
    cases upper <;> cases hp : passes selected p <;>
      simp [retainedWords, UpperMass.rosserMass, hp, List.map_append, List.sum_append,
        -List.map_map, signedSum_cons, ih, sub_eq_add_neg]
theorem firstRejectedWords_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps selected : List ℕ) :
    ((firstRejectedWords passes upper ps selected).map (firstRejectedMass g)).sum =
      if upper then (UpperMass.rejectedMass g passes ps selected).1
      else (UpperMass.rejectedMass g passes ps selected).2 := by
  induction ps generalizing upper selected with
  | nil => cases upper <;> simp [firstRejectedWords, UpperMass.rejectedMass]
  | cons p ps ih =>
    cases upper <;> cases hp : passes selected p <;>
      simp [firstRejectedWords, UpperMass.rejectedMass, hp, List.map_append, List.sum_append,
        -List.map_map, rejectedSum_cons, ih, firstRejectedMass]
theorem retained_sublist (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps selected w : List ℕ)
    (hw : w ∈ retainedWords passes upper ps selected) : w.Sublist ps := by
  induction ps generalizing upper selected w with
  | nil => simpa [retainedWords] using hw
  | cons p ps ih =>
    unfold retainedWords at hw
    rcases List.mem_append.mp hw with h | h
    · exact (ih _ _ _ h).cons p
    · split at h
      · obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
        exact (ih _ _ _ hw').cons_cons p
      · simp at h
theorem prime_dvd_list_product (r : ℕ) (hr : r.Prime) (w : List ℕ)
    (hp : ∀ p ∈ w, p.Prime) (hd : r ∣ w.prod) : r ∈ w := by
  induction w with
  | nil => simp [hr.ne_one] at hd
  | cons p w ih =>
    rcases hr.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hp p (by simp))).mp h with h1 | h2
      · exact (hr.ne_one h1).elim
      · simp [h2]
    · exact List.mem_cons_of_mem _ (ih (fun q hq => hp q (by simp [hq])) h)
theorem retained_moduli_nodup (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps selected : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) :
    ((retainedWords passes upper ps selected).map List.prod).Nodup := by
  induction ps generalizing upper selected with
  | nil => simp [retainedWords]
  | cons p ps ih =>
    obtain ⟨hpnot,hnodup⟩ := List.nodup_cons.mp hps
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    have hpp := hp p (by simp)
    have hskip := ih upper selected hnodup htail
    have htake := ih (!upper) (p::selected) hnodup htail
    unfold retainedWords
    split
    · rw [List.map_append, List.nodup_append]
      have he (ws : List (List ℕ)) : ((ws.map (List.cons p)).map List.prod) =
          (ws.map List.prod).map (fun t => p*t) := by simp [List.map_map,Function.comp_def]
      rw [he]
      refine ⟨hskip,htake.map (fun a b hh => Nat.eq_of_mul_eq_mul_left hpp.pos hh),?_⟩
      intro m hm n hn heq
      subst n
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      obtain ⟨d,_,hd⟩ := List.mem_map.mp hn
      have hsub := retained_sublist passes upper ps selected w hw
      have hdiv : p ∣ w.prod := ⟨d,hd.symm⟩
      exact hpnot (hsub.subset (prime_dvd_list_product p hpp w
        (fun q hq => htail q (hsub.subset hq)) hdiv))
    · simpa using hskip
def retainedCoefficient (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (modulus : ℕ) : ℝ :=
  match (retainedWords passes upper ps []).find? (fun w => w.prod == modulus) with
  | none => 0
  | some w => (-1:ℝ)^w.length
theorem retainedCoefficient_abs_le (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (d : ℕ) : |retainedCoefficient passes upper ps d| ≤ 1 := by
  unfold retainedCoefficient
  split <;> simp [abs_pow]
def labelPasses (label : ℕ → ℝ) (level : ℝ) (selected : List ℕ) (p : ℕ) : Bool :=
  decide ((selected.map label).sum + 3*label p < level)
private theorem retained_prefix_tests (label : ℕ → ℝ) (level : ℝ)
    (initial current : Bool) (ps selected w : List ℕ)
    (hstate : UpperSupport.passesPrefixTests initial level (selected.map label))
    (hnext : current = true ↔ (selected.length+1) % 2 = (if initial then 1 else 0))
    (hw : w ∈ retainedWords (labelPasses label level) current ps selected) :
    UpperSupport.passesPrefixTests initial level ((w.reverse ++ selected).map label) := by
  induction ps generalizing current selected w with
  | nil =>
    have hnil : w = [] := by simpa [retainedWords] using hw
    simpa [hnil] using hstate
  | cons p ps ih =>
    unfold retainedWords at hw
    rcases List.mem_append.mp hw with h | h
    · exact ih current selected w hstate hnext h
    · split at h
      next hallow =>
        obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
        have hstate' : UpperSupport.passesPrefixTests initial level
            ((p::selected).map label) := by
          refine ⟨hstate,?_⟩
          intro hparity
          have hcurr := hnext.mpr (by simpa only [List.length_map] using hparity)
          have htest : (selected.map label).sum + 3*label p < level := by
            simpa [hcurr,labelPasses] using hallow
          simp only [List.sum_cons]
          linarith
        have hnext' : (!current) = true ↔
            ((p::selected).length+1)%2 = (if initial then 1 else 0) := by
          cases initial <;> cases current <;> simp at hnext ⊢ <;> omega
        simpa [List.append_assoc] using ih (!current) (p::selected) w' hstate' hnext' hw'
      next => simp at h
theorem retained_label_sum (label : ℕ → ℝ) (level : ℝ) (upper : Bool) (ps w : List ℕ)
    (hlevel : 0 ≤ level) (hlabels : ∀ p ∈ ps, 0 ≤ label p ∧ label p ≤ level)
    (horder : (ps.map label).Pairwise (· ≥ ·))
    (hw : w ∈ retainedWords (labelPasses label level) upper ps []) :
    (w.map label).sum ≤ level := by
  have hp := retained_prefix_tests label level upper upper ps [] w (by trivial)
    (by cases upper <;> decide) hw
  simp only [List.append_nil] at hp
  have hs := retained_sublist _ upper ps [] w hw
  have ho := horder.sublist (hs.map label)
  have hle := UpperSupport.retained_prefix_sum upper level (w.reverse.map label) hlevel
    (by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact hlabels p (hs.subset (by simpa using hp)))
    (by simpa [List.map_reverse,List.pairwise_reverse] using ho) hp
  simpa [List.map_reverse] using hle
theorem signedMass_eq (g : ℕ → ℝ) (w : List ℕ) :
    signedMass g w = (-1:ℝ)^w.length * (w.map g).prod := by
  induction w with
  | nil => simp [signedMass]
  | cons p w ih =>
    change -(g p)*signedMass g w = _
    rw [ih]
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring
private theorem find_word (ws : List (List ℕ)) (h : (ws.map List.prod).Nodup)
    (w : List ℕ) (hw : w ∈ ws) :
    ws.find? (fun v => v.prod == w.prod) = some w := by
  induction ws with
  | nil => simp at hw
  | cons a ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hw with he | he
    · subst a
      simp
    · have hm : w.prod ∈ ws.map List.prod := List.mem_map.mpr ⟨w,he,rfl⟩
      have hne : a.prod ≠ w.prod := fun heq => hn (heq ▸ hm)
      simpa [hne] using ih ht he
theorem retainedCoefficient_of_word (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps w : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    (hw : w ∈ retainedWords passes upper ps []) :
    retainedCoefficient passes upper ps w.prod = (-1:ℝ)^w.length := by
  unfold retainedCoefficient
  rw [find_word _ (retained_moduli_nodup passes upper ps [] hps hp) w hw]
theorem mass_from_actual_coefficients (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) :
    ((retainedWords passes upper ps []).map (fun w =>
      retainedCoefficient passes upper ps w.prod * (w.map g).prod)).sum =
      if upper then (UpperMass.rosserMass g passes ps []).1
      else (UpperMass.rosserMass g passes ps []).2 := by
  rw [← retainedWords_mass g passes upper ps []]
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [retainedCoefficient_of_word passes upper ps w hps hp hw,signedMass_eq]
private theorem labels_sorted (x : ℝ) (label : ℕ → ℝ) (ps : List ℕ)
    (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hsort : ps.Pairwise (· > ·)) : (ps.map label).Pairwise (· ≥ ·) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hord,htail⟩ := List.pairwise_cons.mp hsort
    apply List.pairwise_cons.mpr
    constructor
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      have hq' := hpr q (List.mem_cons_of_mem _ hq)
      have hp' := hpr p (by simp)
      have h2 : (2:ℝ) < q := by exact_mod_cast (show 2<q by omega)
      exact ((hlabel q (List.mem_cons_of_mem _ hq)).2.trans
        (ordered_prime_labels x q p hq'.1 h2 (hord q hq) hp'.2.2)).trans
        (hlabel p (by simp)).1
    · exact ih (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
        (fun q hq => hlabel q (List.mem_cons_of_mem _ hq)) htail
theorem rosser_word_modulus (hprod : TailPrimeProductEstimate)
    (x level : ℝ) (ps w : List ℕ) (small : Finset ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hw : w ∈ retainedWords (labelPasses label level) upper ps []) :
    Real.log (((∏ p ∈ small, p) * w.prod : ℕ) : ℝ) ≤ (level+25)/0.9879+15.4 := by
  have hsub := retained_sublist _ upper ps [] w hw
  have hnd : w.Nodup := (hsort.imp (fun hab => ne_of_gt hab)).sublist hsub
  have hsum := retained_label_sum label level upper ps w (by linarith)
    (by
      intro p hp
      have hm := hpr p hp
      have h2 : (2:ℝ) < p := by exact_mod_cast (show 2<p by omega)
      have hleft : 0 ≤ primeLabelLeft x p :=
        div_nonneg (by linarith) (reciprocalPrimeProduct_pos p x h2).le
      exact ⟨hleft.trans (hlabel p hp).1,
        ((hlabel p hp).2.trans (primeLabelRight_le_log x p hm.1 h2 hm.2.2)).trans hlevel⟩)
    (labels_sorted x label ps hpr hlabel hsort) hw
  have hb := retained_real_modulus hprod x level small w.toFinset label hx hsmall
    (fun p hp => hpr p (hsub.subset (List.mem_toFinset.mp hp)))
    (fun p hp => (hlabel p (hsub.subset (List.mem_toFinset.mp hp))).1)
    (by simpa only [List.sum_toFinset _ hnd] using hsum)
  simpa [realModulus,List.prod_toFinset _ hnd] using hb
open MeasureTheory
def averagedCoefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (labels : Ω → ℕ → ℝ) (level : ℝ) (upper : Bool) (ps : List ℕ) (d : ℕ) : ℝ :=
  ∫ σ, retainedCoefficient (labelPasses (labels σ) level) upper ps d ∂μ
theorem averagedCoefficient_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (labels : Ω → ℕ → ℝ) (level : ℝ) (upper : Bool)
    (ps : List ℕ) (d : ℕ) : |averagedCoefficient μ labels level upper ps d| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=1)
    (f:=fun σ => retainedCoefficient (labelPasses (labels σ) level) upper ps d)
    (Filter.Eventually.of_forall (fun σ : Ω => by
      simpa [Real.norm_eq_abs] using retainedCoefficient_abs_le
        (labelPasses (labels σ) level) upper ps d))
  simpa [averagedCoefficient, Real.norm_eq_abs] using h
private theorem find_none (ws : List (List ℕ)) (d : ℕ)
    (hn : ∀ w ∈ ws, w.prod ≠ d) : ws.find? (fun w => w.prod == d) = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have he := hn w (by simp)
    simpa [he] using ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))
theorem coefficient_outside_support (hprod : TailPrimeProductEstimate)
    (x level : ℝ) (ps : List ℕ) (small : Finset ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (d : ℕ) (hlarge : (level+25)/0.9879+15.4 < Real.log (((∏ p ∈ small,p)*d : ℕ) : ℝ)) :
    retainedCoefficient (labelPasses label level) upper ps d = 0 := by
  unfold retainedCoefficient
  rw [find_none _ d]
  intro w hw he
  exact (not_lt_of_ge (rosser_word_modulus hprod x level ps w small upper label hx hlevel
    hsmall hpr hsort hlabel hw)) (he ▸ hlarge)
theorem averagedCoefficient_outside_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hprod : TailPrimeProductEstimate) (x level : ℝ)
    (ps : List ℕ) (small : Finset ℕ) (upper : Bool) (labels : Ω → ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabels : ∀ᵐ σ ∂μ, ∀ p ∈ ps, primeLabelLeft x p ≤ labels σ p ∧ labels σ p ≤ primeLabelRight x p)
    (d : ℕ) (hlarge : (level+25)/0.9879+15.4 < Real.log (((∏ p ∈ small,p)*d : ℕ) : ℝ)) :
    averagedCoefficient μ labels level upper ps d = 0 := by
  unfold averagedCoefficient
  calc
    _ = ∫ _ : Ω, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hlabels] with σ hσ
      exact coefficient_outside_support hprod x level ps small upper (labels σ) hx hlevel
        hsmall hpr hsort hσ d hlarge
    _ = _ := by simp
end
end ChenSections.UpperSupportProof
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
 theorem sieveHalfPhase_star (t : ℝ) : star (sieveHalfPhase t) = sieveHalfPhase (-t) := by
  unfold sieveHalfPhase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring
 theorem sieveHalfPhase_difference (s t : ℝ) :
    sieveHalfPhase s * star (sieveHalfPhase t) = sieveHalfPhase (s - t) := by
  rw [sieveHalfPhase_star, ← sieveHalfPhase_add, sub_eq_add_neg]
 theorem finite_complex_norm_expansion {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((‖∑ s, f s‖ ^ 2 : ℝ) : ℂ) = ∑ s, ∑ t, f s * star (f t) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
 theorem sieve_phase_gram {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ι → ℂ)
    (M : ℕ) (J : ℝ) :
    ((∑ n ∈ Finset.range M, ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ t, b s * star (b t) *
        ∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * (x s - x t)) := by
  simp only [Complex.ofReal_sum, finite_complex_norm_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [star_mul]
  rw [show 2 * (J + (n : ℝ)) * (x s - x t) =
    2 * (J + (n : ℝ)) * x s - 2 * (J + (n : ℝ)) * x t by ring,
    ← sieveHalfPhase_difference]
  ring
 theorem twisted_cosecant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ)
    (b : ι → ℂ) (L : ℝ) :
    ‖∑ s, ∑ t, b s * star (b t) * sieveHalfPhase (L * (x s - x t)) *
      (cosecantKernel (x s) (x t) : ℂ)‖ ≤ (1 / δ) * ∑ s, ‖b s‖ ^ 2 := by
  let u := fun s => star (b s * sieveHalfPhase (L * x s))
  have he : (∑ s, ∑ t, b s * star (b t) * sieveHalfPhase (L * (x s - x t)) *
      (cosecantKernel (x s) (x t) : ℂ)) =
      ∑ s, ∑ t, star (u s) * (cosecantKernel (x s) (x t) : ℂ) * u t := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    simp only [u, star_star, star_mul]
    rw [show L * (x s - x t) = L * x s - L * x t by ring,
      ← sieveHalfPhase_difference]
    ring
  rw [he]
  have hb := cosecant_hilbert_bound x δ hδ hx u
  simpa only [u, norm_star, norm_mul, sieveHalfPhase_norm, mul_one] using hb
end Ostmann
end OAI
end

section
open MeasureTheory Set
open scoped Topology
namespace Chen.LinearSieve
theorem integral_tail_primitive (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc c B)) :
    (∫ s in c..B, ∫ t in s..B, h t) = ∫ t in c..B, (t - c) * h t := by
  have hi : IntegrableOn h (uIcc c B) := by
    rw [uIcc_of_le hcB]
    exact hh.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval_left hi
  have hderiv : ∀ s ∈ Ioo (min c B) (max c B),
      HasDerivAt (fun s => ∫ t in s..B, h t) (-h s) s := by
    intro s hs
    rw [min_eq_left hcB, max_eq_right hcB] at hs
    have hsi : IntervalIntegrable h volume s B := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.2.le]
      exact hh.mono (Icc_subset_Icc hs.1.le le_rfl)
    exact intervalIntegral.integral_hasDerivAt_left hsi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hh.mono Ioo_subset_Icc_self) s hs)
      ((hh s ⟨hs.1.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => t - c) (u' := fun _ => 1)
    (v := fun s => ∫ t in s..B, h t) (v' := fun t => -h t)
    (continuousOn_id.sub continuousOn_const) hp
    (fun t _ => (hasDerivAt_id t).sub_const c) hderiv
    (intervalIntegrable_const) hi.intervalIntegrable.neg
  have he : (∫ t in c..B, (t - c) * -h t) = -(∫ t in c..B, (t - c) * h t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he] at hparts
  simp only [intervalIntegral.integral_same, mul_zero, sub_self, zero_mul, zero_sub,
    one_mul] at hparts
  linarith
theorem integral_mul_continuousTail (a c B : ℝ) (ha : 0 < a) (hac : a ≤ c)
    (hcB : c ≤ B) (h : ℝ → ℝ) (hh : ContinuousOn h (Icc c B)) :
    (∫ s in a..B, s * continuousTail c B h s) = ∫ t in c..B, (t - a) * h t := by
  have hc : ContinuousOn (fun s => s * continuousTail c B h s) (Icc a B) :=
    continuousOn_id.mul ((continuousOn_continuousTail c B hcB h hh).mono
      (fun s hs => ha.trans_le hs.1))
  have hia : IntervalIntegrable (fun s => s * continuousTail c B h s) volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hac]
    exact hc.mono (Icc_subset_Icc le_rfl hcB)
  have hic : IntervalIntegrable (fun s => s * continuousTail c B h s) volume c B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcB]
    exact hc.mono (Icc_subset_Icc hac le_rfl)
  have hleft : (∫ s in a..c, s * continuousTail c B h s) =
      (c - a) * ∫ t in c..B, h t := by
    calc
      _ = ∫ _ in a..c, (∫ t in c..B, h t) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hac] at hs
        dsimp only
        rw [mul_continuousTail c B h s (ha.trans_le hs.1).ne']
        simp only [tailCutoff, max_eq_right hs.2, min_eq_left hcB]
      _ = _ := by simp
  have hright : (∫ s in c..B, s * continuousTail c B h s) =
      ∫ t in c..B, (t - c) * h t := by
    rw [← integral_tail_primitive c B hcB h hh]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hcB] at hs
    dsimp only
    rw [mul_continuousTail c B h s (ha.trans_le (hac.trans hs.1)).ne']
    simp only [tailCutoff, max_eq_left hs.1, min_eq_left hs.2]
  have hih : IntervalIntegrable h volume c B := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hcB] using hh
  have hiw : IntervalIntegrable (fun t => (t - c) * h t) volume c B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcB]
    exact (continuousOn_id.sub continuousOn_const).mul hh
  rw [← intervalIntegral.integral_add_adjacent_intervals hia hic, hleft, hright,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hih.const_mul _) hiw]
  apply intervalIntegral.integral_congr
  intro t _
  ring
end Chen.LinearSieve
end

section
namespace ChenSections.UpperErrorMertens
open Finset Real UpperProduct UpperSupportProof UpperErrorMertensLimit UpperErrorMertensPowers
open scoped ArithmeticFunction.vonMangoldt
private theorem hundred : (10:ℝ)^30 ≤ exp 100 := by
  calc
    _ ≤ (2:ℝ)^100 := by norm_num
    _ ≤ (exp 1)^100 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 100 := by rw [←exp_nat_mul]; norm_num
private theorem large_cutoff {x : ℝ} (hx : 0 < x) (hlog : 400 ≤ log x) :
    (10 : ℕ)^14 ≤ Nat.sqrt (⌈x⌉₊-1) ∧ x^(-1/4 : ℝ) ≤ 1/10^30 := by
  have hbig : (10:ℝ)^30 ≤ x := hundred.trans ((le_log_iff_exp_le hx).mp (by linarith))
  have hceil := Nat.le_ceil x
  have hnat : (10:ℕ)^28+1 ≤ ⌈x⌉₊ := by exact_mod_cast (show (10:ℝ)^28+1 ≤ ⌈x⌉₊ by linarith)
  constructor
  · rw [Nat.le_sqrt]
    omega
  · rw [rpow_def_of_pos hx,show log x*(-1/4) = -(log x/4) by ring,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hundred.trans (exp_le_exp.mpr (by linarith)))
private theorem cutoff_sets {x : ℝ} (hx : 1 < x) :
    integerInterval 1 x = Ioc 0 (⌈x⌉₊-1) ∧
    primesBelow x = (Icc 1 (⌈x⌉₊-1)).filter Nat.Prime := by
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  constructor
  · ext n
    simp only [mem_integerInterval,mem_Ioc,←Nat.lt_ceil]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨by exact_mod_cast ha,by omega⟩
    · rintro ⟨ha,hb⟩
      exact ⟨by exact_mod_cast ha,by omega⟩
  · ext n
    simp only [mem_primesBelow, mem_filter, mem_Icc, ←Nat.lt_ceil]
    constructor
    · rintro ⟨hp,hb⟩
      exact ⟨⟨hp.one_le,by omega⟩,hp⟩
    · rintro ⟨⟨_,hb⟩,hp⟩
      exact ⟨hp,by omega⟩
theorem logs_from_integratedPsi (hpsi : IntegratedPsiBound) {x : ℝ}
    (hx : 0 < x) (hlog : 400 ≤ log x) :
    |eulerMascheroniConstant + log (log x) - ∑ p ∈ primesBelow x, log ((p:ℝ)/(p-1))| ≤ 1/10^12 := by
  have hx23 : 23 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hx1 : 1 < x := by linarith
  have hlogpos := log_pos hx1
  obtain ⟨hsqrt,hquarter⟩ := large_cutoff hx hlog
  obtain ⟨hints,hprimes⟩ := cutoff_sets hx1
  let m := ⌈x⌉₊-1
  have hm : 4 ≤ m := by
    have h := Nat.sqrt_le (⌈x⌉₊-1)
    dsimp [m]; nlinarith [hsqrt]
  let logs := ∑ p ∈ primesBelow x, log ((p:ℝ)/(p-1))
  have hpow : |logs - weightedMangoldt 1 x| ≤ 3/(Nat.sqrt m:ℝ) := by
    simpa only [logs,weightedMangoldt,hints,hprimes,m] using prime_power_remainder m hm
  have hM := mangoldt_from_integratedPsi hpsi hx hlog
  have h1 : 3/(Nat.sqrt m:ℝ) ≤ 3/10^14 := by
    have hs : (10:ℝ)^14 ≤ Nat.sqrt m := by exact_mod_cast hsqrt
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have h2 : 2*x^(-1/4:ℝ)/log x ≤ 2/10^30 := by
    apply (div_le_iff₀ hlogpos).mpr
    linarith
  obtain ⟨hpa,hpb⟩ := abs_le.mp (hpow.trans h1)
  obtain ⟨hma,hmb⟩ := abs_le.mp (hM.trans h2)
  rw [abs_le]
  constructor <;> linarith
theorem strict_product_from_integratedPsi (hpsi : IntegratedPsiBound) {x : ℝ}
    (hx : 0 < x) (hlog : 400 ≤ log x) :
    |exp eulerMascheroniConstant * log x * (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤ 1/10^11 := by
  have hx23 : 23 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hx1 : 1 < x := by linarith
  have hlogpos := log_pos hx1
  let logs := ∑ p ∈ primesBelow x, log ((p:ℝ)/(p-1))
  have hsmall : |eulerMascheroniConstant + log (log x) - logs| ≤ 1/10^12 :=
    logs_from_integratedPsi hpsi hx hlog
  have he : exp (-logs) = ∏ p ∈ primesBelow x, mertensFactor p := by
    unfold logs
    rw [←Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp := (mem_primesBelow.mp hp).1
    have hp1 : (1:ℝ) < p := by exact_mod_cast hpp.one_lt
    rw [exp_neg,exp_log (div_pos (by linarith) (by linarith))]
    unfold mertensFactor
    field_simp
  have heq : exp (eulerMascheroniConstant + log (log x) - logs) =
      exp eulerMascheroniConstant * log x * (∏ p ∈ primesBelow x, mertensFactor p) := by
    rw [sub_eq_add_neg,exp_add,exp_add,exp_log hlogpos,he]
  let e := eulerMascheroniConstant + log (log x) - logs
  have hC := Complex.norm_exp_sub_one_le (x := (e:ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hsmall.trans (by norm_num))
  have hR : |exp e - 1| ≤ 2*|e| := by
    simpa only [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] using hC
  rw [← heq]
  exact hR.trans (by linarith [hsmall])
theorem ordinary_product_from_integratedPsi (hpsi : IntegratedPsiBound) (N : ℕ) (x : ℝ)
    (hN : N ≠ 0) (heven : Even N) (hL : 4600 ≤ log N) (hx : 0 < x) (hxL : 0.089*log N ≤ log x) :
    (1-1/10^10)*Manuscript.singularSeries N/log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10)*Manuscript.singularSeries N/log x :=
  ordinary_product_bounds_of_absolute N x hN heven hL hx hxL
    (strict_product_from_integratedPsi hpsi hx (by linarith))
end ChenSections.UpperErrorMertens
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def possibleModuli (ps : List ℕ) : Finset ℕ := (ps.sublists.map List.prod).toFinset
theorem sum_on_possibleModuli (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (F : ℕ → ℝ) :
    (∑ d ∈ possibleModuli ps, retainedCoefficient passes upper ps d * F d) =
      ((retainedWords passes upper ps []).map
        (fun w => retainedCoefficient passes upper ps w.prod * F w.prod)).sum := by
  let words := retainedWords passes upper ps []
  have hnd := retained_moduli_nodup passes upper ps [] hps hp
  have hsub : (words.map List.prod).toFinset ⊆ possibleModuli ps := by
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w,List.mem_sublists.mpr (retained_sublist passes upper ps [] w hw),rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [List.sum_toFinset _ hnd]
    simp [List.map_map,Function.comp_def]
  · intro d _ hd
    have hn : ∀ w ∈ words, w.prod ≠ d := by
      intro w hw he
      exact hd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,he⟩))
    have he : words.find? (fun w => w.prod == d) = none := by
      apply List.find?_eq_none.mpr
      intro w hw
      simp [hn w hw]
    have hzero : retainedCoefficient passes upper ps d = 0 := by
      unfold retainedCoefficient
      change (match words.find? (fun w => w.prod == d) with
        | none => (0:ℝ) | some w => (-1:ℝ)^w.length) = 0
      rw [he]
    rw [hzero,zero_mul]
def divisibilityIndicator (n p : ℕ) : ℝ := if p ∣ n then 1 else 0
private theorem coprime_list_tail (p : ℕ) (w : List ℕ) (hpp : p.Prime)
    (hp : ∀ q ∈ w, q.Prime) (hn : p ∉ w) : p.Coprime w.prod :=
  hpp.coprime_iff_not_dvd.mpr (fun hd => hn (prime_dvd_list_product p hpp w hp hd))
theorem indicator_product (w : List ℕ) (hw : w.Nodup) (hp : ∀ p ∈ w, p.Prime)
    (n : ℕ) : (w.map (divisibilityIndicator n)).prod = divisibilityIndicator n w.prod := by
  induction w with
  | nil => simp [divisibilityIndicator]
  | cons p w ih =>
    obtain ⟨hn,hw⟩ := List.nodup_cons.mp hw
    have hpt : ∀ q ∈ w, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hcop := coprime_list_tail p w (hp p (by simp)) hpt hn
    have he : p * w.prod ∣ n ↔ p ∣ n ∧ w.prod ∣ n :=
      ⟨fun hd => ⟨(dvd_mul_right p _).trans hd, (dvd_mul_left w.prod _).trans hd⟩,
       fun ⟨h1,h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    simp only [List.map_cons,List.prod_cons,ih hw hpt,divisibilityIndicator,he]
    split_ifs <;> simp_all
theorem rosser_indicator_sum (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (n : ℕ) :
    (∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient passes upper ps d else 0) =
      (if upper then (UpperMass.rosserMass (divisibilityIndicator n) passes ps []).1
       else (UpperMass.rosserMass (divisibilityIndicator n) passes ps []).2) := by
  rw [← mass_from_actual_coefficients (divisibilityIndicator n) passes upper ps hps hp]
  calc
    _ = ∑ d ∈ possibleModuli ps, retainedCoefficient passes upper ps d * divisibilityIndicator n d := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d ∣ n <;> simp [divisibilityIndicator,h]
    _ = _ := by
      rw [sum_on_possibleModuli passes upper ps hps hp]
      congr 1
      apply List.map_congr_left
      intro w hw
      have hs := retained_sublist passes upper ps [] w hw
      rw [indicator_product w (hps.sublist hs) (fun p h => hp p (hs.subset h))]
theorem sieve_survivor_indicator (ps : List ℕ) (n : ℕ) :
    UpperMass.sieveProduct (divisibilityIndicator n) ps =
      if ∀ p ∈ ps, ¬p ∣ n then 1 else 0 := by
  induction ps with
  | nil => simp [UpperMass.sieveProduct]
  | cons p ps ih =>
    by_cases h : p ∣ n <;> simp [UpperMass.sieveProduct,ih,divisibilityIndicator,h]
theorem pointwise_divisor_sandwich (passes : List ℕ → ℕ → Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (n : ℕ) :
    (∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient passes false ps d else 0) ≤
      (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ∧
    (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ≤
      ∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient passes true ps d else 0 := by
  rw [rosser_indicator_sum passes false ps hps hp,rosser_indicator_sum passes true ps hps hp,
    ← sieve_survivor_indicator]
  apply UpperMass.rosserSandwich
  · intro p
    unfold divisibilityIndicator
    split <;> norm_num
  · intro p
    unfold divisibilityIndicator
    split <;> norm_num
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
theorem firstRejected_prefix (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps selected w t : List ℕ) (hw : (w,t) ∈ firstRejectedWords passes upper ps selected) :
    ∃ front earlier p, ps = front ++ p::t ∧ w = earlier ++ [p] ∧ earlier.Sublist front := by
  induction ps generalizing upper selected w with
  | nil => simp [firstRejectedWords] at hw
  | cons q ps ih =>
    unfold firstRejectedWords at hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨front,earlier,p,hps,hw,hs⟩ := ih upper selected w h
      exact ⟨q::front,earlier,p,by simp [hps],hw,hs.cons q⟩
    · split at h
      · obtain ⟨⟨w',t'⟩,hh,he⟩ := List.mem_map.mp h
        cases he
        obtain ⟨front,earlier,p,hps,hw,hs⟩ := ih (!upper) (q::selected) w' hh
        exact ⟨q::front,q::earlier,p,by simp [hps],by simp [hw],hs.cons_cons q⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨[],[],q,rfl,rfl,List.Sublist.refl []⟩
def primeDensity (p : ℕ) : ℝ := 1/((p:ℝ)-1)
private theorem firstRejected_test_aux (label : ℕ → ℝ) (level : ℝ)
    (initial current : Bool) (ps selected w t : List ℕ)
    (hstate : UpperSupport.passesPrefixTests initial level (selected.map label))
    (hnext : current = true ↔ (selected.length+1)%2 = (if initial then 1 else 0))
    (hw : (w,t) ∈ firstRejectedWords (labelPasses label level) current ps selected) :
    ∃ earlier p, w = earlier++[p] ∧
      UpperSupport.passesPrefixTests initial level ((earlier.reverse++selected).map label) ∧
      ((earlier.reverse++selected).length+1)%2 = (if initial then 1 else 0) ∧
      level ≤ ((earlier.reverse++selected).map label).sum + 3*label p := by
  induction ps generalizing current selected w with
  | nil => simp [firstRejectedWords] at hw
  | cons q ps ih =>
    unfold firstRejectedWords at hw
    rcases List.mem_append.mp hw with h | h
    · exact ih current selected w hstate hnext h
    · split at h
      next hallow =>
        obtain ⟨⟨w',t'⟩,hh,he⟩ := List.mem_map.mp h
        cases he
        have hstate' : UpperSupport.passesPrefixTests initial level ((q::selected).map label) := by
          refine ⟨hstate,?_⟩
          intro hparity
          have hcurr := hnext.mpr (by simpa only [List.length_map] using hparity)
          have ht : (selected.map label).sum + 3*label q < level := by
            simpa [hcurr,labelPasses] using hallow
          simp only [List.sum_cons]
          linarith
        have hnext' : (!current) = true ↔ ((q::selected).length+1)%2 =
            (if initial then 1 else 0) := by
          cases initial <;> cases current <;> simp at hnext ⊢ <;> omega
        obtain ⟨earlier,p,he,ht,hp,hf⟩ := ih (!current) (q::selected) w' hstate' hnext' hh
        exact ⟨q::earlier,p,by simp [he],by simpa [List.append_assoc] using ht,
          by simpa [List.append_assoc] using hp,by simpa [List.append_assoc] using hf⟩
      next hfail =>
        simp only [List.mem_singleton,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have hc : current = true := by cases current <;> simp_all
        have hf : level ≤ (selected.map label).sum + 3*label q := by
          simpa [hc,labelPasses] using hfail
        exact ⟨[],q,rfl,by simpa using hstate,by simpa using hnext.mp hc,by simpa using hf⟩
theorem firstRejected_test (label : ℕ → ℝ) (level : ℝ) (upper : Bool)
    (ps w t : List ℕ) (hw : (w,t) ∈ firstRejectedWords (labelPasses label level) upper ps []) :
    ∃ earlier p, w = earlier++[p] ∧
      UpperSupport.passesPrefixTests upper level (earlier.reverse.map label) ∧
      (earlier.length+1)%2 = (if upper then 1 else 0) ∧
      level ≤ (earlier.map label).sum + 3*label p := by
  simpa [List.map_reverse] using firstRejected_test_aux label level upper upper ps [] w t
    (by trivial) (by cases upper <;> decide) hw
theorem firstRejected_prefix_nodup (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps selected : List ℕ) (hps : ps.Nodup) :
    ((firstRejectedWords passes upper ps selected).map Prod.fst).Nodup := by
  induction ps generalizing upper selected with
  | nil => simp [firstRejectedWords]
  | cons q ps ih =>
    obtain ⟨hq,htail⟩ := List.nodup_cons.mp hps
    have hskip := ih upper selected htail
    have htake := ih (!upper) (q::selected) htail
    have hfree : ∀ w ∈ (firstRejectedWords passes upper ps selected).map Prod.fst, q ∉ w := by
      intro w hw
      obtain ⟨⟨w',t⟩,hh,rfl⟩ := List.mem_map.mp hw
      obtain ⟨front,earlier,p,hps,hw,hs⟩ := firstRejected_prefix passes upper ps selected w' t hh
      simp only
      rw [hw]
      intro h
      apply hq
      rw [hps]
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hs.subset h)
      · have he : q = p := by simpa using h
        simp [he]
    unfold firstRejectedWords
    rw [List.map_append,List.nodup_append]
    refine ⟨hskip,?_,?_⟩
    · split
      · have he (ws : List (List ℕ × List ℕ)) :
            (ws.map (fun w => (q::w.1,w.2))).map Prod.fst =
              (ws.map Prod.fst).map (List.cons q) := by simp [List.map_map,Function.comp_def]
        rw [he]
        exact htake.map (fun _ _ h => List.cons.inj h |>.2)
      · simp
    · intro a ha b hb he
      subst b
      apply hfree a ha
      split at hb
      · obtain ⟨⟨_,_⟩,hm,rfl⟩ := List.mem_map.mp hb
        obtain ⟨⟨_,_⟩,_,hi⟩ := List.mem_map.mp hm
        cases hi
        simp
      · have he : a = [q] := by simpa using hb
        simp [he]
private theorem sieveProduct_as_prod (ps : List ℕ) :
    UpperMass.sieveProduct primeDensity ps = (ps.map UpperProduct.sieveFactor).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [UpperMass.sieveProduct,ih,UpperProduct.sieveFactor,primeDensity]
private theorem sieveProduct_pos (ps : List ℕ) (hp : ∀ p ∈ ps, (2:ℝ) < p) :
    0 < UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    exact mul_pos (strict_factor_pos p (hp p (by simp)))
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
theorem firstRejectedWeight_div_product (front t w : List ℕ)
    (hp : ∀ p ∈ t, (2:ℝ) < p) :
    firstRejectedMass primeDensity (w,t) / UpperMass.sieveProduct primeDensity (front++t) =
      (w.map primeDensity).prod / (front.map UpperProduct.sieveFactor).prod := by
  unfold firstRejectedMass
  simp only [sieveProduct_as_prod,List.map_append,List.prod_append]
  have ht : (t.map UpperProduct.sieveFactor).prod ≠ 0 := by
    rw [← sieveProduct_as_prod]
    exact (sieveProduct_pos t hp).ne'
  exact mul_div_mul_right _ _ ht
theorem firstRejectedWeight_le (x : ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps w t : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x)
    (hw : (w,t) ∈ firstRejectedWords passes upper ps []) :
    ∃ earlier p i, w = earlier ++ [p] ∧ i < (sortedPrimes x).length ∧ primeAt x i = p ∧
      firstRejectedMass primeDensity (w,t) / UpperMass.sieveProduct primeDensity ps ≤
        (w.map primeDensity).prod / UpperLabels.endpoint (indexedDensity x) (i+1) := by
  obtain ⟨front,earlier,p,rfl,hw',hsub⟩ := firstRejected_prefix passes upper ps [] w t hw
  have hpin := hp p (by simp)
  obtain ⟨i,hi,hip⟩ := primeAt_all x p hpin
  refine ⟨earlier,p,i,hw',hi,hip,?_⟩
  have hfront : (front++[p]).Sublist (front++p::t) := by
    exact ((List.nil_sublist t).cons_cons p).append_left front
  have htail (q : ℕ) (hq : q ∈ t) : (2:ℝ) < q := by
    have := (mem_primeInterval.mp (hp q (by simp [hq]))).2.1
    linarith
  have hword (q : ℕ) (hq : q ∈ w) : 0 ≤ primeDensity q := by
    have hs : w.Sublist (front++[p]) := hw' ▸ hsub.append (List.Sublist.refl [p])
    have := (mem_primeInterval.mp (hp q (hfront.subset (hs.subset hq)))).2.1
    exact one_div_nonneg.mpr (by linarith)
  have hposw : 0 ≤ (w.map primeDensity).prod := List.prod_nonneg (by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact hword q hq)
  rw [show front++p::t = (front++[p])++t by simp,
    firstRejectedWeight_div_product _ _ _ htail,indexed_endpoint_eq_product x i hi,hip]
  have hnd : (front++[p]).Nodup := (hps.imp (fun hm => ne_of_gt hm)).sublist hfront
  rw [← List.prod_toFinset _ hnd,div_eq_mul_inv,div_eq_mul_inv,
    ← Finset.prod_inv_distrib,← Finset.prod_inv_distrib]
  apply mul_le_mul_of_nonneg_left _ hposw
  have hsubprod : (front++[p]).toFinset ⊆ primeInterval p x := by
    intro q hq
    have hq' := List.mem_toFinset.mp hq
    have hpr := mem_primeInterval.mp (hp q (hfront.subset hq'))
    refine mem_primeInterval.mpr ⟨hpr.1,?_,hpr.2.2⟩
    rcases List.mem_append.mp hq' with h | h
    · have hqp : q > p := (List.pairwise_append.mp hps).2.2 q h p (by simp)
      exact_mod_cast hqp.le
    · have he : q = p := by simpa using h
      simp [he]
  have hpos (q : ℕ) (hq : q ∈ primeInterval p x) : 0 < UpperProduct.sieveFactor q :=
    strict_factor_pos q (by linarith [(mem_primeInterval.mp hpin).2.1,
      (mem_primeInterval.mp hq).2.1])
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hsubprod
  · intro q hq
    exact (inv_pos.mpr (hpos q (hsubprod hq))).le
  · intro q hq _
    rw [← one_div]
    apply (le_div_iff₀ (hpos q hq)).2
    unfold UpperProduct.sieveFactor
    have : 0 ≤ 1/((q:ℝ)-1) := one_div_nonneg.mpr (by
      linarith [(mem_primeInterval.mp hpin).2.1,(mem_primeInterval.mp hq).2.1])
    linarith
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def fullPasses (passes : List ℕ → ℕ → Bool) (v : List ℕ) (p : ℕ) : Bool :=
  if p < 23 then true else passes v p
theorem retainedWords_full_large (passes : List ℕ → ℕ → Bool)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 23 ≤ p) (upper : Bool) (selected : List ℕ) :
    retainedWords (fullPasses passes) upper ps selected = retainedWords passes upper ps selected := by
  induction ps generalizing upper selected with
  | nil => rfl
  | cons p ps ih =>
    have hn := not_lt.mpr (hp p (by simp))
    have hpt := fun q hq => hp q (List.mem_cons_of_mem p hq)
    simp only [retainedWords,fullPasses,ite_eq_right hn,ih hpt]
theorem retainedWords_split (passes : List ℕ → ℕ → Bool) (ps ss : List ℕ)
    (upper : Bool) (selected w : List ℕ)
    (hw : w ∈ retainedWords passes upper (ps++ss) selected) :
    ∃ b a, w = b++a ∧ b ∈ retainedWords passes upper ps selected ∧ a.Sublist ss := by
  induction ps generalizing upper selected w with
  | nil => exact ⟨[],w,rfl,by simp [retainedWords],retained_sublist passes upper ss selected w hw⟩
  | cons p ps ih =>
    simp only [List.cons_append,retainedWords] at hw ⊢
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨b,a,he,hb,ha⟩ := ih upper selected w h
      exact ⟨b,a,he,List.mem_append_left _ hb,ha⟩
    · split at h
      next htest =>
        obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
        obtain ⟨b,a,he,hb,ha⟩ := ih (!upper) (p::selected) w' hw'
        exact ⟨p::b,a,by simp [he],List.mem_append_right _
          (by simp only [ite_eq_left htest]; exact List.mem_map.mpr ⟨b,hb,rfl⟩),ha⟩
      next => simp at h
theorem full_word_support (hprod : TailPrimeProductEstimate) (x level : ℝ)
    (ps ss w : List ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hs : ∀ p ∈ ss, p ∈ smallPrimes) (hss : ss.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hw : w ∈ retainedWords (fullPasses (labelPasses label level)) upper (ps++ss) []) :
    Real.log (w.prod : ℝ) ≤ (level+25)/0.9879+15.4 := by
  obtain ⟨b,a,rfl,hb,ha⟩ := retainedWords_split _ ps ss upper [] w hw
  rw [retainedWords_full_large _ _ (fun p h => (hp p h).2.1)] at hb
  have hnd := hss.sublist ha
  have h := rosser_word_modulus hprod x level ps b a.toFinset upper label hx hlevel
    (fun p h => hs p (ha.subset (List.mem_toFinset.mp h))) hp hsort hlabel hb
  simpa [List.prod_toFinset _ hnd,mul_comm] using h
private theorem exact_small_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (ss v : List ℕ) (hs : ∀ p ∈ ss, p < 23) :
    UpperMass.rosserMass g (fullPasses passes) ss v =
      (UpperMass.sieveProduct g ss,UpperMass.sieveProduct g ss) := by
  induction ss generalizing v with
  | nil => rfl
  | cons p ss ih =>
    have h := hs p (by simp)
    have ht := fun q hq => hs q (List.mem_cons_of_mem p hq)
    simp only [UpperMass.rosserMass,UpperMass.sieveProduct,fullPasses,ite_eq_left h,ih _ ht,ite_true]
    congr 1 <;> ring
theorem full_rosser_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (ps ss v : List ℕ) (hp : ∀ p ∈ ps, 23 ≤ p) (hs : ∀ p ∈ ss, p < 23) :
    UpperMass.rosserMass g (fullPasses passes) (ps++ss) v =
      ((UpperMass.rosserMass g passes ps v).1 * UpperMass.sieveProduct g ss,
       (UpperMass.rosserMass g passes ps v).2 * UpperMass.sieveProduct g ss) := by
  induction ps generalizing v with
  | nil => simp [UpperMass.rosserMass,exact_small_mass g passes ss v hs]
  | cons p ps ih =>
    have h := not_lt.mpr (hp p (by simp))
    have ht := fun q hq => hp q (List.mem_cons_of_mem p hq)
    cases htest : passes v p <;>
      simp only [List.cons_append,UpperMass.rosserMass,fullPasses,ite_eq_right h,htest,Bool.false_eq_true,
        ite_false,ite_true,ih _ ht] <;> congr 1 <;> ring
end
end ChenSections.UpperSupportProof
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def twistedCosecantSum (x : ι → ℝ) (b : ι → ℂ) (L : ℝ) : ℂ :=
  ∑ s, ∑ t, b s * star (b t) * sieveHalfPhase (L * (x s - x t)) *
    (cosecantKernel (x s) (x t) : ℂ)
omit [Fintype ι] in
 theorem sieve_pair_kernel (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ)
    (M : ℕ) (J : ℝ) (s t : ι) :
    (∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * (x s - x t))) =
      (if s = t then (M : ℂ) else 0) +
        ((sieveHalfPhase ((2 * (J + M) - 1) * (x s - x t)) -
          sieveHalfPhase ((2 * J - 1) * (x s - x t))) / ((2 : ℂ) * Complex.I)) *
          (cosecantKernel (x s) (x t) : ℂ) := by
  by_cases hst : s = t
  · subst t
    simp
  · rw [ite_eq_right hst, zero_add]
    simpa only [cosecantKernel, Complex.ofReal_inv] using
      sieve_geometric_kernel M J (x s - x t) (circleSeparated_sine_ne_zero x δ hδ hx hst)
 theorem sieve_dual_energy_identity (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (b : ι → ℂ) (M : ℕ) (J : ℝ) :
    ((∑ n ∈ Finset.range M, ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℝ) * ∑ s, ‖b s‖ ^ 2 : ℝ) +
        ((2 : ℂ) * Complex.I)⁻¹ *
          (twistedCosecantSum x b (2 * (J + M) - 1) - twistedCosecantSum x b (2 * J - 1)) := by
  rw [sieve_phase_gram]
  simp_rw [sieve_pair_kernel x δ hδ hx M J]
  have he (s t : ι) : b s * star (b t) *
      ((if s = t then (M : ℂ) else 0) +
        ((sieveHalfPhase ((2 * (J + M) - 1) * (x s - x t)) -
          sieveHalfPhase ((2 * J - 1) * (x s - x t))) / ((2 : ℂ) * Complex.I)) *
          (cosecantKernel (x s) (x t) : ℂ)) =
      (if s = t then (M : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) else 0) +
        ((2 : ℂ) * Complex.I)⁻¹ *
          (b s * star (b t) * sieveHalfPhase ((2 * (J + M) - 1) * (x s - x t)) *
              (cosecantKernel (x s) (x t) : ℂ) -
            b s * star (b t) * sieveHalfPhase ((2 * J - 1) * (x s - x t)) *
              (cosecantKernel (x s) (x t) : ℂ)) := by
    by_cases hst : s = t
    · subst t
      simp only [↓reduceIte, sub_self, mul_zero, sieveHalfPhase_zero,
        cosecantKernel_self, Complex.ofReal_zero, mul_one, add_zero]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      ring
    · simp only [hst, ↓reduceIte, zero_add, div_eq_mul_inv]
      ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_mul, twistedCosecantSum]
 theorem sieve_dual_energy_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (b : ι → ℂ) (M : ℕ) (J : ℝ) :
    (∑ n ∈ Finset.range M, ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2) ≤
      ((M : ℝ) + 1 / δ) * ∑ s, ‖b s‖ ^ 2 := by
  have hi := sieve_dual_energy_identity x δ hδ hx b M J
  have htop := twisted_cosecant_bound x δ hδ hx b (2 * (J + M) - 1)
  have hbottom := twisted_cosecant_bound x δ hδ hx b (2 * J - 1)
  change ‖twistedCosecantSum x b (2 * (J + M) - 1)‖ ≤ _ at htop
  change ‖twistedCosecantSum x b (2 * J - 1)‖ ≤ _ at hbottom
  have htri := norm_add_le (((M : ℝ) * ∑ s, ‖b s‖ ^ 2 : ℝ) : ℂ)
    (((2 : ℂ) * Complex.I)⁻¹ *
      (twistedCosecantSum x b (2 * (J + M) - 1) - twistedCosecantSum x b (2 * J - 1)))
  have hdiff := norm_sub_le (twistedCosecantSum x b (2 * (J + M) - 1))
    (twistedCosecantSum x b (2 * J - 1))
  rw [← hi] at htri
  have hE : 0 ≤ ∑ s, ‖b s‖ ^ 2 := Finset.sum_nonneg (fun s _ => sq_nonneg _)
  have hN : 0 ≤ ∑ n ∈ Finset.range M,
      ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) hE),
    norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I] at htri
  norm_num at htri
  nlinarith
end Ostmann
end OAI
end

section
open MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def oddContinuousMass (N : ℕ) : ℝ :=
  ∫ s in (1 : ℝ)..(2 * N : ℕ) + 3, s * rosserContinuousTerm (2 * N + 1) s
noncomputable def evenContinuousMass (N : ℕ) : ℝ :=
  ∫ s in (2 : ℝ)..(2 * N : ℕ) + 4, s * rosserContinuousTerm (2 * N + 2) s
theorem oddContinuousMass_nonneg (N : ℕ) : 0 ≤ oddContinuousMass N := by
  unfold oddContinuousMass
  apply intervalIntegral.integral_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)])
  intro s hs
  have hs0 : 0 < s := by linarith [hs.1]
  exact mul_nonneg hs0.le (rosserContinuousTerm_nonneg _ s hs0)
theorem evenContinuousMass_nonneg (N : ℕ) : 0 ≤ evenContinuousMass N := by
  unfold evenContinuousMass
  apply intervalIntegral.integral_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)])
  intro s hs
  have hs0 : 0 < s := by linarith [hs.1]
  exact mul_nonneg hs0.le (rosserContinuousTerm_nonneg _ s hs0)
private theorem continuousOn_shift_term_interval (n : ℕ) (c B : ℝ) (hc : 2 ≤ c) :
    ContinuousOn (fun t => rosserContinuousTerm n (t - 1)) (Icc c B) := by
  apply (continuousOn_shift_rosserContinuousTerm n).mono
  intro t ht
  change 1 < t
  linarith [ht.1]
theorem evenContinuousMass_eq_integral (N : ℕ) :
    evenContinuousMass N =
      ∫ t in (1 : ℝ)..(2 * N : ℕ) + 3, (t - 1) * rosserContinuousTerm (2 * N + 1) t := by
  have hc : rosserContinuousCutoff (2 * N + 2) = 2 := by
    simp [rosserContinuousCutoff, Nat.even_add]
  unfold evenContinuousMass
  simp only [rosserContinuousTerm, hc]
  rw [integral_mul_continuousTail 2 2 _ (by norm_num) le_rfl
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]) _
    (continuousOn_shift_term_interval _ _ _ le_rfl)]
  have he : (fun t : ℝ => (t - 2) * rosserContinuousTerm (2 * N + 1) (t - 1)) =
      (fun t => ((t - 1) - 1) * rosserContinuousTerm (2 * N + 1) (t - 1)) := by
    funext t
    congr 1
    ring
  rw [he, intervalIntegral.integral_comp_sub_right (fun t =>
    (t - 1) * rosserContinuousTerm (2 * N + 1) t) 1]
  norm_num
  congr 1
  ring
theorem evenContinuousTerm_two_eq_integral (N : ℕ) :
    2 * rosserContinuousTerm (2 * N + 2) 2 =
      ∫ t in (1 : ℝ)..(2 * N : ℕ) + 3, rosserContinuousTerm (2 * N + 1) t := by
  have hc : rosserContinuousCutoff (2 * N + 2) = 2 := by
    simp [rosserContinuousCutoff, Nat.even_add]
  change 2 * continuousTail _ _ _ 2 = _
  rw [hc, mul_continuousTail _ _ _ _ (by norm_num)]
  have hB : (2 : ℝ) ≤ (2 * N : ℕ) + 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  simp only [tailCutoff, max_self, min_eq_left hB]
  rw [intervalIntegral.integral_comp_sub_right (rosserContinuousTerm (2 * N + 1)) 1]
  norm_num
  congr 1
  ring
theorem evenContinuousMass_balance (N : ℕ) :
    evenContinuousMass N + 2 * rosserContinuousTerm (2 * N + 2) 2 = oddContinuousMass N := by
  rw [evenContinuousMass_eq_integral, evenContinuousTerm_two_eq_integral]
  have hh : ContinuousOn (rosserContinuousTerm (2 * N + 1))
      (Icc (1 : ℝ) ((2 * N : ℕ) + 3)) :=
    (continuousOn_rosserContinuousTerm _).mono (fun t ht => by change 0 < t; linarith [ht.1])
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) + 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  have hi : IntervalIntegrable (rosserContinuousTerm (2 * N + 1)) volume 1 ((2 * N : ℕ) + 3) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hB] using hh
  have hiw : IntervalIntegrable (fun t => (t - 1) * rosserContinuousTerm (2 * N + 1) t)
      volume 1 ((2 * N : ℕ) + 3) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hB]
    exact (continuousOn_id.sub continuousOn_const).mul hh
  rw [← intervalIntegral.integral_add hiw hi]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring
theorem oddContinuousMass_succ (N : ℕ) : oddContinuousMass (N + 1) = evenContinuousMass N := by
  have hn : 2 * (N + 1) + 1 = (2 * N + 1) + 2 := by omega
  have hc : rosserContinuousCutoff ((2 * N + 1) + 2) = 3 := by
    simp [rosserContinuousCutoff, Nat.even_add]
  have hB : ((2 * (N + 1) : ℕ) : ℝ) + 3 = ((2 * N + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
  unfold oddContinuousMass
  rw [hn, hB]
  rw [rosserContinuousTerm, hc]
  rw [integral_mul_continuousTail 1 3 _ (by norm_num) (by norm_num)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N + 1)]) _
    (continuousOn_shift_term_interval _ _ _ (by norm_num))]
  rw [intervalIntegral.integral_comp_sub_right (fun t => t * rosserContinuousTerm ((2 * N + 1) + 1) t) 1]
  have hn' : (2 * N + 1) + 1 = 2 * N + 2 := by omega
  rw [hn']
  unfold evenContinuousMass
  congr 1 <;> push_cast <;> ring
theorem oddContinuousMass_zero : oddContinuousMass 0 = 2 := by
  unfold oddContinuousMass
  norm_num only [Nat.mul_zero, Nat.cast_zero, zero_add]
  calc
    _ = ∫ s in (1 : ℝ)..3, (3 - s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      dsimp only
      rw [rosserContinuousTerm_one s hs0, max_eq_left (sub_nonneg.mpr hs.2)]
      field_simp
    _ = 2 := by
      change (∫ s in (1 : ℝ)..3, 3 - id s) = 2
      rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
      norm_num [integral_id]
end Chen.LinearSieve
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
open Real Finset UpperProduct UpperSupport
private theorem log_reciprocalPrimeProduct_le {u v : ℝ} (hu : 2 < u) :
    Real.log (reciprocalPrimeProduct u v) ≤
      (∑ p ∈ primeInterval u v, 1 / (p : ℝ)) + 1 / (u - 2) := by
  have hpair : ∀ p ∈ primeInterval u v, Odd p ∧ u ≤ (p : ℝ) := by
    intro p hp
    have hm := mem_primeInterval.mp hp
    have hp2 : (2 : ℝ) < p := hu.trans_le hm.2.1
    exact ⟨hm.1.odd_of_ne_two (by exact_mod_cast (ne_of_gt hp2)), hm.2.1⟩
  have htel := odd_reciprocal_correction (primeInterval u v) u hu hpair
  have hlog : Real.log (reciprocalPrimeProduct u v) ≤
      (∑ p ∈ primeInterval u v, 1 / (p : ℝ)) +
      ∑ p ∈ primeInterval u v, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) := by
    unfold reciprocalPrimeProduct
    rw [Real.log_prod (fun p hp => (inv_pos.mpr (strict_factor_pos p
      (hu.trans_le (hpair p hp).2))).ne'), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    linarith [log_reciprocal_sieve_factor p (hu.trans_le (hpair p hp).2)]
  linarith
theorem prime_harmonic_interval (hpsi : IntegratedPsiBound)
    (u v : ℝ) (hu0 : 0 < u) (hlog : 400 ≤ Real.log u) (huv : u ≤ v) :
    (∑ p ∈ primeInterval u v, 1 / (p : ℝ)) ≤
      Real.log (Real.log v / Real.log u) + harmonicErrorBudget u v := by
  have hu2 : 2 < u := by linarith [Real.log_le_sub_one_of_pos hu0]
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogv : 0 < Real.log v := by linarith [Real.log_le_log hu0 huv]
  have h1 := prime_harmonic_le_mangoldt u v hu2
  have h2 := (abs_le.mp (mangoldt_harmonic_interval_tight hpsi u v hu0 hlog huv)).2
  have hbud : 0.01 * u ^ (-1 / 4 : ℝ) / Real.log u ≤ harmonicErrorBudget u v := by
    unfold harmonicErrorBudget
    have hnn1 : 0 ≤ u ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hu0.le _
    have hnn2 : 0 ≤ u ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hu0.le _
    have hnn3 : 0 ≤ (0.48 * v ^ (-1 / 4 : ℝ) + 0.36 * v ^ (-1 / 2 : ℝ)) / Real.log v := by
      have : 0 ≤ v ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hv0.le _
      have : 0 ≤ v ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hv0.le _
      positivity
    have hle : 0.01 * u ^ (-1 / 4 : ℝ) / Real.log u ≤
        (0.44 * u ^ (-1 / 4 : ℝ) + 0.36 * u ^ (-1 / 2 : ℝ)) / Real.log u :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  linarith
private theorem mertens_diff_term_bounds (q : Nat.Primes) :
    0 ≤ -(Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ)) ∧
    -(Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ)) ≤ 2 / (q.1 : ℝ) ^ 2 := by
  have hq2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.two_le
  have hq0 : (0 : ℝ) < (q.1 : ℝ) := by linarith
  have hq1 : (0 : ℝ) < (q.1 : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < 1 - 1 / (q.1 : ℝ) := by rw [sub_pos, div_lt_one hq0]; linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hinv : (1 - 1 / (q.1 : ℝ))⁻¹ = 1 + 1 / ((q.1 : ℝ) - 1) := by
      field_simp [hq0.ne', hq1.ne']; ring
    have hlog : -Real.log (1 - 1 / (q.1 : ℝ)) ≤ 1 / ((q.1 : ℝ) - 1) := by
      rw [← Real.log_inv, hinv]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((q.1 : ℝ) - 1) by positivity)
      linarith
    have hdiff : 1 / ((q.1 : ℝ) - 1) - 1 / (q.1 : ℝ) ≤ 2 / (q.1 : ℝ) ^ 2 := by
      rw [div_sub_div _ _ hq1.ne' hq0.ne', div_le_div_iff₀ (mul_pos hq1 hq0) (sq_pos_of_pos hq0)]
      nlinarith
    linarith
private theorem mertens_diff_summable :
    Summable (fun q : Nat.Primes => -(Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ))) := by
  have hsum_nat : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (2 : ℝ)
  have hsum_p : Summable (fun q : Nat.Primes => (2 : ℝ) / (q.1 : ℝ) ^ 2) :=
    hsum_nat.comp_injective Subtype.val_injective
  exact Summable.of_nonneg_of_le (fun q => (mertens_diff_term_bounds q).1)
    (fun q => (mertens_diff_term_bounds q).2) hsum_p
private theorem prime_recip_upper_from_grh (hpsi : IntegratedPsiBound) {x : ℝ}
    (hx : 0 < x) (hxlog : 409.4 ≤ Real.log x) :
    (∑ q ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' q : Nat.Primes, (Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ))) + 2 / 10 ^ 12 := by
  have hlogs := (abs_le.mp (UpperErrorMertens.logs_from_integratedPsi hpsi hx (by linarith))).1
  have hS_eq : (Finset.range ⌈x⌉₊).filter Nat.Prime = primesBelow x := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, mem_primesBelow, Nat.lt_ceil, and_comm]
  rw [hS_eq]
  let c : Nat.Primes → ℝ := fun q => -(Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ))
  let S' : Finset Nat.Primes :=
    (primesBelow x).attach.map
      ⟨fun q : {q // q ∈ primesBelow x} => (⟨q.1, (mem_primesBelow.mp q.2).1⟩ : Nat.Primes),
       fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.1) h)⟩
  have hsum_diff : (∑ q ∈ primesBelow x, (1 : ℝ) / (q : ℝ)) -
      (∑ q ∈ primesBelow x, Real.log ((q : ℝ) / ((q : ℝ) - 1))) = -∑ q ∈ S', c q := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    dsimp [S']
    rw [Finset.sum_map, ← Finset.sum_attach (primesBelow x)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (mem_primesBelow.mp q.2).1.two_le
    have hq0 : (0 : ℝ) < (q.1 : ℝ) := by linarith
    have hq1 : (0 : ℝ) < (q.1 : ℝ) - 1 := by linarith
    have heq : Real.log ((q.1 : ℝ) / ((q.1 : ℝ) - 1)) = -Real.log (1 - 1 / (q.1 : ℝ)) := by
      rw [← Real.log_inv]
      congr 1; field_simp [hq0.ne', hq1.ne']
    change 1 / (q.1 : ℝ) - Real.log ((q.1 : ℝ) / ((q.1 : ℝ) - 1)) =
      -(-(Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ)))
    linarith [heq]
  have htsum_neg : (∑' q : Nat.Primes, (Real.log (1 - 1 / (q.1 : ℝ)) + 1 / (q.1 : ℝ))) =
      -(∑' q : Nat.Primes, c q) := by
    rw [← tsum_neg]
    congr 1; ext q; dsimp [c]; ring
  have hcompl : (∑ q ∈ S', c q) + (∑' q : ↥((S' : Set Nat.Primes)ᶜ), c q.1) =
      ∑' q : Nat.Primes, c q :=
    mertens_diff_summable.sum_add_tsum_compl (s := S')
  have htail : (∑' q : ↥((S' : Set Nat.Primes)ᶜ), c q.1) ≤ 1 / 10 ^ 12 := by
    have hx_big : (10 : ℝ) ^ 30 ≤ x := by
      have h1 : (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100 := by norm_num
      have h2 : (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
      have h3 : (Real.exp 1) ^ 100 = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 100 ≤ x := by
        have := Real.exp_le_exp.mpr (show (100 : ℝ) ≤ Real.log x by linarith)
        rwa [Real.exp_log hx] at this
      linarith
    have hM_ge : (10 : ℝ) ^ 30 ≤ (⌈x⌉₊ : ℝ) := hx_big.trans (Nat.le_ceil x)
    have hM2 : 2 ≤ ⌈x⌉₊ := by exact_mod_cast (show (2 : ℝ) ≤ ⌈x⌉₊ by linarith)
    have hsum_sub : Summable (fun q : ↥((S' : Set Nat.Primes)ᶜ) => c q.1) :=
      mertens_diff_summable.subtype _
    refine hsum_sub.tsum_le_of_sum_le (fun F => ?_)
    have hmem_ge : ∀ q ∈ F, ⌈x⌉₊ ≤ q.1.1 := by
      intro q _
      by_contra hlt
      push Not at hlt
      have hqx : (q.1.1 : ℝ) < x := Nat.lt_ceil.mp hlt
      have hmem1 : q.1.1 ∈ primesBelow x := mem_primesBelow.mpr ⟨q.1.2, hqx⟩
      have hmem2 : q.1 ∈ S' := Finset.mem_map.mpr ⟨⟨q.1.1, hmem1⟩, Finset.mem_attach _ _, rfl⟩
      exact q.2 hmem2
    let vals : Finset ℕ := F.image (fun q => q.1.1)
    let top : ℕ := vals.sup id + 1
    have hF_le : ∑ q ∈ F, c q.1 ≤ ∑ n ∈ vals, (2 : ℝ) / (n : ℝ) ^ 2 := by
      have h1 : ∑ q ∈ F, c q.1 ≤ ∑ q ∈ F, (2 : ℝ) / (q.1.1 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun q _ => (mertens_diff_term_bounds q.1).2
      have h2 : ∑ q ∈ F, (2 : ℝ) / (q.1.1 : ℝ) ^ 2 = ∑ n ∈ vals, (2 : ℝ) / (n : ℝ) ^ 2 := by
        symm
        apply Finset.sum_image
        intro a _ b _ hab
        exact Subtype.ext (Subtype.ext hab)
      linarith
    have hsub : vals ⊆ (Finset.range top).image (fun j => ⌈x⌉₊ + j) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨q, hqF, rfl⟩
      have hge := hmem_ge q hqF
      have hle : q.1.1 ≤ vals.sup id := Finset.le_sup (f := id) hn
      refine Finset.mem_image.mpr ⟨q.1.1 - ⌈x⌉₊, Finset.mem_range.mpr (by dsimp [top]; omega), by omega⟩
    have hvals_le : ∑ n ∈ vals, (2 : ℝ) / (n : ℝ) ^ 2 ≤
        2 * ∑ j ∈ Finset.range top, (1 : ℝ) / ((⌈x⌉₊ : ℝ) + j) ^ 2 := by
      calc ∑ n ∈ vals, (2 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ n ∈ (Finset.range top).image (fun j => ⌈x⌉₊ + j), (2 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.range top, (2 : ℝ) / (((⌈x⌉₊ + j : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
        _ = 2 * ∑ j ∈ Finset.range top, (1 : ℝ) / ((⌈x⌉₊ : ℝ) + j) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have htel := UpperSupport.reciprocal_square_telescope ⌈x⌉₊ top hM2
    have hlast_nn : 0 ≤ 1 / ((⌈x⌉₊ : ℝ) + (top : ℝ) - 1) :=
      div_nonneg zero_le_one (by linarith [hM_ge, (Nat.cast_nonneg top : (0 : ℝ) ≤ top)])
    have hbound : 2 * (1 / ((⌈x⌉₊ : ℝ) - 1)) ≤ 1 / 10 ^ 12 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith [hF_le, hvals_le, htel, hlast_nn, hbound]
  linarith [hlogs, hsum_diff, htsum_neg, hcompl, htail]
theorem tail_prod (hpsi : IntegratedPsiBound) : TailPrimeProductEstimate := by
  intro p x hp hp23 hpx hxlog
  have hx0 : 0 < x := lt_trans (by exact_mod_cast hp.pos) hpx
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hprod_pos : 0 < reciprocalPrimeProduct (p : ℝ) x := reciprocalPrimeProduct_pos (p : ℝ) x hp2
  have hlog_prod := log_reciprocalPrimeProduct_le (v := x) hp2
  by_cases hsmall : (p : ℝ) ≤ Real.exp 10
  · have hcert := (Conjectures.Goldbach.MertensSmallRangeCert.2 (p : ℝ)
      (by exact_mod_cast hp.two_le) hsmall).1
    have hup := prime_recip_upper_from_grh hpsi hx0 hxlog
    have hceil_p : ⌈(p : ℝ)⌉₊ = p := Nat.ceil_natCast p
    rw [hceil_p] at hcert
    have hsplit : ((Finset.range ⌈x⌉₊).filter Nat.Prime) =
        ((Finset.range p).filter Nat.Prime) ∪ primeInterval (p : ℝ) x := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, mem_primeInterval, Nat.lt_ceil]
      constructor
      · rintro ⟨hqx, hqp⟩
        rcases lt_or_ge (q : ℝ) (p : ℝ) with hlt | hge
        · exact Or.inl ⟨by exact_mod_cast hlt, hqp⟩
        · exact Or.inr ⟨hqp, hge, hqx⟩
      · rintro (⟨hqp, hprime⟩ | ⟨hprime, _, hqx⟩)
        · exact ⟨lt_trans (by exact_mod_cast hqp) hpx, hprime⟩
        · exact ⟨hqx, hprime⟩
    have hdisj : Disjoint ((Finset.range p).filter Nat.Prime) (primeInterval (p : ℝ) x) := by
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      have hlt : q < p := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hge : (p : ℝ) ≤ (q : ℝ) := (mem_primeInterval.mp h2).2.1
      have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hlt
      linarith
    rw [hsplit, Finset.sum_union hdisj] at hup
    have hlog_div : Real.log (Real.log x / Real.log (p : ℝ)) = Real.log (Real.log x) - Real.log (Real.log (p : ℝ)) :=
      Real.log_div hlogx_pos.ne' hlogp_pos.ne'
    have hsum_le : (∑ q ∈ primeInterval (p : ℝ) x, (1 : ℝ) / (q : ℝ)) -
        Real.log (Real.log x / Real.log (p : ℝ)) ≤ 2.964e-6 / Real.log (p : ℝ) + 2 / 10 ^ 12 := by
      linarith [hcert, hup, hlog_div]
    have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
      have : Real.exp 1 ≤ (p : ℝ) := by
        have hp23R : (23 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp23
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have herr_le : 2.964e-6 / Real.log (p : ℝ) + 2 / 10 ^ 12 ≤ 0.0001 := by
      have h1 : 2.964e-6 / Real.log (p : ℝ) ≤ 2.964e-6 / 1 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogp_ge1
      linarith
    have hnn_p : 0 ≤ (0.44 * (p : ℝ) ^ (-1 / 4 : ℝ) + 0.36 * (p : ℝ) ^ (-1 / 2 : ℝ)) / Real.log (p : ℝ) := by
      have : 0 ≤ (p : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ (p : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      positivity
    apply UpperSupport.label_from_prime_product (p : ℝ) (primeLabelLeft x p) hp2
      (div_pos hlogx_pos hprod_pos)
    unfold primeLabelLeft
    rw [Real.log_div hlogp_pos.ne' (div_ne_zero hlogx_pos.ne' hprod_pos.ne'),
      Real.log_div hlogx_pos.ne' hprod_pos.ne']
    rw [hlog_div] at hsum_le
    linarith [hlog_prod, hsum_le, herr_le, hnn_p]
  · push Not at hsmall
    have hpi := TwinSections.BridgeAbel.prime_harmonic_pi_bound hpsi hsmall hpx hxlog
    have hsum_eq : (∑ q ∈ primeInterval (p : ℝ) x, (1 : ℝ) / (q : ℝ)) =
        ∑ q ∈ ((Finset.range ⌈x⌉₊).filter (fun n : ℕ => (p : ℝ) ≤ (n : ℝ))).filter Nat.Prime,
          (1 : ℝ) / (q : ℝ) := rfl
    rw [← hsum_eq] at hpi
    have hexp10 : (22000 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (22000 : ℝ) ≤ (2.71828 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hinv_p : 1 / ((p : ℝ) - 2) ≤ 0.0001 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    let J := primeLabelLeft x p
    have hJ_pos : 0 < J := div_pos hlogx_pos hprod_pos
    have hlog_J : Real.log (Real.log (p : ℝ) / J) ≤ 0.0121 := by
      dsimp [J, primeLabelLeft]
      rw [Real.log_div hlogp_pos.ne' (div_ne_zero hlogx_pos.ne' hprod_pos.ne'),
        Real.log_div hlogx_pos.ne' hprod_pos.ne']
      rw [Real.log_div hlogx_pos.ne' hlogp_pos.ne'] at hpi
      linarith [hlog_prod, hpi, hinv_p]
    have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hJ_pos hlogp_pos)
    rw [Real.log_div hJ_pos.ne' hlogp_pos.ne'] at hlog_sub
    rw [Real.log_div hlogp_pos.ne' hJ_pos.ne'] at hlog_J
    have h1 : 1 - J / Real.log (p : ℝ) ≤ 0.0121 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlogp_pos.le
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hlogp_pos.ne'] at h2
    have hmax : 0 ≤ max (UpperSupport.primeLabelLoss p) 0 := le_max_right _ _
    linarith
end
end ChenSections.UpperSupportProof
end

section
namespace TwinSections
open Real ChenSections ChenSections.UpperProduct ChenSections.UpperSupportProof
theorem largeDivisorProduct_two (x : ℝ) : largeDivisorProduct 2 x = 1 := by
  unfold largeDivisorProduct
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.filter_singleton]
  norm_num
theorem twin_product_bounds_of_absolute (x : ℝ) (hx : 0 < x) (ht : 400 ≤ Real.log x)
    (hMertens : |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤ 1/10^11) :
    (1-1/10^10) * Manuscript.singularSeries 2 / Real.log x ≤ sieveProduct 2 x ∧
      sieveProduct 2 x ≤ (1+1/10^10) * Manuscript.singularSeries 2 / Real.log x := by
  have htpos : 0 < Real.log x := by linarith
  have hs := sqrt_above_log x hx ht
  have hsq := Real.sq_sqrt hx.le
  have hbig : 10^14 * Real.log x ≤ x := by
    have h := mul_le_mul hs (show 1000 ≤ Real.sqrt x by linarith) (by norm_num)
      (Real.sqrt_nonneg x)
    nlinarith
  have hxr : 2 < x := by linarith
  let M := Real.exp Real.eulerMascheroniConstant * Real.log x * ∏ p ∈ primesBelow x, mertensFactor p
  have hmo : |M-1| ≤ 1/10^11 := hMertens
  have hcr := twinProduct_ratio x hxr
  have hcu : finiteTwinProduct x / infiniteTwinProduct ≤ 1+1/10^11 := by
    refine hcr.2.trans (add_le_add le_rfl ?_)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hml,hmu⟩ := abs_le.mp hmo
  have hMpos : 0 ≤ M := by linarith
  have hCpos : 0 ≤ finiteTwinProduct x / infiniteTwinProduct := by linarith [hcr.1]
  have hl : (1-1/10^11) * 1 ≤ M * (finiteTwinProduct x / infiniteTwinProduct) :=
    mul_le_mul (by linarith) hcr.1 (by norm_num) hMpos
  have hu : M * (finiteTwinProduct x / infiniteTwinProduct) ≤ (1+1/10^11)*(1+1/10^11) :=
    mul_le_mul (by linarith) hcu hCpos (by norm_num)
  have heq := ordinary_product_factorization 2 x two_ne_zero even_two hxr
  rw [largeDivisorProduct_two, mul_one] at heq
  change _ = M * (finiteTwinProduct x / infiniteTwinProduct) at heq
  rw [← heq] at hl hu
  have hU := Manuscript.singularSeries_pos 2
  constructor
  · exact (div_le_iff₀ htpos).2 ((le_div_iff₀ hU).1 (le_trans (by norm_num) hl))
  · exact (le_div_iff₀ htpos).2 ((div_le_iff₀ hU).1 (le_trans hu (by norm_num)))
theorem twin_product_from_integratedPsi (hpsi : IntegratedPsiBound) (x : ℝ)
    (hx : 0 < x) (ht : 400 ≤ log x) :
    (1-1/10^10)*Manuscript.singularSeries 2/log x ≤ sieveProduct 2 x ∧
      sieveProduct 2 x ≤ (1+1/10^10)*Manuscript.singularSeries 2/log x :=
  twin_product_bounds_of_absolute x hx ht
    (UpperErrorMertens.strict_product_from_integratedPsi hpsi hx ht)
end TwinSections
end

section
namespace ChenSections.UpperSupportProof
open MeasureTheory UpperBranchWeights UpperBranchProof
noncomputable section
def meanCoefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) (d : ℕ) : ℝ :=
  ∫ ω, retainedCoefficient (passes ω) upper ps d ∂μ
theorem measurable_coefficient {Ω : Type*} [MeasurableSpace Ω]
    (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (d : ℕ) :
    Measurable (fun ω => retainedCoefficient (passes ω) upper ps d) := by
  classical
  let : MeasurableSpace (List (List ℕ)) := ⊤
  let : DiscreteMeasurableSpace (List (List ℕ)) := ⟨fun _ => trivial⟩
  have hm (ps : List ℕ) (upper : Bool) (v : List ℕ) :
      Measurable (fun ω => retainedWords (passes ω) upper ps v) := by
    induction ps generalizing upper v with
    | nil => exact measurable_const
    | cons p ps ih =>
      have htake := ih (!upper) (p::v)
      have hmap : Measurable (fun ω => (retainedWords (passes ω) (!upper) ps (p::v)).map
          (List.cons p)) := (measurable_of_countable _).comp htake
      have hset : MeasurableSet {ω | (!upper || passes ω v p) = true} := by
        cases upper <;> simp [hpass]
      have hadd : Measurable (fun ω => if !upper || passes ω v p then
          (retainedWords (passes ω) (!upper) ps (p::v)).map (List.cons p) else []) :=
        hmap.ite hset measurable_const
      exact (measurable_of_countable (fun z : List (List ℕ) × List (List ℕ) => z.1 ++ z.2)).comp
        ((ih upper v).prodMk hadd)
  exact (measurable_of_countable (fun ws : List (List ℕ) =>
    match ws.find? (fun w => w.prod == d) with
    | none => (0:ℝ) | some w => (-1:ℝ)^w.length)).comp (hm ps upper [])
theorem integrable_coefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (d : ℕ) :
    Integrable (fun ω => retainedCoefficient (passes ω) upper ps d) μ :=
  (integrable_const (1:ℝ)).mono' (measurable_coefficient passes hpass upper ps d).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω : Ω => by
      simpa [Real.norm_eq_abs] using retainedCoefficient_abs_le (passes ω) upper ps d))
theorem meanCoefficient_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) (d : ℕ) :
    |meanCoefficient μ passes upper ps d| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=1)
    (f:=fun ω => retainedCoefficient (passes ω) upper ps d)
    (Filter.Eventually.of_forall (fun ω : Ω => by
      simpa [Real.norm_eq_abs] using retainedCoefficient_abs_le (passes ω) upper ps d))
  simpa [meanCoefficient,Real.norm_eq_abs] using h
def meanDivisorRow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) : DivisorRow :=
  ⟨(possibleModuli ps).filter (fun d => meanCoefficient μ passes upper ps d ≠ 0),
    meanCoefficient μ passes upper ps⟩
theorem meanDivisorRow_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) :
    (meanDivisorRow μ passes upper ps).bounded :=
  fun d _ => meanCoefficient_abs_le μ passes upper ps d
theorem meanDivisorRow_value {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (n : ℕ) :
    (meanDivisorRow μ passes upper ps).value n =
      ∫ ω, (∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient (passes ω) upper ps d else 0) ∂μ := by
  classical
  rw [integral_finsetSum]
  · unfold DivisorRow.value divisorWeight meanDivisorRow
    simp only
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ n
    · simp only [hd,ite_true]
      change (if meanCoefficient μ passes upper ps d ≠ 0 then meanCoefficient μ passes upper ps d else 0)
        = meanCoefficient μ passes upper ps d
      split <;> simp_all
    · simp [hd]
  · intro d hd
    by_cases h : d ∣ n
    · simpa [h] using integrable_coefficient μ passes hpass upper ps d
    · simp [h]
theorem meanDivisorRow_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps,p.Prime) (n : ℕ) :
    (meanDivisorRow μ passes false ps).value n ≤ (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ∧
      (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ≤ (meanDivisorRow μ passes true ps).value n := by
  classical
  rw [meanDivisorRow_value μ passes hpass false ps n,meanDivisorRow_value μ passes hpass true ps n]
  have hi (upper : Bool) : Integrable (fun ω =>
      ∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient (passes ω) upper ps d else 0) μ := by
    apply integrable_finsetSum
    intro d _
    by_cases h : d ∣ n
    · simpa [h] using integrable_coefficient μ passes hpass upper ps d
    · simp [h]
  have hlo := integral_mono (hi false) (integrable_const (if ∀ p ∈ ps, ¬p ∣ n then (1:ℝ) else 0))
    (fun ω => (pointwise_divisor_sandwich (passes ω) ps hps hp n).1)
  have hup := integral_mono (integrable_const (if ∀ p ∈ ps, ¬p ∣ n then (1:ℝ) else 0)) (hi true)
    (fun ω => (pointwise_divisor_sandwich (passes ω) ps hps hp n).2)
  simpa using And.intro hlo hup
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
private theorem tested_prefix (upper : Bool) (level : ℝ) (xs : List ℝ)
    (hpass : UpperSupport.passesPrefixTests upper level xs) (j : ℕ)
    (hj : j < xs.length) (ht : (j+1)%2 = (if upper then 1 else 0)) :
    (xs.reverse.take (j+1)).sum + 2*xs.reverse[j]'(by simpa) < level := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
    · have hjr : j < xs.reverse.length := by simpa using hj'
      simpa only [List.reverse_cons,List.take_append_of_le_length (Nat.succ_le_iff.mpr hjr),
        List.getElem_append_left hjr] using ih hpass.1 j hj' ht
    · subst j
      have h := hpass.2 ht
      simpa [List.reverse_cons,List.getElem_append_right,add_comm] using h
private theorem prefixTest_eq (n : ℕ) (v : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    UpperMassProof.prefixTest v j = ((List.ofFn v).take (j.val+1)).sum + 2*v j := by
  rw [UpperMassProof.prefixTest,List.sum_take_ofFn]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_Iic,Finset.mem_filter,Finset.mem_univ,true_and,Nat.lt_succ_iff]
  rfl
theorem actual_firstRejection (n : ℕ) (primes : Fin (n+1) → ℕ)
    (label : ℕ → ℝ) (level : ℝ) (upper : Bool) (ps t : List ℕ)
    (hw : (List.ofFn primes,t) ∈ firstRejectedWords (labelPasses label level) upper ps []) :
    (fun j => label (primes j)) ∈ UpperMassProof.firstRejection n level ∧
      (n+1)%2 = (if upper then 1 else 0) := by
  obtain ⟨earlier,p,he,hpass,hpar,hfail⟩ := firstRejected_test label level upper ps _ t hw
  have hlen : earlier.length = n := by
    have h := congrArg List.length he
    simp at h
    omega
  have hvals : List.ofFn (fun j => label (primes j)) = earlier.map label ++ [label p] := by
    simpa [← Function.comp_def] using congrArg (List.map label) he
  have hlast : label (primes (Fin.last n)) = label p := by
    calc
      _ = (List.ofFn (fun j => label (primes j)))[n]'(by simp only [List.length_ofFn]; omega) :=
        by simp only [List.getElem_ofFn]; rfl
      _ = (earlier.map label ++ [label p])[n]'(by simp [hlen]) := by simp only [hvals]
      _ = _ := by simp [List.getElem_append_right,hlen]
  refine ⟨⟨?_,?_⟩,by simpa [hlen] using hpar⟩
  · change level ≤ UpperMassProof.prefixTest _ _
    rw [prefixTest_eq,hlast,hvals]
    rw [List.take_of_length_le (by simp [hlen])]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    linarith
  · simp only [Set.mem_iInter]
    intro j
    split
    next h =>
      simp only [Set.mem_setOf_eq]
      rw [prefixTest_eq,hvals]
      have hj : j.val < earlier.length := by simpa [hlen,Fin.lt_def] using h.1
      have hlen' : j.val < (earlier.map label).length := by simpa using hj
      have htest : (j.val+1)%2 = (if upper then 1 else 0) := by
        rw [← hpar,hlen]
        omega
      have ht := tested_prefix upper level (earlier.reverse.map label) hpass j
        (by simpa) htest
      simp only [List.map_reverse,List.reverse_reverse] at ht
      rw [List.take_append_of_le_length (Nat.succ_le_iff.mpr hlen')]
      have hv : label (primes j) = (earlier.map label)[j.val] := by
        calc
          _ = (List.ofFn (fun k => label (primes k)))[j.val]'(by simpa only [List.length_ofFn] using j.isLt) :=
            by simp only [List.getElem_ofFn]
          _ = (earlier.map label ++ [label p])[j.val]'(by simp only [List.length_append,List.length_map,List.length_singleton,hlen]; exact j.isLt) := by simp only [hvals]
          _ = _ := List.getElem_append_left hlen'
      rwa [hv]
    next => exact Set.mem_univ _
end
end ChenSections.UpperSupportProof
end

section
namespace OAI
namespace Ostmann
open Matrix
open scoped BigOperators
noncomputable def sievePhaseMatrix {ι : Type*} (x : ι → ℝ) (M : ℕ) (J : ℝ) :
    Matrix ι (Fin M) ℂ :=
  Matrix.of (fun s n => sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s))
 theorem sievePhaseMatrix_adjoint {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (M : ℕ) (J : ℝ) (b : ι → ℂ) (n : Fin M) :
    ((sievePhaseMatrix x M J)ᴴ *ᵥ b) n =
      star (∑ s, star (b s) * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)) := by
  simp only [mulVec, dotProduct, conjTranspose_apply, sievePhaseMatrix, Matrix.of_apply,
    star_sum, star_mul, star_star]
 theorem separated_additive_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ)
    (M : ℕ) (J : ℝ) (c : Fin M → ℂ) :
    (∑ s, ‖∑ n, c n * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)‖ ^ 2) ≤
      ((M : ℝ) + 1 / δ) * ∑ n, ‖c n‖ ^ 2 := by
  have hdual (b : ι → ℂ) :
      (∑ n, ‖((sievePhaseMatrix x M J)ᴴ *ᵥ b) n‖ ^ 2) ≤
        ((M : ℝ) + 1 / δ) * ∑ s, ‖b s‖ ^ 2 := by
    simp only [sievePhaseMatrix_adjoint, norm_star]
    have hb := sieve_dual_energy_bound x δ hδ hx (fun s => star (b s)) M J
    rw [← Fin.sum_univ_eq_sum_range] at hb
    simpa only [norm_star] using hb
  have hK : 0 ≤ (M : ℝ) + 1 / δ := by positivity
  have h := finite_matrix_duality (sievePhaseMatrix x M J) ((M : ℝ) + 1 / δ) hK hdual c
  simpa only [mulVec, dotProduct, sievePhaseMatrix, Matrix.of_apply, mul_comm] using h
end Ostmann
end OAI
end

section
open Finset MeasureTheory Set
namespace Chen.LinearSieve
theorem continuous_mass_partial_identity (N : ℕ) :
    oddContinuousMass N + 2 * lowerContinuousPartial N 2 = 2 := by
  induction N with
  | zero => simp [oddContinuousMass_zero, lowerContinuousPartial]
  | succ N ih =>
    rw [oddContinuousMass_succ, lowerContinuousPartial_succ]
    linarith [evenContinuousMass_balance N]
theorem lowerContinuousPartial_le_one (N : ℕ) (s : ℝ) (hs : 2 ≤ s) :
    lowerContinuousPartial N s ≤ 1 := by
  have h2 : lowerContinuousPartial N 2 ≤ 1 := by
    linarith [continuous_mass_partial_identity N, oddContinuousMass_nonneg N]
  apply le_trans _ h2
  apply sum_le_sum
  intro k _
  exact antitoneOn_rosserContinuousTerm (2 * k + 2) (by norm_num) (by change 0 < s; linarith) hs
theorem summable_even_rosserContinuousTerm (s : ℝ) (hs : 2 ≤ s) :
    Summable (fun N => rosserContinuousTerm (2 * N + 2) s) := by
  apply summable_of_sum_range_le (c := 1)
    (fun N => rosserContinuousTerm_nonneg _ s (by linarith))
  intro N
  exact lowerContinuousPartial_le_one N s hs
theorem oddContinuousTerm_pointwise_bound (N : ℕ) (s : ℝ) (hs : 1 < s) :
    (min s 2 - 1) * rosserContinuousTerm (2 * N + 1) s ≤
      2 * rosserContinuousTerm (2 * N + 2) 2 := by
  let a : ℝ := min s 2
  have ha : 1 < a := lt_min hs (by norm_num)
  have ha2 : a ≤ 2 := min_le_right _ _
  have has : a ≤ s := min_le_left _ _
  have hB : a ≤ (2 * N : ℕ) + 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  have hh : ContinuousOn (rosserContinuousTerm (2 * N + 1))
      (Icc (1 : ℝ) ((2 * N : ℕ) + 3)) :=
    (continuousOn_rosserContinuousTerm _).mono (fun t ht => by change 0 < t; linarith [ht.1])
  have hia : IntervalIntegrable (rosserContinuousTerm (2 * N + 1)) volume 1 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.le]
    exact hh.mono (Icc_subset_Icc le_rfl hB)
  have hiB : IntervalIntegrable (rosserContinuousTerm (2 * N + 1)) volume 1 ((2 * N : ℕ) + 3) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ha.le.trans hB)]
    exact hh
  rw [evenContinuousTerm_two_eq_integral]
  calc
    _ = ∫ _ in (1 : ℝ)..a, rosserContinuousTerm (2 * N + 1) s := by simp [a]
    _ ≤ ∫ t in (1 : ℝ)..a, rosserContinuousTerm (2 * N + 1) t := by
      apply intervalIntegral.integral_mono_on ha.le intervalIntegrable_const hia
      intro t ht
      exact antitoneOn_rosserContinuousTerm _ (by change 0 < t; linarith [ht.1])
        (by change 0 < s; linarith) (ht.2.trans has)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval le_rfl ha.le hB _ hiB
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro t ht
      exact rosserContinuousTerm_nonneg _ t (by linarith [ht.1])
theorem upperContinuousPartial_le (N : ℕ) (s : ℝ) (hs : 1 < s) :
    upperContinuousPartial N s ≤ 2 / (min s 2 - 1) := by
  have hsum : (min s 2 - 1) * upperContinuousPartial N s ≤
      2 * lowerContinuousPartial (N + 1) 2 := by
    unfold upperContinuousPartial lowerContinuousPartial
    rw [mul_sum, mul_sum]
    exact sum_le_sum (fun k _ => oddContinuousTerm_pointwise_bound k s hs)
  apply (le_div_iff₀ (sub_pos.mpr (lt_min hs (by norm_num)))).mpr
  rw [mul_comm]
  linarith [lowerContinuousPartial_le_one (N + 1) 2 le_rfl]
theorem summable_odd_rosserContinuousTerm (s : ℝ) (hs : 1 < s) :
    Summable (fun N => rosserContinuousTerm (2 * N + 1) s) := by
  apply summable_of_sum_range_le (c := 2 / (min s 2 - 1))
    (fun N => rosserContinuousTerm_nonneg _ s (by linarith))
  intro N
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    exact div_nonneg (by norm_num) (sub_pos.mpr (lt_min hs (by norm_num))).le
  | succ N => exact upperContinuousPartial_le N s hs
theorem tsum_even_rosserContinuousTerm_le_one (s : ℝ) (hs : 2 ≤ s) :
    (∑' N, rosserContinuousTerm (2 * N + 2) s) ≤ 1 :=
  (summable_even_rosserContinuousTerm s hs).tsum_le_of_sum_range_le
    (fun N => lowerContinuousPartial_le_one N s hs)
theorem tsum_odd_rosserContinuousTerm_le (s : ℝ) (hs : 1 < s) :
    (∑' N, rosserContinuousTerm (2 * N + 1) s) ≤ 2 / (min s 2 - 1) := by
  apply (summable_odd_rosserContinuousTerm s hs).tsum_le_of_sum_range_le
  intro N
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    exact div_nonneg (by norm_num) (sub_pos.mpr (lt_min hs (by norm_num))).le
  | succ N => exact upperContinuousPartial_le N s hs
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchPrimeSums
open Real Set Finset
open ChenSections.UpperSupportProof ChenSections.UpperBranchHarmonic
theorem scaled_harmonic (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ primeInterval (exp (a*L)) (exp (b*L)), 1/(p:ℝ)) ≤ log (b/a) + 1/L^2 := by
  have hLpos : 0 < L := by linarith
  have haL : 0.089*L ≤ a*L := mul_le_mul_of_nonneg_right ha hLpos.le
  have hbL : 0.089*L ≤ b*L := mul_le_mul_of_nonneg_right (ha.trans hab) hLpos.le
  have h := prime_harmonic_interval hpsi (exp (a*L)) (exp (b*L))
    (exp_pos _) (by rw [log_exp]; linarith) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hLpos.le))
  rw [log_exp,log_exp, mul_div_mul_right _ _ hLpos.ne'] at h
  apply h.trans
  apply add_le_add le_rfl
  have hdec := UpperDecay.power_exp_bound 1 (c:=0.089/6)
    (by norm_num : (0:ℝ)<4600) hL (by norm_num)
  have hstart : exp (-(0.089/6)*4600) ≤ (2:ℝ)^(-20:ℤ) := by
    calc
      _ ≤ exp (-((20:ℕ)*log 2)) := by apply exp_le_exp.mpr; norm_num; linarith [log_two_lt_d9]
      _ = _ := by rw [exp_neg,exp_nat_mul,exp_log (by norm_num)]; norm_num
  simp only [pow_one] at hdec
  have hsmall : L*exp (-(0.089/6)*L) ≤ 0.005 := by
    exact hdec.trans ((mul_le_mul_of_nonneg_left hstart (by norm_num : (0:ℝ)≤4600)).trans (by norm_num))
  have hpow {c k : ℝ} (hc : 0.089*L ≤ c*L) (hk : k ≤ -(1/6:ℝ)) :
      exp (c*L)^k ≤ exp (-(0.089/6)*L) := by
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    apply exp_le_exp.mpr
    have hc0 : 0 ≤ c*L := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hk hc0,hc]
  unfold harmonicErrorBudget
  rw [log_exp,log_exp]
  have ha0 : 0 < a*L := by linarith
  have hb0 : 0 < b*L := by linarith
  have hbase : 0 < 0.089*L := by positivity
  calc
    _ ≤ (0.44*exp (-(0.089/6)*L)+0.36*exp (-(0.089/6)*L))/(0.089*L) +
          (0.48*exp (-(0.089/6)*L)+0.36*exp (-(0.089/6)*L))/(0.089*L) := by
      apply add_le_add
      · apply div_le_div₀ (by positivity) _ hbase haL
        exact add_le_add (mul_le_mul_of_nonneg_left (hpow haL (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpow haL (by norm_num)) (by norm_num))
      · apply div_le_div₀ (by positivity) _ hbase hbL
        exact add_le_add (mul_le_mul_of_nonneg_left (hpow hbL (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpow hbL (by norm_num)) (by norm_num))
    _ ≤ _ := by
      rw [←add_div,div_le_div_iff₀ hbase (sq_pos_of_pos hLpos)]
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hLpos.le,hLpos.le]
private theorem location {L a b : ℝ} {p : ℕ} (hL : 0 < L)
    (hp : p ∈ primeInterval (exp (a*L)) (exp (b*L))) :
    log p/L ∈ Icc a b := by
  obtain ⟨hprime,ha,hb⟩ := mem_primeInterval.mp hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
  exact ⟨(le_div_iff₀ hL).mpr (exp_le_exp.mp (by simpa only [exp_log hp0] using ha)),
    (div_le_iff₀ hL).mpr (exp_lt_exp.mp (by simpa only [exp_log hp0] using hb)).le⟩
theorem monotone_prime_sum (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hinc : MonotoneOn w (Icc a b)) (hw0 : 0 ≤ w a) :
    (∑ p ∈ primeInterval (exp (a*L)) (exp (b*L)), w (log p/L)/(p:ℝ)) ≤
      (∫ t in a..b, w t/t) + w b/L^2 := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have h := monotone_atomic_sum (primeInterval (exp (a*L)) (exp (b*L)))
    (fun p => log p/L) (fun p => 1/(p:ℝ)) w (fun t => 1/t) hab
    (by positivity : 0 ≤ 1/L^2) (fun _ hp => location hL0 hp) (fun _ _ => by positivity)
    hw hinc hw0 (continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1]))
    (fun t ht => one_div_nonneg.mpr (ha0.le.trans ht.1))
  have ht (x : ℝ) (hx : x ∈ Icc a b) :
      (∑ p ∈ (primeInterval (exp (a*L)) (exp (b*L))).filter (fun (p:ℕ) => x ≤ log (p:ℝ)/L),
         1/(p:ℝ)) ≤ (∫ t in x..b, 1/t) + 1/L^2 := by
    rw [integral_one_div_of_pos (ha0.trans_le hx.1) (ha0.trans_le hab)]
    apply le_trans _ (scaled_harmonic hpsi hL (ha.trans hx.1) hx.2)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpx⟩ := mem_filter.mp hp
      obtain ⟨hprime,_,hb⟩ := mem_primeInterval.mp hp
      have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
      refine mem_primeInterval.mpr ⟨hprime,?_,hb⟩
      simpa only [exp_log hp0] using exp_le_exp.mpr ((le_div_iff₀ hL0).mp hpx)
    · intros; positivity
  simpa only [div_eq_mul_inv,one_mul,mul_comm (L^2)⁻¹] using h ht
theorem antitone_prime_sum (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hdec : AntitoneOn w (Icc a b)) (hw0 : 0 ≤ w b) :
    (∑ p ∈ primeInterval (exp (a*L)) (exp (b*L)), w (log p/L)/(p:ℝ)) ≤
      (∫ t in a..b, w t/t) + w a/L^2 := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have h := antitone_atomic_sum (primeInterval (exp (a*L)) (exp (b*L)))
    (fun p => log p/L) (fun p => 1/(p:ℝ)) w (fun t => 1/t) hab
    (by positivity : 0 ≤ 1/L^2) (fun _ hp => location hL0 hp) (fun _ _ => by positivity)
    hw hdec hw0 (continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1]))
    (fun t ht => one_div_nonneg.mpr (ha0.le.trans ht.1))
  have ht (x : ℝ) (hx : x ∈ Icc a b) :
      (∑ p ∈ (primeInterval (exp (a*L)) (exp (b*L))).filter (fun (p:ℕ) => log (p:ℝ)/L ≤ x),
        1/(p:ℝ)) ≤ (∫ t in a..x, 1/t) + 1/L^2 := by
    rw [integral_one_div_of_pos ha0 (ha0.trans_le hx.1)]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hx0 : 0 < x := ha0.trans_le hx.1
    have hx' : x < x*exp ε := by nlinarith only [mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hε) hx0]
    have hh := scaled_harmonic hpsi hL ha (hx.1.trans hx'.le)
    rw [show x*exp ε/a = (x/a)*exp ε by ring,
      log_mul (div_pos hx0 ha0).ne' (exp_pos _).ne',log_exp] at hh
    apply le_trans _ (hh.trans_eq (by ring))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpx⟩ := mem_filter.mp hp
      obtain ⟨hprime,ha',_⟩ := mem_primeInterval.mp hp
      have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
      refine mem_primeInterval.mpr ⟨hprime,ha',?_⟩
      simpa only [exp_log hp0] using
        (exp_lt_exp.mpr (((div_le_iff₀ hL0).mp hpx).trans_lt (mul_lt_mul_of_pos_right hx' hL0)))
    · intros; positivity
  simpa only [div_eq_mul_inv,one_mul,mul_comm (L^2)⁻¹] using h ht
end ChenSections.UpperBranchPrimeSums
end

section
namespace ChenSections.UpperSupportProof
open MeasureTheory UpperBranchWeights
noncomputable section
theorem word_totient_density (w : List ℕ) (hw : w.Nodup) (hp : ∀ p ∈ w,p.Prime) :
    (w.map primeDensity).prod = 1/(w.prod.totient:ℝ) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hn,hw⟩ := List.nodup_cons.mp hw
    have htail := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hpp := hp p (by simp)
    have hcop := hpp.coprime_iff_not_dvd.mpr (fun hd => hn (prime_dvd_list_product p hpp w htail hd))
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih hw htail,Nat.totient_mul hcop,
      Nat.cast_mul,Nat.totient_prime hpp,Nat.cast_sub hpp.one_le,Nat.cast_one]
    simp [primeDensity,one_div,mul_comm]
theorem coefficient_totient_sum (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps,p.Prime) :
    (∑ d ∈ possibleModuli ps, retainedCoefficient passes upper ps d /(d.totient:ℝ)) =
      if upper then (UpperMass.rosserMass primeDensity passes ps []).1
      else (UpperMass.rosserMass primeDensity passes ps []).2 := by
  rw [← mass_from_actual_coefficients primeDensity passes upper ps hps hp]
  simp only [div_eq_mul_inv]
  rw [sum_on_possibleModuli passes upper ps hps hp]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hsub := retained_sublist passes upper ps [] w hw
  rw [word_totient_density w (hps.sublist hsub) (fun p hh => hp p (hsub.subset hh)),one_div]
theorem meanDivisorRow_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps,p.Prime) :
    (meanDivisorRow μ passes upper ps).mass =
      ∫ ω, if upper then (UpperMass.rosserMass primeDensity (passes ω) ps []).1
        else (UpperMass.rosserMass primeDensity (passes ω) ps []).2 ∂μ := by
  classical
  simp_rw [← coefficient_totient_sum _ upper ps hps hp]
  rw [integral_finsetSum]
  · unfold DivisorRow.mass meanDivisorRow
    simp only
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    simp only [div_eq_mul_inv,integral_mul_const]
    change (if meanCoefficient μ passes upper ps d ≠ 0 then _ else 0) =
      meanCoefficient μ passes upper ps d * (d.totient:ℝ)⁻¹
    split <;> simp_all
  · intro d _
    exact (integrable_coefficient μ passes hpass upper ps d).div_const _
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperSupportProof
noncomputable section
def primeIndex (x : ℝ) (p : ℕ) (hp : p ∈ primeInterval 23 x) : Fin (sortedPrimes x).length :=
  ⟨(primeAt_all x p hp).choose,(primeAt_all x p hp).choose_spec.1⟩
@[simp] theorem primeAt_index (x : ℝ) (p : ℕ) (hp : p ∈ primeInterval 23 x) :
    primeAt x (primeIndex x p hp) = p := (primeAt_all x p hp).choose_spec.2
def sampleLabel (x : ℝ) (sample : Fin (sortedPrimes x).length → ℝ) (p : ℕ) : ℝ :=
  if h : p ∈ primeInterval 23 x then sample (primeIndex x p h) else 0
def wordTuple (x : ℝ) (m : ℕ) (w : List ℕ) (hlen : w.length = m)
    (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) : Fin m → Fin (sortedPrimes x).length :=
  fun k => primeIndex x (w[k.val]'(hlen ▸ k.isLt)) (hp _ (List.getElem_mem _))
theorem wordTuple_decodes (x : ℝ) (m : ℕ) (w : List ℕ) (hlen : w.length = m)
    (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) :
    List.ofFn (fun k => primeAt x (wordTuple x m w hlen hp k)) = w := by
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.getElem_ofFn,wordTuple,primeAt_index]
theorem wordTuple_strict (x : ℝ) (m : ℕ) (w : List ℕ) (hlen : w.length = m)
    (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) (hs : w.Pairwise (· > ·)) :
    StrictMono (wordTuple x m w hlen hp) := by
  intro i j hij
  have hgt : w[j.val]'(hlen ▸ j.isLt) < w[i.val]'(hlen ▸ i.isLt) :=
    List.pairwise_iff_getElem.mp hs _ _ _ _ hij
  by_contra! h
  rcases lt_or_eq_of_le h with hlt | he
  · have hh := primeAt_descends x _ _ (wordTuple x m w hlen hp i).isLt hlt
    simp only [wordTuple,primeAt_index] at hh
    omega
  · have hh := congrArg (fun u : Fin (sortedPrimes x).length => primeAt x u.val) he
    simp only [wordTuple,primeAt_index] at hh
    omega
theorem firstRejected_sublist (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps w t : List ℕ) (hw : (w,t) ∈ firstRejectedWords passes upper ps []) : w.Sublist ps := by
  obtain ⟨front,earlier,p,rfl,rfl,hs⟩ := firstRejected_prefix passes upper ps [] w t hw
  exact hs.append ((List.nil_sublist t).cons_cons p)
theorem sample_projects (x : ℝ) (sample : Fin (sortedPrimes x).length → ℝ) (m : ℕ)
    (w : List ℕ) (hlen : w.length = m) (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) (k : Fin m) :
    sampleLabel x sample (primeAt x (wordTuple x m w hlen hp k)) =
      sample (wordTuple x m w hlen hp k) := by
  simp only [wordTuple,primeAt_index,sampleLabel,dite_eq_left (hp _ (List.getElem_mem _))]
theorem actual_rejected_contribution (x : ℝ) (sample : Fin (sortedPrimes x).length → ℝ)
    (s : ℝ) (upper : Bool) (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) (n : ℕ) (w t : List ℕ)
    (hw : (w,t) ∈ firstRejectedWords (labelPasses (sampleLabel x sample) s) upper ps [])
    (hlen : w.length = n+1) :
    let a := wordTuple x (n+1) w hlen (fun p h => hp p ((firstRejected_sublist _ _ _ _ _ hw).subset h))
    StrictMono a ∧ (n+1)%2 = (if upper then 1 else 0) ∧
    (fun k => sample (a k)) ∈ UpperMassProof.firstRejection n s ∧
    firstRejectedMass primeDensity (w,t) / UpperMass.sieveProduct primeDensity ps ≤
      UpperMassProof.prefixCoefficient (indexedDensity x) (fun k => (a k).val) := by
  dsimp only
  have hsub := firstRejected_sublist _ _ _ _ _ hw
  have hpw : ∀ p ∈ w, p ∈ primeInterval 23 x := fun p h => hp p (hsub.subset h)
  let a := wordTuple x (n+1) w hlen hpw
  have hdec := wordTuple_decodes x (n+1) w hlen hpw
  have hfirst := actual_firstRejection n (fun k => primeAt x (a k))
    (sampleLabel x sample) s upper ps t (by simpa only [a,hdec] using hw)
  have hproj (k) := sample_projects x sample (n+1) w hlen hpw k
  have hev : (fun k => sample (a k)) ∈ UpperMassProof.firstRejection n s := by
    simpa only [a,hproj] using hfirst.1
  refine ⟨wordTuple_strict x _ w hlen hpw (hps.sublist hsub),hfirst.2,hev,?_⟩
  obtain ⟨earlier,p,i,he,hi,hip,hbound⟩ := firstRejectedWeight_le x _ upper ps w t hps hp hw
  have hlen' : earlier.length = n := by rw [he] at hlen; simpa using hlen
  have helast : primeAt x (a (Fin.last n)) = p := by
    unfold a wordTuple
    simp only [primeAt_index,Fin.val_last]
    simp only [he,←hlen']
    simp [List.getElem_append_right]
  have hii : (a (Fin.last n)).val = i := by
    rcases lt_trichotomy (a (Fin.last n)).val i with h | h | h
    · have hh := primeAt_descends x _ _ hi h
      rw [hip,helast] at hh
      exact (lt_irrefl _ hh).elim
    · exact h
    · have hh := primeAt_descends x _ _ (a (Fin.last n)).isLt h
      rw [hip,helast] at hh
      exact (lt_irrefl _ hh).elim
  have hprod : (w.map primeDensity).prod = ∏ k, indexedDensity x (a k) := by
    rw [← hdec,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [hprod,← hii] at hbound
  exact hbound.trans_eq (by
    rw [Fin.prod_univ_castSucc,UpperMassProof.prefixCoefficient]
    ring)
end
end ChenSections.UpperSupportProof
end

section
namespace OAI
namespace Ostmann
open scoped BigOperators
abbrev ReducedFractionIndex (Q : ℕ) :=
  Σ q : {q : ℕ // q ∈ Finset.Icc 1 Q}, {h : ℕ // h ∈ reducedNumerators q.val}
noncomputable def reducedFractionPoint (Q : ℕ) (s : ReducedFractionIndex Q) : ℝ :=
  (s.2.val : ℝ) / s.1.val
 theorem reducedFractionPoint_separated (Q : ℕ) :
    CircleSeparated (reducedFractionPoint Q) (1 / (Q : ℝ) ^ 2) := by
  intro s t hst m
  rcases s with ⟨⟨q, hq⟩, ⟨h, hh⟩⟩
  rcases t with ⟨⟨r, hr⟩, ⟨k, hk⟩⟩
  simp only [Finset.mem_Icc] at hq hr
  simp only [reducedNumerators, Finset.mem_filter, Finset.mem_range] at hh hk
  have hne : (q, h) ≠ (r, k) := by
    intro he
    have hqr := congrArg Prod.fst he
    have hhk := congrArg Prod.snd he
    dsimp at hqr hhk
    subst r
    subst k
    exact hst rfl
  exact reduced_fraction_circle_separation Q q r h k (by omega) (by omega)
    hq.2 hr.2 hh.1 hk.1 hh.2 hk.2 hne m
 theorem sieveAdditivePhase_eq_half (q h : ℕ) (J : ℤ) (n : ℕ) :
    sieveAdditivePhase q h (J + (n : ℤ)) =
      sieveHalfPhase (2 * ((J : ℝ) + (n : ℝ)) * ((h : ℝ) / q)) := by
  unfold sieveAdditivePhase sieveHalfPhase
  congr 1
  push_cast
  ring
 theorem reducedFraction_sum (Q : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ s : ReducedFractionIndex Q, f s.1.val s.2.val) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q, f q h := by
  rw [Fintype.sum_sigma]
  change (∑ q : Finset.Icc 1 Q, ∑ h : reducedNumerators q.val, f q.val h.val) = _
  simp_rw [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (Finset.Icc 1 Q)
    (fun q : ℕ => ∑ h ∈ reducedNumerators q, f q h)
 theorem publishedAdditiveLargeSieve : PublishedAdditiveLargeSieve := by
  classical
  intro M Q _hM hQ J c
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hδ : 0 < 1 / (Q : ℝ) ^ 2 := by positivity
  have h := separated_additive_sieve (reducedFractionPoint Q) (1 / (Q : ℝ) ^ 2)
    hδ (reducedFractionPoint_separated Q) M (J : ℝ) c
  have hconst : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by field_simp
  rw [hconst] at h
  change (∑ s : ReducedFractionIndex Q,
    ‖∑ n, c n * sieveHalfPhase (2 * ((J : ℝ) + (n.val : ℝ)) *
      ((s.2.val : ℝ) / s.1.val))‖ ^ 2) ≤ _ at h
  rw [reducedFraction_sum Q (fun q h =>
    ‖∑ n, c n * sieveHalfPhase (2 * ((J : ℝ) + (n.val : ℝ)) *
      ((h : ℝ) / q))‖ ^ 2)] at h
  simpa only [additiveSieveSum, sieveAdditivePhase_eq_half] using h
end Ostmann
end OAI
end

section
open Finset Set Filter
namespace Chen.LinearSieve
noncomputable def upperContinuousError (s : ℝ) : ℝ :=
  ∑' N, rosserContinuousTerm (2 * N + 1) s
noncomputable def lowerContinuousError (s : ℝ) : ℝ :=
  ∑' N, rosserContinuousTerm (2 * N + 2) s
theorem upperContinuousError_bounds (s : ℝ) (hs : 1 < s) :
    0 ≤ upperContinuousError s ∧ upperContinuousError s ≤ 2 / (min s 2 - 1) :=
  ⟨tsum_nonneg (fun N => rosserContinuousTerm_nonneg _ s (by linarith)),
    tsum_odd_rosserContinuousTerm_le s hs⟩
theorem lowerContinuousError_bounds (s : ℝ) (hs : 2 ≤ s) :
    0 ≤ lowerContinuousError s ∧ lowerContinuousError s ≤ 1 :=
  ⟨tsum_nonneg (fun N => rosserContinuousTerm_nonneg _ s (by linarith)),
    tsum_even_rosserContinuousTerm_le_one s hs⟩
theorem norm_rosserContinuousTerm_le (n : ℕ) (a s : ℝ) (ha : 0 < a) (has : a ≤ s) :
    ‖rosserContinuousTerm n s‖ ≤ rosserContinuousTerm n a := by
  rw [Real.norm_eq_abs, abs_of_nonneg (rosserContinuousTerm_nonneg n s (ha.trans_le has))]
  exact antitoneOn_rosserContinuousTerm n ha (ha.trans_le has) has
theorem tendstoUniformlyOn_upperContinuousError (a : ℝ) (ha : 1 < a) :
    TendstoUniformlyOn (fun N s => ∑ k ∈ range N, rosserContinuousTerm (2 * k + 1) s)
      upperContinuousError atTop (Ici a) := by
  exact tendstoUniformlyOn_tsum_nat (summable_odd_rosserContinuousTerm a ha)
    (fun N s hs => norm_rosserContinuousTerm_le _ a s (by linarith) hs)
theorem tendstoUniformlyOn_lowerContinuousError (a : ℝ) (ha : 2 ≤ a) :
    TendstoUniformlyOn (fun N s => ∑ k ∈ range N, rosserContinuousTerm (2 * k + 2) s)
      lowerContinuousError atTop (Ici a) := by
  exact tendstoUniformlyOn_tsum_nat (summable_even_rosserContinuousTerm a ha)
    (fun N s hs => norm_rosserContinuousTerm_le _ a s (by linarith) hs)
theorem continuousOn_upperContinuousError_Ici (a : ℝ) (ha : 1 < a) :
    ContinuousOn upperContinuousError (Ici a) := by
  exact continuousOn_tsum
    (fun N => (continuousOn_rosserContinuousTerm (2 * N + 1)).mono
      (fun s hs => by change 0 < s; linarith [show a ≤ s from hs]))
    (summable_odd_rosserContinuousTerm a ha)
    (fun N s hs => norm_rosserContinuousTerm_le _ a s (by linarith) hs)
theorem continuousOn_upperContinuousError : ContinuousOn upperContinuousError (Ioi 1) := by
  intro s hs
  have ha : 1 < (s + 1) / 2 := by linarith [show 1 < s from hs]
  have has : (s + 1) / 2 < s := by linarith [show 1 < s from hs]
  exact ((continuousOn_upperContinuousError_Ici _ ha s has.le).continuousAt
    (Ici_mem_nhds has)).continuousWithinAt
theorem continuousOn_lowerContinuousError : ContinuousOn lowerContinuousError (Ici 2) := by
  exact continuousOn_tsum
    (fun N => (continuousOn_rosserContinuousTerm (2 * N + 2)).mono
      (fun s hs => by change 0 < s; linarith [show 2 ≤ s from hs]))
    (summable_even_rosserContinuousTerm 2 le_rfl)
    (fun N s hs => norm_rosserContinuousTerm_le _ 2 s (by norm_num) hs)
theorem antitoneOn_mul_upperContinuousError :
    AntitoneOn (fun s => s * upperContinuousError s) (Ioi 1) := by
  intro s hs t ht hst
  dsimp only [upperContinuousError]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((summable_odd_rosserContinuousTerm t ht).mul_left t).tsum_le_tsum
    (fun N => antitoneOn_mul_rosserContinuousTerm (2 * N + 1)
      (by change 0 < s; linarith [show 1 < s from hs])
      (by change 0 < t; linarith [show 1 < t from ht]) hst)
    ((summable_odd_rosserContinuousTerm s hs).mul_left s)
theorem antitoneOn_mul_lowerContinuousError :
    AntitoneOn (fun s => s * lowerContinuousError s) (Ici 2) := by
  intro s hs t ht hst
  dsimp only [lowerContinuousError]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((summable_even_rosserContinuousTerm t ht).mul_left t).tsum_le_tsum
    (fun N => antitoneOn_mul_rosserContinuousTerm (2 * N + 2)
      (by change 0 < s; linarith [show 2 ≤ s from hs])
      (by change 0 < t; linarith [show 2 ≤ t from ht]) hst)
    ((summable_even_rosserContinuousTerm s hs).mul_left s)
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchOrdinary
open Real Finset Set UpperSupport UpperSupportProof UpperBranchWeights UpperMassProof
open UpperBranchMass UpperSieveIntegrals
noncomputable def ordinaryWeight (u : ℝ) : ℝ := upperFunction ((0.4786-u)/0.089)
private theorem parameter_range {u : ℝ} (hu : u ∈ Set.Icc 0.089 (1/3)) :
    (0.4786-u)/0.089 ∈ Set.Icc 1 (sieveParameter-1) := by
  unfold sieveParameter
  constructor
  · apply (le_div_iff₀ (by norm_num)).mpr; linarith [hu.2]
  · apply (div_le_iff₀ (by norm_num)).mpr; linarith [hu.1]
private theorem weight_nonneg {u : ℝ} (hu : u ∈ Set.Icc 0.089 (1/3)) : 0 ≤ ordinaryWeight u :=
  upperFunction_nonneg (parameter_range hu)
private theorem large_prime {L : ℝ} (hL : 4600 ≤ L) : (10:ℝ)^15 ≤ exp (0.089*L) := by
  calc
    _ ≤ (2:ℝ)^60 := by norm_num
    _ = exp ((60:ℕ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    _ ≤ _ := by apply exp_le_exp.mpr; norm_num; linarith [log_two_lt_d9]
theorem ordinary_prime_sum (hpsi : IntegratedPsiBound) {L : ℝ} (hL : 4600 ≤ L) (N : ℕ) :
    (∑ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
       upperFunction ((0.4786-log q/L)/0.089)/(q.totient:ℝ)) ≤
      ((∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) +
         2*upperFunction ((0.4786-1/3)/0.089)/L^2)/(1-10^(-15:ℤ)) := by
  let S := outerPrimes N (exp (0.089*L)) (exp ((1/3)*L))
  let T := primeInterval (exp (0.089*L)) (exp ((1/3)*L))
  have hs : S ⊆ T := by
    intro p hp
    obtain ⟨_,hprime,ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_primeInterval.mpr ⟨hprime,ha,hb⟩
  have hL0 : 0 < L := by linarith
  have hloc {p : ℕ} (hp : p ∈ T) : log p/L ∈ Set.Icc 0.089 (1/3) := by
    obtain ⟨hprime,ha,hb⟩ := mem_primeInterval.mp hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
    exact ⟨(le_div_iff₀ hL0).mpr (exp_le_exp.mp (by simpa only [exp_log hp0] using ha)),
      (div_le_iff₀ hL0).mpr (exp_lt_exp.mp (by simpa only [exp_log hp0] using hb)).le⟩
  have hweight : ContinuousOn ordinaryWeight (Set.Icc 0.089 (1/3)) :=
    upperFunction_cont.comp (by fun_prop) (fun _ hx => parameter_range hx)
  have hinc : MonotoneOn ordinaryWeight (Set.Icc 0.089 (1/3)) :=
    fun _ hx _ hy hxy => upperFunction_anti (parameter_range hy) (parameter_range hx)
      (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have hsum := UpperBranchPrimeSums.monotone_prime_sum hpsi hL (a:=0.089) (b:=1/3)
    le_rfl (by norm_num) ordinaryWeight hweight hinc (weight_nonneg ⟨le_rfl,by norm_num⟩)
  have hfrac : 0 < 1-(10:ℝ)^(-15:ℤ) := by norm_num
  change (∑ q ∈ S, ordinaryWeight (log q/L)/(q.totient:ℝ)) ≤
    ((∫ u in (0.089:ℝ)..(1/3:ℝ), ordinaryWeight u/u)+2*ordinaryWeight (1/3)/L^2)/
      (1-10^(-15:ℤ))
  apply (le_div_iff₀ hfrac).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ S, ordinaryWeight (log p/L)/(p:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime,hlo,_⟩ := mem_primeInterval.mp (hs hp)
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
      have hp1 : 1 < (p:ℝ) := by exact_mod_cast hprime.one_lt
      have hphi : (p.totient:ℝ) = p-1 := by
        rw [Nat.totient_prime hprime,Nat.cast_sub hprime.one_lt.le,Nat.cast_one]
      rw [hphi,div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) hp0]
      have hbig := (large_prime hL).trans hlo
      have hbig' : (1000000000000000:ℝ) ≤ p := by convert hbig using 1; norm_num
      have hp' : (1-10^(-15:ℤ))*(p:ℝ) ≤ p-1 := by norm_num; linarith only [hbig']
      nlinarith only [mul_le_mul_of_nonneg_left hp' (weight_nonneg (hloc (hs hp)))]
    _ ≤ ∑ p ∈ T, ordinaryWeight (log p/L)/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => div_nonneg (weight_nonneg (hloc hp))
        (Nat.cast_nonneg p))
    _ ≤ _ := by
      apply hsum.trans
      have hw := div_nonneg (weight_nonneg (u:=1/3) ⟨by norm_num,le_rfl⟩) (sq_nonneg L)
      rw [show 2*ordinaryWeight (1/3)/L^2 = 2*(ordinaryWeight (1/3)/L^2) by ring]
      linarith only [hw]
end ChenSections.UpperBranchOrdinary
end

section
namespace ChenSections.UpperBranchSwitched
open Real Finset Set UpperSupportProof UpperBranchHarmonic UpperBranchPrimeSums
private theorem harmonic_closed (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ log p/L ∈ Set.Icc a b) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ log (b/a)+1/L^2 := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hL0 : 0 < L := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : b < b*exp ε := by nlinarith only [mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hε) hb0]
  have hh := scaled_harmonic hpsi hL ha (hab.trans hε'.le)
  rw [show b*exp ε/a=(b/a)*exp ε by ring,log_mul (div_pos hb0 ha0).ne' (exp_pos _).ne',log_exp] at hh
  apply le_trans _ (hh.trans_eq (by ring))
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpr,hpa,hpb⟩ := hS p hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hpr.pos
    refine mem_primeInterval.mpr ⟨hpr,?_,?_⟩
    · simpa only [exp_log hp0] using exp_le_exp.mpr ((le_div_iff₀ hL0).mp hpa)
    · simpa only [exp_log hp0] using
        (exp_lt_exp.mpr (((div_le_iff₀ hL0).mp hpb).trans_lt (mul_lt_mul_of_pos_right hε' hL0)))
  · intros; positivity
private theorem monotone_closed (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ log p/L ∈ Set.Icc a b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc a b)) (hinc : MonotoneOn w (Set.Icc a b)) (hw0 : 0 ≤ w a) :
    (∑ p ∈ S, w (log p/L)/(p:ℝ)) ≤ (∫ x in a..b, w x/x)+w b/L^2 := by
  have ha0 : 0 < a := by linarith
  have h := monotone_atomic_sum S (fun p => log p/L) (fun p => 1/(p:ℝ)) w (fun t => 1/t) hab
    (by positivity : 0 ≤ 1/L^2) (fun p hp => (hS p hp).2) (fun _ _ => by positivity) hw hinc hw0
    (continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1]))
    (fun t ht => one_div_nonneg.mpr (ha0.le.trans ht.1))
  have ht (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (∑ p ∈ S.filter (fun (p:ℕ) => x ≤ log (p:ℝ)/L),1/(p:ℝ)) ≤
        (∫ t in x..b, 1/t) + 1/L^2 := by
    rw [integral_one_div_of_pos (ha0.trans_le hx.1) (ha0.trans_le hab)]
    apply harmonic_closed hpsi hL (ha.trans hx.1) hx.2
    intro p hp
    obtain ⟨hmem,hx'⟩ := mem_filter.mp hp
    exact ⟨(hS p hmem).1,hx',(hS p hmem).2.2⟩
  simpa only [div_eq_mul_inv,one_mul,mul_comm (L^2)⁻¹] using h ht
theorem inner_prime_sum (hpsi : IntegratedPsiBound) {L u : ℝ} (hL : 4600 ≤ L)
    (hu : u ∈ Set.Icc 0.089 (1/3)) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ log r/L ∈ Set.Icc (1/3) ((1-u)/2+log 1.0001/(2*L))) :
    (∑ r ∈ S, (1/(1-u-log r/L))/(r:ℝ)) ≤
      log (2-3*u)/(1-u) + (6*log 1.0001/L+8/L^2) := by
  let c := (1-u)/2
  let d := c+log 1.0001/(2*L)
  have hL0 : 0 < L := by linarith
  have hlog : (0:ℝ) < log 1.0001 := log_pos (by norm_num)
  have hlog' : log 1.0001 ≤ 0.0001 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0001)]
  have hdif : log 1.0001/(2*L) ≤ 0.01 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : (1/3:ℝ) ≤ c := by unfold c; linarith [hu.2]
  have hcd : c ≤ d := by dsimp [d]; exact le_add_of_nonneg_right (by positivity)
  have hden (x : ℝ) (hx : x ≤ d) : 1/4 ≤ 1-u-x := by dsimp [d,c] at hx; linarith [hu.2]
  have hw : ContinuousOn (fun x : ℝ => 1/(1-u-x)) (Set.Icc (1/3) d) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => ne_of_gt (by linarith [hden x hx.2] : (0:ℝ) < 1 - u - x))
  have hsum := monotone_closed hpsi hL (by norm_num) (hc.trans hcd) S hS
    (fun v => 1/(1-u-v)) hw (fun x hx y hy hxy =>
      one_div_le_one_div_of_le (by linarith [hden y hy.2]) (by linarith))
    (one_div_nonneg.mpr (by linarith [hu.2]))
  have hker : ContinuousOn (fun x : ℝ => (1/(1-u-x))/x) (Set.Icc (1/3) d) :=
    hw.div continuousOn_id (fun x hx => by linarith [hx.1])
  have hInt {s t : ℝ} (hs : 1/3 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
      IntervalIntegrable (fun x : ℝ => (1/(1-u-x))/x) MeasureTheory.volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hst]
    exact hker.mono (Set.Icc_subset_Icc hs ht)
  have hext := intervalIntegral.integral_mono_on hcd (hInt hc hcd le_rfl)
    (g:=fun _ => (12:ℝ)) intervalIntegrable_const (fun x hx => by
      apply (div_le_iff₀ (by linarith [hx.1])).mpr
      have hw' : 1/(1-u-x) ≤ 4 := (div_le_iff₀ (by linarith [hden x hx.2])).mpr (by linarith [hden x hx.2])
      linarith [hx.1])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hext
  have hbase := SwitchedIntegral.inner_integral (L:=1) (by norm_num) hu.2
  simp only [one_mul] at hbase
  have hint : (∫ v in (1/3:ℝ)..c, (1/(1-u-v))/v) = log (2-3*u)/(1-u) := by
    rw [←hbase]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [div_div,mul_comm (1-u-v) v]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt le_rfl hc hcd) (hInt hc hcd le_rfl)
  rw [hint] at hadd
  have h4 : 1/(1-u-d) ≤ 4 := (div_le_iff₀ (by linarith [hden d le_rfl])).mpr (by linarith [hden d le_rfl])
  have h4' := div_le_div_of_nonneg_right h4 (sq_nonneg L)
  have hdiff : (d-c)*12 = 6*log 1.0001/L := by dsimp [d]; ring
  rw [hdiff] at hext
  apply hsum.trans
  rw [←hadd]
  linarith only [hext,h4',div_le_div_of_nonneg_right (by norm_num : (4:ℝ)≤8) (sq_nonneg L)]
theorem outer_prime_sum (hpsi : IntegratedPsiBound) {L : ℝ} (hL : 4600 ≤ L) :
    (∑ q ∈ primeInterval (exp (0.089*L)) (exp ((1/3)*L)),
      (log (2-3*(log q/L))/(1-log q/L)+(6*log 1.0001/L+8/L^2))/(q:ℝ)) ≤
    (∫ u in (0.089:ℝ)..(1/3:ℝ), log (2-3*u)/(u*(1-u))) + 2/L^2 +
       (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2) := by
  let w := fun u : ℝ => log (2-3*u)/(1-u)
  let e := 6*log 1.0001/L+8/L^2
  have hsub : Set.Icc (0.089:ℝ) (1/3) ⊆ Set.Icc 0 (1/3) := Set.Icc_subset_Icc (by norm_num) le_rfl
  have hcont : ContinuousOn w (Set.Icc 0.089 (1/3)) := by
    apply ContinuousOn.div
    · exact ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.2])
    · exact continuousOn_const.sub continuousOn_id
    · intro x hx; exact sub_ne_zero.mpr (ne_of_gt (by linarith [hx.2] : x < 1))
  have hanti := SwitchedIntegral.outer_weight_antitone.mono hsub
  have hsum := antitone_prime_sum hpsi hL (a:=0.089) (b:=1/3) le_rfl (by norm_num)
    w hcont hanti (SwitchedIntegral.outer_weight_range ⟨by norm_num,le_rfl⟩).1
  have hh := scaled_harmonic hpsi hL (a:=0.089) (b:=1/3) le_rfl (by norm_num)
  have hw : w 0.089 ≤ 1 := (SwitchedIntegral.outer_weight_range ⟨by norm_num,by norm_num⟩).2
  have hLog := log_pos (by norm_num : (1:ℝ) < 1.0001)
  have hL0 : 0 < L := by linarith
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsame : (fun u : ℝ => w u/u) = fun u => log (2-3*u)/(u*(1-u)) := by
    funext u; dsimp [w]; rw [div_div,mul_comm (1-u) u]
  rw [hsame] at hsum
  change (∑ q ∈ primeInterval (exp (0.089*L)) (exp ((1/3)*L)), (w (log q/L)+e)/(q:ℝ)) ≤ _
  simp_rw [add_div,show ∀ q:ℕ, e/(q:ℝ) = (1/(q:ℝ))*e by intro q; ring]
  rw [sum_add_distrib,←sum_mul]
  change _ ≤ _ + _ + (log ((1/3)/0.089)+2/L^2)*e
  have h12 := div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) (sq_nonneg L)
  apply add_le_add
  · exact hsum.trans (add_le_add le_rfl ((div_le_div_of_nonneg_right hw (sq_nonneg L)).trans h12))
  · exact mul_le_mul_of_nonneg_right (hh.trans (add_le_add le_rfl h12)) he
end ChenSections.UpperBranchSwitched
end

section
namespace ChenSections.UpperErrorLargeSieve
open OAI.Ostmann
open scoped BigOperators ComplexConjugate
noncomputable def column {M q : ℕ} (J : ℤ) (a : Fin M → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n, a n * χ ((J+(n.val:ℤ) : ℤ) : ZMod q)
private def unitsEquiv (q : ℕ) [NeZero q] :
    (ZMod q)ˣ ≃ {a : ℕ // a ∈ reducedNumerators q} where
  toFun u := ⟨(u : ZMod q).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  left_inv _u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv a := Subtype.ext (ZMod.val_natCast_of_lt
    (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1))
private theorem addPhase (q : ℕ) [NeZero q] (h : ℕ) (n : ℤ) :
    sieveAdditivePhase q h n = ZMod.stdAddChar ((h : ZMod q) * (n : ZMod q)) := by
  have hh : (h : ZMod q) * (n : ZMod q) = (((h : ℤ) * n : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hh, ZMod.stdAddChar_coe]
  unfold sieveAdditivePhase
  congr 1
  push_cast
  ring
theorem weighted_primitive_large_sieve (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (J : ℤ) (a : Fin M → ℂ) (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hf : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ family q, χ.IsPrimitive) :
    (∑ q ∈ Finset.Icc 1 Q, (q:ℝ)/q.totient * ∑ χ ∈ family q, ‖column J a χ‖^2) ≤
      ((M:ℝ)+(Q:ℝ)^2) * ∑ n, ‖a n‖^2 := by
  classical
  refine le_trans (Finset.sum_le_sum (g := fun q =>
    ∑ b ∈ reducedNumerators q, ‖additiveSieveSum (fun n => star (a n)) J q b‖^2) ?_) ?_
  · intro q hq
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    let : NeZero q := ⟨hqpos.ne'⟩
    have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
    have h := primitive_inverse_energy (family q) (hf q hq) (fun n => star (a n))
      (fun n => ((J + (n.val:ℤ) : ℤ) : ZMod q))
    have hstar (χ : DirichletCharacter ℂ q) :
        ‖∑ n, star (a n) * χ⁻¹ ((J+(n.val:ℤ) : ℤ) : ZMod q)‖ = ‖column J a χ‖ := by
      rw [← norm_star (column J a χ)]
      congr 1
      simp only [column,star_sum,star_mul,MulChar.star_apply',mul_comm]
    simp only [hstar] at h
    have heq (f : ℕ → ℝ) : (∑ b ∈ reducedNumerators q, f b) =
        ∑ u : (ZMod q)ˣ, f (u:ZMod q).val := by
      rw [← Finset.sum_coe_sort]
      exact ((unitsEquiv q).sum_comp (fun b => f b.val)).symm
    rw [heq,div_mul_eq_mul_div,div_le_iff₀ ht]
    simpa only [additiveSieveSum,addPhase,ZMod.natCast_zmod_val,mul_comm] using h
  · simpa only [norm_star] using publishedAdditiveLargeSieve M Q hM hQ J (fun n => star (a n))
private theorem conductor_cauchy {ι : Type*} {κ : ι → Type*}
    (s : Finset ι) (f : (r : ι) → Finset (κ r)) (w : ι → ℝ)
    (A B : (r : ι) → κ r → ℝ) (hw : ∀ r ∈ s, 0 ≤ w r) :
    (∑ r ∈ s, w r * ∑ c ∈ f r, A r c * B r c)^2 ≤
      (∑ r ∈ s, w r * ∑ c ∈ f r, (A r c)^2) *
      (∑ r ∈ s, w r * ∑ c ∈ f r, (B r c)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun r hr => mul_nonneg (hw r hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact fun r hr => mul_nonneg (hw r hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro r hr
    have h : (∑ c ∈ f r, A r c*B r c)^2 ≤
        (∑ c ∈ f r,(A r c)^2)*(∑ c ∈ f r,(B r c)^2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun _ _ => sq_nonneg _
      · exact fun _ _ => sq_nonneg _
      · exact fun _ _ => le_of_eq (by ring)
    calc
      _ = (w r)^2 * (∑ c ∈ f r,A r c*B r c)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
theorem dyadic_bilinear_large_sieve (M N Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (R : ℝ) (hR : 0 < R) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 Q)
    (hmin : ∀ q ∈ s, R ≤ (q:ℝ))
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hf : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ family q, χ.IsPrimitive)
    (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ) :
    (∑ q ∈ s, (1/(q.totient:ℝ)) * ∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖) ≤
      Real.sqrt ((((M:ℝ)+(Q:ℝ)^2) * ∑ i, ‖a i‖^2) *
        (((N:ℝ)+(Q:ℝ)^2) * ∑ j, ‖b j‖^2)) / R := by
  classical
  apply (le_div_iff₀ hR).2
  rw [mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ s, (q:ℝ)/q.totient * ∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖ := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hmin q hq) (by positivity))
        (Finset.sum_nonneg (fun _ _ => by positivity))
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)/q.totient *
          ∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      refine (conductor_cauchy (Finset.Icc 1 Q) family (fun q => (q:ℝ)/q.totient)
        (fun _ χ => ‖column J a χ‖) (fun _ χ => ‖column K b χ‖)
        (fun _ _ => by positivity)).trans ?_
      exact mul_le_mul (weighted_primitive_large_sieve M Q hM hQ J a family hf)
        (weighted_primitive_large_sieve N Q hN hQ K b family hf) (by positivity) (by positivity)
theorem rectangle_norm_bound (M N Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (R X Y : ℝ) (hR : 0 < R) (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y) (hQmax : (Q:ℝ) ≤ 2*R)
    (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 Q) (hmin : ∀ q ∈ s, R ≤ (q:ℝ))
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hf : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ family q, χ.IsPrimitive)
    (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ q ∈ s, (1/(q.totient:ℝ))*∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖) ≤
      Real.sqrt ((X+4*R^2)*(Y+4*R^2)*(X*Y))/R := by
  have energy {T : ℕ} (c : Fin T → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
      ∑ i, ‖c i‖^2 ≤ (T:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin T, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by gcongr; exact hc i)
      _ = _ := by simp
  have hq : (Q:ℝ)^2 ≤ 4*R^2 := by
    calc
      _ ≤ (2*R)^2 := by gcongr
      _ = _ := by ring
  have hX := (Nat.cast_nonneg (α := ℝ) M).trans hmx
  have hY := (Nat.cast_nonneg (α := ℝ) N).trans hny
  refine (dyadic_bilinear_large_sieve M N Q hM hN hQ R hR s hs hmin family hf J K a b).trans ?_
  apply div_le_div_of_nonneg_right _ hR.le
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ((X+4*R^2)*X)*((Y+4*R^2)*Y) := by
      gcongr <;> first | exact (energy a ha).trans hmx | exact (energy b hb).trans hny
    _ = _ := by ring
end ChenSections.UpperErrorLargeSieve
end

section
open Finset Set Filter
namespace Chen.LinearSieve
theorem summable_odd_rosserContinuousTerm_tail (s : ℝ) (hs : 1 < s) :
    Summable (fun N => rosserContinuousTerm (2 * N + 3) s) := by
  have h := (summable_odd_rosserContinuousTerm s hs).comp_injective Nat.succ_injective
  convert! h using 1
theorem upperContinuousError_eq_tsum_tail (s : ℝ) (hs : 3 < s) :
    upperContinuousError s = ∑' N, rosserContinuousTerm (2 * N + 3) s := by
  unfold upperContinuousError
  rw [(summable_odd_rosserContinuousTerm s (by linarith)).tsum_eq_zero_add]
  simp only [Nat.mul_zero, zero_add]
  rw [rosserContinuousTerm_eq_zero 1 s (by norm_num; linarith), zero_add]
  apply tsum_congr
  intro N
  congr 1
theorem hasDerivAt_mul_lowerContinuousError (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun s => s * lowerContinuousError s) (-upperContinuousError (s - 1)) s := by
  let a : ℝ := (s + 2) / 2
  have ha : 2 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have hu := summable_odd_rosserContinuousTerm (a - 1) (by linarith)
  have hg : ∀ N y, y ∈ Ioi a →
      HasDerivAt (fun y => y * rosserContinuousTerm (2 * N + 2) y)
        (-rosserContinuousTerm (2 * N + 1) (y - 1)) y := by
    intro N y hy
    apply hasDerivAt_mul_rosserContinuousTerm (2 * N) y
    have hc : rosserContinuousCutoff (2 * N + 2) = 2 := by
      simp [rosserContinuousCutoff, Nat.even_add]
    rw [hc]
    exact ha.trans hy
  have hbound : ∀ N y, y ∈ Ioi a →
      ‖-rosserContinuousTerm (2 * N + 1) (y - 1)‖ ≤
        rosserContinuousTerm (2 * N + 1) (a - 1) := by
    intro N y hy
    rw [norm_neg]
    exact norm_rosserContinuousTerm_le _ _ _ (by linarith) (sub_le_sub_right hy.le 1)
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi a).isPreconnected
    hg hbound (show s ∈ Ioi a from has)
    ((summable_even_rosserContinuousTerm s hs.le).mul_left s) (show s ∈ Ioi a from has)
  simpa only [tsum_mul_left, tsum_neg, upperContinuousError, lowerContinuousError] using h
theorem hasDerivAt_mul_upperContinuousError (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun s => s * upperContinuousError s) (-lowerContinuousError (s - 1)) s := by
  let a : ℝ := (s + 3) / 2
  have ha : 3 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have hu := summable_even_rosserContinuousTerm (a - 1) (by linarith)
  have hg : ∀ N y, y ∈ Ioi a →
      HasDerivAt (fun y => y * rosserContinuousTerm (2 * N + 3) y)
        (-rosserContinuousTerm (2 * N + 2) (y - 1)) y := by
    intro N y hy
    have hc : rosserContinuousCutoff (2 * N + 1 + 2) < y := by
      simp only [rosserContinuousCutoff]
      have he : ¬Even (2 * N + 1 + 2) := by simp [Nat.even_add]
      rw [if_neg he]
      exact ha.trans hy
    convert! hasDerivAt_mul_rosserContinuousTerm (2 * N + 1) y hc using 1
  have hbound : ∀ N y, y ∈ Ioi a →
      ‖-rosserContinuousTerm (2 * N + 2) (y - 1)‖ ≤
        rosserContinuousTerm (2 * N + 2) (a - 1) := by
    intro N y hy
    rw [norm_neg]
    exact norm_rosserContinuousTerm_le _ _ _ (by linarith) (sub_le_sub_right hy.le 1)
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi a).isPreconnected
    hg hbound (show s ∈ Ioi a from has)
    ((summable_odd_rosserContinuousTerm_tail s (by linarith)).mul_left s)
    (show s ∈ Ioi a from has)
  have h' : HasDerivAt (fun y => y * ∑' N, rosserContinuousTerm (2 * N + 3) y)
      (-lowerContinuousError (s - 1)) s := by
    simpa only [tsum_mul_left, tsum_neg, lowerContinuousError] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with y hy
  rw [upperContinuousError_eq_tsum_tail y hy]
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchAssembly
open Real Finset UpperSupport UpperSupportProof UpperProduct UpperBranchProof UpperBranchWeights
open UpperBranchOrdinary UpperMassProof UpperBranchMass UpperErrorProof
open scoped Classical
structure OrdinaryRows (N H : ℕ) (L : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow) : Prop where
  bounded : R.bounded
  outer_bounded : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)), (T q).bounded
  support : ∀ d ∈ R.divisors, d ∈ Finset.Icc 1 H ∧ d.Coprime N
  outer_support : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)), ∀ d ∈ (T q).divisors,
    q*d ∈ Finset.Icc 1 H ∧ (q*d).Coprime N ∧ q.Coprime d ∧ ∀ p, p.Prime → p∣d → (p:ℝ)<exp (0.089*L)
  lower : ∀ p ∈ ordinaryPrimes N, R.value (N-p) ≤
      if survives (sievePrimes N (exp (0.089*L))) (N-p) then (1:ℝ) else 0
  upper : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)), ∀ p ∈ progressionPrimes N q,
    (if survives (sievePrimes N (exp (0.089*L))) (N-p) then (1:ℝ) else 0) ≤ (T q).value (N-p)
  lower_mass : sieveProduct N (exp (0.089*L))*lowerFunction (0.4786/0.089) ≤ R.mass
  upper_mass : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
    (T q).mass ≤ sieveProduct N (exp (0.089*L))*ordinaryWeight (log q/L)
theorem ordinary_from_rows_budget (hpsi : IntegratedPsiBound)
    (N H : ℕ) (hN : N ≠ 0) (heven : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (B E : ℝ) (hB : 0≤B)
    (hBE : (3/2)*(H:ℝ)*B ≤ E*(Manuscript.singularSeries N*N/L^2))
    (hA : (N:ℝ)/L ≤ (ordinaryPrimes N).card ∧
      ((ordinaryPrimes N).card:ℝ) ≤ (1+2/L)*N/L)
    (hap : ∀ d ∈ Finset.Icc 1 H, d.Coprime N →
      |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ B)
    (R : DivisorRow) (T : ℕ → DivisorRow) (hrows : OrdinaryRows N H L R T) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries N*N/L^2) <
      ((ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  let V := sieveProduct N (exp (0.089*L))
  let U := Manuscript.singularSeries N
  let scale := U*N/L^2
  let A : ℝ := (ordinaryPrimes N).card
  let Q := outerPrimes N (exp (0.089*L)) (exp ((1/3)*L))
  let I := (∫ u in (0.089:ℝ)..(1/3), ordinaryWeight u/u) + 2*ordinaryWeight (1/3)/L^2
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU : 0.74 < U := UpperErrors.singularSeries_gt N
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hv := UpperErrorMertens.ordinary_product_from_integratedPsi hpsi N (exp (0.089*L)) hN heven (hlog ▸ hL)
    (exp_pos _) (by rw [log_exp,hlog])
  rw [log_exp] at hv
  rw [show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  change (1-(10:ℝ)^(-10:ℤ))*U/(0.089*L) ≤ V ∧ V ≤ (1+(10:ℝ)^(-10:ℤ))*U/(0.089*L) at hv
  obtain ⟨hm0,hm1,_⟩ := main_budgets L hL
  change (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I < 9.0704 at hm1
  have hv0 : 0 ≤ V := (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)).trans hv.1
  have hf : 0 ≤ lowerFunction (0.4786/0.089) :=
    nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 11.2273) hm0.le) (by norm_num)
  have hlow : 11.2273*scale < A*R.mass := by
    calc
      _ < ((1-10^(-10:ℤ))/0.089*lowerFunction (0.4786/0.089))*scale := mul_lt_mul_of_pos_right hm0 hs
      _ = ((N:ℝ)/L)*(((1-10^(-10:ℤ))*U/(0.089*L))*lowerFunction (0.4786/0.089)) := by unfold scale; ring
      _ ≤ A*R.mass := mul_le_mul hA.1 ((mul_le_mul_of_nonneg_right hv.1 hf).trans hrows.lower_mass)
        (by apply mul_nonneg _ hf; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hA0
  have hsum := ordinary_prime_sum hpsi hL N
  change (∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ)) ≤ I/(1-10^(-15:ℤ)) at hsum
  have hsum0 : 0 ≤ ∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ) := by
    apply sum_nonneg
    intro q hq
    obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
    have hx := log_le_log (exp_pos _) ha
    have hy := log_lt_log hp0 hb
    rw [log_exp] at hx hy
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply upperFunction_nonneg
    constructor
    · apply (le_div_iff₀ (by norm_num)).mpr
      linarith only [(div_lt_iff₀ hL0).mpr hy]
    · unfold UpperSieveIntegrals.sieveParameter
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [(le_div_iff₀ hL0).mpr hx]
  have hupper : (∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2 < 9.0704*scale := by
    calc
      _ ≤ (A*V)*(∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [mul_sum]; apply sum_le_sum
        intro q hq
        calc
          _ ≤ (A/(q.totient:ℝ))*(V*ordinaryWeight (log q/L)) :=
            mul_le_mul_of_nonneg_left (hrows.upper_mass _ hq) (div_nonneg hA0 (Nat.cast_nonneg _))
          _ = _ := by ring
      _ ≤ (((1+2/L)*N/L)*((1+10^(-10:ℤ))*U/(0.089*L)))*(I/(1-10^(-15:ℤ)))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (mul_le_mul hA.2 hv.2 hv0 (by positivity)) hsum hsum0
          (by apply mul_nonneg (by positivity); exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
      _ = ((1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I)*scale := by unfold scale; ring
      _ < _ := mul_lt_mul_of_pos_right hm1 hs
  have hfinite := ordinary_difference N H (exp (0.089*L)) (exp ((1/3)*L)) _ R T
    hB hrows.bounded hrows.outer_bounded hrows.support hrows.outer_support hap hrows.lower hrows.upper
  change A*R.mass-(∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2-
    (3/2)*(H:ℝ)*B ≤ _ at hfinite
  change (3/2)*(H:ℝ)*B ≤ E*scale at hBE
  change (11.2273-9.0704-E)*scale < _
  linarith only [hlow,hupper,hBE,hfinite]
theorem ordinary_from_rows (hpsi : IntegratedPsiBound)
    (N H : ℕ) (hN : N ≠ 0) (heven : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hH : (H:ℝ) ≤ √N/(L^3*√L))
    (hA : (N:ℝ)/L ≤ (ordinaryPrimes N).card ∧
      ((ordinaryPrimes N).card:ℝ) ≤ (1+2/L)*N/L)
    (hap : ∀ d ∈ Finset.Icc 1 H, d.Coprime N →
      |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ 0.195*√N*L)
    (R : DivisorRow) (T : ℕ → DivisorRow) (hrows : OrdinaryRows N H L R T) :
    (11.2273-9.0704-0.00583)*(Manuscript.singularSeries N*N/L^2) <
      ((ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hL0 : 0<L := by linarith
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU := UpperErrors.singularSeries_gt N
  have hs : 0 < Manuscript.singularSeries N*N/L^2 := div_pos (mul_pos (by linarith) hN0) (sq_pos_of_pos hL0)
  apply ordinary_from_rows_budget hpsi N H hN heven hlog hL _ _ (by positivity) _ hA hap R T hrows
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ)≤3/2))
    (by positivity : 0 ≤ 0.195*√(N:ℝ)*L))
  have hap' := UpperErrors.progression_budget N L (Manuscript.singularSeries N) hN0 hL0 hU.le
  have he := (div_le_iff₀ hs).mp (hap'.trans (UpperPositivity.ap_error_on_halfline hL).le)
  convert he using 1; ring
end ChenSections.UpperBranchAssembly
end

section
namespace ChenSections.UpperBranchPairBudget
open Real Finset UpperBranchPairs UpperBranchRect UpperSupportProof UpperBranchSwitched
theorem rectangular_pair_bound (hpsi : IntegratedPsiBound) (N : ℕ) {L : ℝ}
    (hN : 0 < (N:ℝ)) (hlogN : log N=L) (hL : 4600 ≤ L)
    (hpi : ∀ x : ℝ, exp (L/3) ≤ x → ((UpperProduct.primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x) :
    (∑ i ∈ occupied N (exp (0.089*L)) (exp (L/3)),
      ((rectPairs N (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i)
        (exp (L/3))).card:ℝ)) ≤
      (1.0001*(1+4/L)*N/L)*((∫ u in (0.089:ℝ)..(1/3:ℝ), log (2-3*u)/(u*(1-u))) +
      2/L^2+(log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)) := by
  let P := primeInterval (exp (0.089*L)) (exp (L/3))
  let R := fun q => smallerPrimes N q (exp (L/3))
  let C := 1.0001*(1+4/L)*N/L
  let outer := fun q : ℕ => log (2-3*(log q/L))/(1-log q/L) + (6*log 1.0001/L+8/L^2)
  have hL0 : 0 < L := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog := log_pos (by norm_num : (1:ℝ)<1.0001)
  have hlog' : log 1.0001 ≤ 0.0001 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0001)]
  have hQ {q : ℕ} (hq : q ∈ P) : q.Prime ∧ log q/L ∈ Set.Icc 0.089 (1/3) := by
    obtain ⟨hp,hz,hy⟩ := mem_primeInterval.mp hq
    have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
    have hl := log_le_log (exp_pos _) hz
    have hu := log_lt_log hp0 hy
    rw [log_exp] at hl hu
    exact ⟨hp,(le_div_iff₀ hL0).mpr hl,(div_le_iff₀ hL0).mpr (by linarith)⟩
  have hR {q r : ℕ} (hq : q ∈ P) (hr : r ∈ R q) :
      r.Prime ∧ log r/L ∈ Set.Icc (1/3) ((1-log q/L)/2+log 1.0001/(2*L)) := by
    obtain ⟨_,hp,hy,hsq⟩ := mem_filter.mp hr
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hQ hq).1.pos
    have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
    have hl := log_le_log (exp_pos _) hy
    rw [log_exp] at hl
    have hh := log_le_log (mul_pos hq0 (sq_pos_of_pos hr0)) hsq
    rw [log_mul hq0.ne' (sq_pos_of_pos hr0).ne',log_pow,
      log_mul (by norm_num) hN.ne',hlogN] at hh
    refine ⟨hp,(le_div_iff₀ hL0).mpr (by linarith),?_⟩
    field_simp [hL0.ne']
    nlinarith only [hh]
  have hpoint {q r : ℕ} (hq : q ∈ P) (hr : r ∈ R q) :
      ((UpperProduct.primesAtMost (1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ)))).card:ℝ) ≤
        (C/q)*((1/(1-log q/L-log r/L))/r) := by
    let x := 1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ))
    obtain ⟨_,hp,hy,hsq⟩ := mem_filter.mp hr
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hQ hq).1.pos
    have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
    have hx : (r:ℝ) ≤ x := (le_div_iff₀ (mul_pos hq0 hr0)).mpr (by nlinarith only [hsq])
    have hpx := hpi x (hy.trans hx)
    have hlogx : log x = log 1.0001 + L - log q - log r := by
      unfold x
      rw [log_div (mul_pos (by norm_num) hN).ne' (mul_pos hq0 hr0).ne',
        log_mul (by norm_num) hN.ne',log_mul hq0.ne' hr0.ne',hlogN]
      ring
    have hu := (div_le_iff₀ hL0).mp (hQ hq).2.2
    have hv := (hR hq hr).2.2
    have hv' : log r ≤ (L-log q)/2 + log 1.0001/2 := by
      field_simp [hL0.ne'] at hv
      linarith only [hv]
    have hden : 0 < L-log q-log r := by linarith only [hlog',hL,hu,hv']
    apply hpx.trans
    calc
      _ ≤ (1+4/L)*x/(L-log q-log r) := div_le_div₀ (by positivity) le_rfl hden (by linarith only [hlogx,hlog])
      _ = _ := by
        unfold C x
        rw [show 1-log q/L-log r/L=(L-log q-log r)/L by field_simp]
        field_simp
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr (count_by_prime_pairs N (y:=exp (L/3)) (exp_pos (0.089*L)))
  push_cast at hcard
  apply hcard.trans
  change (∑ q ∈ P, ∑ r ∈ R q, _) ≤ C*_
  calc
    _ ≤ ∑ q ∈ P, C*(outer q/q) := by
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hQ hq).1.pos
      have hi := inner_prime_sum hpsi hL (hQ hq).2 (R q) (fun r hr => hR hq hr)
      calc
        _ ≤ ∑ r ∈ R q, (C/q)*((1/(1-log q/L-log r/L))/r) := sum_le_sum (fun r hr => hpoint hq hr)
        _ = (C/q)*∑ r ∈ R q, (1/(1-log q/L-log r/L))/r := (mul_sum ..).symm
        _ ≤ (C/q)*outer q := mul_le_mul_of_nonneg_left hi (div_nonneg hC hq0.le)
        _ = _ := by ring
    _ = C*(∑ q ∈ P, outer q/q) := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [outer,P,show (1/3:ℝ)*L=L/3 by ring] using outer_prime_sum hpsi hL
end ChenSections.UpperBranchPairBudget
end

section
namespace ChenSections.TailConductor
open Finset Real ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section
theorem large_conductor_sum {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {X Y H R c : ℝ} (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y)
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hHp : 0 < H) (hH : 2 ≤ Real.log H)
    (s : Finset ℕ) (hs : ∀ r ∈ s, R ≤ (r:ℝ) ∧ (r:ℝ) ≤ H/c)
    (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ r ∈ s, (1/(r.totient:ℝ))*∑ χ ∈ primitiveFamily r,
        ‖UpperErrorLargeSieve.column J a χ‖ * ‖UpperErrorLargeSieve.column K b χ‖) ≤
      (12*√(X*Y))*(2*H/c) +
      (√12*(√X+√Y)*√(X*Y))*(2*Real.log H) + (X*Y)*(2/R) := by
  have hRp : 0 < R := by linarith
  have hX := (Nat.cast_nonneg (α := ℝ) M).trans hmx
  have hY := (Nat.cast_nonneg (α := ℝ) N).trans hny
  apply dyadic_aggregate s _ hR hc hHp hH hs (by positivity) (by positivity) (by positivity)
  intro j hj
  let radius : ℝ := 2^j*R
  have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hradius : 1 ≤ radius := one_le_mul_of_one_le_of_one_le hpow hR
  have hpos : 0 < radius := by linarith
  have hsize (r : ℕ) (hr : r ∈ s.filter (fun r => dyadicIndex R r = j)) :
      radius ≤ (r:ℝ) ∧ (r:ℝ) < 2*radius := by
    obtain ⟨hrs,hrj⟩ := mem_filter.mp hr
    simpa only [radius, hrj] using dyadicIndex_mem hRp (hs r hrs).1
  have hls := UpperErrorLargeSieve.rectangle_norm_bound M N ⌊2*radius⌋₊ hM hN
    (Nat.le_floor (by simpa using (show (1:ℝ) ≤ 2*radius by linarith))) radius X Y hpos hmx hny
    (Nat.floor_le (by positivity)) (s.filter (fun r => dyadicIndex R r = j))
    (fun r hr => mem_Icc.mpr ⟨by exact_mod_cast hradius.trans (hsize r hr).1,
      Nat.le_floor (hsize r hr).2.le⟩) (fun r hr => (hsize r hr).1)
    primitiveFamily (fun q _ χ hχ => by simpa [primitiveFamily] using hχ) J K a b ha hb
  have hquad : (X+4*radius^2)*(Y+4*radius^2)*(X*Y) ≤
      (X+12*radius^2)*(Y+12*radius^2)*(X*Y) := by
    gcongr <;> norm_num
  refine (hls.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hquad) hpos.le)).trans ?_
  calc
    √((X+12*radius^2)*(Y+12*radius^2)*(X*Y))/radius ≤ _ :=
      UpperErrors.dyadic_large_sieve_bound X Y radius hX hY hpos
    _ = _ := by dsimp [radius]; ring
theorem sum_cofactor_bounds {H : ℕ} (hH : 10 ≤ Real.log H) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Squarefree n ∧ Odd n ∧ n ≤ H) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (value : ℕ → ℝ) (h : ∀ n ∈ s, value n ≤ A/(n:ℝ) + B) :
    (∑ n ∈ s, value n / (n.totient:ℝ)) ≤ 3*A + 1.1*Real.log H*B := by
  have h₁ := TailHarmonic.squarefree_weight_lt_three s (fun n hn => (hs n hn).1)
  have h₂ := TailHarmonic.odd_reciprocal_totient hH s hs
  calc
    _ ≤ ∑ n ∈ s, (A/(n:ℝ)+B)/(n.totient:ℝ) :=
      sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg _)
    _ = (∑ n ∈ s, 1/((n:ℝ)*n.totient))*A + (∑ n ∈ s, 1/(n.totient:ℝ))*B := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl; intro n hn; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁.le hA) (mul_le_mul_of_nonneg_right h₂ hB)
theorem total_large_conductor_sum {M N H : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {X Y R : ℝ} (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y)
    (hR : 1 ≤ R) (hH : 10 ≤ Real.log H) (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ c ∈ cofactors H, ∑ r ∈ (conductors H c).filter (fun r : ℕ => R ≤ (r:ℝ)),
      primitiveColumnCost Finset.univ Finset.univ (fun i => J+i.val) (fun j => K+j.val) a b c r) ≤
      72*H*√(X*Y) + 2*√12*(√X+√Y)*√(X*Y)*1.1*(Real.log H)^2 + 2.2*(X*Y)*Real.log H/R := by
  classical
  have hHp : 0 < (H:ℝ) := by
    have hne : H ≠ 0 := by rintro rfl; norm_num at hH
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hX := (Nat.cast_nonneg (α := ℝ) M).trans hmx
  have hY := (Nat.cast_nonneg (α := ℝ) N).trans hny
  have hRp : 0 < R := by linarith
  have hlog : 0 ≤ Real.log H := by linarith
  let rows (c : ℕ) := (conductors H c).filter (fun r : ℕ => R ≤ (r:ℝ))
  let left (c : ℕ) := mask c (fun i : Fin M => J+i.val) a
  let right (c : ℕ) := mask c (fun j : Fin N => K+j.val) b
  let value (c : ℕ) := ∑ r ∈ rows c, (1/(r.totient:ℝ)) * ∑ χ ∈ primitiveFamily r,
    ‖UpperErrorLargeSieve.column J (left c) χ‖ * ‖UpperErrorLargeSieve.column K (right c) χ‖
  have hbound := sum_cofactor_bounds hH (cofactors H) (fun c hc =>
    ⟨(mem_filter.mp hc).2.1,(mem_filter.mp hc).2.2,(mem_Icc.mp (mem_filter.mp hc).1).2⟩)
    (A := 24*H*√(X*Y)) (B := 2*√12*(√X+√Y)*√(X*Y)*Real.log H+2*(X*Y)/R)
    (by positivity) (by positivity) value (by
      intro c hc
      have hc1 := (mem_Icc.mp (mem_filter.mp hc).1).1
      have hcpos : 0 < c := hc1
      have hreal : (1:ℝ) ≤ c := by exact_mod_cast hc1
      have hl := large_conductor_sum hM hN hmx hny hR hreal hHp (by linarith)
        (rows c) (fun r hr => by
          obtain ⟨hrc, hmin⟩ := mem_filter.mp hr
          have hnr := (mem_Icc.mp (mem_filter.mp hrc).1).2
          have hm := (Nat.le_div_iff_mul_le hcpos).mp hnr
          exact ⟨hmin, (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)⟩)
        J K (left c) (right c) (fun i => by
          dsimp [left,mask]; split_ifs <;> simp [ha])
        (fun j => by dsimp [right,mask]; split_ifs <;> simp [hb])
      exact hl.trans_eq (by ring))
  calc
    _ = ∑ c ∈ cofactors H, value c / c.totient := by
      apply sum_congr rfl; intro c hc
      dsimp only [value]
      rw [sum_div]
      apply sum_congr rfl; intro r hr
      unfold primitiveColumnCost
      rw [one_div_mul_eq_div]
      rfl
    _ ≤ _ := hbound.trans_eq (by ring)
end
end ChenSections.TailConductor
end

section
namespace ChenSections.UpperErrorProjection
open scoped BigOperators Classical
noncomputable section
def characterColumn (s : Finset ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ q ∈ s, χ (q : ZMod d)
def congruentPairs (s t : Finset ℕ) (N d : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ t).filter (fun a => Nat.ModEq d (a.1*a.2) N)
theorem rectangle_projector (s t : Finset ℕ) (N d : ℕ) [NeZero d] (hc : N.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        characterColumn s χ * characterColumn t χ) =
      (congruentPairs s t N d).card * (d.totient : ℂ) := by
  have hunit := (ZMod.isUnit_iff_coprime N d).mpr hc
  have horth (q n : ℕ) : (∑ χ : DirichletCharacter ℂ d,
      χ (N:ZMod d)⁻¹ * (χ (q:ZMod d) * χ (n:ZMod d))) =
      if Nat.ModEq d (q*n) N then (d.totient:ℂ) else 0 := by
    have hqn (χ : DirichletCharacter ℂ d) : χ (q:ZMod d) * χ (n:ZMod d) = χ ((q*n:ℕ):ZMod d) := by simp
    simp_rw [hqn]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]
    have hiff : ((N:ZMod d) = ((q*n:ℕ):ZMod d)) ↔ Nat.ModEq d (q*n) N :=
      (ZMod.natCast_eq_natCast_iff N (q*n) d).trans Nat.ModEq.comm
    simp only [hiff]
  calc
    _ = ∑ χ : DirichletCharacter ℂ d, ∑ q ∈ s, ∑ n ∈ t,
          χ (N:ZMod d)⁻¹ * (χ (q:ZMod d) * χ (n:ZMod d)) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [characterColumn, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ q ∈ s,∑ n ∈ t, if Nat.ModEq d (q*n) N then (d.totient:ℂ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun n _ => horth q n)
    _ = _ := by
      rw [← Finset.sum_product']
      simp [congruentPairs,Finset.sum_ite]
private theorem principalColumn (s : Finset ℕ) (d : ℕ) [NeZero d] :
    characterColumn s (1 : DirichletCharacter ℂ d) =
      ((s.filter (fun q => q.Coprime d)).card : ℂ) := by
  unfold characterColumn
  calc
    _ = ∑ q ∈ s, if q.Coprime d then (1:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      split_ifs with h
      · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime q d).2 h)
      · exact MulChar.map_nonunit _ (fun u => h ((ZMod.isUnit_iff_coprime q d).1 u))
    _ = _ := by simp
theorem rectangle_nonprincipal (s t : Finset ℕ) (N d : ℕ) [NeZero d] (hc : N.Coprime d) :
    |((congruentPairs s t N d).card : ℝ) -
      (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card /
        (d.totient:ℝ)| ≤
      (1/(d.totient:ℝ)) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        ‖characterColumn s χ‖ * ‖characterColumn t χ‖ := by
  let F (χ : DirichletCharacter ℂ d) :=
    χ (N:ZMod d)⁻¹ * characterColumn s χ * characterColumn t χ
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ d)) F (Finset.mem_univ 1)
  have htotal := rectangle_projector s t N d hc
  change (∑ χ, F χ) = _ at htotal
  have h1 : F 1 = ((s.filter (fun q => q.Coprime d)).card:ℂ) *
      (t.filter (fun n => n.Coprime d)).card := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime N d).2 hc
    have hi : IsUnit (N:ZMod d)⁻¹ := by rw [←hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
    dsimp [F]
    rw [MulChar.one_apply hi, one_mul,principalColumn,principalColumn]
  rw [h1,htotal] at hsum
  have hn (χ : DirichletCharacter ℂ d) : ‖F χ‖ ≤ ‖characterColumn s χ‖*‖characterColumn t χ‖ := by
    unfold F
    simp only [norm_mul,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have htriangle := (norm_sum_le ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1) F).trans
    (Finset.sum_le_sum (fun χ _ => hn χ))
  have heq := eq_sub_of_add_eq hsum
  rw [heq] at htriangle
  have hreal : |((congruentPairs s t N d).card : ℝ)*d.totient -
      (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card| ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        ‖characterColumn s χ‖ * ‖characterColumn t χ‖ := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using htriangle
  have hd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [show ((congruentPairs s t N d).card:ℝ) -
      (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card / (d.totient:ℝ) =
      (((congruentPairs s t N d).card:ℝ)*d.totient -
        (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card) / (d.totient:ℝ)
      by field_simp, abs_div, abs_of_pos hd]
  rw [one_div, mul_comm (d.totient:ℝ)⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hreal hd.le
end
end ChenSections.UpperErrorProjection
end

section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_mul_rosserContinuousTerm_zero (n : ℕ) :
    Tendsto (fun s : ℝ => s * rosserContinuousTerm n s) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ((n : ℝ) + 2)] with s hs
  rw [rosserContinuousTerm_eq_zero n s hs, mul_zero]
theorem norm_mul_rosserContinuousTerm_le (n : ℕ) (s : ℝ) (hs : 2 ≤ s) :
    ‖s * rosserContinuousTerm n s‖ ≤ 2 * rosserContinuousTerm n 2 := by
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (rosserContinuousTerm_nonneg n s hs0))]
  exact antitoneOn_mul_rosserContinuousTerm n (by norm_num) hs0 hs
theorem tendsto_mul_upperContinuousError_zero :
    Tendsto (fun s : ℝ => s * upperContinuousError s) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_odd_rosserContinuousTerm 2 (by norm_num)).mul_left 2)
    (fun N => tendsto_mul_rosserContinuousTerm_zero (2 * N + 1)) (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      intro N
      exact norm_mul_rosserContinuousTerm_le _ s hs)
  simpa only [tsum_mul_left, tsum_zero, upperContinuousError] using h
theorem tendsto_mul_lowerContinuousError_zero :
    Tendsto (fun s : ℝ => s * lowerContinuousError s) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_even_rosserContinuousTerm 2 le_rfl).mul_left 2)
    (fun N => tendsto_mul_rosserContinuousTerm_zero (2 * N + 2)) (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      intro N
      exact norm_mul_rosserContinuousTerm_le _ s hs)
  simpa only [tsum_mul_left, tsum_zero, lowerContinuousError] using h
theorem tendsto_upperContinuousError_zero : Tendsto upperContinuousError atTop (𝓝 0) := by
  have h := tendsto_mul_upperContinuousError_zero.mul tendsto_inv_atTop_zero
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp
theorem tendsto_lowerContinuousError_zero : Tendsto lowerContinuousError atTop (𝓝 0) := by
  have h := tendsto_mul_lowerContinuousError_zero.mul tendsto_inv_atTop_zero
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp
end Chen.LinearSieve
end

section
namespace TwinSections
open Finset Real ChenSections ChenSections.UpperBranchProof ChenSections.UpperBranchWeights
open ChenSections.UpperSupport ChenSections.UpperProduct ChenSections.UpperMassProof
open ChenSections.UpperBranchOrdinary
open scoped Classical
def twinOrdinaryPrimes (X : ℕ) : Finset ℕ :=
  (Finset.range (X - 2)).filter (fun p => p.Prime ∧ p.Coprime 2)
def twinProgressionPrimes (X d : ℕ) : Finset ℕ :=
  (twinOrdinaryPrimes X).filter (fun p => d ∣ p + 2)
def twinFullPrimes (X : ℕ) : Finset ℕ := (Finset.range (X - 2)).filter Nat.Prime
noncomputable def twinSievePrimes (X : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun p => p.Prime ∧ (p : ℝ) < z ∧ ¬ p ∣ 2
noncomputable def twinSiftedProgression (X d : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (twinProgressionPrimes X d).filter (fun p => survives (twinSievePrimes X z) (p + 2))
noncomputable def twinOuterPrimes (X : ℕ) (z y : ℝ) : Finset ℕ := by
  classical
  exact (mediumPrimes X z y).filter (fun q => ¬ q ∣ 2)
structure TwinOrdinaryRows (X H : ℕ) (L : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow) : Prop where
  bounded : R.bounded
  outer_bounded : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)), (T q).bounded
  support : ∀ d ∈ R.divisors, d ∈ Finset.Icc 1 H ∧ d.Coprime 2
  outer_support : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)), ∀ d ∈ (T q).divisors,
    q*d ∈ Finset.Icc 1 H ∧ (q*d).Coprime 2 ∧ q.Coprime d ∧
      ∀ p, p.Prime → p ∣ d → (p:ℝ) < exp (0.089*L)
  lower : ∀ p ∈ twinOrdinaryPrimes X, R.value (p + 2) ≤
      if survives (twinSievePrimes X (exp (0.089*L))) (p + 2) then (1:ℝ) else 0
  upper : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)), ∀ p ∈ twinProgressionPrimes X q,
    (if survives (twinSievePrimes X (exp (0.089*L))) (p + 2) then (1:ℝ) else 0) ≤ (T q).value (p + 2)
  lower_mass : sieveProduct 2 (exp (0.089*L))*lowerFunction (0.4786/0.089) ≤ R.mass
  upper_mass : ∀ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
    (T q).mass ≤ sieveProduct 2 (exp (0.089*L))*ordinaryWeight (log q/L)
end TwinSections
end

section
namespace ChenSections.UpperBranchSwitchAssembly
open Real Finset UpperSupport UpperSupportProof UpperBranchProof UpperBranchRect UpperBranchWeights
open UpperBranchMass UpperMassProof UpperProduct
open scoped Classical
structure SwitchedRow (N : ℕ) (L : ℝ) (R : DivisorRow) : Prop where
  bounded : R.bounded
  upper : ∀ i ∈ occupied N (exp (0.089*L)) (exp (L/3)),
    ∀ v ∈ rectPairs N (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)),
      (if rectKeep N (sievePrimes N (exp (L/3))) v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) N)
  mass : R.mass ≤ sieveProduct N (exp (L/3))*upperFunction (0.474/(1/3))
noncomputable def blockError (N : ℕ) (L : ℝ) (D : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ d ∈ D, |((rectColumn N (blockStart (exp (0.089*L)) i)
    (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)) d).card:ℝ)-
    ((rectPairs N (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i)
      (exp (L/3))).card:ℝ)/(d.totient:ℝ)|
theorem switched_from_row (hpsi : IntegratedPsiBound)
    (N : ℕ) (hN : N ≠ 0) (heven : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hpi : ∀ x : ℝ, exp (L/3) ≤ x → ((primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x)
    (R : DivisorRow) (hrow : SwitchedRow N L R)
    (hb : ∀ i ∈ occupied N (exp (0.089*L)) (exp (L/3)), blockError N L R.divisors i ≤
        72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6)) :
    ((siftedSwitchedTriples N (exp (0.089*L)) (exp (L/3))).card:ℝ)/2 ≤
      (2.109+0.000007)*(Manuscript.singularSeries N*N/L^2) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let U := Manuscript.singularSeries N
  let D := ∑ i ∈ occupied N z y, ((rectPairs N (blockStart z i) (blockEnd z y i) y).card:ℝ)
  let E := ∑ i ∈ occupied N z y, blockError N L R.divisors i
  let I := (∫ u in (0.089:ℝ)..(1/3), log (2-3*u)/(u*(1-u))) + 2/L^2+
       (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)
  let scale := U*N/L^2
  let F := upperFunction (0.474/(1/3))
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU : 0.74 < U := UpperErrors.singularSeries_gt N
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hD0 : 0 ≤ D := sum_nonneg (fun i hi => Nat.cast_nonneg _)
  have hF : 0 ≤ F := upperFunction_nonneg (by constructor <;> norm_num [UpperSieveIntegrals.sieveParameter])
  have hfinite := switched_charge N z y (exp_pos _) (sievePrimes N y) R
    (fun p hp => (mem_filter.mp hp).2) hrow.bounded hrow.upper
  change ((siftedSwitchedTriples N z y).card:ℝ) ≤ R.mass*D+E at hfinite
  have hpairs := UpperBranchPairBudget.rectangular_pair_bound hpsi N hN0 hlog hL hpi
  change D ≤ (1.0001*(1+4/L)*N/L)*I at hpairs
  have hv := (UpperErrorMertens.ordinary_product_from_integratedPsi hpsi N y hN heven (hlog ▸ hL) (exp_pos _)
    (by dsimp [y]; rw [log_exp,hlog]; linarith)).2
  dsimp [y] at hv
  rw [log_exp,show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  have hmain := (main_budgets L hL).2.2
  rw [show (2.1090:ℝ)=2.109 by norm_num] at hmain
  change (1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I < 2.109 at hmain
  have hmass : R.mass*D/2 ≤ 2.109*scale := by
    calc
      _ ≤ ((1+10^(-10:ℤ))*U/(L/3)*F)*((1.0001*(1+4/L)*N/L)*I)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (hrow.mass.trans (mul_le_mul_of_nonneg_right hv hF)) hpairs hD0
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hF)
      _ = ((1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I)*scale := by unfold scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain.le hs.le
  have herr : E/2 < 0.000007*scale :=
    UpperBranchRectError.total_remainder hN0 hL hU.le (blockError N L R.divisors) hb
  change ((siftedSwitchedTriples N z y).card:ℝ)/2 ≤ (2.109+0.000007)*scale
  linarith only [hfinite,hmass,herr]
end ChenSections.UpperBranchSwitchAssembly
end

section
namespace ChenSections.TailConductor
open Finset Real
open scoped Classical
noncomputable section
private theorem sparse_sum {M : ℕ} (s : Finset ℕ) (hs : s ⊆ Icc 1 M) (f : ℕ → ℂ) :
    (∑ i : Fin M, if i.val+1 ∈ s then f (i.val+1) else 0) = ∑ n ∈ s, f n := by
  classical
  let t := (univ : Finset (Fin M)).filter (fun i => i.val+1 ∈ s)
  have ht : t.image (fun i : Fin M => i.val+1) = s := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hi).2
    · intro hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hn)
      let i : Fin M := ⟨n-1, by omega⟩
      have he : i.val+1=n := by dsimp [i]; omega
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he ▸ hn⟩,he⟩
  rw [← Finset.sum_filter]
  change (∑ i ∈ t, f (i.val+1)) = _
  rw [← ht, Finset.sum_image]
  intro i hi j hj he
  apply Fin.ext
  exact Nat.add_right_cancel he
private def sparseIndicator {M : ℕ} (s : Finset ℕ) (i : Fin M) : ℂ :=
  if i.val+1 ∈ s then 1 else 0
private theorem sparse_column {M r c : ℕ} (s : Finset ℕ) (hs : s ⊆ Icc 1 M)
    (χ : DirichletCharacter ℂ r) :
    column univ (fun i : Fin M => (1:ℤ)+i.val)
      (mask c (fun i : Fin M => (1:ℤ)+i.val) (sparseIndicator s)) χ =
      column s (fun n : ℕ => (n:ℤ)) (mask c (fun n : ℕ => (n:ℤ)) (fun _ => 1)) χ := by
  unfold column
  rw [← sparse_sum s hs]
  apply Finset.sum_congr rfl; intro i hi
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1:ℤ) (i.val:ℤ)]
  by_cases h : i.val+1 ∈ s <;> simp [mask, sparseIndicator, h, ite_mul, add_comm (1:ℤ) (i.val:ℤ)]
theorem total_large_conductor_nat {M N H : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {X Y R : ℝ} (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y)
    (hR : 1 ≤ R) (hH : 10 ≤ Real.log H)
    (s t : Finset ℕ) (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N) :
    (∑ c ∈ cofactors H, ∑ r ∈ (conductors H c).filter (fun r : ℕ => R ≤ (r:ℝ)),
      primitiveColumnCost s t (fun n : ℕ => (n:ℤ)) (fun n : ℕ => (n:ℤ))
        (fun _ => 1) (fun _ => 1) c r) ≤
      72*H*√(X*Y) + 2*√12*(√X+√Y)*√(X*Y)*1.1*(Real.log H)^2 + 2.2*(X*Y)*Real.log H/R := by
  have h := total_large_conductor_sum hM hN hmx hny hR hH 1 1 (sparseIndicator s)
    (sparseIndicator t)
    (fun i => by unfold sparseIndicator; split_ifs <;> simp)
    (fun j => by unfold sparseIndicator; split_ifs <;> simp)
  simpa only [primitiveColumnCost, sparse_column s hs, sparse_column t ht] using h
end
end ChenSections.TailConductor
end

section
namespace ChenSections.UpperErrorCharacterAP
open Finset UpperErrorProof UpperErrorProjection UpperProduct Real
open scoped Classical
private theorem singleton_pairs (N d : ℕ) :
    congruentPairs (fullPrimes N) {1} N d = fullProgressionPrimes N d ×ˢ {1} := by
  ext ⟨p,n⟩
  simp only [congruentPairs,mem_filter,mem_product,mem_singleton,progression_mem_iff,fullPrimes,mem_range]
  constructor
  · rintro ⟨⟨⟨hp,hpr⟩,rfl⟩,hm⟩
    exact ⟨⟨hpr,hp,by simpa using hm⟩,rfl⟩
  · rintro ⟨⟨hpr,hp,hm⟩,rfl⟩
    exact ⟨⟨⟨hp,hpr⟩,rfl⟩,by simpa using hm⟩
theorem full_AP_character_bound (N d : ℕ) [NeZero d] (hc : N.Coprime d) {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖characterColumn (fullPrimes N) χ‖ ≤ E) :
    |((fullProgressionPrimes N d).card:ℝ) - ((fullPrimes N).filter (fun p => p.Coprime d)).card /
      (d.totient:ℝ)| ≤ E := by
  have h := rectangle_nonprincipal (fullPrimes N) {1} N d hc
  rw [singleton_pairs,card_product] at h
  have hone (χ : DirichletCharacter ℂ d) : characterColumn {1} χ = 1 := by simp [characterColumn]
  have hfilter : ({1}:Finset ℕ).filter (fun n => n.Coprime d) = {1} := by simp
  simp only [hfilter,card_singleton,mul_one,hone,norm_one,Nat.cast_one] at h
  apply h.trans
  have htot : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [one_div,mul_comm _ (∑ _χ ∈ _, _),← div_eq_mul_inv,div_le_iff₀ htot]
  calc
    _ ≤ ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1, E :=
      sum_le_sum (fun χ hmem => hχ χ (mem_erase.mp hmem).1)
    _ ≤ E*d.totient := by
      rw [sum_const,nsmul_eq_mul,mul_comm E]
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast (card_le_card (erase_subset 1 (univ : Finset (DirichletCharacter ℂ d)))).trans_eq
        (by rw [card_univ,← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d])
theorem ordinary_AP_of_nonprincipal (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (hd : 2 ≤ d.totient) (hdN : d ≤ N) (hL : 4600 ≤ log N)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (fullPrimes N) χ‖ ≤ 0.18*sqrt N*log N) :
    |((progressionPrimes N d).card:ℝ) - (ordinaryPrimes N).card/(d.totient:ℝ)| ≤
      0.195*sqrt N*log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log N := by linarith
  have hfull := full_AP_character_bound N d hc (by positivity) hχ
  have hrem := deleted_prime_bound (fullPrimes N) (NeZero.ne d) (fun p hp => (mem_filter.mp hp).2)
  have hnn : ((fullPrimes N).filter (fun p => p.Coprime d)).card ≤ (fullPrimes N).card :=
    card_le_card (filter_subset _ _)
  rw [← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnn))] at hrem
  have hr := progression_recenter hn hd _ _ _ hfull hrem
  have hlogd : log d ≤ log N := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdN)
  have hd' : (d.primeFactors.card:ℝ) ≤ 2*log N := (primeFactors_card_le d (NeZero.ne d)).trans (mul_le_mul_of_nonneg_left
    hlogd (by norm_num : (0:ℝ)≤2))
  have hs := sqrt_above_log (N:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt N by linarith) hlog
  apply hr.trans
  linarith only [hb,hd',primeFactors_card_le N hn,hlog]
theorem ordinary_AP_of_closed_nonprincipal (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (hd : 2 ≤ d.totient) (hdN : d ≤ N) (hL : 4600 ≤ log N)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (primesAtMost N) χ‖ ≤ 4.2*sqrt N*log N) :
    |((progressionPrimes N d).card:ℝ) - (ordinaryPrimes N).card/(d.totient:ℝ)| ≤
      4.4*sqrt N*log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log N := by linarith
  have hp (χ : DirichletCharacter ℂ d) (hχ' : χ ≠ 1) :
      ‖characterColumn (fullPrimes N) χ‖ ≤ 4.2*sqrt N*log N+1 := by
    by_cases hprime : N.Prime
    · have hset : primesAtMost (N:ℝ) = insert N (fullPrimes N) := by
        simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hprime]
      have hnot : N ∉ fullPrimes N := by simp [fullPrimes]
      have heq : characterColumn (primesAtMost N) χ = χ (N:ZMod d) + characterColumn (fullPrimes N) χ := by
        simp only [hset,characterColumn,Finset.sum_insert hnot]
      have he : characterColumn (fullPrimes N) χ = characterColumn (primesAtMost N) χ - χ (N:ZMod d) := by
        rw [heq]; abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (hχ χ hχ') (χ.norm_le_one _))
    · have hset : primesAtMost (N:ℝ) = fullPrimes N := by
        simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hprime]
      rw [← hset]
      linarith only [hχ χ hχ']
  have hf := full_AP_character_bound N d hc (by positivity) hp
  have hrem := deleted_prime_bound (fullPrimes N) (NeZero.ne d) (fun p h => (mem_filter.mp h).2)
  have hnn : ((fullPrimes N).filter (fun p => p.Coprime d)).card ≤ (fullPrimes N).card :=
    card_le_card (filter_subset _ _)
  rw [← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnn))] at hrem
  have hr := progression_recenter hn hd _ _ _ hf hrem
  have hlogd : log d ≤ log N := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdN)
  have hs := sqrt_above_log (N:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt N by linarith) hlog
  apply hr.trans
  linarith only [hb,primeFactors_card_le d (NeZero.ne d),primeFactors_card_le N hn,hlogd,hL]
end ChenSections.UpperErrorCharacterAP
end

section
namespace ChenSections.UpperErrorCharacterAbel
open Real Finset MeasureTheory UpperProduct UpperErrorProjection
open scoped Interval
noncomputable section
def mangoldtCharacter {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n:ZMod d)
def thetaCoefficient {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  if n.Prime then (log n:ℂ) * χ (n:ZMod d) else 0
def thetaCharacter {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, thetaCoefficient χ n
theorem theta_difference {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖mangoldtCharacter χ x - thetaCharacter χ x‖ ≤ 2*sqrt x*log x := by
  have h := (le_abs_self (Chebyshev.psi x - Chebyshev.theta x)).trans
    (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)
  apply le_trans _ h
  rw [mangoldtCharacter,thetaCharacter,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,
    sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  by_cases hp : n.Prime
  · simp [thetaCoefficient,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [thetaCoefficient,hp,ite_false,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
private theorem column_Icc {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) :
    characterColumn (primesAtMost x) χ =
      ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then χ (n:ZMod d) else 0 := by
  simp only [characterColumn,primesAtMost,Nat.range_succ_eq_Icc_zero,sum_filter]
private theorem invlog_deriv {t : ℝ} (ht : 1<t) :
    HasDerivAt (fun y : ℝ => (log y)⁻¹) (-(t*log t^2)⁻¹) t := by
  have h := (hasDerivAt_log (by linarith : t ≠ 0)).inv (log_pos ht).ne'
  convert h using 1
  field_simp
theorem prime_character_abel {d : ℕ} (χ : DirichletCharacter ℂ d)
    {a x : ℝ} (ha : 1<a) (hax : a≤x) :
    characterColumn (primesAtMost x) χ - characterColumn (primesAtMost a) χ =
      ((log x)⁻¹:ℝ)*thetaCharacter χ x - ((log a)⁻¹:ℝ)*thetaCharacter χ a -
        ∫ t in Set.Ioc a x, (-(t*log t^2)⁻¹:ℝ)*thetaCharacter χ t := by
  let f (t : ℝ) : ℂ := ((log t)⁻¹:ℝ)
  have hd (t : ℝ) (ht : t ∈ Set.Icc a x) :
      HasDerivAt f ((-(t*log t^2)⁻¹:ℝ):ℂ) t := (invlog_deriv (ha.trans_le ht.1)).ofReal_comp
  have hi : IntegrableOn (deriv f) (Set.Icc a x) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.congr (f := fun t : ℝ => ((-(t*log t^2)⁻¹:ℝ):ℂ))
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl : 0 < log t := log_pos (ha.trans_le ht.1)
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    · intro t ht
      exact (hd t ht).deriv
  have hab := sum_mul_eq_sub_sub_integral_mul (thetaCoefficient χ) (f:=f)
    (by linarith : 0≤a) hax (fun t ht => (hd t ht).differentiableAt) hi
  have hsub : Icc 0 ⌊a⌋₊ ⊆ Icc 0 ⌊x⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_le_floor hax)
  have hdiff : Icc 0 ⌊x⌋₊ \ Icc 0 ⌊a⌋₊ = Ioc ⌊a⌋₊ ⌊x⌋₊ := by
    ext n
    simp only [mem_sdiff,mem_Icc,zero_le,true_and,mem_Ioc]
    omega
  rw [column_Icc,column_Icc,← sum_sdiff_eq_sub hsub,hdiff]
  calc
    _ = ∑ n ∈ Ioc ⌊a⌋₊ ⌊x⌋₊, f n * thetaCoefficient χ n := by
      apply sum_congr rfl
      intro n hn
      by_cases hp : n.Prime
      · have hl : log (n:ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
        simp only [f,thetaCoefficient,ite_eq_left hp,Complex.ofReal_inv,←mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl),one_mul]
      · simp [thetaCoefficient,hp]
    _ = _ := by
      rw [hab]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact congrArg (fun z => z*thetaCharacter χ t) (hd t ⟨ht.1.le,ht.2⟩).deriv
private theorem theta_norm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (x : ℝ) :
    ‖thetaCharacter χ x‖ ≤ Chebyshev.theta x := by
  rw [thetaCharacter,Chebyshev.theta_eq_sum_Icc,sum_filter]
  apply (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  by_cases hp : n.Prime
  · have hn : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
    simp only [thetaCoefficient,ite_eq_left hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_of_le_one_right hn (χ.norm_le_one _)
  · simp [thetaCoefficient,hp]
private theorem column_norm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 0 ≤ x) : ‖characterColumn (primesAtMost x) χ‖ ≤ x+1 := by
  calc
    _ ≤ ∑ n ∈ primesAtMost x, ‖χ (n:ZMod d)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ primesAtMost x, (1:ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      have hc : (primesAtMost x).card ≤ ⌊x⌋₊ + 1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
      exact (show ((primesAtMost x).card:ℝ) ≤ ⌊x⌋₊+1 by exact_mod_cast hc).trans
        (by linarith [Nat.floor_le hx])
private theorem theta_from_mangoldt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x A : ℝ} (hx : 1≤x) (h : ‖mangoldtCharacter χ x‖ ≤ A*sqrt x*log x^2) :
    ‖thetaCharacter χ x‖ ≤ A*sqrt x*log x^2 + 2*sqrt x*log x := by
  calc
    _ = ‖mangoldtCharacter χ x-(mangoldtCharacter χ x-thetaCharacter χ x)‖ := by abel_nf
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h (theta_difference χ hx))
private theorem integral_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {a x : ℝ} (ha : 1<a) (hal : 2≤log a) (hax : a≤x)
    (hpsi : ∀ t ∈ Set.Icc a x, ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*log t^2) :
    ‖∫ t in Set.Ioc a x, (-(t*log t^2)⁻¹:ℝ)*thetaCharacter χ t‖ ≤ 16*sqrt x := by
  have hint : IntervalIntegrable (fun t : ℝ => 8/sqrt t) volume a x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hax]
    intro t ht
    have ht0 : 0<t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have he : (∫ t in a..x, 8/sqrt t) = 16*sqrt x-16*sqrt a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
    rw [Set.uIcc_of_le hax]
    intro t ht
    have ht0 : 0<t := by linarith [ht.1]
    convert (hasDerivAt_sqrt ht0.ne').const_mul 16 using 1 <;> ring
  rw [←intervalIntegral.integral_of_le hax]
  apply (intervalIntegral.norm_integral_le_of_norm_le hax _ hint).trans (he.le.trans
    (by linarith [sqrt_nonneg a]))
  apply Filter.Eventually.of_forall
  intro t ht
  have ht0 : 0<t := by linarith [ht.1]
  have hl := hal.trans (log_le_log (by linarith) ht.1.le)
  have hθ := theta_from_mangoldt χ (by linarith [ht.1]) (hpsi t ⟨ht.1.le,ht.2⟩)
  have hθ' : ‖thetaCharacter χ t‖ ≤ 8*sqrt t*log t^2 := by
    have hm := mul_le_mul_of_nonneg_left (show 2*log t ≤ log t^2 by nlinarith) (sqrt_nonneg t)
    linarith only [hθ,hm]
  have hl0 : 0 < log t := by linarith
  have hp : 0 < (t*log t^2)⁻¹ := inv_pos.mpr (mul_pos ht0 (sq_pos_of_pos hl0))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hθ' (by positivity)).trans_eq
  field_simp [ht0.ne', hl0.ne', (sqrt_pos.mpr ht0).ne']
  nlinarith only [sq_sqrt ht0.le]
theorem primes_from_mangoldt_budget {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x A B : ℝ} (hx : 0<x) (hl : 400≤log x) (hbudget : 22 ≤ (B-A)*log x)
    (hend : ‖mangoldtCharacter χ x‖ ≤ A*sqrt x*log x^2)
    (hwindow : ∀ t ∈ Set.Icc (sqrt x) x, ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*log t^2) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ B*sqrt x*log x := by
  have hx1 : 1≤x := by linarith [log_le_sub_one_of_pos hx]
  have ha0 := sqrt_pos.mpr hx
  have hal : 2≤log (sqrt x) := by rw [log_sqrt hx.le]; linarith
  have ha : 1<sqrt x := by linarith [log_le_sub_one_of_pos ha0]
  have hax : sqrt x≤x := by nlinarith [sq_sqrt hx.le]
  have he := prime_character_abel χ ha hax
  have hI := integral_bound χ ha hal hax hwindow
  have hlp : 0<log x := by linarith
  have hp : ‖(((log x)⁻¹:ℝ):ℂ)*thetaCharacter χ x‖ ≤
      A*sqrt x*log x+2*sqrt x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlp)]
    apply (mul_le_mul_of_nonneg_left (theta_from_mangoldt χ hx1 hend) (by positivity)).trans_eq
    field_simp
  have haθ : ‖(((log (sqrt x))⁻¹:ℝ):ℂ)*thetaCharacter χ (sqrt x)‖ ≤ sqrt x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith))]
    have h := (theta_norm χ (sqrt x)).trans (Chebyshev.theta_le_log4_mul_x ha0.le)
    rw [inv_mul_eq_div,div_le_iff₀ (by linarith)]
    exact h.trans (by
      have hlog4 : log 4≤2 := by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith [log_two_lt_d9]
      nlinarith only [mul_le_mul_of_nonneg_right (hlog4.trans hal) ha0.le])
  have ht := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hp haθ)) hI)
  rw [← he] at ht
  have hs := (norm_add_le (characterColumn (primesAtMost x) χ-characterColumn (primesAtMost (sqrt x)) χ)
    (characterColumn (primesAtMost (sqrt x)) χ)).trans (add_le_add ht (column_norm χ ha0.le))
  rw [sub_add_cancel] at hs
  apply hs.trans
  nlinarith only [mul_le_mul_of_nonneg_right hbudget ha0.le,ha]
theorem primes_from_mangoldt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 0<x) (hl : 400≤log x)
    (hend : ‖mangoldtCharacter χ x‖ ≤ 4.05*sqrt x*log x^2)
    (hwindow : ∀ t ∈ Set.Icc (sqrt x) x, ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*log t^2) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ 4.2*sqrt x*log x :=
  primes_from_mangoldt_budget χ hx hl (by linarith) hend hwindow
end
end ChenSections.UpperErrorCharacterAbel
end

section
namespace ChenSections.UpperErrorRect
open UpperErrorProjection UpperErrorNonunits UpperBranchRect
open scoped Classical BigOperators
noncomputable def primeColumn (N : ℕ) (Z Y : ℝ) :=
  (Finset.range N).filter (fun q : ℕ => q.Prime ∧ Z ≤ (q:ℝ) ∧ (q:ℝ) < Y)
noncomputable def semiprimeColumn (N : ℕ) (Z y : ℝ) :=
  (Finset.range N).filter (fun n : ℕ => (n:ℝ) ≤ N/Z ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y ≤ (r:ℝ) ∧ r ≤ s ∧ n = r*s)
theorem rectPairs_eq (N : ℕ) (Z Y y : ℝ) :
    rectPairs N Z Y y = primeColumn N Z Y ×ˢ semiprimeColumn N Z y := by
  ext ⟨q,n⟩
  simp only [rectPairs,primeColumn,semiprimeColumn,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨⟨hq,hn⟩,hp,hZ,hY,hx,hfac⟩
    exact ⟨⟨hq,hp,hZ,hY⟩,hn,hx,hfac⟩
  · rintro ⟨⟨hq,hp,hZ,hY⟩,hn,hx,hfac⟩
    exact ⟨⟨hq,hn⟩,hp,hZ,hY,hx,hfac⟩
theorem rectColumn_error (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (Z Y y z : ℝ) (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) :
    |((rectColumn N Z Y y d).card:ℝ) - (rectPairs N Z Y y).card/(d.totient:ℝ)| ≤
      (1/(d.totient:ℝ)) * (∑ χ ∈ (@Finset.erase (DirichletCharacter ℂ d) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1),
        ‖characterColumn (primeColumn N Z Y) χ‖*‖characterColumn (semiprimeColumn N Z y) χ‖)
      + 2 * ⌊Y⌋₊ * ⌊(N:ℝ)/Z⌋₊ * d.primeFactors.card / (z*d.totient) := by
  have hZ := hz.trans_le hzZ
  let s := primeColumn N Z Y
  let t := semiprimeColumn N Z y
  have hs : s ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro q hq
    obtain ⟨_,hp,_,hu⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hp.one_le,Nat.le_floor hu.le⟩
  have ht : t ⊆ Finset.Icc 1 ⌊(N:ℝ)/Z⌋₊ := by
    intro n hn
    obtain ⟨_,hu,r,w,hr,hw,_,_,rfl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos hw.pos,Nat.le_floor hu⟩
  have hsr : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,hn,hl,_⟩ := Finset.mem_filter.mp hn
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
    exact hzZ.trans hl
  have htr : ∀ n ∈ t, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,_,r,w,hr,hw,hyr,hrw,rfl⟩ := Finset.mem_filter.mp hn
    rcases hp.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
      exact hzy.trans hyr
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hw).mp h
      exact (hzy.trans hyr).trans (by exact_mod_cast hrw)
  have h1 := rectangle_nonprincipal s t N d hc
  have h2 := full_center_cost s t (NeZero.ne d) hz hs ht hsr htr
  rw [abs_sub_comm] at h2
  have h3 := (abs_sub_le ((congruentPairs s t N d).card:ℝ) _ ((s.card:ℝ)*t.card/d.totient)).trans
    (add_le_add h1 h2)
  simp only [rectColumn, rectPairs_eq, Finset.card_product, Nat.cast_mul, congruentPairs, s, t] at h3 ⊢
  refine h3.trans_eq ?_
  congr 2
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
end ChenSections.UpperErrorRect
end

section
open Set MeasureTheory
namespace Chen.LinearSieve
noncomputable def linearSieveInitialConstant : ℝ := 3 * (1 + upperContinuousError 3)
theorem linearSieveInitialConstant_ge_three : 3 ≤ linearSieveInitialConstant := by
  have h := (upperContinuousError_bounds 3 (by norm_num)).1
  unfold linearSieveInitialConstant
  linarith
theorem upperContinuousError_eq_first_add_tail (s : ℝ) (hs : 1 < s) :
    upperContinuousError s = rosserContinuousTerm 1 s +
      ∑' N, rosserContinuousTerm (2 * N + 3) s := by
  unfold upperContinuousError
  rw [(summable_odd_rosserContinuousTerm s hs).tsum_eq_zero_add]
  simp only [Nat.mul_zero, zero_add]
  congr 1
theorem mul_upperContinuousError_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    s * upperContinuousError s = linearSieveInitialConstant - s := by
  have hs0 : 0 < s := by linarith
  have hterm : ∀ N : ℕ, s * rosserContinuousTerm (2 * N + 3) s =
      3 * rosserContinuousTerm (2 * N + 3) 3 := by
    intro N
    have hc : rosserContinuousCutoff (2 * N + 1 + 2) = 3 := by
      simp [rosserContinuousCutoff, Nat.even_add]
    have h := mul_rosserContinuousTerm_constant_below (2 * N + 1) s hs0 (by rwa [hc])
    simpa only [hc] using h
  have htail : s * (∑' N, rosserContinuousTerm (2 * N + 3) s) =
      3 * ∑' N, rosserContinuousTerm (2 * N + 3) 3 := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr hterm
  have h3 := upperContinuousError_eq_first_add_tail 3 (by norm_num)
  rw [rosserContinuousTerm_eq_zero 1 3 (by norm_num), zero_add] at h3
  have hfirst : s * rosserContinuousTerm 1 s = 3 - s := by
    rw [rosserContinuousTerm_one s hs0, max_eq_left (sub_nonneg.mpr hs3)]
    field_simp
  rw [upperContinuousError_eq_first_add_tail s hs, mul_add, hfirst, htail, ← h3]
  unfold linearSieveInitialConstant
  ring
theorem upperContinuousError_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    upperContinuousError s = linearSieveInitialConstant / s - 1 := by
  have h := mul_upperContinuousError_initial s hs hs3
  have hs0 : s ≠ 0 := by linarith
  field_simp
  nlinarith
theorem mul_lowerContinuousError_initial (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    s * lowerContinuousError s = 2 * lowerContinuousError 2 + s - 2 -
      linearSieveInitialConstant * Real.log (s - 1) := by
  let g : ℝ → ℝ := fun t => 1 - linearSieveInitialConstant / (t - 1)
  have hgcont : ContinuousOn g (Icc 2 s) :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr (ne_of_gt (by linarith [ht.1] : (1 : ℝ) < t))))
  have hgi : IntervalIntegrable g volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hs] using hgcont
  have hprod : ContinuousOn (fun t => t * lowerContinuousError t) (Icc 2 s) :=
    continuousOn_id.mul (continuousOn_lowerContinuousError.mono (fun _ ht => ht.1))
  have hdprod : ∀ t ∈ Ioo 2 s,
      HasDerivAt (fun t => t * lowerContinuousError t) (g t) t := by
    intro t ht
    have hu := upperContinuousError_initial (t - 1) (by linarith [ht.1]) (by linarith [ht.2])
    have h := hasDerivAt_mul_lowerContinuousError t ht.1
    rw [hu] at h
    convert! h using 1
    dsimp [g]
    ring
  have hprodI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hprod hdprod hgi
  have hprimitive : ∀ t ∈ uIcc 2 s,
      HasDerivAt (fun t => t - linearSieveInitialConstant * Real.log (t - 1)) (g t) t := by
    intro t ht
    rw [uIcc_of_le hs] at ht
    have ht0 : t - 1 ≠ 0 := by linarith [ht.1]
    have hlog := (Real.hasDerivAt_log ht0).comp t ((hasDerivAt_id t).sub_const 1)
    convert! (hasDerivAt_id t).sub (hlog.const_mul linearSieveInitialConstant) using 1
    dsimp [g]
    ring
  have hprimI := intervalIntegral.integral_eq_sub_of_hasDerivAt hprimitive hgi
  norm_num only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, sub_zero] at hprimI
  linarith
end Chen.LinearSieve
end

section
namespace TwinSections
open Finset Real ChenSections ChenSections.UpperBranchProof ChenSections.UpperBranchWeights
open ChenSections.UpperSupport
open scoped Classical
theorem odd_of_coprime_two {n : ℕ} (h : n.Coprime 2) : ¬ 2 ∣ n := by
  intro h2
  have := Nat.dvd_gcd h2 (dvd_refl 2)
  rw [Nat.Coprime.gcd_eq_one h] at this
  omega
theorem mem_twinOrdinaryPrimes {X p : ℕ} :
    p ∈ twinOrdinaryPrimes X ↔ p.Prime ∧ ¬ 2 ∣ p ∧ p + 2 < X := by
  simp only [twinOrdinaryPrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨h, hp, hc⟩
    exact ⟨hp, odd_of_coprime_two hc, by omega⟩
  · rintro ⟨hp, hc, h⟩
    exact ⟨by omega, hp, (Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hc))⟩
theorem twin_survivor_criterion {X p : ℕ} (hp : p ∈ twinOrdinaryPrimes X) (z : ℝ) :
    p + 2 ∈ twinSurvivors X z ↔ survives (twinSievePrimes X z) (p + 2) := by
  obtain ⟨hpr, hodd, hX⟩ := mem_twinOrdinaryPrimes.mp hp
  have hm2 : ¬ 2 ∣ p + 2 := by omega
  have hcop : (p + 2).Coprime 2 :=
    Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hm2)
  simp only [twinSurvivors, mem_filter, mem_Ioo, Nat.add_sub_cancel]
  constructor
  · rintro ⟨_, _, _, h⟩ q hq hd
    obtain ⟨_, hqp, hlt, _⟩ := mem_filter.mp hq
    exact (not_lt_of_ge (h q (Nat.mem_primeFactors.mpr ⟨hqp, hd, by omega⟩))) hlt
  · intro h
    refine ⟨⟨by omega, hX⟩, hpr, hcop, ?_⟩
    intro q hq
    by_contra! hlt
    have hdiv := Nat.dvd_of_mem_primeFactors hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqle := Nat.le_of_dvd (by omega) hdiv
    have hq2 : ¬ q ∣ 2 := by
      intro h2
      have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2
      subst this
      exact hm2 hdiv
    exact h q (mem_filter.mpr ⟨mem_range.mpr (by omega), hqp, hlt, hq2⟩) hdiv
theorem twin_sifted_card (X q : ℕ) (z : ℝ) :
    (twinSiftedProgression X q z).card =
      ((twinSurvivors X z).filter (fun m => q ∣ m)).card := by
  apply Finset.card_bij (fun p _ => p + 2)
  · intro p hp
    obtain ⟨hprog, hs⟩ := mem_filter.mp hp
    obtain ⟨hord, hq⟩ := mem_filter.mp hprog
    exact mem_filter.mpr ⟨(twin_survivor_criterion hord z).2 hs, hq⟩
  · intro p _ p' _ h
    omega
  · intro m hm
    obtain ⟨hs, hd⟩ := mem_filter.mp hm
    obtain ⟨hIoo, hpr, hcop, _⟩ := mem_filter.mp hs
    obtain ⟨_, hmX⟩ := mem_Ioo.mp hIoo
    have h2 := hpr.two_le
    have hback : m - 2 + 2 = m := by omega
    have hodd : ¬ 2 ∣ m - 2 := by
      intro h
      apply odd_of_coprime_two hcop
      rw [← hback]
      exact Nat.dvd_add h (dvd_refl 2)
    have hord : m - 2 ∈ twinOrdinaryPrimes X :=
      mem_twinOrdinaryPrimes.mpr ⟨hpr, hodd, by omega⟩
    refine ⟨m - 2, mem_filter.mpr ⟨mem_filter.mpr ⟨hord, by rwa [hback]⟩, ?_⟩, hback⟩
    exact (twin_survivor_criterion hord z).1 (by rwa [hback])
theorem twinProgressionPrimes_one (X : ℕ) :
    twinProgressionPrimes X 1 = twinOrdinaryPrimes X := by
  simp [twinProgressionPrimes]
theorem twin_ordinary_column (X q d : ℕ) (hcop : q.Coprime d) :
    column (twinProgressionPrimes X q) (fun p m => m ∣ p + 2) d =
      ((twinProgressionPrimes X (q*d)).card : ℝ) := by
  unfold column twinProgressionPrimes
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hp, hq⟩, hd⟩
    exact ⟨hp, hcop.mul_dvd_of_dvd_of_dvd hq hd⟩
  · rintro ⟨hp, hprod⟩
    exact ⟨⟨hp, (dvd_mul_right q d).trans hprod⟩, (dvd_mul_left d q).trans hprod⟩
private theorem twin_sum_keep (X q : ℕ) (z : ℝ) :
    (∑ p ∈ twinProgressionPrimes X q,
      if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0) =
    (twinSiftedProgression X q z).card := by
  rw [← Finset.sum_filter]
  simp [twinSiftedProgression]
theorem twin_expansion_error (X q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((twinProgressionPrimes X (q*d)).card : ℝ) -
        ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient (q*d) : ℝ)| ≤ B) :
    |(∑ p ∈ twinProgressionPrimes X q, divisorWeight D w (fun d => d ∣ p + 2)) -
      ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient q : ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d : ℝ))| ≤ D.card*B := by
  have hexp : (∑ p ∈ twinProgressionPrimes X q, divisorWeight D w (fun d => d ∣ p + 2)) =
      ∑ d ∈ D, w d * ((twinProgressionPrimes X (q*d)).card : ℝ) := by
    rw [sum_of_divisor_columns (twinProgressionPrimes X q) (fun p m => m ∣ p + 2)]
    exact Finset.sum_congr rfl fun d hd => by rw [twin_ordinary_column X q d (hcop d hd)]
  have hcen : (∑ d ∈ D, w d * (((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient (q*d) : ℝ))) =
      ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient q : ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [density_column q d (hcop d hd)]
    ring
  rw [hexp, ← hcen]
  exact centered_column_error _ _ _ _ _ hb hw hap
theorem twin_ordinary_difference (X H : ℕ) (z y B : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow)
    (hb : 0 ≤ B) (hR : R.bounded) (hT : ∀ q ∈ twinOuterPrimes X z y, (T q).bounded)
    (hRsup : ∀ d ∈ R.divisors, d ∈ Icc 1 H ∧ d.Coprime 2)
    (hTsup : ∀ q ∈ twinOuterPrimes X z y, ∀ d ∈ (T q).divisors,
      q*d ∈ Icc 1 H ∧ (q*d).Coprime 2 ∧ q.Coprime d ∧
      ∀ p, p.Prime → p ∣ d → (p:ℝ) < z)
    (hap : ∀ d ∈ Icc 1 H, d.Coprime 2 →
      |((twinProgressionPrimes X d).card : ℝ) -
        ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient d : ℝ)| ≤ B)
    (hlo : ∀ p ∈ twinOrdinaryPrimes X, R.value (p + 2) ≤
        if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0)
    (hup : ∀ q ∈ twinOuterPrimes X z y, ∀ p ∈ twinProgressionPrimes X q,
      (if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0) ≤ (T q).value (p + 2)) :
    ((twinOrdinaryPrimes X).card : ℝ)*R.mass -
      (∑ q ∈ twinOuterPrimes X z y,
        (((twinOrdinaryPrimes X).card : ℝ)/(q.totient : ℝ))*(T q).mass)/2 -
      (3/2)*(H:ℝ)*B ≤
      ((twinSurvivors X z).card : ℝ) -
      (∑ q ∈ mediumPrimes X z y, (((twinSurvivors X z).filter (fun m => q ∣ m)).card : ℝ))/2 := by
  have hlow : ((twinOrdinaryPrimes X).card : ℝ)*R.mass - R.divisors.card*B ≤
      (twinSurvivors X z).card := by
    have he := (abs_le.mp (twin_expansion_error X 1 R.divisors R.coefficient B
      (fun _ _ => Nat.coprime_one_left _) hb hR
      (fun d hd => by simpa only [one_mul] using hap _ (hRsup _ hd).1 (hRsup _ hd).2))).1
    have hs := Finset.sum_le_sum (f := fun p => divisorWeight R.divisors R.coefficient (fun d => d ∣ p + 2))
      (g := fun p => if survives (twinSievePrimes X z) (p + 2) then (1:ℝ) else 0)
      (s := twinProgressionPrimes X 1)
      (fun p hp => by
        rw [twinProgressionPrimes_one] at hp
        exact hlo p hp)
    rw [twin_sum_keep, twin_sifted_card] at hs
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_dvd, filter_true_of_mem,
      implies_true] at he hs
    unfold DivisorRow.mass
    linarith
  have hupper (q : ℕ) (hq : q ∈ twinOuterPrimes X z y) :
      ((twinSiftedProgression X q z).card : ℝ) ≤
        ((twinOrdinaryPrimes X).card : ℝ)/(Nat.totient q : ℝ) * (T q).mass +
          (T q).divisors.card*B := by
    have he := (abs_le.mp (twin_expansion_error X q (T q).divisors (T q).coefficient B
      (fun d hd => (hTsup q hq d hd).2.2.1) hb (hT _ hq)
      (fun d hd => hap _ (hTsup q hq d hd).1 (hTsup q hq d hd).2.1))).2
    have hs := Finset.sum_le_sum (hup q hq)
    rw [twin_sum_keep] at hs
    unfold DivisorRow.mass
    unfold DivisorRow.value at hs
    linarith
  have hcounts : (∑ q ∈ twinOuterPrimes X z y, (T q).divisors.card) ≤ H :=
    count_distinct_outer_moduli _ _ H z
      (fun q hq => by
        obtain ⟨_, hp, hz, _⟩ := mem_filter.mp (mem_filter.mp hq).1
        exact ⟨hp, hz⟩)
      (fun q hq d hd => (hTsup q hq d hd).2.2.2)
      (fun q hq d hd => mem_Icc.mp (hTsup q hq d hd).1)
  have hcounts' := Nat.cast_le (α := ℝ) |>.mpr hcounts
  push_cast at hcounts'
  have hRcount : R.divisors.card ≤ H := by
    simpa [Nat.card_Icc] using
      Finset.card_le_card (show R.divisors ⊆ Icc 1 H from fun d hd => (hRsup _ hd).1)
  have hRcount' : (R.divisors.card : ℝ) ≤ H := by exact_mod_cast hRcount
  have hU := Finset.sum_le_sum hupper
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hU
  have houter : (∑ q ∈ mediumPrimes X z y,
      (((twinSurvivors X z).filter (fun m => q ∣ m)).card : ℝ)) =
      ∑ q ∈ twinOuterPrimes X z y, ((twinSiftedProgression X q z).card : ℝ) := by
    simp_rw [twin_sifted_card]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hn
    have hprime := (mem_filter.mp hq).2.1
    have hdiv : q ∣ 2 := by
      by_contra h; exact hn (mem_filter.mpr ⟨hq, h⟩)
    have hq2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdiv
    subst hq2
    have : (twinSurvivors X z).filter (fun m => 2 ∣ m) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hs, hd⟩ := mem_filter.mp hm
      exact odd_of_coprime_two (mem_filter.mp hs).2.2.1 hd
    simp [this]
  rw [houter]
  linarith only [hlow, hU, mul_le_mul_of_nonneg_right hcounts' hb,
     mul_le_mul_of_nonneg_right hRcount' hb]
end TwinSections
end

section
namespace TwinSections
open Finset Real ChenSections ChenSections.UpperProduct ChenSections.UpperErrorProjection
open ChenSections.UpperErrorProof
theorem twinOrdinary_eq_erase (X : ℕ) : twinOrdinaryPrimes X = (twinFullPrimes X).erase 2 := by
  ext p
  simp only [twinOrdinaryPrimes, twinFullPrimes, mem_filter, mem_erase, mem_range]
  constructor
  · rintro ⟨h, hp, hc⟩
    refine ⟨?_, h, hp⟩
    rintro rfl
    exact absurd hc (by decide)
  · rintro ⟨h2, h, hp⟩
    refine ⟨h, hp, ?_⟩
    exact Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm))
theorem twinFull_subset (X : ℕ) : twinFullPrimes X ⊆ primesAtMost (X:ℝ) := by
  intro p hp
  simp only [twinFullPrimes, primesAtMost, mem_filter, mem_range] at hp ⊢
  refine ⟨?_, hp.2⟩
  rw [Nat.floor_natCast]
  omega
theorem primesAtMost_sdiff_card (X : ℕ) :
    (primesAtMost (X:ℝ) \ twinFullPrimes X).card ≤ 3 := by
  have hs : primesAtMost (X:ℝ) \ twinFullPrimes X ⊆ {X-2, X-1, X} := by
    intro p hp
    simp only [twinFullPrimes, primesAtMost, mem_sdiff, mem_filter, mem_range] at hp
    rw [Nat.floor_natCast] at hp
    obtain ⟨⟨h1, hp1⟩, h2⟩ := hp
    have : ¬ p < X - 2 := fun h => h2 ⟨h, hp1⟩
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hs).trans (card_le_three)
theorem twin_card_bounds (hpsi : UpperSupportProof.IntegratedPsiBound) (X : ℕ)
    (hL : 4600 ≤ log X) :
    X/log X ≤ ((twinOrdinaryPrimes X).card : ℝ) ∧
      ((twinOrdinaryPrimes X).card : ℝ) ≤ (1+2/log X)*X/log X := by
  have hn : X ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log X := by linarith
  have h := UpperErrorPrimeCount.prime_count_bounds hpsi hN (by linarith)
  have hs := sqrt_above_log (X:ℝ) hN (by linarith)
  have hsq := sq_sqrt hN.le
  have hX5 : (5:ℝ) ≤ X := by nlinarith
  have h2 : 2 ∈ twinFullPrimes X := by
    simp only [twinFullPrimes, mem_filter, mem_range]
    have : (4:ℕ) < X := by exact_mod_cast (show (4:ℝ) < X by linarith)
    exact ⟨by omega, Nat.prime_two⟩
  have hcard : ((twinOrdinaryPrimes X).card : ℝ) = (twinFullPrimes X).card - 1 := by
    rw [twinOrdinary_eq_erase, card_erase_of_mem h2, Nat.cast_sub (card_pos.mpr ⟨2, h2⟩)]
    simp
  have hsub := card_le_card (twinFull_subset X)
  have hsplit := card_sdiff_add_card_eq_card (twinFull_subset X)
  have h3 := primesAtMost_sdiff_card X
  have hA : ((primesAtMost (X:ℝ)).card : ℝ) ≤ (twinFullPrimes X).card + 3 := by
    have : (primesAtMost (X:ℝ)).card ≤ (twinFullPrimes X).card + 3 := by omega
    exact_mod_cast this
  have hB : ((twinFullPrimes X).card : ℝ) ≤ (primesAtMost (X:ℝ)).card := by exact_mod_cast hsub
  have hbig : 4 ≤ 0.48*X/log X^2 := by
    have h1 : (10:ℝ)^22*log X^2 ≤ X := by
      have := mul_le_mul hs hs (by positivity) (sqrt_nonneg _)
      rw [Real.mul_self_sqrt hN.le] at this
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (log X)]
  constructor
  · rw [hcard]; linarith [h.1]
  · rw [hcard]
    have : X/log X + 1.28*X/log X^2 ≤ (1+2/log X)*X/log X := by
      field_simp
      nlinarith
    linarith [h.2]
theorem twin_modEq_iff {d p : ℕ} (hd : 2 ≤ d) : Nat.ModEq d (p*1) (d-2) ↔ d ∣ p + 2 := by
  rw [mul_one, Nat.modEq_iff_dvd, Nat.cast_sub hd]
  rw [show ((d:ℤ) - (2:ℕ) - p) = (d:ℤ) - ((p+2 : ℕ):ℤ) by push_cast; ring]
  rw [dvd_sub_right (dvd_refl _), Int.natCast_dvd_natCast]
theorem twin_residue_coprime {d : ℕ} (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d) : (d-2).Coprime d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d-2, by omega⟩
  rw [Nat.add_sub_cancel, Nat.coprime_self_add_right]
  exact ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)).symm
theorem twin_full_AP_character_bound (X d : ℕ) [NeZero d] (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖characterColumn (twinFullPrimes X) χ‖ ≤ E) :
    |(((twinFullPrimes X).filter (fun p => d ∣ p + 2)).card : ℝ) -
      ((twinFullPrimes X).filter (fun p => p.Coprime d)).card / (d.totient : ℝ)| ≤ E := by
  have h := rectangle_nonprincipal (twinFullPrimes X) {1} (d-2) d (twin_residue_coprime hd hodd)
  have hpairs : congruentPairs (twinFullPrimes X) {1} (d-2) d =
      ((twinFullPrimes X).filter (fun p => d ∣ p + 2)) ×ˢ {1} := by
    ext ⟨p, n⟩
    simp only [congruentPairs, mem_filter, mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨hp, rfl⟩, hm⟩
      exact ⟨⟨hp, (twin_modEq_iff (by omega)).mp hm⟩, rfl⟩
    · rintro ⟨⟨hp, hm⟩, rfl⟩
      exact ⟨⟨hp, rfl⟩, (twin_modEq_iff (by omega)).mpr hm⟩
  rw [hpairs, card_product] at h
  have hone (χ : DirichletCharacter ℂ d) : characterColumn {1} χ = 1 := by simp [characterColumn]
  have hfilter : ({1}:Finset ℕ).filter (fun n => n.Coprime d) = {1} := by simp
  simp only [hfilter, card_singleton, mul_one, hone, norm_one, Nat.cast_one] at h
  apply h.trans
  have htot : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [one_div, mul_comm _ (∑ _χ ∈ _, _), ← div_eq_mul_inv, div_le_iff₀ htot]
  refine (Finset.sum_le_card_nsmul _ _ E ?_).trans ?_
  · intro χ hmem
    exact hχ χ (by rintro rfl; simp at hmem)
  rw [nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hE
  exact_mod_cast (card_le_univ _).trans_eq (by rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d])
theorem twin_column_shift (X d : ℕ) (χ : DirichletCharacter ℂ d) :
    ‖characterColumn (twinFullPrimes X) χ‖ ≤ ‖characterColumn (primesAtMost (X:ℝ)) χ‖ + 3 := by
  have hsum : characterColumn (primesAtMost (X:ℝ)) χ =
      characterColumn (primesAtMost (X:ℝ) \ twinFullPrimes X) χ +
        characterColumn (twinFullPrimes X) χ := by
    unfold characterColumn
    rw [Finset.sum_sdiff (twinFull_subset X)]
  have hrest : ‖characterColumn (primesAtMost (X:ℝ) \ twinFullPrimes X) χ‖ ≤ 3 := by
    unfold characterColumn
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ primesAtMost (X:ℝ) \ twinFullPrimes X, (1:ℝ) :=
        sum_le_sum (fun q _ => χ.norm_le_one _)
      _ ≤ 3 := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast primesAtMost_sdiff_card X
  have he : characterColumn (twinFullPrimes X) χ = characterColumn (primesAtMost (X:ℝ)) χ -
      characterColumn (primesAtMost (X:ℝ) \ twinFullPrimes X) χ := by
    rw [hsum]; abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)
theorem twin_AP_of_closed_nonprincipal (X d : ℕ) [NeZero d] (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    (hdX : d ≤ X) (hL : 4600 ≤ log X)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (primesAtMost (X:ℝ)) χ‖ ≤ 4.2*sqrt X*log X) :
    |((twinProgressionPrimes X d).card : ℝ) - (twinOrdinaryPrimes X).card/(d.totient : ℝ)| ≤
      4.4*sqrt X*log X := by
  have hn : X ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log X := by linarith
  have hf := twin_full_AP_character_bound X d hd hodd (E := 4.2*sqrt X*log X + 3) (by positivity)
    (fun χ hχ' => (twin_column_shift X d χ).trans (by linarith [hχ χ hχ']))
  have hprog : (twinFullPrimes X).filter (fun p => d ∣ p + 2) = twinProgressionPrimes X d := by
    ext p
    simp only [twinProgressionPrimes, twinOrdinary_eq_erase, mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, hdv⟩
      refine ⟨⟨?_, hp⟩, hdv⟩
      rintro rfl
      have := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d <;> simp_all
    · rintro ⟨⟨_, hp⟩, hdv⟩
      exact ⟨hp, hdv⟩
  rw [hprog] at hf
  set F := twinFullPrimes X
  set C := (F.filter (fun p => p.Coprime d)).card
  have hdel := deleted_prime_bound F (NeZero.ne d) (fun p hp => (mem_filter.mp hp).2)
  have hCle : (C:ℝ) ≤ F.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have h2 : 2 ∈ F := by
    have hs := sqrt_above_log (X:ℝ) hN (by linarith)
    have hsq := sq_sqrt hN.le
    have hX5 : (5:ℝ) ≤ X := by nlinarith
    have : (4:ℕ) < X := by exact_mod_cast (show (4:ℝ) < X by linarith)
    simp only [F, twinFullPrimes, mem_filter, mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have hord : ((twinOrdinaryPrimes X).card : ℝ) = F.card - 1 := by
    rw [twinOrdinary_eq_erase, card_erase_of_mem h2, Nat.cast_sub (card_pos.mpr ⟨2, h2⟩)]
    simp
  have hphi : (2:ℝ) ≤ d.totient := by
    have hh := Nat.totient_pos.mpr (show 0 < d by omega)
    have hne : d.totient ≠ 1 := by
      intro hh; rcases Nat.totient_eq_one_iff.mp hh with hh|hh <;> omega
    exact_mod_cast (show 2 ≤ d.totient by omega)
  have htot : (0:ℝ) < d.totient := by linarith
  have hlogd : log d ≤ log X := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdX)
  have hω := (primeFactors_card_le d (NeZero.ne d)).trans
    (mul_le_mul_of_nonneg_left hlogd (by norm_num : (0:ℝ) ≤ 2))
  have hcen : |(C:ℝ)/d.totient - (twinOrdinaryPrimes X).card/d.totient| ≤ (2*log X + 1)/2 := by
    rw [← sub_div, abs_div, abs_of_pos htot, hord]
    have : |(C:ℝ) - (F.card - 1)| ≤ 2*log X + 1 := by
      rw [abs_le]; constructor <;> linarith
    exact (div_le_div_of_nonneg_right this htot.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hphi)
  have hs := sqrt_above_log (X:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt X by linarith) hlog
  have htri := abs_sub_le ((twinProgressionPrimes X d).card : ℝ) ((C:ℝ)/d.totient)
    ((twinOrdinaryPrimes X).card/d.totient)
  linarith
end TwinSections
end

section
namespace ChenSections.UpperBranchConductor
open Real Finset UpperErrorRect UpperErrorProjection TailConductor UpperBranchRect
open scoped Classical
theorem rect_to_primitive (N H : ℕ) (D : Finset ℕ) (Z Y y z L : ℝ)
    (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) (hY : 0 ≤ Y) (hH : 10 ≤ log H) (hH' : log H ≤ L/2)
    (hD : ∀ d ∈ D, 0<d ∧ Squarefree d ∧ Odd d ∧ d≤H ∧ d.Coprime N) :
    (∑ d ∈ D, |((rectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)|) ≤
       (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, primitiveColumnCost
         (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
          (fun _ => 1) (fun _ => 1) s r) + 2*((N:ℝ)/Z*Y)*L^2/z := by
  let X := (N:ℝ)/Z
  let Q := primeColumn N Z Y
  let M := semiprimeColumn N Z y
  let value := fun (d:ℕ) => (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖characterColumn Q χ‖*‖characterColumn M χ‖)/(d.totient:ℝ)
  let W := X*Y
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) (hz.le.trans hzZ)
  have hL0 : 0 ≤ L := by linarith
  have hW : 0 ≤ W := mul_nonneg hX hY
  have hH0 : 0 ≤ log H := by linarith
  have hh := TailHarmonic.odd_reciprocal_totient hH D
    (fun d hd => ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2.1⟩)
  have hp := nonprincipal_to_primitive Q M (fun n => (n:ℤ)) (fun n => (n:ℤ))
    (fun _ => 1) (fun _ => 1) H D (fun d hd =>
      ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2.1⟩)
  have heq (d : ℕ) (χ : DirichletCharacter ℂ d) (T : Finset ℕ) :
      column T (fun n:ℕ => (n:ℤ)) (fun _ => (1:ℂ)) χ = characterColumn T χ := by
    simp [column,characterColumn]
  simp_rw [heq] at hp
  have hfloor : (⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ) ≤ W := by
    unfold W; rw [mul_comm X Y]
    exact mul_le_mul (Nat.floor_le hY) (Nat.floor_le hX) (Nat.cast_nonneg _) hY
  have hc (d : ℕ) (hd : d ∈ D) :
      |((rectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)| ≤
        value d + (2*W*L/z)*(1/(d.totient:ℝ)) := by
    obtain ⟨hpos,_,_,hDH,hcop⟩ := hD d hd
    let _ : NeZero d := ⟨hpos.ne'⟩
    have h := rectColumn_error N d hcop.symm Z Y y z hz hzZ hzy
    have hlog := log_le_log (by exact_mod_cast hpos : 0<(d:ℝ)) (by exact_mod_cast hDH : (d:ℝ)≤H)
    have hw := (UpperProduct.primeFactors_card_le d hpos.ne').trans (show 2*log d ≤ L by linarith)
    have hp0 : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
    apply h.trans
    apply add_le_add
    · unfold value; rw [one_div_mul_eq_div]
    · calc
        _ = 2*((⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ))*d.primeFactors.card/(z*d.totient) := by ring
        _ ≤ 2*W*L/(z*d.totient) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hz hp0).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hw (Nat.cast_nonneg _)
            (by positivity)
        _ = _ := by field_simp
  have hsum := sum_le_sum hc
  rw [sum_add_distrib,←mul_sum] at hsum
  apply hsum.trans (add_le_add hp ?_)
  have hsum' := mul_le_mul_of_nonneg_left hh (show 0≤2*W*L/z by positivity)
  apply hsum'.trans
  change (2*W*L/z)*(1.1*log H) ≤ 2*W*L^2/z
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hz.le
  have hw := mul_le_mul_of_nonneg_left (show 1.1*log H ≤ L by linarith) (show 0 ≤ 2*W*L by positivity)
  nlinarith only [hw]
end ChenSections.UpperBranchConductor
end

section
namespace ChenSections.UpperErrorLowCharacter
open UpperErrorProjection UpperErrorRect UpperProduct Finset Real
open scoped Classical
noncomputable def residueSlice (s : Finset ℕ) {d : ℕ} (b : ZMod d) :=
  s.filter (fun n : ℕ => (n:ZMod d) = b)
private theorem sum_units {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (f : ZMod d → ℂ) :
    (∑ u : (ZMod d)ˣ, χ u * f u) = ∑ b : ZMod d, χ b * f b := by
  rw [OAI.Ostmann.sum_units_eq_sum_ite (fun b => χ b * f b)]
  apply sum_congr rfl
  intro b _
  by_cases hb : IsUnit b
  · simp [hb]
  · simp [hb,χ.map_nonunit hb]
private theorem character_column_slices {d : ℕ} [NeZero d] (s : Finset ℕ) (χ : DirichletCharacter ℂ d) :
    characterColumn s χ = ∑ u : (ZMod d)ˣ, χ u * ((residueSlice s (u:ZMod d)).card:ℂ) := by
  rw [sum_units χ (fun b => ((residueSlice s b).card:ℂ))]
  have hc (b : ZMod d) : ((residueSlice s b).card:ℂ) =
      s.sum (fun n : ℕ => if (n:ZMod d) = b then 1 else 0) := by
    simp only [residueSlice,Finset.sum_ite,Finset.sum_const,add_zero,nsmul_eq_mul,mul_one,mul_zero]
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp [mul_ite]
theorem character_from_AP {d : ℕ} [NeZero d] (s : Finset ℕ) (χ : DirichletCharacter ℂ d)
    (hnon : χ ≠ 1) (center E : ℝ)
    (h : ∀ u : (ZMod d)ˣ, |((residueSlice s (u:ZMod d)).card:ℝ)-center| ≤ E) :
    ‖characterColumn s χ‖ ≤ d.totient*E := by
  have hzero : ∑ u : (ZMod d)ˣ, χ u * (center:ℂ) = 0 := by
    rw [sum_units χ (fun _ => (center:ℂ)),←sum_mul,MulChar.sum_eq_zero_of_ne_one hnon,zero_mul]
  rw [character_column_slices s χ,←sub_zero (∑ u : (ZMod d)ˣ, _),←hzero,←sum_sub_distrib]
  calc
    _ ≤ ∑ u : (ZMod d)ˣ, ‖χ u * ((residueSlice s (u:ZMod d)).card:ℂ) - χ u * center‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _u : (ZMod d)ˣ, E := by
      apply sum_le_sum
      intro u _
      rw [←mul_sub,norm_mul,χ.unit_norm_eq_one,one_mul]
      simpa only [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h u
    _ = _ := by simp [ZMod.card_units_eq_totient]
theorem drop_nonunits {d s₀ : ℕ} [NeZero d] (hs₀ : s₀ ≠ 0) (s : Finset ℕ)
    (hprime : ∀ q ∈ s, q.Prime) (χ : DirichletCharacter ℂ d) :
    ‖characterColumn (s.filter (fun q => q.Coprime s₀)) χ‖ ≤
      ‖characterColumn s χ‖ + s₀.primeFactors.card := by
  let bad := s.filter (fun q => ¬q.Coprime s₀)
  have hsub : bad ⊆ s₀.primeFactors := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    have hp := hprime q hq
    have hqdiv : q ∣ s₀ := by simpa [hp.coprime_iff_not_dvd] using hn
    exact Nat.mem_primeFactors.mpr ⟨hp,hqdiv,hs₀⟩
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun q => q.Coprime s₀)
    (fun q => χ (q:ZMod d))
  change characterColumn _ χ + characterColumn bad χ = characterColumn s χ at hsum
  have hb : ‖characterColumn bad χ‖ ≤ (s₀.primeFactors.card:ℝ) := by
    calc
      _ ≤ ∑ q ∈ bad, ‖χ (q:ZMod d)‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ bad, (1:ℝ) := sum_le_sum (fun q _ => χ.norm_le_one _)
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card hsub
  rw [eq_sub_of_add_eq hsum]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hb)
private theorem strict_closed {d : ℕ} (b : ZMod d) {x : ℝ} (hx : 0 ≤ x) :
    ((residueSlice (primesBelow x) b).card:ℝ) ≤ (residueSlice (primesAtMost x) b).card ∧
    ((residueSlice (primesAtMost x) b).card:ℝ) ≤ (residueSlice (primesBelow x) b).card + 1 := by
  have hsub : residueSlice (primesBelow x) b ⊆ residueSlice (primesAtMost x) b := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hprime,hx'⟩ := mem_primesBelow.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hx'.le)),
      hprime⟩,hb⟩
  have hsub' : residueSlice (primesAtMost x) b ⊆ insert ⌊x⌋₊ (residueSlice (primesBelow x) b) := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hfloor,hprime⟩ := mem_filter.mp hp
    have hp' := Nat.le_of_lt_succ (mem_range.mp hfloor)
    rcases lt_or_eq_of_le hp' with h | h
    · have hr : (p:ℝ) < ⌊x⌋₊ := by exact_mod_cast h
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_primesBelow.mpr
        ⟨hprime,hr.trans_le (Nat.floor_le hx)⟩,hb⟩)
    · exact mem_insert.mpr (Or.inl h)
  refine ⟨by exact_mod_cast card_le_card hsub,?_⟩
  exact_mod_cast (card_le_card hsub').trans (card_insert_le _ _)
private theorem window_count (N : ℕ) {d : ℕ} (b : ZMod d) {Z Y : ℝ} (hZY : Z ≤ Y) (hYN : Y ≤ N) :
    ((residueSlice (primeColumn N Z Y) b).card:ℝ) =
    (residueSlice (primesBelow Y) b).card - (residueSlice (primesBelow Z) b).card := by
  have hsub : residueSlice (primesBelow Z) b ⊆ residueSlice (primesBelow Y) b := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    have h := mem_primesBelow.mp hp
    exact mem_filter.mpr ⟨mem_primesBelow.mpr ⟨h.1,h.2.trans_le hZY⟩,hb⟩
  have heq : residueSlice (primeColumn N Z Y) b =
      residueSlice (primesBelow Y) b \ residueSlice (primesBelow Z) b := by
    ext p
    simp only [primeColumn,residueSlice,mem_filter,mem_sdiff,mem_primesBelow,mem_range]
    constructor
    · rintro ⟨⟨_,hp,hZ,hY⟩,hr⟩
      exact ⟨⟨⟨hp,hY⟩,hr⟩,fun h => hZ.not_gt h.1.2⟩
    · rintro ⟨⟨⟨hp,hY⟩,hr⟩,hZ⟩
      have hpn : (p:ℝ) < N := hY.trans_le hYN
      exact ⟨⟨by exact_mod_cast hpn,hp,le_of_not_gt (fun hh => hZ ⟨⟨hp,hh⟩,hr⟩),hY⟩,hr⟩
  rw [heq, Finset.card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
theorem low_conductor_column (N d s₀ : ℕ) [NeZero d] (hs₀ : s₀ ≠ 0)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) {Z Y centerZ centerY : ℝ}
    (hZ : 1 ≤ Z) (hZY : Z ≤ Y) (hYN : Y ≤ N)
    (hzAP : ∀ b : (ZMod d)ˣ, |((residueSlice (primesAtMost Z) (b:ZMod d)).card:ℝ) - centerZ|
        ≤ 0.64 * sqrt Z * log Z)
    (hyAP : ∀ b : (ZMod d)ˣ, |((residueSlice (primesAtMost Y) (b:ZMod d)).card:ℝ) - centerY|
        ≤ 0.64 * sqrt Y * log Y) :
    ‖characterColumn ((primeColumn N Z Y).filter (fun q => q.Coprime s₀)) χ‖ ≤
      d.totient * (2 + 1.28 * sqrt Y * log Y) + s₀.primeFactors.card := by
  apply (drop_nonunits hs₀ _ (fun q hq => (mem_filter.mp hq).2.1) χ).trans
  apply add_le_add _ le_rfl
  apply character_from_AP _ χ hχ (centerY-centerZ)
  intro b
  rw [window_count N (b:ZMod d) hZY hYN]
  have hz := strict_closed (b:ZMod d) (by linarith : 0 ≤ Z)
  have hy := strict_closed (b:ZMod d) (by linarith : 0 ≤ Y)
  have hmono : 0.64*sqrt Z*log Z ≤ 0.64*sqrt Y*log Y :=
    mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hZY) (by norm_num))
      (log_le_log (by linarith) hZY) (log_nonneg hZ) (by positivity)
  obtain ⟨hzl,hzu⟩ := abs_le.mp (hzAP b)
  obtain ⟨hyl,hyu⟩ := abs_le.mp (hyAP b)
  rw [abs_le]
  constructor <;> linarith [hz.1,hz.2,hy.1,hy.2]
end ChenSections.UpperErrorLowCharacter
end

section
open Set MeasureTheory Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def continuousErrorMass (s : ℝ) : ℝ :=
  s * upperContinuousError s + s * lowerContinuousError s
theorem continuousOn_continuousErrorMass : ContinuousOn continuousErrorMass (Ici 2) :=
  (continuousOn_id.mul (continuousOn_upperContinuousError_Ici 2 (by norm_num))).add
    (continuousOn_id.mul continuousOn_lowerContinuousError)
theorem continuousErrorMass_nonneg (s : ℝ) (hs : 2 ≤ s) : 0 ≤ continuousErrorMass s := by
  exact add_nonneg
    (mul_nonneg (by linarith) (upperContinuousError_bounds s (by linarith)).1)
    (mul_nonneg (by linarith) (lowerContinuousError_bounds s hs).1)
theorem antitoneOn_continuousErrorMass : AntitoneOn continuousErrorMass (Ici 2) := by
  intro s hs t ht hst
  exact add_le_add
    (antitoneOn_mul_upperContinuousError (by change 1 < s; linarith [show 2 ≤ s from hs])
      (by change 1 < t; linarith [show 2 ≤ t from ht]) hst)
    (antitoneOn_mul_lowerContinuousError hs ht hst)
theorem tendsto_continuousErrorMass_zero : Tendsto continuousErrorMass atTop (𝓝 0) := by
  unfold continuousErrorMass
  simpa only [add_zero] using
    tendsto_mul_upperContinuousError_zero.add tendsto_mul_lowerContinuousError_zero
theorem intervalIntegrable_continuousErrorMass (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable continuousErrorMass volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact continuousOn_continuousErrorMass.mono (fun _ ht => ha.trans ht.1)
theorem hasDerivAt_continuousErrorMass (s : ℝ) (hs : 3 < s) :
    HasDerivAt continuousErrorMass
      (-(upperContinuousError (s - 1) + lowerContinuousError (s - 1))) s := by
  convert! (hasDerivAt_mul_upperContinuousError s hs).add
    (hasDerivAt_mul_lowerContinuousError s (by linarith)) using 1
  ring
theorem hasDerivAt_mul_continuousErrorMass (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun t => (t - 1) * continuousErrorMass t)
      (continuousErrorMass s - continuousErrorMass (s - 1)) s := by
  convert! ((hasDerivAt_id s).sub_const 1).mul
    (hasDerivAt_continuousErrorMass s hs) using 1
  dsimp [continuousErrorMass]
  ring
theorem continuousErrorMass_pairing (s : ℝ) (hs : 3 ≤ s) :
    (s - 1) * continuousErrorMass s - (∫ t in (s - 1)..s, continuousErrorMass t) =
      2 * continuousErrorMass 3 - (∫ t in (2 : ℝ)..3, continuousErrorMass t) := by
  have hi23 := intervalIntegrable_continuousErrorMass 2 3 le_rfl (by norm_num)
  have hi3s := intervalIntegrable_continuousErrorMass 3 s (by norm_num) hs
  have hi2m := intervalIntegrable_continuousErrorMass 2 (s - 1) le_rfl (by linarith)
  have hims := intervalIntegrable_continuousErrorMass (s - 1) s (by linarith) (by linarith)
  have hshift : IntervalIntegrable (fun t => continuousErrorMass (t - 1)) volume 3 s := by
    convert! hi2m.comp_sub_right 1 using 1 <;> ring
  have hc : ContinuousOn (fun t => (t - 1) * continuousErrorMass t) (Icc 3 s) :=
    (continuousOn_id.sub continuousOn_const).mul
      (continuousOn_continuousErrorMass.mono (fun t ht => by change 2 ≤ t; linarith [ht.1]))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc
    (fun t ht => hasDerivAt_mul_continuousErrorMass t ht.1) (hi3s.sub hshift)
  rw [intervalIntegral.integral_sub hi3s hshift,
    intervalIntegral.integral_comp_sub_right] at hftc
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num] at hftc
  have h1 := intervalIntegral.integral_add_adjacent_intervals hi23 hi3s
  have h2 := intervalIntegral.integral_add_adjacent_intervals hi2m hims
  linarith
theorem continuousErrorMass_pairing_nonneg :
    0 ≤ 2 * continuousErrorMass 3 - (∫ t in (2 : ℝ)..3, continuousErrorMass t) := by
  have hlim : Tendsto (fun s : ℝ => -continuousErrorMass (s - 1)) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg, neg_zero, Function.comp_apply, id_eq] using (tendsto_continuousErrorMass_zero.comp (tendsto_atTop_add_const_right _ (-1)
      tendsto_id)).neg
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
  rw [← continuousErrorMass_pairing s hs]
  have hi := intervalIntegrable_continuousErrorMass (s - 1) s (by linarith) (by linarith)
  have hbound := intervalIntegral.integral_mono_on (show s - 1 ≤ s by linarith) hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => continuousErrorMass (s - 1)) volume (s - 1) s)
    (fun t ht => antitoneOn_continuousErrorMass (by change 2 ≤ s - 1; linarith)
      (by change 2 ≤ t; linarith [ht.1]) ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hn := mul_nonneg (show 0 ≤ s - 1 by linarith) (continuousErrorMass_nonneg s (by linarith))
  nlinarith
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchLowConductor
open Real Finset DirichletCharacter PrimitiveCharacters TailConductor UpperErrorRect UpperErrorProjection
open UpperErrorLowCharacter UpperProduct
open scoped Classical
theorem column_supports (N : ℕ) (Z Y y : ℝ) :
    primeColumn N Z Y ⊆ Finset.Icc 1 ⌊Y⌋₊ ∧
    semiprimeColumn N Z y ⊆ Finset.Icc 1 ⌊(N:ℝ)/Z⌋₊ := by
  constructor
  · intro q hq
    obtain ⟨_,hp,_,hu⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hu.le⟩
  · intro n hn
    obtain ⟨_,hu,r,w,hr,hw,_,_,rfl⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨Nat.mul_pos hr.pos hw.pos,Nat.le_floor hu⟩
private theorem masked_column (S : Finset ℕ) (s : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :
    column S (fun n:ℕ => (n:ℤ)) (mask s (fun n:ℕ => (n:ℤ)) (fun _ => 1)) χ =
    characterColumn (S.filter (fun n => n.Coprime s)) χ := by
  classical
  unfold column mask characterColumn
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  have hc : IsCoprime (n:ℤ) (s:ℤ) ↔ n.Coprime s := by norm_cast
  by_cases h : n.Coprime s <;> simp [hc,h]
def PrimeAPEndpoint (x : ℝ) (r : ℕ) : Prop :=
  ∃ center : ℝ, ∀ b : (ZMod r)ˣ,
    |((residueSlice (primesAtMost x) (b:ZMod r)).card:ℝ)-center| ≤ 0.64*sqrt x*log x
theorem low_conductor_total_of_columns (N H : ℕ) {Z Y y R : ℝ} (A : ℝ)
    (hZ : 1 ≤ Z) (hR : 0 ≤ R) (hH : 10 ≤ log H) (hA : 0≤A)
    (hchar : ∀ (s r : ℕ), 0<s → 1<r → (r:ℝ)<R → ∀ χ ∈ primitiveFamily r,
      ‖characterColumn ((primeColumn N Z Y).filter (fun q => q.Coprime s)) χ‖ ≤ r.totient*A+s.primeFactors.card) :
    (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R), primitiveColumnCost
      (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
      (fun _ => 1) (fun _ => 1) s r) ≤
      1.1*((N:ℝ)/Z)*log H*(A*R^2+2*log H*R) := by
  let X := (N:ℝ)/Z
  let M := semiprimeColumn N Z y
  let Q := primeColumn N Z Y
  let F := fun s => (conductors H s).filter (fun r:ℕ => (r:ℝ)<R)
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hH0 : 0 ≤ log H := by linarith
  have hF (s r : ℕ) (hr : r ∈ F s) : 1<r ∧ (r:ℝ)<R :=
    ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1,(mem_filter.mp hr).2⟩
  have hS (s : ℕ) (hs : s ∈ cofactors H) : Squarefree s ∧ Odd s ∧ s ≤ H :=
    ⟨(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2,(mem_Icc.mp (mem_filter.mp hs).1).2⟩
  have htcard : M.card ≤ ⌊X⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card (column_supports N Z Y y).2
  have htr (s : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :
      ‖column M (fun n:ℕ => (n:ℤ)) (mask s (fun n:ℕ => (n:ℤ)) (fun _ => 1)) χ‖ ≤ X := by
    rw [masked_column]
    unfold characterColumn
    calc
      _ ≤ ∑ n ∈ M.filter (fun n => n.Coprime s), ‖χ (n:ZMod r)‖ := norm_sum_le ..
      _ ≤ ∑ _n ∈ M.filter (fun n => n.Coprime s), (1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
      _ ≤ X := by
        simp only [sum_const,nsmul_one]
        exact (Nat.cast_le.mpr ((card_filter_le ..).trans htcard)).trans (Nat.floor_le hX)
  have hcost (s : ℕ) (hs : s ∈ cofactors H) (r : ℕ) (hr : r ∈ F s) :
      primitiveColumnCost Q M (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r ≤
        ((R*A+2*log H)*X)/(s.totient:ℝ) := by
    obtain ⟨hr1,hrR⟩ := hF s r hr
    have hspos := (mem_Icc.mp (mem_filter.mp hs).1).1
    let _ : NeZero r := ⟨by omega⟩
    have hfac := UpperProduct.primeFactors_card_le s (by omega)
    have hlog := log_le_log (by exact_mod_cast hspos : 0<(s:ℝ)) (by exact_mod_cast (hS s hs).2.2 : (s:ℝ)≤H)
    have hphi : (r.totient:ℝ) ≤ R := (Nat.cast_le.mpr (Nat.totient_le r)).trans hrR.le
    have hqbound (χ : DirichletCharacter ℂ r) (hc : χ ∈ primitiveFamily r) :
        ‖column Q (fun n:ℕ => (n:ℤ)) (mask s (fun n:ℕ => (n:ℤ)) (fun _ => 1)) χ‖ ≤ R*A+2*log H := by
      rw [masked_column]
      have h := hchar s r hspos hr1 hrR χ hc
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hphi hA) (by linarith))
    have hcharcount : (primitiveFamily r).card ≤ r.totient := by
      simpa only [Finset.card_univ,←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_card (subset_univ (primitiveFamily r))
    have htot : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<r)
    unfold primitiveColumnCost
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (div_le_iff₀ htot).mpr
    calc
      _ ≤ ∑ _χ ∈ primitiveFamily r, (R*A+2*log H)*X := sum_le_sum (fun χ hχ =>
        mul_le_mul (hqbound χ hχ) (htr s χ) (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_comm ((R*A+2*log H)*X) _]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcharcount) (by positivity)
  have hcount (s : ℕ) : ((F s).card:ℝ) ≤ R := by
    have hs : F s ⊆ Finset.Icc 1 ⌊R⌋₊ :=
      fun r hr => mem_Icc.mpr ⟨(hF s r hr).1.le,Nat.le_floor (hF s r hr).2.le⟩
    exact (Nat.cast_le.mpr (show (F s).card ≤ ⌊R⌋₊ by simpa [Nat.card_Icc] using card_le_card hs)).trans
      (Nat.floor_le hR)
  have hB : 0 ≤ (R*A+2*log H)*X := by positivity
  have hsum (s : ℕ) (hs : s ∈ cofactors H) :
      (∑ r ∈ F s, primitiveColumnCost Q M (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r) ≤
      ((R*A+2*log H)*X*R)*(1/(s.totient:ℝ)) := by
    apply (sum_le_sum (hcost s hs)).trans
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ R*(((R*A+2*log H)*X)/(s.totient:ℝ)) :=
        mul_le_mul_of_nonneg_right (hcount s) (div_nonneg hB (Nat.cast_nonneg _))
      _ = _ := by ring
  have h := sum_le_sum hsum
  rw [←mul_sum] at h
  apply h.trans
  have hmass := TailHarmonic.odd_reciprocal_totient hH (cofactors H) hS
  exact (mul_le_mul_of_nonneg_left hmass (mul_nonneg hB hR)).trans_eq (by dsimp only [X]; ring)
theorem low_conductor_total (N H : ℕ) {Z Y y R : ℝ}
    (hZ : 1 ≤ Z) (hZY : Z ≤ Y) (hYN : Y ≤ N) (hR : 0 ≤ R) (hH : 10 ≤ log H)
    (hap : ∀ r : ℕ, 1<r → (r:ℝ)<R → PrimeAPEndpoint Z r ∧ PrimeAPEndpoint Y r) :
    (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R), primitiveColumnCost
      (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
      (fun _ => 1) (fun _ => 1) s r) ≤
      1.1*((N:ℝ)/Z)*log H*((2+1.28*sqrt Y*log Y)*R^2+2*log H*R) := by
  have hln := log_nonneg (hZ.trans hZY)
  apply low_conductor_total_of_columns N H _ hZ hR hH (by positivity)
  intro s r hs hr hrR χ hc
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨⟨z0,hz0⟩,⟨y0,hy0⟩⟩ := hap r hr hrR
  have hprim : χ.IsPrimitive := by simpa [primitiveFamily] using hc
  have hne : χ≠1 := by intro h; subst χ; change (1 : DirichletCharacter ℂ r).conductor=r at hprim; rw [conductor_one] at hprim; omega
  exact low_conductor_column N r s hs.ne' χ hne hZ hZY hYN hz0 hy0
end ChenSections.UpperBranchLowConductor
end

section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem continuousErrorMass_initial (s : ℝ) (hs : 2 ≤ s) (hs3 : s ≤ 3) :
    continuousErrorMass s = linearSieveInitialConstant + 2 * lowerContinuousError 2 - 2 -
      linearSieveInitialConstant * Real.log (s - 1) := by
  unfold continuousErrorMass
  rw [mul_upperContinuousError_initial s (by linarith) hs3,
    mul_lowerContinuousError_initial s hs (by linarith)]
  ring
theorem continuousErrorMass_pairing_initial :
    2 * continuousErrorMass 3 - (∫ t in (2 : ℝ)..3, continuousErrorMass t) =
      2 * lowerContinuousError 2 - 2 := by
  let A := linearSieveInitialConstant
  let B := 2 * lowerContinuousError 2 - 2
  let f : ℝ → ℝ := fun t => (A + B) * t - A * ((t - 1) * Real.log (t - 1) - (t - 1))
  have hd : ∀ t ∈ uIcc (2 : ℝ) 3, HasDerivAt f (continuousErrorMass t) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    have ht0 : t - 1 ≠ 0 := by linarith [ht.1]
    have hsub := (hasDerivAt_id t).sub_const 1
    have hlog := (Real.hasDerivAt_log ht0).comp t hsub
    have h := ((hasDerivAt_id t).const_mul (A + B)).sub
      (((hsub.mul hlog).sub hsub).const_mul A)
    convert! h using 1
    rw [continuousErrorMass_initial t ht.1 ht.2]
    dsimp [A, B]
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_continuousErrorMass 2 3 le_rfl (by norm_num))
  rw [hi, continuousErrorMass_initial 3 (by norm_num) le_rfl]
  norm_num [f, A, B]
  ring
theorem lowerContinuousError_two : lowerContinuousError 2 = 1 := by
  have h := continuousErrorMass_pairing_nonneg
  rw [continuousErrorMass_pairing_initial] at h
  have hle := (lowerContinuousError_bounds 2 le_rfl).2
  linarith
theorem continuousErrorMass_pairing_zero (s : ℝ) (hs : 3 ≤ s) :
    (s - 1) * continuousErrorMass s = ∫ t in (s - 1)..s, continuousErrorMass t := by
  have h := continuousErrorMass_pairing s hs
  rw [continuousErrorMass_pairing_initial, lowerContinuousError_two] at h
  linarith
theorem lowerContinuousError_initial (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    lowerContinuousError s = 1 - linearSieveInitialConstant * Real.log (s - 1) / s := by
  have h := mul_lowerContinuousError_initial s hs hs4
  rw [lowerContinuousError_two] at h
  have hs0 : s ≠ 0 := by linarith
  field_simp
  nlinarith
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchCharacterWindow
open Real Finset UpperProduct UpperErrorProjection UpperErrorRect UpperErrorLowCharacter PrimitiveCharacters
open scoped Classical
private theorem mem_closed {x : ℝ} {p : ℕ} (hx : 0≤x) :
    p ∈ primesAtMost x ↔ p.Prime ∧ (p:ℝ)≤x := by
  simp [primesAtMost,Nat.le_floor_iff hx,and_comm]
private theorem strict_prefix {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (x : ℝ) (hx : 0≤x) : ‖characterColumn (primesBelow x) χ‖ ≤ ‖characterColumn (primesAtMost x) χ‖+1 := by
  have hsub : primesBelow x ⊆ primesAtMost x := by
    intro p hp
    obtain ⟨hpr,hpx⟩ := mem_primesBelow.mp hp
    exact (mem_closed hx).mpr ⟨hpr,hpx.le⟩
  have hone : ((primesAtMost x) \ primesBelow x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have loc {n : ℕ} (hn : n ∈ primesAtMost x \ primesBelow x) : (n:ℝ)=x := by
      obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hn
      obtain ⟨hpr,hle⟩ := (mem_closed hx).mp hmem
      exact le_antisymm hle (le_of_not_gt (fun h => hnot (mem_primesBelow.mpr ⟨hpr,h⟩)))
    exact_mod_cast (loc hp).trans (loc hq).symm
  have hadd := Finset.sum_sdiff hsub (f:=fun n : ℕ => χ (n:ZMod r))
  change characterColumn (primesAtMost x \ primesBelow x) χ + characterColumn (primesBelow x) χ =
    characterColumn (primesAtMost x) χ at hadd
  have hnorm : ‖characterColumn (primesAtMost x \ primesBelow x) χ‖ ≤ 1 := by
    unfold characterColumn
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (s:=primesAtMost x \ primesBelow x) (fun p hp => χ.norm_le_one (p:ZMod r))).trans
    simpa using (Nat.cast_le.mpr hone : (((primesAtMost x) \ primesBelow x).card:ℝ) ≤ (1:ℕ))
  rw [show characterColumn (primesBelow x) χ = characterColumn (primesAtMost x) χ -
    characterColumn (primesAtMost x \ primesBelow x) χ by rw [←hadd]; abel]
  exact (norm_sub_le ..).trans (add_le_add le_rfl hnorm)
theorem rectangle_character_bound (N r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    {Z Y : ℝ} (hZ : 1≤Z) (hZY : Z≤Y) (hYN : Y≤N)
    (hleft : ‖characterColumn (primesAtMost Z) χ‖ ≤ 5*√Z*log Z)
    (hright : ‖characterColumn (primesAtMost Y) χ‖ ≤ 5*√Y*log Y) :
    ‖characterColumn (primeColumn N Z Y) χ‖ ≤ 2+10*√Y*log Y := by
  have hsub : primesBelow Z ⊆ primesBelow Y := fun p hp =>
    mem_primesBelow.mpr ⟨(mem_primesBelow.mp hp).1,(mem_primesBelow.mp hp).2.trans_le hZY⟩
  have heq : primeColumn N Z Y = primesBelow Y \ primesBelow Z := by
    ext p
    simp only [primeColumn,mem_filter,mem_range,mem_sdiff,mem_primesBelow]
    constructor
    · rintro ⟨_,hp,hz,hy⟩
      exact ⟨⟨hp,hy⟩,fun h => (not_lt_of_ge hz) h.2⟩
    · rintro ⟨⟨hp,hy⟩,hnot⟩
      exact ⟨by exact_mod_cast hy.trans_le hYN,hp,le_of_not_gt (fun h => hnot ⟨hp,h⟩),hy⟩
  have hadd := Finset.sum_sdiff hsub (f:=fun n : ℕ => χ (n:ZMod r))
  change characterColumn (primesBelow Y \ primesBelow Z) χ + characterColumn (primesBelow Z) χ =
    characterColumn (primesBelow Y) χ at hadd
  rw [heq,show characterColumn (primesBelow Y \ primesBelow Z) χ =
    characterColumn (primesBelow Y) χ-characterColumn (primesBelow Z) χ by rw [←hadd]; abel]
  apply (norm_sub_le ..).trans
  have hmono : 5*√Z*log Z ≤ 5*√Y*log Y := mul_le_mul
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hZY) (by norm_num)) (log_le_log (by linarith) hZY)
    (log_nonneg hZ) (by positivity)
  linarith only [strict_prefix χ Z (by linarith),strict_prefix χ Y (by linarith),hleft,hright,hmono]
def CharacterWindows (N : ℕ) (L : ℝ) : Prop :=
  ∀ (Z Y : ℝ), exp (0.089*L)≤Z → Z≤Y → Y≤N → ∀ (s r : ℕ), 0<s → 1<r → (r:ℝ)^2≤Z →
    ∀ χ ∈ primitiveFamily r, ‖characterColumn ((primeColumn N Z Y).filter (fun q => q.Coprime s)) χ‖ ≤
      r.totient*(2+10*sqrt Y*log Y)+s.primeFactors.card
theorem windows_of_prefix (N : ℕ) {L : ℝ} (hL : 4600≤L)
    (hp : ∀ (x:ℝ) (r:ℕ), exp (0.089*L)≤x → x≤N → 1<r → (r:ℝ)^2≤x →
      ∀ χ : DirichletCharacter ℂ r, χ≠1 → ‖characterColumn (primesAtMost x) χ‖≤5*√x*log x) :
    CharacterWindows N L := by
  intro Z Y hz hZY hYN s r hs hr hrZ χ hχ
  let _ : NeZero r := ⟨by omega⟩
  have hZ : 1≤Z := (one_le_exp (by linarith : 0≤0.089*L)).trans hz
  have hprim : χ.IsPrimitive := by simpa [primitiveFamily] using hχ
  have hne : χ≠1 := by intro h; subst χ; change (1:DirichletCharacter ℂ r).conductor=r at hprim; rw [DirichletCharacter.conductor_one] at hprim; omega
  have h := rectangle_character_bound N r χ hZ hZY hYN
    (hp Z r hz (hZY.trans hYN) hr hrZ χ hne) (hp Y r (hz.trans hZY) hYN hr (hrZ.trans hZY) χ hne)
  have hdrop := drop_nonunits hs.ne' (primeColumn N Z Y) (fun q hq => (mem_filter.mp hq).2.1) χ
  apply hdrop.trans
  apply add_le_add _ le_rfl
  apply h.trans
  have hph : (1:ℝ)≤r.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<r))
  exact le_mul_of_one_le_left (by have := log_nonneg (hZ.trans hZY); positivity) hph
end ChenSections.UpperBranchCharacterWindow
end

section
namespace ChenSections.UpperBranchRawAP
open Real Finset UpperErrorLowCharacter UpperErrorProof UpperBranchLowConductor UpperProduct
def UniformAP (center : ℝ → ℝ) : Prop :=
  ∀ (x:ℝ) (r:ℕ), 409.4 ≤ log x → 0<x → 3≤r → (r:ℝ)^2≤x →
    ∀ b : (ZMod r)ˣ, |((residueSlice (primesAtMost x) (b:ZMod r)).card:ℝ)-
        center x/(r.totient:ℝ)| ≤ UpperErrors.qPlus (log x)*√x*log x
theorem switched_endpoint {center : ℝ → ℝ} (hAP : UniformAP center) {L x : ℝ} {r : ℕ}
    (hL : 4600 ≤ L) (hx : exp (0.089*L) ≤ x) (hr : 1<r) (hrx : (r:ℝ)^2≤x) :
    PrimeAPEndpoint x r := by
  have hx0 := (exp_pos _).trans_le hx
  have hl := log_le_log (exp_pos _) hx
  rw [log_exp] at hl
  have h409 : 409.4 ≤ log x := by linarith
  by_cases h2 : r=2
  · subst r
    refine ⟨((residueSlice (primesAtMost x) (1:ZMod 2)).card:ℝ),?_⟩
    intro b
    have he : b = 1 := by decide +revert
    rw [he]; simp only [Units.val_one,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (by linarith)
  · refine ⟨center x/(r.totient:ℝ),fun b => (hAP x r h409 hx0 (by omega) hrx b).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (UpperErrors.qPlus_switched_range _ h409).le (sqrt_nonneg _)) (by linarith)
theorem closed_primes {N : ℕ} (h : ¬N.Prime) : primesAtMost (N:ℝ)=fullPrimes N := by
  ext p
  simp only [primesAtMost,fullPrimes,mem_filter,mem_range,Nat.floor_natCast,Nat.lt_succ_iff]
  exact ⟨fun ⟨hp,hpr⟩ => ⟨lt_of_le_of_ne hp (fun hh => h (hh ▸ hpr)),hpr⟩,fun ⟨hp,hpr⟩ => ⟨hp.le,hpr⟩⟩
theorem ordinary_ap_coarse {center : ℝ → ℝ} (hAP : UniformAP center) {N d : ℕ}
    (hN : N≠0) (hNp : ¬N.Prime) (he : Even N) (hL : 4600 ≤ log N) (hd : 0<d)
    (hdsq : (d:ℝ)^2≤N) (hc : d.Coprime N)
    (hpi : |((primesAtMost (N:ℝ)).card:ℝ)-center N| ≤ 0.34*√N*log N+1) :
    |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤
         0.36*√N*log N := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL0 : 0<log (N:ℝ) := by linarith
  by_cases h1 : d=1
  · subst d; simp; positivity
  have h2 : d≠2 := by
    rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
  have hphi : 2 ≤ d.totient := by
    have h := Nat.totient_pos.mpr hd
    have hn : d.totient≠1 := by intro hh; rcases Nat.totient_eq_one_iff.mp hh with h|h <;> contradiction
    omega
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime N d).mpr hc.symm
  have hraw := hAP (N:ℝ) d (by linarith) hN0 (by omega) hdsq u
  have heq : residueSlice (primesAtMost (N:ℝ)) (u:ZMod d)=fullProgressionPrimes N d := by
    ext p; rw [residueSlice,mem_filter,closed_primes hNp,progression_mem_iff]
    simp only [fullPrimes,mem_filter,mem_range,hu,ZMod.natCast_eq_natCast_iff]; tauto
  rw [heq] at hraw
  rw [closed_primes hNp] at hpi
  have h := progression_recenter hN hphi (center N) _ _ hraw hpi
  apply h.trans
  have hs : 1000 ≤ √(N:ℝ) := by
    have h' := UpperProduct.sqrt_above_log N hN0 (by linarith)
    linarith
  have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (UpperErrors.qPlus_upper_range (log N) hL).le (sqrt_nonneg (N:ℝ))) hL0.le
  have hF := UpperProduct.primeFactors_card_le N hN
  nlinarith only [hA,hF,mul_le_mul_of_nonneg_right hs hL0.le,hL]
theorem ordinary_ap {center : ℝ → ℝ} (hAP : UniformAP center) (N : ℕ) (hN : N≠0)
    (he : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hpi : |((primesAtMost (N:ℝ)).card:ℝ)-center N| ≤ √N*L/(8*Real.pi))
    (d : ℕ) (hd : d ∈ Finset.Icc 1 ⌊√N/(L^3*√L)⌋₊) (hc : d.Coprime N) :
    |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ 0.195*√N*L := by
  have hL0 : 0<L := by linarith
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hN2 : N≠2 := by rintro rfl; norm_num at hlog; linarith [log_two_lt_d9]
  have hNp : ¬N.Prime := by
    intro hpr
    have h := (Nat.dvd_prime hpr).mp (even_iff_two_dvd.mp he)
    omega
  have hdpos := (mem_Icc.mp hd).1
  by_cases h1 : d=1
  · subst d; simp; positivity
  have h2 : d≠2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
  have hphi : 2 ≤ d.totient := by
    have h := Nat.totient_pos.mpr hdpos
    have hn : d.totient≠1 := by intro hh; rcases Nat.totient_eq_one_iff.mp hh with h|h <;> contradiction
    omega
  have hbound := (Nat.cast_le.mpr (mem_Icc.mp hd).2 : (d:ℝ) ≤ (⌊√N/(L^3*√L)⌋₊:ℝ)).trans
    (Nat.floor_le (by positivity))
  have hsqrt : 1 ≤ √L := (one_le_sqrt).mpr (by linarith)
  have hl3 : 1 ≤ L^3 := one_le_pow₀ (by linarith : 1≤L)
  have hd' := hbound.trans (div_le_self (sqrt_nonneg _) (one_le_mul_of_one_le_of_one_le hl3 hsqrt))
  have hdsq : (d:ℝ)^2 ≤ N := (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2).trans_eq (sq_sqrt hN0.le)
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime N d).mpr hc.symm
  have hraw := hAP (N:ℝ) d (by linarith) hN0 (by omega) hdsq u
  have heq : residueSlice (primesAtMost (N:ℝ)) (u:ZMod d) = fullProgressionPrimes N d := by
    ext p
    rw [residueSlice,mem_filter,closed_primes hNp,progression_mem_iff]
    simp only [fullPrimes,mem_filter,mem_range,hu,ZMod.natCast_eq_natCast_iff]
    tauto
  rw [heq] at hraw
  rw [closed_primes hNp] at hpi
  simpa only [hlog] using ordinary_ap_from_prime_estimates hN hphi (hlog ▸ hL) (center N) hraw (hlog ▸ hpi)
end ChenSections.UpperBranchRawAP
end

section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def upperLinearSieveFunction (s : ℝ) : ℝ := 1 + upperContinuousError s
noncomputable def lowerLinearSieveFunction (s : ℝ) : ℝ := 1 - lowerContinuousError s
theorem upperLinearSieveFunction_ge_one (s : ℝ) (hs : 1 < s) :
    1 ≤ upperLinearSieveFunction s := by
  have h := (upperContinuousError_bounds s hs).1
  dsimp [upperLinearSieveFunction]
  linarith
theorem lowerLinearSieveFunction_bounds (s : ℝ) (hs : 2 ≤ s) :
    0 ≤ lowerLinearSieveFunction s ∧ lowerLinearSieveFunction s ≤ 1 := by
  have h := lowerContinuousError_bounds s hs
  dsimp [lowerLinearSieveFunction]
  constructor <;> linarith [h.1, h.2]
theorem upperLinearSieveFunction_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    upperLinearSieveFunction s = linearSieveInitialConstant / s := by
  unfold upperLinearSieveFunction
  rw [upperContinuousError_initial s hs hs3]
  ring
theorem lowerLinearSieveFunction_initial (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    lowerLinearSieveFunction s = linearSieveInitialConstant * Real.log (s - 1) / s := by
  unfold lowerLinearSieveFunction
  rw [lowerContinuousError_initial s hs hs4]
  ring
theorem lowerLinearSieveFunction_two : lowerLinearSieveFunction 2 = 0 := by
  simp [lowerLinearSieveFunction, lowerContinuousError_two]
theorem continuousOn_upperLinearSieveFunction :
    ContinuousOn upperLinearSieveFunction (Ioi 1) :=
  continuousOn_const.add continuousOn_upperContinuousError
theorem continuousOn_lowerLinearSieveFunction :
    ContinuousOn lowerLinearSieveFunction (Ici 2) :=
  continuousOn_const.sub continuousOn_lowerContinuousError
theorem tendsto_upperLinearSieveFunction_one :
    Tendsto upperLinearSieveFunction atTop (𝓝 1) := by
  unfold upperLinearSieveFunction
  simpa only [add_zero] using tendsto_const_nhds.add tendsto_upperContinuousError_zero
theorem tendsto_lowerLinearSieveFunction_one :
    Tendsto lowerLinearSieveFunction atTop (𝓝 1) := by
  unfold lowerLinearSieveFunction
  simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_lowerContinuousError_zero
theorem hasDerivAt_mul_upperLinearSieveFunction (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun t => t * upperLinearSieveFunction t) (lowerLinearSieveFunction (s - 1)) s := by
  convert! (hasDerivAt_id s).add (hasDerivAt_mul_upperContinuousError s hs) using 1
  funext t
  dsimp [upperLinearSieveFunction]
  ring
theorem hasDerivAt_mul_lowerLinearSieveFunction (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun t => t * lowerLinearSieveFunction t) (upperLinearSieveFunction (s - 1)) s := by
  convert! (hasDerivAt_id s).sub (hasDerivAt_mul_lowerContinuousError s hs) using 1
  · funext t
    dsimp [lowerLinearSieveFunction]
    ring
  · dsimp [upperLinearSieveFunction]
    ring
end Chen.LinearSieve
end

section
namespace ChenSections.UpperBranchBlockBudget
open Real Finset TailConductor UpperBranchRect UpperBranchSwitchAssembly UpperErrorRect
open UpperBranchLowConductor
def SmallCharacterWindows (N : ℕ) (L : ℝ) : Prop :=
  ∀ Z Y : ℝ, exp (0.089*L) ≤ Z → Z ≤ Y → Y ≤ N →
    ∀ s r : ℕ, 0 < s → 1 < r → (r:ℝ)^2 ≤ Z → log r ≤ 0.167*log Z →
    ∀ χ ∈ PrimitiveCharacters.primitiveFamily r,
      ‖UpperErrorProjection.characterColumn
        ((primeColumn N Z Y).filter (fun q => q.Coprime s)) χ‖ ≤
        r.totient*(2+10*√Y*log Y) + s.primeFactors.card
theorem block_error_of_small_windows (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N)
    (hwin : SmallCharacterWindows N L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    blockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let Z := blockStart z i
  let Y := blockEnd z y i
  let X := (N:ℝ)/Z
  let W := X*Y
  let H := ⌊√N/L^6⌋₊
  let R := exp (log Y/6)
  let value := fun s r => primitiveColumnCost (primeColumn N Z Y) (semiprimeColumn N Z y)
        (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r
  have hL0 : 0 < L := by linarith
  have hz : 1 ≤ z := one_le_exp (by positivity)
  obtain ⟨hzZ,hZY,hYy,hYX,ht,ht',hRZ,hW⟩ := UpperBranchGeometry.occupied_geometry N hN hlog hL i hi
  change z ≤ Z at hzZ
  change Z < Y at hZY
  change Y ≤ y at hYy
  change Y ≤ X at hYX
  change 0.089*L ≤ log Y at ht
  change log Y ≤ L at ht'
  change exp (log Y/3) ≤ Z at hRZ
  change W ≤ 1.0001*N at hW
  have hYpos : 0 < Y := (zero_lt_one.trans_le (hz.trans hzZ)).trans hZY
  have hXpos := hYpos.trans_le hYX
  have hWpos : 0 < W := mul_pos hXpos hYpos
  have hHN := UpperBranchGeometry.modulus_level N hN hlog hL
  change 10 ≤ log H ∧ log H ≤ L/2 at hHN
  have hHnn : 0 ≤ log H := by linarith [hHN.1]
  have hR1 : 1 ≤ R := one_le_exp (by linarith)
  have hYN : Y ≤ N := hYy.trans (by rw [←exp_log hN,hlog]; exact exp_le_exp.mpr (by linarith))
  have hrZ (r : ℕ) (hrR : (r:ℝ)<R) : (r:ℝ)^2 ≤ Z := by
    have hr' : (r:ℝ)^2 ≤ exp (log Y/3) := by
      have h : (r:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrR.le _
      apply h.trans_eq
      rw [show R^2=exp ((2:ℕ)*(log Y/6)) by rw [exp_nat_mul]]
      congr 1; push_cast; ring
    exact hr'.trans hRZ
  have hlogY := log_nonneg (hz.trans (hzZ.trans hZY.le))
  have hZpos : 0 < Z := zero_lt_one.trans_le (hz.trans hzZ)
  have hratio := log_le_log hYpos (show Y ≤ 1.0001*Z from min_le_left _ _)
  rw [log_mul (by norm_num) hZpos.ne'] at hratio
  have hZlog := log_le_log (exp_pos _) hzZ
  change log (exp (0.089*L)) ≤ log Z at hZlog
  rw [log_exp] at hZlog
  have hsmall (r : ℕ) (hr : 1 < r) (hrR : (r:ℝ) < R) : log r ≤ 0.167*log Z := by
    have hrlog := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hr : 0 < (r:ℝ)) hrR.le
    change log r ≤ log (exp (log Y/6)) at hrlog
    rw [log_exp] at hrlog
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]
  have hl := low_conductor_total_of_columns N H (y:=y) (2+10*√Y*log Y) (hz.trans hzZ)
    (zero_le_one.trans hR1) hHN.1 (by positivity) (fun s r hs hr hrR χ hc =>
      hwin Z Y hzZ hZY.le hYN s r hs hr (hrZ r hrR) (hsmall r hr hrR) χ hc)
  have hsqrt : exp (log Y/2)=√Y := by rw [←log_sqrt hYpos.le,exp_log (sqrt_pos.mpr hYpos)]
  have hthird := log_le_log hYpos hYy
  change log Y ≤ log (exp (L/3)) at hthird
  rw [log_exp] at hthird
  have hln := UpperBranchRectError.low_conductor_budget (X:=X) hXpos.le hL ht (by linarith) hHnn hHN.2
  rw [exp_log hYpos,hsqrt] at hln
  have hlow : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),
      value s r) ≤ 6*W*L^2*exp (-0.089*L/6) := hl.trans hln
  have hYY : (1:ℝ) ≤ Y := hz.trans (hzZ.trans hZY.le)
  have hXX : (1:ℝ) ≤ X := hYY.trans hYX
  have hh := total_large_conductor_nat (show 1 ≤ ⌊Y⌋₊ from Nat.le_floor (by simpa using hYY))
    (show 1 ≤ ⌊X⌋₊ from Nat.le_floor (by simpa using hXX)) (Nat.floor_le hYpos.le) (Nat.floor_le hXpos.le)
    hR1 hHN.1 (primeColumn N Z Y) (semiprimeColumn N Z y) (column_supports N Z Y y).1 (column_supports N Z Y y).2
  rw [mul_comm Y X,add_comm (√Y) (√X)] at hh
  have hhigh' := UpperBranchRectError.high_conductor_budget (X:=X) hL ht
    (show exp (log Y) ≤ X by rw [exp_log hYpos]; exact hYX) hHnn hHN.2
  rw [exp_log hYpos] at hhigh'
  have hhigh : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),
      value s r) ≤ 72*H*√W+18*W*L^2*exp (-0.089*L/6) := by
    apply hh.trans
    dsimp only [W,R]
    linarith only [hhigh']
  have hsplit : (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, value s r) =
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),value s r) +
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),value s r) := by
    rw [←sum_add_distrib]; apply sum_congr rfl
    intro s hs
    simpa only [not_le] using (sum_filter_add_sum_filter_not (conductors H s) (fun r:ℕ => R≤(r:ℝ)) (value s)).symm
  have hraw := UpperBranchConductor.rect_to_primitive N H D Z Y y z L (exp_pos _) hzZ
    (hzZ.trans (hZY.le.trans hYy)) hYpos.le hHN.1 hHN.2 (fun d hd =>
      ⟨(mem_Icc.mp (hD d hd).1).1,(hD d hd).2.1,(hD d hd).2.2.1,(mem_Icc.mp (hD d hd).1).2,(hD d hd).2.2.2⟩)
  change blockError N L D i ≤ (∑ s ∈ cofactors H, ∑ r ∈ conductors H s,value s r)+2*W*L^2/z at hraw
  rw [hsplit] at hraw
  have hz' : 1/z ≤ exp (-0.089*L/6) := by
    rw [one_div,←exp_neg]; exact exp_le_exp.mpr (by linarith)
  have hdel : 2*W*L^2/z ≤ 2*W*L^2*exp (-0.089*L/6) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hz' (by positivity)
  have hnum : blockError N L D i ≤ 72*H*√W + 26*W*L^2*exp (-0.089*L/6) := by
    linarith only [hraw,hlow,hhigh,hdel]
  apply hnum.trans; apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
      (sqrt_le_sqrt hW) (sqrt_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by norm_num)) (sq_nonneg L)) (exp_pos _).le
theorem block_error_of_windows (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N)
    (hwin : UpperBranchCharacterWindow.CharacterWindows N L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    blockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) :=
  block_error_of_small_windows N hN hlog hL D hD
    (fun Z Y hz hZY hYN s r hs hr hrZ _ => hwin Z Y hz hZY hYN s r hs hr hrZ) i hi
theorem block_error (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N)
    (hap : ∀ (x:ℝ) (r:ℕ), exp (0.089*L) ≤ x → x ≤ N → 1<r → (r:ℝ)^2 ≤ x → PrimeAPEndpoint x r)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    blockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) := by
  apply block_error_of_windows N hN hlog hL D hD _ i hi
  intro Z Y hz hZY hYN s r hs hr hrZ χ hc
  let _ : NeZero r := ⟨by omega⟩
  have hZ : 1 ≤ Z := (one_le_exp (by linarith : 0≤0.089*L)).trans hz
  obtain ⟨_,hz0⟩ := hap Z r hz (hZY.trans hYN) hr hrZ
  obtain ⟨_,hy0⟩ := hap Y r (hz.trans hZY) hYN hr (hrZ.trans hZY)
  have hprim : χ.IsPrimitive := by simpa [PrimitiveCharacters.primitiveFamily] using hc
  have hne : χ≠1 := by intro h; subst χ; change (1:DirichletCharacter ℂ r).conductor=r at hprim; rw [DirichletCharacter.conductor_one] at hprim; omega
  have h := UpperErrorLowCharacter.low_conductor_column N r s hs.ne' χ hne hZ hZY hYN hz0 hy0
  have hlogY := log_nonneg (hZ.trans hZY)
  apply h.trans
  gcongr; norm_num
end ChenSections.UpperBranchBlockBudget
end

section
open Set
namespace Chen.LinearSieve
theorem hasDerivAt_upperContinuousError (s : ℝ) (hs : 3 < s) :
    HasDerivAt upperContinuousError
      (-(lowerContinuousError (s - 1) + upperContinuousError s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h := (hasDerivAt_mul_upperContinuousError s hs).div (hasDerivAt_id s) hs0
  have heq : (fun t => t * upperContinuousError t / t) =ᶠ[nhds s] upperContinuousError := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ ht
  apply (h.congr_of_eventuallyEq heq.symm).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring
theorem hasDerivAt_lowerContinuousError (s : ℝ) (hs : 2 < s) :
    HasDerivAt lowerContinuousError
      (-(upperContinuousError (s - 1) + lowerContinuousError s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h := (hasDerivAt_mul_lowerContinuousError s hs).div (hasDerivAt_id s) hs0
  have heq : (fun t => t * lowerContinuousError t / t) =ᶠ[nhds s] lowerContinuousError := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ ht
  apply (h.congr_of_eventuallyEq heq.symm).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring
theorem antitoneOn_upperContinuousError : AntitoneOn upperContinuousError (Ioi 1) := by
  intro s hs t ht hst
  have hw := antitoneOn_mul_upperContinuousError hs ht hst
  have ht0 := (upperContinuousError_bounds t ht).1
  have hspos : 0 < s := by linarith [show 1 < s from hs]
  dsimp only at hw
  nlinarith
theorem antitoneOn_lowerContinuousError : AntitoneOn lowerContinuousError (Ici 2) := by
  intro s hs t ht hst
  have hw := antitoneOn_mul_lowerContinuousError hs ht hst
  have ht0 := (lowerContinuousError_bounds t ht).1
  have hspos : 0 < s := by linarith [show 2 ≤ s from hs]
  dsimp only at hw
  nlinarith
theorem antitoneOn_mul_shift_upperContinuousError :
    AntitoneOn (fun s => s * upperContinuousError (s - 1)) (Ioi 2) := by
  intro s hs t ht hst
  have hs1 : s - 1 ∈ Ioi (1 : ℝ) := by change 1 < s - 1; linarith [show 2 < s from hs]
  have ht1 : t - 1 ∈ Ioi (1 : ℝ) := by change 1 < t - 1; linarith [show 2 < t from ht]
  have hw := antitoneOn_mul_upperContinuousError hs1 ht1 (sub_le_sub_right hst 1)
  have hf := antitoneOn_upperContinuousError hs1 ht1 (sub_le_sub_right hst 1)
  dsimp only at hw hf ⊢
  nlinarith
theorem antitoneOn_mul_shift_lowerContinuousError :
    AntitoneOn (fun s => s * lowerContinuousError (s - 1)) (Ici 3) := by
  intro s hs t ht hst
  have hs2 : s - 1 ∈ Ici (2 : ℝ) := by change 2 ≤ s - 1; linarith [show 3 ≤ s from hs]
  have ht2 : t - 1 ∈ Ici (2 : ℝ) := by change 2 ≤ t - 1; linarith [show 3 ≤ t from ht]
  have hw := antitoneOn_mul_lowerContinuousError hs2 ht2 (sub_le_sub_right hst 1)
  have hf := antitoneOn_lowerContinuousError hs2 ht2 (sub_le_sub_right hst 1)
  dsimp only at hw hf ⊢
  nlinarith
theorem continuousOn_deriv_upperContinuousError :
    ContinuousOn (deriv upperContinuousError) (Ioi 3) := by
  have hl : ContinuousOn (fun s => lowerContinuousError (s - 1)) (Ioi 3) :=
    continuousOn_lowerContinuousError.comp (continuousOn_id.sub continuousOn_const)
      (fun s hs => by change 2 ≤ s - 1; linarith [show 3 < s from hs])
  have hu := continuousOn_upperContinuousError.mono
    (show Ioi (3 : ℝ) ⊆ Ioi 1 from fun s hs => by change 1 < s; linarith [show 3 < s from hs])
  apply ((hl.add hu).neg.div continuousOn_id
    (fun s hs => by change s ≠ 0; linarith [show 3 < s from hs])).congr
  intro s hs
  exact (hasDerivAt_upperContinuousError s hs).deriv
theorem continuousOn_deriv_lowerContinuousError :
    ContinuousOn (deriv lowerContinuousError) (Ioi 2) := by
  have hu : ContinuousOn (fun s => upperContinuousError (s - 1)) (Ioi 2) :=
    continuousOn_upperContinuousError.comp (continuousOn_id.sub continuousOn_const)
      (fun s hs => by change 1 < s - 1; linarith [show 2 < s from hs])
  have hl := continuousOn_lowerContinuousError.mono (Ioi_subset_Ici_self)
  apply ((hu.add hl).neg.div continuousOn_id
    (fun s hs => by change s ≠ 0; linarith [show 2 < s from hs])).congr
  intro s hs
  exact (hasDerivAt_lowerContinuousError s hs).deriv
theorem deriv_upperContinuousError_nonpos (s : ℝ) (hs : 3 < s) :
    deriv upperContinuousError s ≤ 0 := by
  rw [(hasDerivAt_upperContinuousError s hs).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
    (lowerContinuousError_bounds (s - 1) (by linarith)).1
    (upperContinuousError_bounds s (by linarith)).1)) (by linarith)
theorem deriv_lowerContinuousError_nonpos (s : ℝ) (hs : 2 < s) :
    deriv lowerContinuousError s ≤ 0 := by
  rw [(hasDerivAt_lowerContinuousError s hs).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
    (upperContinuousError_bounds (s - 1) (by linarith)).1
    (lowerContinuousError_bounds s hs.le).1)) (by linarith)
end Chen.LinearSieve
end

section
open Set MeasureTheory Filter
open scoped Topology
namespace Chen.LinearSieve
theorem continuous_clamped_lowerContinuousError :
    Continuous (fun s : ℝ => lowerContinuousError (max (s - 1) 2)) :=
  continuousOn_lowerContinuousError.comp_continuous
    ((continuous_id.sub continuous_const).max continuous_const)
    (fun s => le_max_right (s - 1) 2)
theorem hasDerivAt_mul_upperContinuousError_three :
    HasDerivAt (fun s => s * upperContinuousError s) (-1) 3 := by
  let H : ℝ → ℝ := fun s => lowerContinuousError (max (s - 1) 2)
  have hH : Continuous H := continuous_clamped_lowerContinuousError
  have hi : HasDerivAt (fun s => ∫ t in (3 : ℝ)..s, H t) (H 3) 3 :=
    intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 3 3)
      hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  have hright0 : HasDerivAt (fun s => 3 * upperContinuousError 3 - ∫ t in (3 : ℝ)..s, H t) (-1) 3 := by
    convert! hi.const_sub (3 * upperContinuousError 3) using 1
    norm_num [H, lowerContinuousError_two]
  have heqright : ∀ s ∈ Ici (3 : ℝ),
      s * upperContinuousError s = 3 * upperContinuousError 3 - ∫ t in (3 : ℝ)..s, H t := by
    intro s hs
    have hc : ContinuousOn (fun t => t * upperContinuousError t) (Icc 3 s) :=
      continuousOn_id.mul (continuousOn_upperContinuousError.mono
        (fun t ht => by change 1 < t; linarith [ht.1]))
    have hd : ∀ t ∈ Ioo (3 : ℝ) s,
        HasDerivAt (fun t => t * upperContinuousError t) (-H t) t := by
      intro t ht
      dsimp [H]
      rw [max_eq_left (by linarith [ht.1])]
      exact hasDerivAt_mul_upperContinuousError t ht.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc hd
      (hH.intervalIntegrable 3 s).neg
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hright : HasDerivWithinAt (fun s => s * upperContinuousError s) (-1) (Ici 3) 3 :=
    hright0.hasDerivWithinAt.congr heqright (heqright 3 (by norm_num))
  have hleft0 : HasDerivAt (fun s : ℝ => linearSieveInitialConstant - s) (-1) 3 := by
    convert! (hasDerivAt_id (3 : ℝ)).const_sub linearSieveInitialConstant using 1
  have heqleft : ∀ s ∈ Icc (2 : ℝ) 3, s * upperContinuousError s = linearSieveInitialConstant - s :=
    fun s hs => mul_upperContinuousError_initial s (by linarith [hs.1]) hs.2
  have hleft : HasDerivWithinAt (fun s => s * upperContinuousError s) (-1) (Icc 2 3) 3 :=
    hleft0.hasDerivWithinAt.congr heqleft (heqleft 3 (by norm_num))
  have hunion : Icc (2 : ℝ) 3 ∪ Ici 3 = Ici 2 := by
    ext s
    simp only [mem_union, mem_Icc, mem_Ici]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases hs : s ≤ 3
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr (by linarith)
  have h := hleft.union hright
  rw [hunion] at h
  exact h.hasDerivAt (Ici_mem_nhds (by norm_num : (2 : ℝ) < 3))
theorem hasDerivAt_mul_upperContinuousError_all (s : ℝ) (hs : 1 < s) :
    HasDerivAt (fun t => t * upperContinuousError t)
      (-lowerContinuousError (max (s - 1) 2)) s := by
  rcases lt_trichotomy s 3 with hlt | rfl | hgt
  · have heq : (fun t => t * upperContinuousError t) =ᶠ[𝓝 s]
        (fun t => linearSieveInitialConstant - t) := by
      filter_upwards [Ioo_mem_nhds hs hlt] with t ht
      exact mul_upperContinuousError_initial t ht.1 ht.2.le
    have h := (hasDerivAt_id s).const_sub linearSieveInitialConstant
    have hd := h.congr_of_eventuallyEq heq
    simpa only [max_eq_right (show s - 1 ≤ 2 by linarith), lowerContinuousError_two] using hd
  · convert! hasDerivAt_mul_upperContinuousError_three using 1
    norm_num [lowerContinuousError_two]
  · rw [max_eq_left (by linarith)]
    exact hasDerivAt_mul_upperContinuousError s hgt
theorem hasDerivAt_upperContinuousError_all (s : ℝ) (hs : 1 < s) :
    HasDerivAt upperContinuousError
      (-(lowerContinuousError (max (s - 1) 2) + upperContinuousError s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h := (hasDerivAt_mul_upperContinuousError_all s hs).div (hasDerivAt_id s) hs0
  have heq : (fun t => t * upperContinuousError t / t) =ᶠ[𝓝 s] upperContinuousError := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ ht
  apply (h.congr_of_eventuallyEq heq.symm).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring
theorem continuousOn_deriv_upperContinuousError_all :
    ContinuousOn (deriv upperContinuousError) (Ioi 1) := by
  apply ((continuous_clamped_lowerContinuousError.continuousOn.add continuousOn_upperContinuousError).neg.div
    continuousOn_id (fun s hs => by change s ≠ 0; linarith [show 1 < s from hs])).congr
  intro s hs
  exact (hasDerivAt_upperContinuousError_all s hs).deriv
theorem deriv_upperContinuousError_nonpos_all (s : ℝ) (hs : 1 < s) :
    deriv upperContinuousError s ≤ 0 := by
  rw [(hasDerivAt_upperContinuousError_all s hs).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
    (lowerContinuousError_bounds _ (le_max_right _ _)).1
    (upperContinuousError_bounds s hs).1)) (by linarith)
end Chen.LinearSieve
end

section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def buchstabFunction (s : ℝ) : ℝ :=
  if s ≤ 2 then 1 / s
  else (upperLinearSieveFunction s + lowerLinearSieveFunction s) / linearSieveInitialConstant
theorem linearSieveInitialConstant_pos : 0 < linearSieveInitialConstant :=
  lt_of_lt_of_le (by norm_num) linearSieveInitialConstant_ge_three
theorem buchstabFunction_initial (s : ℝ) (hs : s ≤ 2) :
    buchstabFunction s = 1 / s := by
  simp [buchstabFunction, hs]
theorem buchstabFunction_eq_sieve (s : ℝ) (hs : 2 ≤ s) :
    buchstabFunction s =
      (upperLinearSieveFunction s + lowerLinearSieveFunction s) /
        linearSieveInitialConstant := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [buchstabFunction_initial 2 le_rfl,
      upperLinearSieveFunction_initial 2 (by norm_num) (by norm_num),
      lowerLinearSieveFunction_two]
    field_simp [ne_of_gt linearSieveInitialConstant_pos]
    ring
  · simp [buchstabFunction, not_le.mpr hs]
theorem continuousOn_buchstabFunction : ContinuousOn buchstabFunction (Ici 1) := by
  unfold buchstabFunction
  apply ContinuousOn.if
  · intro s hs
    have hs2 : s = 2 := by
      simpa only [show {a : ℝ | a ≤ 2} = Iic 2 from rfl,
        frontier_Iic, mem_singleton_iff] using hs.2
    subst s
    simpa only [buchstabFunction_initial 2 le_rfl] using buchstabFunction_eq_sieve 2 le_rfl
  · apply continuousOn_const.div continuousOn_id
    intro s hs
    have : 1 ≤ s := hs.1
    change s ≠ 0
    linarith
  · apply ((continuousOn_upperLinearSieveFunction.mono ?_).add
      (continuousOn_lowerLinearSieveFunction.mono ?_)).div_const
    · intro s hs
      have : 2 ≤ s := by
        simpa only [show {a : ℝ | ¬a ≤ 2} = Ioi 2 from by ext a; simp,
          closure_Ioi, mem_Ici] using hs.2
      change 1 < s
      linarith
    · intro s hs
      simpa only [show {a : ℝ | ¬a ≤ 2} = Ioi 2 from by ext a; simp,
        closure_Ioi] using hs.2
theorem buchstabFunction_bounds (s : ℝ) (hs : 1 ≤ s) :
    0 ≤ buchstabFunction s ∧ buchstabFunction s ≤ 2 := by
  by_cases hs2 : s ≤ 2
  · rw [buchstabFunction_initial s hs2]
    constructor
    · positivity
    · exact (div_le_one (by linarith : 0 < s)).mpr hs |>.trans (by norm_num)
  · have hs2' : 2 ≤ s := (not_le.mp hs2).le
    rw [buchstabFunction_eq_sieve s hs2']
    have hF := upperLinearSieveFunction_ge_one s (by linarith)
    have hf := lowerLinearSieveFunction_bounds s hs2'
    have hU := (upperContinuousError_bounds s (by linarith)).2
    rw [min_eq_right hs2'] at hU
    constructor
    · exact div_nonneg (by linarith) linearSieveInitialConstant_pos.le
    · apply (div_le_iff₀ linearSieveInitialConstant_pos).mpr
      dsimp [upperLinearSieveFunction] at *
      linarith [linearSieveInitialConstant_ge_three]
theorem tendsto_buchstabFunction :
    Tendsto buchstabFunction atTop (𝓝 (2 / linearSieveInitialConstant)) := by
  have h := (tendsto_upperLinearSieveFunction_one.add
    tendsto_lowerLinearSieveFunction_one).div_const linearSieveInitialConstant
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  exact (buchstabFunction_eq_sieve s hs).symm
theorem hasDerivAt_mul_upperLinearSieveFunction_all (s : ℝ) (hs : 1 < s) :
    HasDerivAt (fun t => t * upperLinearSieveFunction t)
      (1 - lowerContinuousError (max (s - 1) 2)) s := by
  convert! (hasDerivAt_id s).add (hasDerivAt_mul_upperContinuousError_all s hs) using 1
  · funext t
    dsimp [upperLinearSieveFunction]
    ring
theorem hasDerivAt_mul_buchstabFunction (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun t => t * buchstabFunction t) (buchstabFunction (s - 1)) s := by
  have h := ((hasDerivAt_mul_upperLinearSieveFunction_all s (by linarith)).add
    (hasDerivAt_mul_lowerLinearSieveFunction s hs)).div_const linearSieveInitialConstant
  have heq : (fun t => t * buchstabFunction t) =ᶠ[𝓝 s]
      (fun t => (t * upperLinearSieveFunction t + t * lowerLinearSieveFunction t) /
        linearSieveInitialConstant) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [buchstabFunction_eq_sieve t ht.le]
    ring
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  by_cases hs3 : s ≤ 3
  · rw [max_eq_right (by linarith), lowerContinuousError_two,
      upperLinearSieveFunction_initial (s - 1) (by linarith) (by linarith),
      buchstabFunction_initial (s - 1) (by linarith)]
    field_simp [ne_of_gt linearSieveInitialConstant_pos]
    ring
  · rw [max_eq_left (by linarith), buchstabFunction_eq_sieve (s - 1) (by linarith)]
    dsimp [lowerLinearSieveFunction]
    ring
theorem buchstabFunction_integral_equation (s : ℝ) (hs : 2 ≤ s) :
    s * buchstabFunction s = 1 + ∫ t in (2 : ℝ)..s, buchstabFunction (t - 1) := by
  have hc : ContinuousOn (fun t => buchstabFunction (t - 1)) (Icc 2 s) :=
    continuousOn_buchstabFunction.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change 1 ≤ t - 1; linarith [ht.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuousOn_id.mul (continuousOn_buchstabFunction.mono
      (fun t ht => by change 1 ≤ t; linarith [ht.1])))
    (fun t ht => hasDerivAt_mul_buchstabFunction t ht.1)
    (hc.intervalIntegrable_of_Icc hs)
  simp only [Pi.mul_apply, id_eq, buchstabFunction_initial 2 le_rfl] at h
  linarith
end Chen.LinearSieve
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
noncomputable def buchstabLaplace (t : ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), buchstabFunction s * Real.exp (-t * s)
theorem integrableOn_mul_exp_neg (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-t * s)) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 1) (p := 1) (by norm_num) (by norm_num) ht
  simp only [Real.rpow_one] at h
  exact h.mono_set (Ioi_subset_Ioi (by norm_num))
theorem integrableOn_buchstabLaplace (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s => buchstabFunction s * Real.exp (-t * s)) (Ioi 1) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 1).const_mul 2).mono'
  · exact ((continuousOn_buchstabFunction.mono Ioi_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hb := buchstabFunction_bounds s hs.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos _).le
theorem integrableOn_buchstabLaplace_moment (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s => s * buchstabFunction s * Real.exp (-t * s)) (Ioi 1) := by
  apply ((integrableOn_mul_exp_neg t ht).const_mul 2).mono'
  · exact ((continuousOn_id.mul (continuousOn_buchstabFunction.mono Ioi_subset_Ici_self)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hb := buchstabFunction_bounds s hs.le
    have hs0 : 0 ≤ s := by linarith [show 1 < s from hs]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs0 hb.1) (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left hb.2 (mul_nonneg hs0 (Real.exp_pos (-t * s)).le)]
theorem hasDerivAt_buchstabLaplace (t : ℝ) (ht : 0 < t) :
    HasDerivAt buchstabLaplace
      (-(∫ s in Ioi (1 : ℝ), s * buchstabFunction s * Real.exp (-t * s))) t := by
  let F : ℝ → ℝ → ℝ := fun x s => buchstabFunction s * Real.exp (-x * s)
  let F' : ℝ → ℝ → ℝ := fun x s => -(s * buchstabFunction s * Real.exp (-x * s))
  have hmeas (x : ℝ) : AEStronglyMeasurable (F x) (volume.restrict (Ioi 1)) :=
    ((continuousOn_buchstabFunction.mono Ioi_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun s => 2 * (s * Real.exp (-(t / 2) * s)))
    (Ioi_mem_nhds (show t / 2 < t by linarith))
    (Eventually.of_forall hmeas) (integrableOn_buchstabLaplace t ht)
    (integrableOn_buchstabLaplace_moment t ht).neg.aestronglyMeasurable
    ?_ ((integrableOn_mul_exp_neg (t / 2) (by positivity)).const_mul 2) ?_
  · unfold buchstabLaplace
    simpa only [F, F', integral_neg] using h.2
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    intro x hx
    have hb := buchstabFunction_bounds s hs.le
    have hs0 : 0 ≤ s := by linarith [show 1 < s from hs]
    have he : Real.exp (-x * s) ≤ Real.exp (-(t / 2) * s) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith [show t / 2 < x from hx]) hs0
    dsimp [F']
    rw [abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hs0 hb.1) (Real.exp_pos _).le)]
    calc
      s * buchstabFunction s * Real.exp (-x * s)
          ≤ s * 2 * Real.exp (-(t / 2) * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hs0) he (Real.exp_pos _).le (by positivity)
      _ = 2 * (s * Real.exp (-(t / 2) * s)) := by ring
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    intro x hx
    convert! (((hasDerivAt_id x).neg.mul_const s).exp.const_mul (buchstabFunction s)) using 1
    dsimp [F, F']
    ring
theorem buchstabLaplace_bounds (t : ℝ) (ht : 0 < t) :
    0 ≤ buchstabLaplace t ∧ buchstabLaplace t ≤ 2 * Real.exp (-t) / t := by
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro s hs
    exact mul_nonneg (buchstabFunction_bounds s hs.le).1 (Real.exp_pos _).le
  · have hi := integral_mono_ae (integrableOn_buchstabLaplace t ht)
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 1).const_mul 2)
      (show ∀ᵐ s ∂volume.restrict (Ioi (1 : ℝ)),
        buchstabFunction s * Real.exp (-t * s) ≤ 2 * Real.exp (-t * s) from by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
          exact mul_le_mul_of_nonneg_right (buchstabFunction_bounds s hs.le).2 (Real.exp_pos _).le)
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ht)] at hi
    unfold buchstabLaplace
    simpa only [mul_one, neg_div_neg_eq, mul_div_assoc] using hi
end Chen.LinearSieve
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
noncomputable def buchstabExtended (s : ℝ) : ℝ := (Ioi (1 : ℝ)).indicator buchstabFunction s
theorem buchstabExtended_eq (s : ℝ) (hs : 1 < s) :
    buchstabExtended s = buchstabFunction s := indicator_of_mem hs _
theorem measurable_buchstabExtended : Measurable buchstabExtended := by
  have hc := continuousOn_buchstabFunction.comp_continuous
    (continuous_id.max continuous_const) (fun s => show 1 ≤ max s 1 from le_max_right _ _)
  have heq : buchstabExtended = (Ioi (1 : ℝ)).indicator (fun s => buchstabFunction (max s 1)) := by
    funext s
    by_cases hs : 1 < s
    · simp [buchstabExtended, hs, max_eq_left hs.le]
    · simp [buchstabExtended, hs]
  rw [heq]
  exact hc.measurable.indicator measurableSet_Ioi
theorem buchstabExtended_bounds (s : ℝ) :
    0 ≤ buchstabExtended s ∧ buchstabExtended s ≤ 2 := by
  by_cases hs : 1 < s
  · rw [buchstabExtended_eq s hs]
    exact buchstabFunction_bounds s hs.le
  · simp [buchstabExtended, hs]
theorem tendsto_buchstabExtended :
    Tendsto buchstabExtended atTop (𝓝 (2 / linearSieveInitialConstant)) := by
  apply tendsto_buchstabFunction.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  exact (buchstabExtended_eq s hs).symm
theorem integral_buchstabExtended (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), buchstabExtended s * Real.exp (-t * s)) = buchstabLaplace t := by
  have heq : (fun s => buchstabExtended s * Real.exp (-t * s)) =
      (Ioi (1 : ℝ)).indicator (fun s => buchstabFunction s * Real.exp (-t * s)) := by
    funext s
    by_cases hs : 1 < s <;> simp [buchstabExtended, hs]
  rw [heq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
  rfl
theorem mul_buchstabLaplace_eq_dilated (t : ℝ) (ht : 0 < t) :
    t * buchstabLaplace t =
      ∫ u in Ioi (0 : ℝ), buchstabExtended (u / t) * Real.exp (-u) := by
  have h := integral_comp_mul_left_Ioi
    (fun u => buchstabExtended (u / t) * Real.exp (-u)) 0 ht
  have heq : (fun s => buchstabExtended (t * s / t) * Real.exp (-(t * s))) =
      (fun s => buchstabExtended s * Real.exp (-t * s)) := by
    funext s
    rw [mul_div_cancel_left₀ s ht.ne', neg_mul]
  simp only [heq, mul_zero, smul_eq_mul, integral_buchstabExtended] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
theorem tendsto_mul_buchstabLaplace_initialConstant :
    Tendsto (fun t => t * buchstabLaplace t) (𝓝[>] 0)
      (𝓝 (2 / linearSieveInitialConstant)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ))
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t u : ℝ => buchstabExtended (u / t) * Real.exp (-u))
    (f := fun u => (2 / linearSieveInitialConstant) * Real.exp (-u))
    (fun u : ℝ => 2 * Real.exp (-u)) ?_ ?_ ((integrableOn_exp_neg_Ioi 0).const_mul 2) ?_
  · have hint : (∫ u in Ioi (0 : ℝ), (2 / linearSieveInitialConstant) * Real.exp (-u)) =
        2 / linearSieveInitialConstant := by
      rw [integral_const_mul]
      have he : (∫ u in Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
        simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      rw [he, mul_one]
    rw [hint] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_buchstabLaplace_eq_dilated t ht).symm
  · exact Eventually.of_forall (fun t =>
      ((measurable_buchstabExtended.comp (measurable_id.div_const t)).mul
        (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro t
    exact Eventually.of_forall (fun u => by
      have hb := buchstabExtended_bounds (u / t)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos _).le)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hd : Tendsto (fun t : ℝ => u / t) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu
    exact (tendsto_buchstabExtended.comp hd).mul_const (Real.exp (-u))
end Chen.LinearSieve
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
theorem integrableOn_buchstabLaplace_shift (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s => buchstabFunction (s - 1) * Real.exp (-t * s)) (Ioi 2) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 2).const_mul 2).mono'
  · exact ((continuousOn_buchstabFunction.comp (continuousOn_id.sub continuousOn_const)
      (fun s hs => by change 1 ≤ s - 1; linarith [show 2 < s from hs])).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hb := buchstabFunction_bounds (s - 1) (by linarith [show 2 < s from hs])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos _).le
theorem integral_buchstabLaplace_shift (t : ℝ) (ht : 0 < t) :
    (∫ s in Ioi (2 : ℝ), buchstabFunction (s - 1) * Real.exp (-t * s)) =
      Real.exp (-t) * buchstabLaplace t := by
  have hleft := intervalIntegral_tendsto_integral_Ioi 2
    (integrableOn_buchstabLaplace_shift t ht) tendsto_id
  have hright := (intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_buchstabLaplace t ht)
      (show Tendsto (fun b : ℝ => b - 1) atTop atTop from tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul (Real.exp (-t))
  have heq (b : ℝ) : (∫ s in (2 : ℝ)..b, buchstabFunction (s - 1) * Real.exp (-t * s)) =
      Real.exp (-t) * ∫ s in (1 : ℝ)..(b - 1), buchstabFunction s * Real.exp (-t * s) := by
    have hf (s : ℝ) : buchstabFunction (s - 1) * Real.exp (-t * s) =
        Real.exp (-t) * (buchstabFunction (s - 1) * Real.exp (-t * (s - 1))) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hf]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun s => buchstabFunction s * Real.exp (-t * s)) 1]
    norm_num
  exact tendsto_nhds_unique hleft (hright.congr (fun b => (heq b).symm))
theorem tendsto_weighted_buchstab_exp_zero (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s => (s * buchstabFunction s) * Real.exp (-t * s)) atTop (𝓝 0) := by
  have hm : Tendsto (fun s : ℝ => s * Real.exp (-t * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 t ht
  have h := hm.mul tendsto_buchstabFunction
  simp only [zero_mul] at h
  convert! h using 1
  funext s
  ring
theorem buchstabLaplace_tail_moment (t : ℝ) (ht : 0 < t) :
    t * (∫ s in Ioi (2 : ℝ), s * buchstabFunction s * Real.exp (-t * s)) =
      Real.exp (-t * 2) + Real.exp (-t) * buchstabLaplace t := by
  have hmoment := (integrableOn_buchstabLaplace_moment t ht).mono_set
    (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))
  have hzero : Tendsto (fun s => (s * buchstabFunction s) * Real.exp (-t * s))
      (𝓝[>] 2) (𝓝 (Real.exp (-t * 2))) := by
    have hb : ContinuousAt buchstabFunction 2 :=
      continuousOn_buchstabFunction.continuousAt (Ici_mem_nhds (by norm_num))
    have hc : ContinuousAt (fun s => (s * buchstabFunction s) * Real.exp (-t * s)) 2 :=
      (continuousAt_id.mul hb).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    simpa only [buchstabFunction_initial 2 le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_mul] using hc.tendsto.mono_left (show 𝓝[>] (2 : ℝ) ≤ 𝓝 2 from inf_le_left)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (2 : ℝ))
    (u := fun s => s * buchstabFunction s) (u' := fun s => buchstabFunction (s - 1))
    (v := fun s => Real.exp (-t * s)) (v' := fun s => -t * Real.exp (-t * s))
    (fun s hs => hasDerivAt_mul_buchstabFunction s hs)
    (fun s _ => by simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id s).const_mul (-t)).exp)
    (by
      change IntegrableOn (fun s => (s * buchstabFunction s) * (-t * Real.exp (-t * s))) (Ioi 2)
      exact (hmoment.const_mul (-t)).congr (Eventually.of_forall (fun s => by ring)))
    (integrableOn_buchstabLaplace_shift t ht) hzero (tendsto_weighted_buchstab_exp_zero t ht)
  have heq : (∫ s in Ioi (2 : ℝ), (s * buchstabFunction s) * (-t * Real.exp (-t * s))) =
      -t * (∫ s in Ioi (2 : ℝ), s * buchstabFunction s * Real.exp (-t * s)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun s => by ring)
  rw [heq, integral_buchstabLaplace_shift t ht] at h
  linarith
theorem buchstabLaplace_initial_moment (t : ℝ) (ht : 0 < t) :
    t * (∫ s in (1 : ℝ)..2, s * buchstabFunction s * Real.exp (-t * s)) =
      Real.exp (-t) - Real.exp (-t * 2) := by
  have heq : (∫ s in (1 : ℝ)..2, s * buchstabFunction s * Real.exp (-t * s)) =
      ∫ s in (1 : ℝ)..2, Real.exp (-t * s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
    dsimp only
    rw [buchstabFunction_initial s hs.2, mul_one_div_cancel (by linarith [hs.1] : s ≠ 0), one_mul]
  rw [heq]
  have hd (s : ℝ) : HasDerivAt (fun s => -Real.exp (-t * s) / t) (Real.exp (-t * s)) s := by
    convert! (((hasDerivAt_id s).const_mul (-t)).exp.neg.div_const t) using 1
    simp only [id_eq]
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 1 2)
  rw [h]
  field_simp
  ring
theorem buchstabLaplace_moment_equation (t : ℝ) (ht : 0 < t) :
    t * (∫ s in Ioi (1 : ℝ), s * buchstabFunction s * Real.exp (-t * s)) =
      Real.exp (-t) * (1 + buchstabLaplace t) := by
  have hi := integrableOn_buchstabLaplace_moment t ht
  rw [← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))), mul_add,
    buchstabLaplace_initial_moment t ht, buchstabLaplace_tail_moment t ht]
  ring
theorem hasDerivAt_buchstabLaplace_equation (t : ℝ) (ht : 0 < t) :
    HasDerivAt buchstabLaplace (-Real.exp (-t) / t * (1 + buchstabLaplace t)) t := by
  apply (hasDerivAt_buchstabLaplace t ht).congr_deriv
  have h := buchstabLaplace_moment_equation t ht
  have hJ : (∫ s in Ioi (1 : ℝ), s * buchstabFunction s * Real.exp (-t * s)) =
      Real.exp (-t) * (1 + buchstabLaplace t) / t :=
    (eq_div_iff ht.ne').mpr (by nlinarith [h])
  rw [hJ]
  ring
end Chen.LinearSieve
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_buchstabLaplace_zero : Tendsto buchstabLaplace atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (buchstabLaplace_bounds t ht).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply (buchstabLaplace_bounds t ht).2.trans
    apply div_le_div_of_nonneg_right _ ht.le
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
theorem hasDerivAt_log_buchstabLaplace (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (1 + buchstabLaplace t)) (-Real.exp (-t) / t) t := by
  have hp : 0 < 1 + buchstabLaplace t := by linarith [(buchstabLaplace_bounds t ht).1]
  have h := ((hasDerivAt_buchstabLaplace_equation t ht).const_add 1).log hp.ne'
  simpa only [mul_div_cancel_right₀ _ hp.ne'] using h
theorem log_buchstabLaplace_eq_exponentialIntegral (t : ℝ) (ht : 0 < t) :
    Real.log (1 + buchstabLaplace t) = exponentialIntegral t := by
  have hlim : Tendsto (fun t => Real.log (1 + buchstabLaplace t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.add tendsto_buchstabLaplace_zero).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa only [add_zero, Real.log_one] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => hasDerivAt_log_buchstabLaplace u (lt_of_lt_of_le ht hu))
    (by simpa only [Pi.neg_def, neg_div] using (integrableOn_exponentialIntegral t ht).neg) hlim
  simp only [neg_div, integral_neg, zero_sub] at h
  unfold exponentialIntegral
  linarith
theorem buchstabLaplace_eq_exp_exponentialIntegral (t : ℝ) (ht : 0 < t) :
    buchstabLaplace t = Real.exp (exponentialIntegral t) - 1 := by
  have hp : 0 < 1 + buchstabLaplace t := by linarith [(buchstabLaplace_bounds t ht).1]
  rw [← log_buchstabLaplace_eq_exponentialIntegral t ht, Real.exp_log hp]
  ring
theorem tendsto_mul_buchstabLaplace_euler :
    Tendsto (fun t => t * buchstabLaplace t) (𝓝[>] 0)
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (Real.continuous_exp.tendsto _ |>.comp tendsto_exponentialIntegral_add_log).sub
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left inf_le_left)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_def]
  rw [Real.exp_add, Real.exp_log ht, buchstabLaplace_eq_exp_exponentialIntegral t ht]
  ring
end Chen.LinearSieve
end

section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem linearSieveInitialConstant_eq_two_exp_eulerMascheroni :
    linearSieveInitialConstant = 2 * Real.exp Real.eulerMascheroniConstant := by
  have h := tendsto_nhds_unique tendsto_mul_buchstabLaplace_initialConstant
    tendsto_mul_buchstabLaplace_euler
  have hm : linearSieveInitialConstant * Real.exp (-Real.eulerMascheroniConstant) = 2 := by
    have h' := (div_eq_iff linearSieveInitialConstant_pos.ne').mp h
    nlinarith [h']
  calc
    linearSieveInitialConstant = linearSieveInitialConstant *
        (Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = 2 * Real.exp Real.eulerMascheroniConstant := by rw [← mul_assoc, hm]
theorem upperLinearSieveFunction_initial_calibrated (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    upperLinearSieveFunction s = 2 * Real.exp Real.eulerMascheroniConstant / s := by
  rw [upperLinearSieveFunction_initial s hs hs3,
    linearSieveInitialConstant_eq_two_exp_eulerMascheroni]
theorem lowerLinearSieveFunction_initial_calibrated (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    lowerLinearSieveFunction s =
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s := by
  rw [lowerLinearSieveFunction_initial s hs hs4,
    linearSieveInitialConstant_eq_two_exp_eulerMascheroni]
theorem tendsto_buchstabFunction_euler :
    Tendsto buchstabFunction atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := tendsto_nhds_unique tendsto_mul_buchstabLaplace_initialConstant
    tendsto_mul_buchstabLaplace_euler
  rw [← h]
  exact tendsto_buchstabFunction
end Chen.LinearSieve
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open Real Set MeasureTheory Chen.LinearSieve
open scoped Topology
private def seriesUpper (s : ℝ) : ℝ :=
  if s ≤ 3 then sieveConstant / s else upperLinearSieveFunction s
private def seriesLower (s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else lowerLinearSieveFunction s
private theorem seriesUpper_eq {s : ℝ} (hs : 1 < s) : seriesUpper s = upperLinearSieveFunction s := by
  unfold seriesUpper
  split
  · rename_i h3
    exact (upperLinearSieveFunction_initial_calibrated s hs h3).symm
  · rfl
private theorem seriesLower_eq {s : ℝ} (hs : 2 ≤ s) : seriesLower s = lowerLinearSieveFunction s := by
  unfold seriesLower
  split
  · rename_i h2
    have := le_antisymm hs h2
    subst s
    exact lowerLinearSieveFunction_two.symm
  · rfl
private theorem continuousOn_seriesUpper : ContinuousOn seriesUpper (Ici 1) := by
  intro s hs
  by_cases h : 1 < s
  · apply (continuousOn_upperLinearSieveFunction.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht
      exact seriesUpper_eq ht
    · exact seriesUpper_eq h
  · have he : s = 1 := le_antisymm (le_of_not_gt h) hs
    subst s
    have hc : ContinuousAt (fun t : ℝ => sieveConstant / t) 1 := by fun_prop (disch := norm_num)
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<3))] with t ht
      simp [seriesUpper, (show t ≤ 3 from (show t < 3 from ht).le)]
    · norm_num [seriesUpper]
private theorem continuousOn_seriesLower : ContinuousOn seriesLower (Ici 2) :=
  continuousOn_lowerLinearSieveFunction.congr (fun _ hx => seriesLower_eq hx)
private theorem seriesUpper_delay {s : ℝ} (hs : 3 ≤ s) :
    s * seriesUpper s = sieveConstant + ∫ u in (2 : ℝ)..(s-1), seriesLower u := by
  have hcont : ContinuousOn (fun w => w * upperLinearSieveFunction w) (Icc 3 s) :=
    continuousOn_id.mul (continuousOn_upperLinearSieveFunction.mono
      (fun w hw => show (1:ℝ)<w by linarith [hw.1]))
  have hcomp : ContinuousOn (fun w => seriesLower (w-1)) (Icc 3 s) :=
    continuousOn_seriesLower.comp (continuousOn_id.sub continuousOn_const)
      (fun w hw => show 2 ≤ w-1 by linarith [hw.1])
  have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont
    (f' := fun w => seriesLower (w-1))
    (fun w hw => by
      rw [seriesLower_eq (by linarith [hw.1])]
      exact hasDerivAt_mul_upperLinearSieveFunction w hw.1)
    (hcomp.intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_comp_sub_right seriesLower 1] at hD
  rw [seriesUpper_eq (by linarith), upperLinearSieveFunction_initial_calibrated 3 (by norm_num) le_rfl] at *
  norm_num [sieveConstant] at hD ⊢
  linarith
private theorem seriesLower_delay {s : ℝ} (hs : 2 ≤ s) :
    s * seriesLower s = ∫ u in (1 : ℝ)..(s-1), seriesUpper u := by
  have hcont : ContinuousOn (fun w => w * lowerLinearSieveFunction w) (Icc 2 s) :=
    continuousOn_id.mul (continuousOn_lowerLinearSieveFunction.mono (fun _ hw => hw.1))
  have hcomp : ContinuousOn (fun w => seriesUpper (w-1)) (Icc 2 s) :=
    continuousOn_seriesUpper.comp (continuousOn_id.sub continuousOn_const)
      (fun w hw => show 1 ≤ w-1 by linarith [hw.1])
  have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont
    (f' := fun w => seriesUpper (w-1))
    (fun w hw => by
      rw [seriesUpper_eq (by linarith [hw.1])]
      exact hasDerivAt_mul_lowerLinearSieveFunction w hw.1)
    (hcomp.intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_comp_sub_right seriesUpper 1] at hD
  rw [seriesLower_eq hs]
  rw [lowerLinearSieveFunction_two] at hD
  norm_num at hD
  exact hD.symm
private theorem profiles_eq_series (n : ℕ) (s : ℝ) (hs : 1 ≤ s) (hn : s ≤ n+2) :
    (profiles n).1 s = seriesUpper s ∧ (profiles n).2 s = seriesLower s := by
  induction n generalizing s with
  | zero =>
    have hs2 : s ≤ 2 := by norm_num at hn; exact hn
    simp [profiles, seriesUpper, seriesLower, hs2, (by linarith : s ≤ 3)]
  | succ n ih =>
    push_cast at hn
    have hspos : 0 < s := by linarith
    constructor
    · by_cases h3 : s ≤ 3
      · simp [profiles, seriesUpper, h3, max_eq_left (by linarith : s-1 ≤ 2)]
      · change (sieveConstant + ∫ t in (2:ℝ)..max 2 (s-1), (profiles n).2 t)/s = _
        rw [max_eq_right (by linarith)]
        apply (div_eq_iff hspos.ne').mpr
        rw [mul_comm, seriesUpper_delay (le_of_not_ge h3)]
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact (ih t (by linarith [ht.1]) (by linarith [ht.2])).2
    · by_cases h2 : s ≤ 2
      · simp [profiles, seriesLower, h2, max_eq_left (by linarith : s-1 ≤ 1)]
      · change (∫ t in (1:ℝ)..max 1 (s-1), (profiles n).1 t)/s = _
        rw [max_eq_right (by linarith)]
        apply (div_eq_iff hspos.ne').mpr
        rw [mul_comm, seriesLower_delay (le_of_not_ge h2)]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact (ih t ht.1 (by linarith [ht.2])).1
theorem upperFunction_eq_Rosser {s : ℝ} (hs : 1 < s) :
    upperFunction s = upperLinearSieveFunction s :=
  (profiles_eq_series ⌈s⌉₊ s hs.le (by linarith [Nat.le_ceil s])).1.trans (seriesUpper_eq hs)
theorem lowerFunction_eq_Rosser {s : ℝ} (hs : 2 ≤ s) :
    lowerFunction s = lowerLinearSieveFunction s :=
  (profiles_eq_series ⌈s⌉₊ s (by linarith) (by linarith [Nat.le_ceil s])).2.trans (seriesLower_eq hs)
theorem lowerFunction_bounds {s : ℝ} (hs : 2 ≤ s) : 0 ≤ lowerFunction s ∧ lowerFunction s ≤ 1 := by
  rw [lowerFunction_eq_Rosser hs]
  exact lowerLinearSieveFunction_bounds s hs
theorem upperFunction_ge_one {s : ℝ} (hs : 1 ≤ s) : 1 ≤ upperFunction s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    have hi := upper_initial (s := 1) (by norm_num)
    have hC := linearSieveInitialConstant_ge_three
    rw [linearSieveInitialConstant_eq_two_exp_eulerMascheroni] at hC
    simp only [one_mul, sieveConstant] at hi
    linarith
  · rw [upperFunction_eq_Rosser h]
    exact upperLinearSieveFunction_ge_one s h
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set UpperMass Chen.LinearSieve
open scoped ENNReal
open scoped Topology
private def validThreshold (n : ℕ) (s : ℝ) := 1 ≤ s ∧ (n % 2 = 1 → 2 ≤ s)
private theorem levelFacts {n : ℕ} {s w : ℝ} (hs : validThreshold (n+1) s)
    (hw : w ∈ levelRange n s) :
    validThreshold n (w-1) ∧ rosserContinuousCutoff (n+2) ≤ w := by
  have h₁ := hw.1
  have h₂ := hw.2
  by_cases hpar : n % 2 = 0
  · have hodd : (n+1) % 2 = 1 := by omega
    have he : Even (n+2) := Nat.even_iff.mpr (by omega)
    have hs₂ := hs.2 hodd
    exact ⟨⟨by linarith, by omega⟩, by simp [rosserContinuousCutoff, he]; linarith⟩
  · have h₃ := h₂ (by omega)
    have he : ¬ Even (n+2) := by rw [Nat.even_iff]; omega
    exact ⟨⟨by linarith, by intro; linarith⟩, by simpa [rosserContinuousCutoff, he] using h₃.le⟩
private theorem compactLIntegral {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (f t)) = ENNReal.ofReal (∫ t in a..b, f t) := by
  have hsets : Icc a b =ᵐ[(volume : Measure ℝ)] Ioc a b := Ioc_ae_eq_Icc.symm
  rw [setLIntegral_congr hsets, intervalIntegral.integral_of_le hab]
  exact (ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hf t ⟨ht.1.le, ht.2⟩))).symm
private theorem singletonIntegral_upper {s : ℝ} (hs : 0 < s) :
    geometricTerm 0 s ≤ ENNReal.ofReal (max (3/s-1) 0) := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmap := (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp
    (measurable_geometricIntegrand 0 s)
  have he (t : ℝ) : e t = fun _ : Fin 1 => t := rfl
  have hu : min (s/3) 1 ≤ 1 := min_le_right _ _
  have hl : 0 < min (s/3) 1 := lt_min (by linarith) zero_lt_one
  have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc (min (s/3) 1) 1) :=
    (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hl.trans_le ht.1).ne'
  calc
    _ = ∫⁻ t : ℝ, geometricIntegrand 0 s (e t) := hmap.symm
    _ ≤ ∫⁻ t in Icc (min (s/3) 1) 1, ENNReal.ofReal ((t^2)⁻¹) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro t
      change geometricIntegrand 0 s (e t) ≤ _
      rw [he]
      by_cases h : (fun _ : Fin 1 => t) ∈ firstRejection 0 s ∩ orderedSimplex 0
      · have hthree : prefixTest (fun _ : Fin 1 => t) (Fin.last 0) = 3*t := by
          simp [prefixTest]; ring
        have h₁ := (firstRejection_iff.mp h.1).1
        rw [hthree] at h₁
        have hmem : t ∈ Icc (min (s/3) 1) 1 :=
          ⟨(min_le_left _ _).trans (by linarith), h.2.2.2 0⟩
        rw [geometricIntegrand, indicator_of_mem h, indicator_of_mem hmem]
        simp [prefixKernel]
      · rw [geometricIntegrand, indicator_of_notMem h]; exact zero_le
    _ = ENNReal.ofReal (max (3/s-1) 0) := by
      rw [compactLIntegral hu hc (fun t _ => inv_nonneg.mpr (sq_nonneg t)), singletonRejectionIntegral hs]
theorem geometricTerm_zero {s : ℝ} (hs : 0 < s) :
    geometricTerm 0 s = ENNReal.ofReal (max (3/s-1) 0) := by
  apply le_antisymm (singletonIntegral_upper hs)
  by_cases h : s ≤ 3
  · let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hmap := (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp
      (measurable_geometricIntegrand 0 s)
    have he (t : ℝ) : e t = fun _ : Fin 1 => t := rfl
    have hu : s/3 ≤ 1 := by linarith
    have hl : 0 < s/3 := by linarith
    have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc (s/3) 1) :=
      (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hl.trans_le ht.1).ne'
    have hv := singletonRejectionIntegral hs
    rw [min_eq_left hu] at hv
    rw [← hv, ← compactLIntegral hu hc (fun t _ => inv_nonneg.mpr (sq_nonneg t))]
    change _ ≤ ∫⁻ x, geometricIntegrand 0 s x
    refine le_trans ?_ hmap.le
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro t
    change _ ≤ geometricIntegrand 0 s (e t)
    rw [he]
    by_cases ht : t ∈ Icc (s/3) 1
    · have hthree : prefixTest (fun _ : Fin 1 => t) (Fin.last 0) = 3*t := by
        simp [prefixTest]; ring
      have hmem : (fun _ : Fin 1 => t) ∈ firstRejection 0 s ∩ orderedSimplex 0 := by
        refine ⟨firstRejection_iff.mpr ⟨hthree ▸ (by linarith [ht.1]),?_⟩,
          (fun _ _ _ => le_rfl),fun _ => hl.trans_le ht.1,fun _ => ht.2⟩
        intro j hj
        have hj0 := j.isLt
        change j.val < 0 at hj
        omega
      rw [indicator_of_mem ht,geometricIntegrand,indicator_of_mem hmem]
      simp [prefixKernel]
    · rw [indicator_of_notMem ht]
      exact zero_le
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith))), ENNReal.ofReal_zero]
    exact zero_le
private theorem singletonIntegral_le {s : ℝ} (hs : 0 < s) :
    geometricTerm 0 s ≤ ENNReal.ofReal (rosserContinuousTerm 1 s) := by
  rw [geometricTerm_zero hs]
  apply le_of_eq
  rw [rosserContinuousTerm_one s hs]
  congr 1
  by_cases h : s ≤ 3
  · rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by linarith))),
      max_eq_left (sub_nonneg.mpr h)]
    field_simp
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith))),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), zero_div]
private theorem termComparison (n : ℕ) (s : ℝ) (hs : validThreshold n s) :
    geometricTerm n s ≤ ENNReal.ofReal (rosserContinuousTerm (n+1) s) := by
  induction n generalizing s with
  | zero => exact singletonIntegral_le (by linarith [hs.1])
  | succ n ih =>
    let c := rosserContinuousCutoff (n+2)
    let B : ℝ := n+4
    let a := tailCutoff c B s
    let f := fun w => rosserContinuousTerm (n+1) (w-1)
    have hc := rosserContinuousCutoff_bounds (n+2)
    have hcB : c ≤ B := by dsimp [c,B]; linarith [hc.2, Nat.cast_nonneg (α := ℝ) n]
    have hal : c ≤ a := (tailCutoff_mem c B s hcB).1
    have hab : a ≤ B := (tailCutoff_mem c B s hcB).2
    have hwpos (w : ℝ) (hw : w ∈ Icc a B) : 0 < w-1 := by dsimp [c] at hal; linarith [hc.1,hw.1]
    have hcont : ContinuousOn f (Icc a B) :=
      (continuousOn_rosserContinuousTerm (n+1)).comp (continuousOn_id.sub continuousOn_const) hwpos
    have hnonneg (w : ℝ) (hw : w ∈ Icc a B) : 0 ≤ f w := rosserContinuousTerm_nonneg _ _ (hwpos _ hw)
    have hlate (w : ℝ) (hw : B ≤ w) : f w = 0 := by
      apply rosserContinuousTerm_eq_zero
      dsimp [B] at hw
      push_cast
      linarith
    have hcut : ∫⁻ w in levelRange n s, ENNReal.ofReal (f w) ≤
        ∫⁻ w in Icc a B, ENNReal.ofReal (f w) := by
      have he (w : ℝ) : ENNReal.ofReal (f w) =
          (Iic B).indicator (fun x => ENNReal.ofReal (f x)) w := by
        by_cases h : w ≤ B
        · exact (indicator_of_mem (show w ∈ Iic B from h) (fun x => ENNReal.ofReal (f x))).symm
        · simp [indicator_of_notMem (show w ∉ Iic B from h), hlate w (le_of_not_ge h)]
      calc
        _ = ∫⁻ w in levelRange n s, (Iic B).indicator (fun x => ENNReal.ofReal (f x)) w :=
          lintegral_congr he
        _ = ∫⁻ w in Iic B ∩ levelRange n s, ENNReal.ofReal (f w) := by
          rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        _ ≤ _ := by
          apply lintegral_mono_set
          intro w hw
          have ha : a ≤ w := (min_le_left _ _).trans (max_le hw.2.1 (levelFacts hs hw.2).2)
          exact ⟨ha,hw.1⟩
    have hm : MeasurableSet (levelRange n s) := by
      by_cases h : (n+1)%2=0
      · have he : levelRange n s = Ici s ∩ Ioi 3 := by ext x; simp [levelRange, h]
        rw [he]; exact measurableSet_Ici.inter measurableSet_Ioi
      · have he : levelRange n s = Ici s := by ext x; simp [levelRange, h]
        rw [he]; exact measurableSet_Ici
    have hDom : ENNReal.ofReal s * geometricTerm (n+1) s ≤
        ENNReal.ofReal (∫ t in a..B, f t) := by
      rw [geometricRecurrence n s (by linarith [hs.1])]
      exact ((setLIntegral_mono' hm fun w hw => ih _ (levelFacts hs hw).1).trans hcut).trans_eq
        (compactLIntegral hab hcont hnonneg)
    have hspos : 0 < s := by linarith [hs.1]
    calc
      _ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * geometricTerm (n+1) s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hspos.le), inv_mul_cancel₀ hspos.ne']
        simp
      _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (∫ t in a..B, f t) :=
        mul_le_mul_of_nonneg_left hDom zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hspos.le)]
        change ENNReal.ofReal (s⁻¹ * _) = ENNReal.ofReal ((∫ t in a..B, f t)/s)
        congr 1
        ring
def rejectedContribution {n : ℕ} (g : ℕ → ℝ) (s : ℝ) (tuples : Finset (Fin (n+1) → ℕ)) :
    ℝ≥0∞ :=
  ∑ a ∈ tuples, ENNReal.ofReal (prefixCoefficient g a) *
    (Measure.pi (fun k => UpperLabels.labelMeasure g (a k))) (firstRejection n s)
theorem rejectedContribution_le_term {n : ℕ} (g : ℕ → ℝ)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 ≤ s)
    (hs' : n % 2 = 1 → 2 ≤ s) (tuples : Finset (Fin (n+1) → ℕ))
    (hord : ∀ a ∈ tuples, StrictMono a) :
    rejectedContribution g s tuples ≤ ENNReal.ofReal (rosserContinuousTerm (n+1) s) := by
  refine (finitePrefixRejections_le g hg hg' s tuples hord).trans ?_
  refine (le_trans (lintegral_mono_set (Set.inter_subset_inter_right _ (strict_subset_ordered n))) ?_)
  rw [← lintegral_indicator ((measurable_firstRejection n s).inter (measurable_orderedSimplex n))]
  exact termComparison n s ⟨hs,hs'⟩
private theorem ofReal_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ENNReal.ofReal (∑ k ∈ I, f k) = ∑ k ∈ I, ENNReal.ofReal (f k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ENNReal.ofReal_add (hf _) (Finset.sum_nonneg fun k _ => hf k), ih]
theorem oddRejections_le {K : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 < s)
    (tuples : (k : ℕ) → Finset (Fin (2*k+1) → ℕ))
    (hord : ∀ k, ∀ a ∈ tuples k, StrictMono a) :
    (∑ k ∈ Finset.range K, rejectedContribution g s (tuples k)) ≤
      ENNReal.ofReal (upperFunction s - 1) := by
  have hn (k : ℕ) : 0 ≤ rosserContinuousTerm (2*k+1) s :=
    rosserContinuousTerm_nonneg _ _ (by linarith)
  calc
    _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (rosserContinuousTerm (2*k+1) s) :=
      Finset.sum_le_sum (fun k _ => rejectedContribution_le_term g hg hg' s hs.le (by omega) _ (hord k))
    _ = ENNReal.ofReal (∑ k ∈ Finset.range K, rosserContinuousTerm (2*k+1) s) :=
      (ofReal_sum _ _ hn).symm
    _ ≤ ENNReal.ofReal (upperContinuousError s) := ENNReal.ofReal_le_ofReal
      ((summable_odd_rosserContinuousTerm s hs).sum_le_tsum _ (fun k _ => hn k))
    _ = _ := by rw [upperFunction_eq_Rosser hs]; simp [upperLinearSieveFunction]
theorem evenRejections_le {K : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 2 ≤ s)
    (tuples : (k : ℕ) → Finset (Fin (2*k+1+1) → ℕ))
    (hord : ∀ k, ∀ a ∈ tuples k, StrictMono a) :
    (∑ k ∈ Finset.range K, rejectedContribution g s (tuples k)) ≤
      ENNReal.ofReal (1 - lowerFunction s) := by
  have hn (k : ℕ) : 0 ≤ rosserContinuousTerm (2*k+2) s :=
    rosserContinuousTerm_nonneg _ _ (by linarith)
  calc
    _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (rosserContinuousTerm (2*k+2) s) :=
      Finset.sum_le_sum (fun k _ => rejectedContribution_le_term g hg hg' s (by linarith) (fun _ => hs) _ (hord k))
    _ = ENNReal.ofReal (∑ k ∈ Finset.range K, rosserContinuousTerm (2*k+2) s) :=
      (ofReal_sum _ _ hn).symm
    _ ≤ ENNReal.ofReal (lowerContinuousError s) := ENNReal.ofReal_le_ofReal
      ((summable_even_rosserContinuousTerm s hs).sum_le_tsum _ (fun k _ => hn k))
    _ = _ := by rw [lowerFunction_eq_Rosser hs]; simp [lowerLinearSieveFunction]
theorem upperRejections_le {K : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 ≤ s)
    (tuples : (k : ℕ) → Finset (Fin (2*k+1) → ℕ))
    (hord : ∀ k, ∀ a ∈ tuples k, StrictMono a) :
    (∑ k ∈ Finset.range K, rejectedContribution g s (tuples k)) ≤
      ENNReal.ofReal (upperFunction s - 1) := by
  rcases hs.eq_or_lt with rfl | hlt
  · let S := fun r : ℝ => ∑ k ∈ Finset.range K, rosserContinuousTerm (2*k+1) r
    have hAll (m : ℕ) : ContinuousAt (fun r : ℝ => ∑ k ∈ Finset.range m,
        rosserContinuousTerm (2*k+1) r) 1 := by
      induction m with
      | zero => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 1)
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((continuousOn_rosserContinuousTerm _).continuousAt
          (isOpen_Ioi.mem_nhds (show (0:ℝ)<1 by norm_num)))
    have hS : ContinuousAt S 1 := hAll K
    have hG : ContinuousAt (fun r : ℝ => sieveConstant / r - 1) 1 := by fun_prop (disch := norm_num)
    have hcmp : S 1 ≤ sieveConstant / 1 - 1 := by
      apply le_of_tendsto_of_tendsto
        (hS.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1))
        (hG.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (show (1:ℝ)<3 by norm_num))] with r hr1 hr3
      change 1 < r at hr1
      change r < 3 at hr3
      have hle : S r ≤ upperContinuousError r :=
        (summable_odd_rosserContinuousTerm r hr1).sum_le_tsum _
          (fun k _ => rosserContinuousTerm_nonneg _ _ (by linarith))
      have hid := upperLinearSieveFunction_initial_calibrated r hr1 hr3.le
      change 1+upperContinuousError r = sieveConstant/r at hid
      linarith
    calc
      _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (rosserContinuousTerm (2*k+1) 1) :=
        Finset.sum_le_sum (fun k _ => rejectedContribution_le_term g hg hg' 1 le_rfl (by omega) _ (hord k))
      _ = ENNReal.ofReal (S 1) :=
        (ofReal_sum _ _ (fun k => rosserContinuousTerm_nonneg (2*k+1) 1 zero_lt_one)).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hi := upper_initial (s := 1) (by norm_num)
        simpa [← hi] using hcmp
  · exact oddRejections_le g hg hg' s hlt tuples hord
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open scoped Classical in
def increasingTuples (d m : ℕ) : Finset (Fin m → Fin d) := Finset.univ.filter StrictMono
def natTuple {m d : ℕ} (a : Fin m → Fin d) : Fin m → ℕ := fun i => (a i).val
private theorem natTuple_injective {m d : ℕ} : Function.Injective (@natTuple m d) := by
  intro a b h
  funext i
  exact Fin.ext (congrFun h i)
def prefixEnvelope (d n : ℕ) (g : ℕ → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ a ∈ increasingTuples d (n+1), ENNReal.ofReal (prefixCoefficient g (natTuple a)) *
    (firstRejection n s).indicator 1 (fun k => x (a k))
def upperPrefixEnvelope (d K : ℕ) (g : ℕ → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, prefixEnvelope d (2*k) g s x
def lowerPrefixEnvelope (d K : ℕ) (g : ℕ → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, prefixEnvelope d (2*k+1) g s x
def allLabelLaw (d : ℕ) (g : ℕ → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i : Fin d => UpperLabels.labelMeasure g i.val)
theorem measurable_prefixEnvelope (d n : ℕ) (g : ℕ → ℝ) (s : ℝ) :
    Measurable (prefixEnvelope d n g s) := by
  unfold prefixEnvelope
  apply Finset.measurable_fun_sum
  intro a _
  exact measurable_const.mul (((show Measurable (1 : (Fin (n+1) → ℝ) → ℝ≥0∞)
    from measurable_const).indicator (measurable_firstRejection n s)).comp
    (show Measurable (fun x : Fin d → ℝ => fun k => x (a k)) by fun_prop))
theorem prefixEnvelope_integral (d n : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) :
    (∫⁻ x, prefixEnvelope d n g s x ∂(allLabelLaw d g)) =
      rejectedContribution g s ((increasingTuples d (n+1)).image natTuple) := by
  classical
  let (i : Fin d) : IsProbabilityMeasure (UpperLabels.labelMeasure g i.val) :=
    ⟨UpperLabels.labelMeasure_univ g hg hg' i.val⟩
  unfold rejectedContribution
  rw [Finset.sum_image (fun _ _ _ _ h => natTuple_injective h)]
  exact cylinderIntegral (fun i : Fin d => UpperLabels.labelMeasure g i.val)
    (increasingTuples d (n+1)) (fun _ => n+1) (fun a => a)
    (fun a ha => ((Finset.mem_filter.mp ha).2 : StrictMono a).injective)
    (fun a => ENNReal.ofReal (prefixCoefficient g (natTuple a))) (fun _ => firstRejection n s)
    (fun _ _ => measurable_firstRejection n s)
private theorem image_strict (d m : ℕ) (a : Fin m → ℕ)
    (ha : a ∈ (increasingTuples d m).image natTuple) : StrictMono a := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp hb).2
theorem upperExpectedCharge_le (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 ≤ s) :
    (∫⁻ x, upperPrefixEnvelope d K g s x ∂(allLabelLaw d g)) ≤ ENNReal.ofReal (upperFunction s - 1) := by
  unfold upperPrefixEnvelope
  rw [lintegral_finsetSum _ (f := fun k x => prefixEnvelope d (2*k) g s x)
    (fun k _ => measurable_prefixEnvelope _ _ _ _)]
  simp_rw [prefixEnvelope_integral d _ g hg hg' s]
  exact upperRejections_le g hg hg' s hs _ (fun k => image_strict d (2*k+1))
theorem lowerExpectedCharge_le (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 2 ≤ s) :
    (∫⁻ x, lowerPrefixEnvelope d K g s x ∂(allLabelLaw d g)) ≤ ENNReal.ofReal (1 - lowerFunction s) := by
  unfold lowerPrefixEnvelope
  rw [lintegral_finsetSum _ (f := fun k x => prefixEnvelope d (2*k+1) g s x)
    (fun k _ => measurable_prefixEnvelope _ _ _ _)]
  simp_rw [prefixEnvelope_integral d _ g hg hg' s]
  exact evenRejections_le g hg hg' s hs _ (fun k => image_strict d (2*k+1+1))
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set
open scoped ENNReal
theorem allLabelLaw_probability (d : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) : IsProbabilityMeasure (allLabelLaw d g) := by
  let (i : Fin d) : IsProbabilityMeasure (UpperLabels.labelMeasure g i.val) :=
    ⟨UpperLabels.labelMeasure_univ g hg hg' i.val⟩
  unfold allLabelLaw
  infer_instance
theorem allLabelLaw_windows (d : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) :
    ∀ᵐ x ∂allLabelLaw d g, ∀ i : Fin d, x i ∈ UpperLabels.window g i := by
  let := allLabelLaw_probability d g hg hg'
  let (i : Fin d) : IsProbabilityMeasure (UpperLabels.labelMeasure g i.val) :=
    ⟨UpperLabels.labelMeasure_univ g hg hg' i.val⟩
  let B := fun i : Fin d => UpperLabels.window g i.val
  have hmem : univ.pi B ∈ ae (allLabelLaw d g) := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))).mpr
    rw [allLabelLaw,Measure.pi_pi]
    apply Finset.prod_eq_one
    intro i _
    rw [← UpperLabels.labelMeasure_univ g hg hg' i.val]
    unfold UpperLabels.labelMeasure
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_univ]
    simp [UpperLabels.window]
  filter_upwards [hmem] with x hx i
  exact hx i (mem_univ i)
theorem integrable_rosserMass {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : α → ℝ) (passes : Ω → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true}) (ps w : List α) :
    Integrable (fun x => (UpperMass.rosserMass g (passes x) ps w).1) μ ∧
    Integrable (fun x => (UpperMass.rosserMass g (passes x) ps w).2) μ := by
  induction ps generalizing w with
  | nil => exact ⟨integrable_const 1,integrable_const 1⟩
  | cons p ps ih =>
    obtain ⟨hsu,hsl⟩ := ih w
    obtain ⟨htu,htl⟩ := ih (p::w)
    refine ⟨hsu.sub ?_,hsl.sub (htu.const_mul (g p))⟩
    apply ((htl.const_mul (g p)).indicator (hm w p)).congr
    exact ae_of_all _ (fun x => by by_cases h : passes x w p = true <;> simp [h])
private theorem realCharge_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Integrable f μ) (H : Ω → ℝ≥0∞)
    (hpoint : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ H x) (c : ℝ) (hc : 0 ≤ c)
    (hH : (∫⁻ x, H x ∂μ) ≤ ENNReal.ofReal c) : (∫ x, f x ∂μ) ≤ c := by
  let pos := fun x => max (f x) 0
  have hp : Integrable pos μ := hf.pos_part
  have hn (x) : 0 ≤ pos x := le_max_right _ _
  apply (integral_mono hf hp (fun _ => le_max_left _ _)).trans
  have hE : ENNReal.ofReal (∫ x, pos x ∂μ) ≤ ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hn)]
    apply le_trans (lintegral_mono_ae ?_) hH
    filter_upwards [hpoint] with x hx
    rcases le_total 0 (f x) with h | h
    · simpa [pos,max_eq_left h] using hx
    · simp [pos,max_eq_right h]
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn), ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
theorem upperRealMass_le {α : Type*} (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 ≤ s) (density : α → ℝ) (ps : List α)
    (hprod : 0 < UpperMass.sieveProduct density ps)
    (passes : (Fin d → ℝ) → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true})
    (hcharge : ∀ᵐ x ∂allLabelLaw d g,
      ENNReal.ofReal ((UpperMass.rejectedMass density (passes x) ps []).1 /
        UpperMass.sieveProduct density ps) ≤ upperPrefixEnvelope d K g s x) :
    (∫ x, (UpperMass.rosserMass density (passes x) ps []).1 ∂allLabelLaw d g) ≤
      UpperMass.sieveProduct density ps * upperFunction s := by
  let := allLabelLaw_probability d g hg hg'
  let P := UpperMass.sieveProduct density ps
  let R := fun x => (UpperMass.rosserMass density (passes x) ps []).1
  have hi : Integrable R (allLabelLaw d g) := (integrable_rosserMass _ _ _ hm ps []).1
  have hp : 0 < P := hprod
  have h := realCharge_le (allLabelLaw d g) (fun x => (R x-P)/P)
    ((hi.sub (integrable_const P)).div_const P) (upperPrefixEnvelope d K g s)
    (by simpa only [R,P,fun x => (UpperMass.firstRejectionDecomposition density (passes x) ps []).1]
        using hcharge)
    (upperFunction s - 1) (sub_nonneg.mpr (upperFunction_ge_one hs))
    (upperExpectedCharge_le d K g hg hg' s hs)
  rw [integral_div,integral_sub hi (integrable_const P),integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  change (∫ x, R x ∂allLabelLaw d g) ≤ P * upperFunction s
  nlinarith [(div_le_iff₀ hp).mp h]
theorem lowerRealMass_le {α : Type*} (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 2 ≤ s) (density : α → ℝ) (ps : List α)
    (hprod : 0 < UpperMass.sieveProduct density ps)
    (passes : (Fin d → ℝ) → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true})
    (hcharge : ∀ᵐ x ∂allLabelLaw d g,
      ENNReal.ofReal ((UpperMass.rejectedMass density (passes x) ps []).2 /
        UpperMass.sieveProduct density ps) ≤ lowerPrefixEnvelope d K g s x) :
    UpperMass.sieveProduct density ps * lowerFunction s ≤
      ∫ x, (UpperMass.rosserMass density (passes x) ps []).2 ∂allLabelLaw d g := by
  let := allLabelLaw_probability d g hg hg'
  let P := UpperMass.sieveProduct density ps
  let R := fun x => (UpperMass.rosserMass density (passes x) ps []).2
  have hi : Integrable R (allLabelLaw d g) := (integrable_rosserMass _ _ _ hm ps []).2
  have hp : 0 < P := hprod
  have h := realCharge_le (allLabelLaw d g) (fun x => (P-R x)/P)
    (((integrable_const P).sub hi).div_const P) (lowerPrefixEnvelope d K g s)
    (by simpa only [R,P,fun x => (UpperMass.firstRejectionDecomposition density (passes x) ps []).2]
        using hcharge)
    (1-lowerFunction s) (sub_nonneg.mpr (lowerFunction_bounds hs).2)
    (lowerExpectedCharge_le d K g hg hg' s hs)
  rw [integral_div,integral_sub (integrable_const P) hi,integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  change P * lowerFunction s ≤ ∫ x, R x ∂allLabelLaw d g
  nlinarith [(div_le_iff₀ hp).mp h]
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperSupportProof
open UpperMassProof
open scoped ENNReal
noncomputable section
def normalizedGap (x : ℝ) (ps : List ℕ) (upper : Bool) (s : ℝ)
    (sample : Fin (sortedPrimes x).length → ℝ) : ℝ :=
  (if upper then (UpperMass.rejectedMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).1
    else (UpperMass.rejectedMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).2) /
    UpperMass.sieveProduct primeDensity ps
private def depth (upper : Bool) (k : ℕ) := if upper then 2*k else 2*k+1
private theorem ofReal_sum_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (∑ i ∈ S, f i) ≤ ∑ i ∈ S, ENNReal.ofReal (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
theorem normalizedGap_le_envelope (x : ℝ) (ps : List ℕ)
    (hps : ps.Pairwise (· > ·)) (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x)
    (upper : Bool) (s : ℝ) (sample : Fin (sortedPrimes x).length → ℝ) :
    ENNReal.ofReal (normalizedGap x ps upper s sample) ≤
      if upper then upperPrefixEnvelope (sortedPrimes x).length (ps.length+1) (indexedDensity x) s sample
      else lowerPrefixEnvelope (sortedPrimes x).length (ps.length+1) (indexedDensity x) s sample := by
  classical
  let passes := labelPasses (sampleLabel x sample) s
  let ws := firstRejectedWords passes upper ps []
  let R := ws.toFinset
  let K := Finset.range (ps.length+1)
  let T := K.sigma (fun k => increasingTuples (sortedPrimes x).length (depth upper k+1))
  let charge := fun u : List ℕ × List ℕ => firstRejectedMass primeDensity u / UpperMass.sieveProduct primeDensity ps
  let cost := fun q : (Σ k : ℕ, Fin (depth upper k+1) → Fin (sortedPrimes x).length) =>
    ENNReal.ofReal (prefixCoefficient (indexedDensity x) (natTuple q.2)) *
      (firstRejection (depth upper q.1) s).indicator 1 (fun k => sample (q.2 k))
  have hmap : (ws.map Prod.fst).Nodup := firstRejected_prefix_nodup passes upper ps [] (hps.imp (fun h => ne_of_gt h))
  have hnodup : ws.Nodup := List.Nodup.of_map _ hmap
  have hmem (u : R) : (u:List ℕ × List ℕ) ∈ ws := List.mem_toFinset.mp u.property
  have hsub (u : R) := firstRejected_sublist passes upper ps u.val.1 u.val.2 (hmem u)
  have hpw (u : R) (p : ℕ) (hp' : p ∈ u.val.1) := hp p ((hsub u).subset hp')
  let k := fun u : R => (u.val.1.length-1)/2
  have hk (u : R) : u.val.1.length = depth upper (k u)+1 := by
    obtain ⟨earlier,p,he,_,ht,_⟩ := firstRejected_test (sampleLabel x sample) s upper ps _ _ (hmem u)
    have hl : u.val.1.length = earlier.length+1 := by rw [he]; simp
    change u.val.1.length = depth upper ((u.val.1.length-1)/2)+1
    rw [hl]
    cases upper <;> simp [depth] at ht ⊢ <;> omega
  let enc := fun u : R => (⟨k u,wordTuple x _ u.val.1 (hk u) (hpw u)⟩ :
    Σ k : ℕ, Fin (depth upper k+1) → Fin (sortedPrimes x).length)
  have hgood (u : R) := actual_rejected_contribution x sample s upper ps hps hp (depth upper (k u))
    u.val.1 u.val.2 (hmem u) (hk u)
  have hin (u : R) : enc u ∈ T := by
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hgood u).1⟩⟩
    have := (hsub u).length_le
    change (u.val.1.length-1)/2 < ps.length+1
    omega
  have hinj : Function.Injective enc := by
    intro u v he
    have hu := wordTuple_decodes x _ u.val.1 (hk u) (hpw u)
    have hv := wordTuple_decodes x _ v.val.1 (hk v) (hpw v)
    have h := congrArg (fun q : Σ k : ℕ, Fin (depth upper k+1) → Fin (sortedPrimes x).length =>
      List.ofFn (fun j => primeAt x (q.2 j))) he
    change List.ofFn _ = List.ofFn _ at h
    exact Subtype.ext (List.inj_on_of_nodup_map hmap (hmem u) (hmem v) (hu.symm.trans (h.trans hv)))
  have hcost (u : R) : ENNReal.ofReal (charge u) ≤ cost (enc u) := by
    obtain ⟨_,_,he,hb⟩ := hgood u
    unfold cost enc
    rw [Set.indicator_of_mem he]
    simp only [Pi.one_apply,mul_one]
    exact ENNReal.ofReal_le_ofReal hb
  have hexpand : normalizedGap x ps upper s sample = ∑ u ∈ R, charge u := by
    unfold normalizedGap
    rw [← firstRejectedWords_mass primeDensity passes upper ps [], ← List.sum_toFinset _ hnodup]
    exact Finset.sum_div _ _ _
  rw [hexpand]
  calc
    _ ≤ ∑ u ∈ R, ENNReal.ofReal (charge u) := ofReal_sum_le R charge
    _ = ∑ u ∈ R.attach, ENNReal.ofReal (charge u) := (Finset.sum_attach R _).symm
    _ ≤ ∑ u ∈ R.attach, cost (enc u) := Finset.sum_le_sum (fun u _ => hcost u)
    _ = ∑ q ∈ R.attach.image enc, cost q := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ q ∈ T, cost q := Finset.sum_le_sum_of_subset (by
      intro q hq
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
      exact hin u)
    _ = _ := by
      rw [Finset.sum_sigma]
      cases upper <;> rfl
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory Set UpperSupportProof
theorem measurable_sampleLabel (x : ℝ) (p : ℕ) :
    Measurable (fun sample => sampleLabel x sample p) := by
  by_cases h : p ∈ primeInterval 23 x
  · simpa only [sampleLabel, dite_eq_left h] using measurable_pi_apply (primeIndex x p h)
  · simpa only [sampleLabel, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin (sortedPrimes x).length → ℝ => (0:ℝ)))
theorem measurableSet_labelPasses (x s : ℝ) (selected : List ℕ) (p : ℕ) :
    MeasurableSet {sample | labelPasses (sampleLabel x sample) s selected p = true} := by
  have hsum (w : List ℕ) : Measurable (fun sample => (w.map (sampleLabel x sample)).sum) := by
    induction w with
    | nil => exact measurable_const
    | cons q qs ih => exact (measurable_sampleLabel x q).add ih
  simpa only [labelPasses,decide_eq_true_eq,Pi.add_apply,Pi.mul_apply] using
    measurableSet_lt ((hsum selected).add (measurable_const.mul (measurable_sampleLabel x p)))
      (measurable_const (a:=s))
theorem sampleLabel_window_ae (x : ℝ) (hx : 1 < x) :
    ∀ᵐ sample ∂allLabelLaw (sortedPrimes x).length (indexedDensity x),
      ∀ p ∈ primeInterval 23 x,
        sampleLabel x sample p * Real.log x ∈ Ioc (primeLabelLeft x p) (primeLabelRight x p) := by
  filter_upwards [allLabelLaw_windows (sortedPrimes x).length (indexedDensity x)
    (fun i => (indexed_density_range x i).1) (fun i => (indexed_density_range x i).2)] with σ h p hp
  let i := primeIndex x p hp
  have hw := (indexed_window_iff x i.val i.isLt hx (σ i)).mp (h i)
  simpa only [sampleLabel,dite_eq_left hp,i,primeAt_index] using hw
theorem labelPasses_scale (label : ℕ → ℝ) (level c : ℝ) (hc : 0 < c) :
    labelPasses (fun p => label p * c) (level*c) = labelPasses label level := by
  funext w p
  have hsum (v : List ℕ) : (v.map (fun q => label q*c)).sum = (v.map label).sum*c := by
    induction v with
    | nil => simp
    | cons q qs ih => simp [ih,add_mul]
  unfold labelPasses
  rw [hsum, ← mul_assoc, ← add_mul]
  simp [mul_lt_mul_iff_left₀ hc]
theorem primeList_sieveProduct_pos (x : ℝ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) : 0 < UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    apply mul_pos _ (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    have h := (mem_primeInterval.mp (hp p List.mem_cons_self)).2.1
    unfold primeDensity
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory UpperSupportProof
theorem actualUpperMass (x s : ℝ) (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) (hs : 1 ≤ s) :
    (∫ sample, (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).1
      ∂allLabelLaw (sortedPrimes x).length (indexedDensity x)) ≤
      UpperMass.sieveProduct primeDensity ps * upperFunction s := by
  apply upperRealMass_le _ (ps.length+1) _ (fun i => (indexed_density_range x i).1)
    (fun i => (indexed_density_range x i).2) _ hs _ _ (primeList_sieveProduct_pos x ps hp)
    _ (measurableSet_labelPasses x s)
  exact ae_of_all _ (fun sample => normalizedGap_le_envelope x ps hps hp true s sample)
theorem actualLowerMass (x s : ℝ) (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) (hs : 2 ≤ s) :
    UpperMass.sieveProduct primeDensity ps * lowerFunction s ≤
      ∫ sample, (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).2
      ∂allLabelLaw (sortedPrimes x).length (indexedDensity x) := by
  apply lowerRealMass_le _ (ps.length+1) _ (fun i => (indexed_density_range x i).1)
    (fun i => (indexed_density_range x i).2) _ hs _ _ (primeList_sieveProduct_pos x ps hp)
    _ (measurableSet_labelPasses x s)
  exact ae_of_all _ (fun sample => normalizedGap_le_envelope x ps hps hp false s sample)
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperSupportProof
open MeasureTheory UpperBranchWeights UpperBranchProof UpperMassProof
noncomputable section
def eligiblePrimes (N : ℕ) (x : ℝ) := (UpperProduct.primesBelow x).filter (fun p => ¬p ∣ N)
def largePrimesList (N : ℕ) (x : ℝ) : List ℕ :=
  ((eligiblePrimes N x).filter (fun p => 23 ≤ p)).sort (· ≥ ·)
def exactSmallPrimesList (N : ℕ) (x : ℝ) : List ℕ :=
  ((eligiblePrimes N x).filter (fun p => ¬23 ≤ p)).sort (· ≥ ·)
def canRow (N : ℕ) (x s : ℝ) (upper : Bool) : DivisorRow :=
  meanDivisorRow (allLabelLaw (sortedPrimes x).length (indexedDensity x))
    (fun sample => fullPasses (labelPasses (sampleLabel x sample) s)) upper
    (largePrimesList N x ++ exactSmallPrimesList N x)
theorem mem_eligible {N p : ℕ} {x : ℝ} :
    p ∈ eligiblePrimes N x ↔ (p.Prime ∧ (p:ℝ)<x) ∧ ¬p ∣ N := by
  simp [eligiblePrimes,UpperProduct.mem_primesBelow]
theorem mem_largeList {N p : ℕ} {x : ℝ} :
    p ∈ largePrimesList N x ↔ p ∈ eligiblePrimes N x ∧ 23 ≤ p := by simp [largePrimesList]
theorem mem_smallList {N p : ℕ} {x : ℝ} :
    p ∈ exactSmallPrimesList N x ↔ p ∈ eligiblePrimes N x ∧ p < 23 := by simp [exactSmallPrimesList]
theorem largeList_sort (N : ℕ) (x : ℝ) : (largePrimesList N x).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise
theorem largeList_primeInterval {N p : ℕ} {x : ℝ} (h : p ∈ largePrimesList N x) :
    p ∈ primeInterval 23 x := by
  obtain ⟨he,hp⟩ := mem_largeList.mp h
  obtain ⟨⟨hpr,hpx⟩,_⟩ := mem_eligible.mp he
  exact mem_primeInterval.mpr ⟨hpr,by exact_mod_cast hp,hpx⟩
theorem allList_mem {N p : ℕ} {x : ℝ} :
    p ∈ largePrimesList N x ++ exactSmallPrimesList N x ↔ p ∈ eligiblePrimes N x := by
  rw [List.mem_append,mem_largeList,mem_smallList]
  by_cases h : 23 ≤ p <;> simp [h,show (p<23) ↔ ¬23≤p by omega]
theorem allList_nodup (N : ℕ) (x : ℝ) : (largePrimesList N x ++ exactSmallPrimesList N x).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,?_⟩
  intro p hp q hq he
  subst q
  exact (Nat.not_lt_of_ge (mem_largeList.mp hp).2) (mem_smallList.mp hq).2
theorem smallList_smallPrimes {N p : ℕ} {x : ℝ} (hN : Even N)
    (hp : p ∈ exactSmallPrimesList N x) : p ∈ smallPrimes := by
  obtain ⟨he,hlt⟩ := mem_smallList.mp hp
  obtain ⟨⟨hpr,_⟩,hnd⟩ := mem_eligible.mp he
  have hne : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp hN)
  interval_cases p <;> norm_num [smallPrimes] at *
theorem full_test_measurable (x s : ℝ) (v : List ℕ) (p : ℕ) :
    MeasurableSet {sample | fullPasses (labelPasses (sampleLabel x sample) s) v p = true} := by
  by_cases h : p < 23
  · simp [fullPasses,h]
  · simpa only [fullPasses,ite_eq_right h] using measurableSet_labelPasses x s v p
theorem actual_law_prob (x : ℝ) :
    IsProbabilityMeasure (allLabelLaw (sortedPrimes x).length (indexedDensity x)) :=
  allLabelLaw_probability _ _ (fun i => (indexed_density_range x i).1)
    (fun i => (indexed_density_range x i).2)
private theorem product_on_list (ps : List ℕ) :
    UpperMass.sieveProduct primeDensity ps = (ps.map UpperProduct.sieveFactor).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [UpperMass.sieveProduct,UpperProduct.sieveFactor,primeDensity,ih]
theorem canRow_product (N : ℕ) (x : ℝ) :
    UpperMass.sieveProduct primeDensity (largePrimesList N x) *
      UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x) = UpperProduct.sieveProduct N x := by
  rw [product_on_list, product_on_list]
  unfold largePrimesList exactSmallPrimesList
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),
    ← List.prod_toFinset _ (Finset.sort_nodup _ _)]
  simp only [Finset.sort_toFinset]
  exact Finset.prod_filter_mul_prod_filter_not _ (fun p => 23 ≤ p) _
theorem canRow_bounded (N : ℕ) (x s : ℝ) (upper : Bool) : (canRow N x s upper).bounded := by
  let := actual_law_prob x
  exact meanDivisorRow_bounded _ _ _ _
theorem canRow_pointwise (N : ℕ) (x s : ℝ) (n : ℕ) :
    (canRow N x s false).value n ≤ (if ∀ p ∈ eligiblePrimes N x, ¬p ∣ n then 1 else 0) ∧
    (if ∀ p ∈ eligiblePrimes N x, ¬p ∣ n then 1 else 0) ≤ (canRow N x s true).value n := by
  let := actual_law_prob x
  have hs := meanDivisorRow_sandwich (allLabelLaw (sortedPrimes x).length (indexedDensity x))
    _ (full_test_measurable x s)
    _ (allList_nodup N x) (fun p h => (mem_eligible.mp (allList_mem.mp h)).1.1) n
  have he : (∀ p ∈ largePrimesList N x ++ exactSmallPrimesList N x, ¬p ∣ n) ↔
      (∀ p ∈ eligiblePrimes N x, ¬p ∣ n) := by simp only [allList_mem]
  by_cases hf : ∀ p ∈ eligiblePrimes N x, ¬p ∣ n
  · simpa only [canRow,ite_eq_left hf,ite_eq_left (he.mpr hf)] using hs
  · simpa only [canRow,ite_eq_right hf,ite_eq_right (fun h => hf (he.mp h))] using hs
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperMassProof
noncomputable section
open MeasureTheory UpperSupportProof
private theorem primeSieveProduct_nonneg (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    0 ≤ UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => exact zero_le_one
  | cons p ps ih =>
    apply mul_nonneg _ (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hp p List.mem_cons_self).two_le
    unfold primeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
theorem canRow_mass_integral (N : ℕ) (x s : ℝ) (upper : Bool) :
    (canRow N x s upper).mass =
      (∫ sample, (if upper then
        (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s)
          (largePrimesList N x) []).1 else
        (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s)
          (largePrimesList N x) []).2)
        ∂allLabelLaw (sortedPrimes x).length (indexedDensity x)) *
      UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x) := by
  let := actual_law_prob x
  unfold canRow
  rw [meanDivisorRow_mass _ _ (full_test_measurable x s) _ _ (allList_nodup N x)
    (fun _ h => (mem_eligible.mp (allList_mem.mp h)).1.1)]
  simp_rw [full_rosser_mass _ _ (largePrimesList N x) (exactSmallPrimesList N x) []
    (fun _ h => (mem_largeList.mp h).2) (fun _ h => (mem_smallList.mp h).2)]
  cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true,integral_mul_const]
theorem actualMeanRow_upper_mass (N : ℕ) (x s : ℝ) (hs : 1 ≤ s) :
    (canRow N x s true).mass ≤ UpperProduct.sieveProduct N x * upperFunction s := by
  rw [canRow_mass_integral,← canRow_product]
  simp only [ite_true]
  have h := actualUpperMass x s (largePrimesList N x) (largeList_sort N x)
    (fun _ h => largeList_primeInterval h) hs
  have hp := primeSieveProduct_nonneg (exactSmallPrimesList N x)
    (fun _ h => (mem_eligible.mp (mem_smallList.mp h).1).1.1)
  linarith only [mul_le_mul_of_nonneg_right h hp, mul_right_comm
    (UpperMass.sieveProduct primeDensity (largePrimesList N x)) (upperFunction s)
    (UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x))]
theorem actualMeanRow_lower_mass (N : ℕ) (x s : ℝ) (hs : 2 ≤ s) :
    UpperProduct.sieveProduct N x * lowerFunction s ≤ (canRow N x s false).mass := by
  rw [canRow_mass_integral,← canRow_product]
  simp only [Bool.false_eq_true,ite_false]
  have h := actualLowerMass x s (largePrimesList N x) (largeList_sort N x)
    (fun _ h => largeList_primeInterval h) hs
  have hp := primeSieveProduct_nonneg (exactSmallPrimesList N x)
    (fun _ h => (mem_eligible.mp (mem_smallList.mp h).1).1.1)
  linarith only [mul_le_mul_of_nonneg_right h hp, mul_right_comm
    (UpperMass.sieveProduct primeDensity (largePrimesList N x)) (lowerFunction s)
    (UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x))]
theorem normalizedProduct_pos (N : ℕ) (x : ℝ) (hN : Even N) :
    0 < UpperProduct.sieveProduct N x := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨⟨hpr,_⟩,hnd⟩ := mem_eligible.mp hp
  have hne : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp hN)
  exact strict_factor_pos p (by exact_mod_cast (lt_of_le_of_ne hpr.two_le hne.symm))
theorem actualNormalized_upper_mass (N : ℕ) (x s : ℝ) (hN : Even N) (hs : 1 ≤ s) :
    (canRow N x s true).mass / UpperProduct.sieveProduct N x ≤ upperFunction s := by
  apply (div_le_iff₀ (normalizedProduct_pos N x hN)).mpr
  simpa only [mul_comm (upperFunction s)] using actualMeanRow_upper_mass N x s hs
theorem actualNormalized_lower_mass (N : ℕ) (x s : ℝ) (hN : Even N) (hs : 2 ≤ s) :
    lowerFunction s ≤ (canRow N x s false).mass / UpperProduct.sieveProduct N x := by
  apply (le_div_iff₀ (normalizedProduct_pos N x hN)).mpr
  simpa only [mul_comm (lowerFunction s)] using actualMeanRow_lower_mass N x s hs
end
end ChenSections.UpperMassProof
end

section
namespace ChenSections.UpperSupportProof
open MeasureTheory UpperMassProof
noncomputable section
theorem canRow_arithmetic (N : ℕ) (x s : ℝ) (upper : Bool) (d : ℕ)
    (hd : d ∈ (canRow N x s upper).divisors) :
    0 < d ∧ d.Coprime N ∧ ∀ p, p.Prime → p ∣ d → (p:ℝ) < x := by
  have hposs := (Finset.mem_filter.mp hd).1
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hposs)
  have hsub := List.mem_sublists.mp hw
  have hall (p : ℕ) (hp : p ∈ w) := mem_eligible.mp (allList_mem.mp (hsub.subset hp))
  have hpr := fun p h => (hall p h).1.1
  have hprod (v : List ℕ) (hv : ∀ p ∈ v, p.Prime ∧ ¬p ∣ N) : 0 < v.prod ∧ v.prod.Coprime N := by
    induction v with
    | nil => simp
    | cons p v ih =>
      obtain ⟨hprime,hnd⟩ := hv p (by simp)
      obtain ⟨hpos,hcop⟩ := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      exact ⟨Nat.mul_pos hprime.pos hpos,(hprime.coprime_iff_not_dvd.mpr hnd).mul_left hcop⟩
  have h := hprod w (fun p hp => ⟨hpr p hp,(hall p hp).2⟩)
  exact ⟨h.1,h.2,fun p hp hd => (hall p (prime_dvd_list_product p hp w hpr hd)).1.2⟩
theorem canRow_squarefree (N : ℕ) (x s : ℝ) (upper : Bool) (d : ℕ)
    (hd : d ∈ (canRow N x s upper).divisors) : Squarefree d := by
  have hposs := (Finset.mem_filter.mp hd).1
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hposs)
  have hsub := List.mem_sublists.mp hw
  have hnd := (allList_nodup N x).sublist hsub
  have hprime (p : ℕ) (hp : p ∈ w) := (mem_eligible.mp (allList_mem.mp (hsub.subset hp))).1.1
  clear hw hsub hposs hd
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hnd
    have hp := hprime p (by simp)
    have hrest := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    have hcop := hp.coprime_iff_not_dvd.mpr
      (fun h => hn (prime_dvd_list_product p hp w hrest h))
    exact (Nat.squarefree_mul hcop).2 ⟨hp.squarefree,ih ht hrest⟩
theorem canRow_support (hprod : TailPrimeProductEstimate) (N : ℕ) (x s : ℝ) (upper : Bool)
    (he : Even N) (hx : 409.4 ≤ Real.log x) (hx1 : 1 < x) (hs : 1 ≤ s)
    (d : ℕ) (hd : d ∈ (canRow N x s upper).divisors) :
    Real.log d ≤ (s*Real.log x+25)/0.9879+15.4 := by
  classical
  by_contra! hlarge
  apply (Finset.mem_filter.mp hd).2
  unfold meanCoefficient
  calc
    _ = ∫ _ : Fin (sortedPrimes x).length → ℝ, (0:ℝ)
          ∂allLabelLaw (sortedPrimes x).length (indexedDensity x) := by
      apply integral_congr_ae
      filter_upwards [sampleLabel_window_ae x hx1] with σ hwin
      unfold retainedCoefficient
      split
      next => rfl
      next w hfind =>
        have hw := List.mem_of_find?_eq_some hfind
        have hwd : w.prod = d := by simpa using List.find?_some hfind
        rw [← labelPasses_scale (sampleLabel x σ) s (Real.log x) (Real.log_pos hx1)] at hw
        have hb := full_word_support hprod x (s*Real.log x) (largePrimesList N x)
          (exactSmallPrimesList N x) w upper (fun p => sampleLabel x σ p * Real.log x) hx
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.log_pos hx1).le])
          (fun _ hh => smallList_smallPrimes he hh) (Finset.sort_nodup _ _)
          (fun p hh => ⟨(mem_primeInterval.mp (largeList_primeInterval hh)).1,(mem_largeList.mp hh).2,
            (mem_primeInterval.mp (largeList_primeInterval hh)).2.2⟩)
          (largeList_sort N x) (fun p hh => ⟨(hwin p (largeList_primeInterval hh)).1.le,
            (hwin p (largeList_primeInterval hh)).2⟩) hw
        rw [hwd] at hb
        exact (not_lt_of_ge hb hlarge).elim
    _ = 0 := by simp
end
end ChenSections.UpperSupportProof
end

section
namespace ChenSections.UpperBranchCanonical
open Real Finset UpperSupportProof UpperBranchAssembly UpperBranchProof UpperBranchWeights UpperMassProof
open scoped Classical
theorem sieve_eq_eligible {N : ℕ} {x : ℝ} (hx : x ≤ N) : sievePrimes N x=eligiblePrimes N x := by
  ext p
  rw [mem_eligible]
  simp only [sievePrimes,mem_filter,mem_range]
  exact ⟨fun ⟨_,hp,hx,hd⟩ => ⟨⟨hp,hx⟩,hd⟩,
    fun ⟨⟨hp,hpx⟩,hd⟩ => ⟨by exact_mod_cast hpx.trans_le hx,hp,hpx,hd⟩⟩
private theorem level_denominator {L : ℝ} (hL : 0 < L) : L^(7/2:ℝ)=L^3*√L := by
  rw [sqrt_eq_rpow,show (7/2:ℝ)=(3:ℕ)+(1/2:ℝ) by norm_num,rpow_add hL,rpow_natCast]
theorem ordinary_rows_tight (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N ≠ 0) (he : Even N)
    {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) :
    OrdinaryRows N ⌊0.305*(√N/(L^3*√L))⌋₊ L (canRow N (exp (0.089*L)) (0.4786/0.089) false)
      (fun q => canRow N (exp (0.089*L)) ((0.4786-log q/L)/0.089) true) := by
  let z := exp (0.089*L)
  let y := exp ((1/3)*L)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL0 : 0 < L := by linarith
  have hz : 1 < z := one_lt_exp_iff.mpr (by positivity)
  have hlogz : log z=0.089*L := log_exp _
  have h409 : 409.4 ≤ log z := by rw [hlogz]; linarith
  have hzN : z ≤ N := by
    rw [←exp_log hN0,hlog]; exact exp_le_exp.mpr (by linarith)
  have hsup {d : ℕ} (hd : log d ≤ (0.4786*L+25)/0.9879+15.4) :
      d ≤ ⌊0.305*(√N/(L^3*√L))⌋₊ := by
    have ht := hd.trans_lt (UpperSupport.support_halfline L hL).1
    by_cases hd0 : d=0
    · simp [hd0]
    have hdpos : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have h305 : -(1.2:ℝ) ≤ log 0.305 := by
      have hlog' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200/183)
      have h := log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (200/183:ℝ)≠0)
      rw [show (3:ℝ)*(200/183)=(0.305:ℝ)⁻¹ by norm_num,log_inv] at h
      linarith [log_three_lt_d9]
    apply Nat.le_floor
    apply (log_le_log_iff hdpos (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity : (√(N:ℝ)/(L^3*√L)) ≠ 0),
      ←level_denominator hL0,log_div (sqrt_pos.mpr hN0).ne' (rpow_pos_of_pos hL0 _).ne',
      log_sqrt hN0.le,log_rpow hL0,hlog]
    linarith
  have hQ {q : ℕ} (hq : q ∈ outerPrimes N z y) :
      q.Prime ∧ ¬q∣N ∧ z ≤ q ∧ 1 ≤ (0.4786-log q/L)/0.089 := by
    obtain ⟨hq,hnd⟩ := mem_filter.mp hq
    obtain ⟨_,hpr,hz',hy⟩ := mem_filter.mp hq
    have hp0 : (0:ℝ) < q := by exact_mod_cast hpr.pos
    have hu := log_lt_log hp0 hy
    change log (q:ℝ) < log (exp ((1/3)*L)) at hu
    rw [log_exp] at hu
    have h₁ := (div_lt_iff₀ hL0).mpr hu
    exact ⟨hpr,hnd,hz',(le_div_iff₀ (by norm_num)).mpr (by linarith)⟩
  have hsame := sieve_eq_eligible hzN
  have hind (n : ℕ) : (if survives (sievePrimes N z) n then (1:ℝ) else 0) =
      (if ∀ p ∈ eligiblePrimes N z, ¬p∣n then (1:ℝ) else 0) := by
    by_cases h : survives (sievePrimes N z) n
    · have h' : ∀ p ∈ eligiblePrimes N z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_left h,ite_eq_left h']
    · have h' : ¬∀ p ∈ eligiblePrimes N z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_right h,ite_eq_right h']
  refine ⟨canRow_bounded N z _ false,fun _ _ => canRow_bounded N z _ true,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic N z _ false d hd
    have hs := canRow_support (tail_prod hpsi) N z (0.4786/0.089) false he h409 hz (by norm_num) d hd
    rw [hlogz,show (0.4786/0.089)*(0.089*L)=0.4786*L by ring] at hs
    exact ⟨mem_Icc.mpr ⟨hpos,hsup hs⟩,hcop⟩
  · intro q hq d hd
    obtain ⟨hpr,hnd,hzq,hpar⟩ := hQ hq
    obtain ⟨hd0,hcop,hsmall⟩ := canRow_arithmetic N z _ true d hd
    have hqd : q.Coprime d := hpr.coprime_iff_not_dvd.mpr
      (fun h => (not_lt_of_ge hzq) (hsmall q hpr h))
    have hs := canRow_support (tail_prod hpsi) N z _ true he h409 hz hpar d hd
    rw [hlogz,show ((0.4786-log q/L)/0.089)*(0.089*L)=0.4786*L-log q by field_simp] at hs
    have hs' := UpperSupport.distinguished_prime_support _ _ _
      (log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤q)) hs
    rw [←log_mul (by exact_mod_cast hpr.ne_zero) (by exact_mod_cast hd0.ne'),←Nat.cast_mul] at hs'
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hd0,hsup hs'⟩,
      Nat.Coprime.mul_left (hpr.coprime_iff_not_dvd.mpr hnd) hcop,hqd,hsmall⟩
  · intro p hp
    exact (canRow_pointwise N z (0.4786/0.089) (N-p)).1.trans_eq (hind _).symm
  · intro q hq p hp
    exact (hind _).trans_le (canRow_pointwise N z ((0.4786-log q/L)/0.089) (N-p)).2
  · exact actualMeanRow_lower_mass N z _ (by norm_num)
  · intro q hq
    exact actualMeanRow_upper_mass N z _ (hQ hq).2.2.2
theorem ordinary_rows (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N ≠ 0) (he : Even N)
    {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) :
    OrdinaryRows N ⌊√N/(L^3*√L)⌋₊ L (canRow N (exp (0.089*L)) (0.4786/0.089) false)
      (fun q => canRow N (exp (0.089*L)) ((0.4786-log q/L)/0.089) true) := by
  have h := ordinary_rows_tight hpsi N hN he hlog hL
  have hL0 : 0 < L := by linarith
  have hH := Nat.floor_mono (show 0.305*(√(N:ℝ)/(L^3*√L)) ≤ √N/(L^3*√L) from
    mul_le_of_le_one_left (by positivity) (by norm_num))
  exact ⟨h.bounded,h.outer_bounded,fun d hd =>
    ⟨Finset.Icc_subset_Icc le_rfl hH (h.support d hd).1,(h.support d hd).2⟩,
    fun q hq d hd => ⟨Finset.Icc_subset_Icc le_rfl hH (h.outer_support q hq d hd).1,
      (h.outer_support q hq d hd).2⟩,h.lower,h.upper,h.lower_mass,h.upper_mass⟩
theorem ordinary_estimate (hpsi : IntegratedPsiBound)
    (N : ℕ) (hN : N ≠ 0) (he : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hA : (N:ℝ)/L ≤ (UpperErrorProof.ordinaryPrimes N).card ∧
      ((UpperErrorProof.ordinaryPrimes N).card:ℝ) ≤ (1+2/L)*N/L)
    (hap : ∀ d ∈ Finset.Icc 1 ⌊√N/(L^3*√L)⌋₊, d.Coprime N →
      |((UpperErrorProof.progressionPrimes N d).card:ℝ)-
       ((UpperErrorProof.ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ 0.195*√N*L) :
    (11.2273-9.0704-0.00583)*(Manuscript.singularSeries N*N/L^2) <
      ((UpperSupport.ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ UpperSupport.mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((UpperSupport.ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hL0 : 0 < L := by linarith
  exact ordinary_from_rows hpsi N _ hN he hlog hL (Nat.floor_le (by positivity))
    hA hap _ _ (ordinary_rows hpsi N hN he hlog hL)
end ChenSections.UpperBranchCanonical
end

section
namespace ChenSections.UpperBranchCanonicalSwitch
open Real Finset UpperSupportProof UpperBranchCanonical UpperBranchSwitchAssembly UpperBranchProof
open UpperBranchWeights UpperBranchRect UpperMassProof
open scoped Classical
private theorem modEq_indicator (N : ℕ) (x s : ℝ) (hx : x ≤ N) (a b : ℕ) :
    (if rectKeep N (sievePrimes N x) (a,b) then (1:ℝ) else 0) ≤
      divisorWeight (canRow N x s true).divisors (canRow N x s true).coefficient
        (fun d => Nat.ModEq d (a*b) N) := by
  let m := if a*b ≤ N then N-a*b else a*b-N
  have heq (d : ℕ) : Nat.ModEq d (a*b) N ↔ d ∣ m := by
    by_cases h : a*b ≤ N
    · simpa only [m,ite_eq_left h] using (@Nat.modEq_iff_dvd' d (a*b) N h)
    · rw [show m=a*b-N by simp [m,h],←Nat.modEq_iff_dvd' (by omega : N≤a*b)]
      exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  have h := (canRow_pointwise N x s m).2
  simpa only [rectKeep,sieve_eq_eligible hx,heq,DivisorRow.value] using h
theorem switched_row (N : ℕ) (hN : N ≠ 0) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) :
    SwitchedRow N L (canRow N (exp (L/3)) (0.474/(1/3)) true) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hy : exp (L/3) ≤ N := by rw [←exp_log hN0,hlog]; exact exp_le_exp.mpr (by linarith)
  refine ⟨canRow_bounded N _ _ true,fun i hi v hv => modEq_indicator N _ _ hy v.1 v.2,?_⟩
  exact actualMeanRow_upper_mass N _ _ (by norm_num)
theorem switched_support (hpsi : IntegratedPsiBound) (N : ℕ) (he : Even N) {L : ℝ}
    (hlog : log N=L) (hL : 4600 ≤ L) (d : ℕ)
    (hd : d ∈ (canRow N (exp (L/3)) (0.474/(1/3)) true).divisors) :
    d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic N _ _ true d hd
  have hoc := canRow_support (tail_prod hpsi) N (exp (L/3)) (0.474/(1/3)) true he
    (by rw [log_exp]; linarith) (one_lt_exp_iff.mpr (by positivity)) (by norm_num) d hd
  rw [log_exp,show (0.474/(1/3))*(L/3)=0.474*L by ring] at hoc
  have hh := hoc.trans_lt (UpperSupport.support_halfline L hL).2
  have hbound := modulus_below_H N d 6 1.5 (hlog ▸ hL) (by norm_num) (hlog ▸ hh)
  rw [hlog,show L^(6:ℝ)=L^6 by norm_cast] at hbound
  have hodd : Odd d := by
    rw [←Nat.not_even_iff_odd]
    intro hh
    have h := Nat.dvd_gcd (even_iff_two_dvd.mp hh) (even_iff_two_dvd.mp he)
    change d.gcd N=1 at hcop
    rw [hcop] at h
    norm_num at h
  exact ⟨Finset.mem_Icc.mpr ⟨hpos,Nat.le_floor hbound.le⟩,canRow_squarefree N _ _ true d hd,hodd,hcop⟩
end ChenSections.UpperBranchCanonicalSwitch
end

section
namespace ChenSections.UpperBranchFlexible
open Real Finset UpperSupport UpperSupportProof UpperBranchAssembly UpperBranchCanonical UpperErrorProof
theorem ordinary_with_error (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N≠0) (he : Even N)
    {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) (κ E : ℝ) (hκ : 0≤κ) (hE : 0≤E)
    (hnum : 1.5*0.305*κ ≤ 0.74*67.8*E)
    (hap : ∀ d ∈ Finset.Icc 1 ⌊0.305*(√N/(L^3*√L))⌋₊, d.Coprime N →
      |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ κ*√N*L) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries N*N/L^2) <
      ((ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL0 : 0<L := by linarith
  have hA := UpperErrorPrimeCount.ordinary_card_bounds hpsi N (hlog ▸ hL)
  rw [hlog] at hA
  apply ordinary_from_rows_budget hpsi N _ hN he hlog hL _ E
    (mul_nonneg (mul_nonneg hκ (sqrt_nonneg _)) hL0.le) _ hA hap _ _ (ordinary_rows_tight hpsi N hN he hlog hL)
  have hs : 67.8 ≤ √L := by nlinarith [sq_sqrt hL0.le,sqrt_nonneg L]
  have hu := UpperErrors.singularSeries_gt N
  have hlS := sqrt_pos.mpr hL0
  have hfactor : 1.5*0.305*κ/√L ≤ E*Manuscript.singularSeries N := by
    apply (div_le_iff₀ hlS).mpr
    exact hnum.trans (by
      calc
        _ = (0.74*E)*67.8 := by ring
        _ ≤ (Manuscript.singularSeries N*E)*√L := mul_le_mul
          (mul_le_mul_of_nonneg_right hu.le hE) hs (by norm_num) (mul_nonneg (by linarith) hE)
        _ = _ := by ring)
  calc
    _ ≤ (3/2)*(0.305*(√N/(L^3*√L)))*(κ*√N*L) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)) (by positivity)
    _ = (1.5*0.305*κ/√L)*(N/L^2) := by
      field_simp; ring_nf; rw [sq_sqrt hN0.le]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hfactor (div_nonneg hN0.le (sq_nonneg L))
      convert h using 1; ring
end ChenSections.UpperBranchFlexible
end

section
namespace TwinSections
open Real Finset ChenSections UpperSupport UpperSupportProof UpperProduct UpperBranchProof
open UpperBranchWeights UpperBranchOrdinary UpperMassProof UpperBranchMass
open scoped Classical
theorem twin_ordinary_prime_sum (hpsi : IntegratedPsiBound) {L : ℝ} (hL : 4600 ≤ L) (X : ℕ) :
    (∑ q ∈ twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
       upperFunction ((0.4786-log q/L)/0.089)/(q.totient:ℝ)) ≤
      ((∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) +
         2*upperFunction ((0.4786-1/3)/0.089)/L^2)/(1-10^(-15:ℤ)) := by
  obtain ⟨P, hPX, hP⟩ := Nat.exists_infinite_primes X
  have hL0 : 0 < L := by linarith
  have hsub : twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L)) ⊆
      outerPrimes P (exp (0.089*L)) (exp ((1/3)*L)) := by
    intro q hq
    obtain ⟨hm, _⟩ := mem_filter.mp hq
    obtain ⟨hr, hpr, ha, hb⟩ := mem_filter.mp hm
    have hqX := mem_range.mp hr
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, ha, hb⟩, ?_⟩
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hpr hP).mp hd
    omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (ordinary_prime_sum hpsi hL P)
  intro q hq _
  obtain ⟨_, hp, ha, hb⟩ := mem_filter.mp (mem_filter.mp hq).1
  have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hx := log_le_log (exp_pos _) ha
  have hy := log_lt_log hp0 hb
  rw [log_exp] at hx hy
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply upperFunction_nonneg
  constructor
  · apply (le_div_iff₀ (by norm_num)).mpr
    linarith only [(div_lt_iff₀ hL0).mpr hy]
  · unfold UpperSieveIntegrals.sieveParameter
    apply (div_le_iff₀ (by norm_num)).mpr
    linarith only [(le_div_iff₀ hL0).mpr hx]
theorem twin_ordinary_from_rows_budget (hpsi : IntegratedPsiBound)
    (X H : ℕ) (hX : X ≠ 0) {L : ℝ} (hlog : log X = L) (hL : 4600 ≤ L)
    (B E : ℝ) (hB : 0 ≤ B)
    (hBE : (3/2)*(H:ℝ)*B ≤ E*(Manuscript.singularSeries 2*X/L^2))
    (hA : (X:ℝ)/L ≤ (twinOrdinaryPrimes X).card ∧
      ((twinOrdinaryPrimes X).card:ℝ) ≤ (1+2/L)*X/L)
    (hap : ∀ d ∈ Finset.Icc 1 H, d.Coprime 2 →
      |((twinProgressionPrimes X d).card:ℝ)-((twinOrdinaryPrimes X).card:ℝ)/(d.totient:ℝ)| ≤ B)
    (R : DivisorRow) (T : ℕ → DivisorRow) (hrows : TwinOrdinaryRows X H L R T) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries 2*X/L^2) <
      ((twinSurvivors X (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
        (((twinSurvivors X (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  let V := sieveProduct 2 (exp (0.089*L))
  let U := Manuscript.singularSeries 2
  let scale := U*X/L^2
  let A : ℝ := (twinOrdinaryPrimes X).card
  let Q := twinOuterPrimes X (exp (0.089*L)) (exp ((1/3)*L))
  let I := (∫ u in (0.089:ℝ)..(1/3), ordinaryWeight u/u) + 2*ordinaryWeight (1/3)/L^2
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hU : 0.74 < U := UpperErrors.singularSeries_gt 2
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hv := twin_product_from_integratedPsi hpsi (exp (0.089*L)) (exp_pos _)
    (by rw [log_exp]; linarith)
  rw [log_exp] at hv
  rw [show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  change (1-(10:ℝ)^(-10:ℤ))*U/(0.089*L) ≤ V ∧ V ≤ (1+(10:ℝ)^(-10:ℤ))*U/(0.089*L) at hv
  obtain ⟨hm0,hm1,_⟩ := main_budgets L hL
  change (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I < 9.0704 at hm1
  have hv0 : 0 ≤ V := (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)).trans hv.1
  have hf : 0 ≤ lowerFunction (0.4786/0.089) :=
    nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 11.2273) hm0.le) (by norm_num)
  have hlow : 11.2273*scale < A*R.mass := by
    calc
      _ < ((1-10^(-10:ℤ))/0.089*lowerFunction (0.4786/0.089))*scale := mul_lt_mul_of_pos_right hm0 hs
      _ = ((X:ℝ)/L)*(((1-10^(-10:ℤ))*U/(0.089*L))*lowerFunction (0.4786/0.089)) := by unfold scale; ring
      _ ≤ A*R.mass := mul_le_mul hA.1 ((mul_le_mul_of_nonneg_right hv.1 hf).trans hrows.lower_mass)
        (by apply mul_nonneg _ hf; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hA0
  have hsum := twin_ordinary_prime_sum hpsi hL X
  change (∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ)) ≤ I/(1-10^(-15:ℤ)) at hsum
  have hsum0 : 0 ≤ ∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ) := by
    apply sum_nonneg
    intro q hq
    obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
    have hx := log_le_log (exp_pos _) ha
    have hy := log_lt_log hp0 hb
    rw [log_exp] at hx hy
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply upperFunction_nonneg
    constructor
    · apply (le_div_iff₀ (by norm_num)).mpr
      linarith only [(div_lt_iff₀ hL0).mpr hy]
    · unfold UpperSieveIntegrals.sieveParameter
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [(le_div_iff₀ hL0).mpr hx]
  have hupper : (∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2 < 9.0704*scale := by
    calc
      _ ≤ (A*V)*(∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [mul_sum]; apply sum_le_sum
        intro q hq
        calc
          _ ≤ (A/(q.totient:ℝ))*(V*ordinaryWeight (log q/L)) :=
            mul_le_mul_of_nonneg_left (hrows.upper_mass _ hq) (div_nonneg hA0 (Nat.cast_nonneg _))
          _ = _ := by ring
      _ ≤ (((1+2/L)*X/L)*((1+10^(-10:ℤ))*U/(0.089*L)))*(I/(1-10^(-15:ℤ)))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (mul_le_mul hA.2 hv.2 hv0 (by positivity)) hsum hsum0
          (by apply mul_nonneg (by positivity); exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
      _ = ((1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I)*scale := by unfold scale; ring
      _ < _ := mul_lt_mul_of_pos_right hm1 hs
  have hfinite := twin_ordinary_difference X H (exp (0.089*L)) (exp ((1/3)*L)) _ R T
    hB hrows.bounded hrows.outer_bounded hrows.support hrows.outer_support hap hrows.lower hrows.upper
  change A*R.mass-(∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2-
    (3/2)*(H:ℝ)*B ≤ _ at hfinite
  change (3/2)*(H:ℝ)*B ≤ E*scale at hBE
  change (11.2273-9.0704-E)*scale < _
  linarith only [hlow,hupper,hBE,hfinite]
theorem twin_sieve_eq_eligible {X : ℕ} {x : ℝ} (hx : x ≤ X) :
    twinSievePrimes X x = eligiblePrimes 2 x := by
  ext p
  rw [mem_eligible]
  simp only [twinSievePrimes, mem_filter, mem_range]
  exact ⟨fun ⟨_,hp,hx,hd⟩ => ⟨⟨hp,hx⟩,hd⟩,
    fun ⟨⟨hp,hpx⟩,hd⟩ => ⟨by exact_mod_cast hpx.trans_le hx,hp,hpx,hd⟩⟩
private theorem level_denominator {L : ℝ} (hL : 0 < L) : L^(7/2:ℝ)=L^3*√L := by
  rw [sqrt_eq_rpow,show (7/2:ℝ)=(3:ℕ)+(1/2:ℝ) by norm_num,rpow_add hL,rpow_natCast]
theorem twin_ordinary_rows_tight (hpsi : IntegratedPsiBound) (X : ℕ) (hX : X ≠ 0)
    {L : ℝ} (hlog : log X = L) (hL : 4600 ≤ L) :
    TwinOrdinaryRows X ⌊0.305*(√X/(L^3*√L))⌋₊ L (canRow 2 (exp (0.089*L)) (0.4786/0.089) false)
      (fun q => canRow 2 (exp (0.089*L)) ((0.4786-log q/L)/0.089) true) := by
  let z := exp (0.089*L)
  let y := exp ((1/3)*L)
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hL0 : 0 < L := by linarith
  have hz : 1 < z := one_lt_exp_iff.mpr (by positivity)
  have hlogz : log z=0.089*L := log_exp _
  have h409 : 409.4 ≤ log z := by rw [hlogz]; linarith
  have hzN : z ≤ X := by
    rw [←exp_log hN0,hlog]; exact exp_le_exp.mpr (by linarith)
  have hsup {d : ℕ} (hd : log d ≤ (0.4786*L+25)/0.9879+15.4) :
      d ≤ ⌊0.305*(√X/(L^3*√L))⌋₊ := by
    have ht := hd.trans_lt (UpperSupport.support_halfline L hL).1
    by_cases hd0 : d=0
    · simp [hd0]
    have hdpos : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have h305 : -(1.2:ℝ) ≤ log 0.305 := by
      have hlog' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200/183)
      have h := log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (200/183:ℝ)≠0)
      rw [show (3:ℝ)*(200/183)=(0.305:ℝ)⁻¹ by norm_num,log_inv] at h
      linarith [log_three_lt_d9]
    apply Nat.le_floor
    apply (log_le_log_iff hdpos (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity : (√(X:ℝ)/(L^3*√L)) ≠ 0),
      ←level_denominator hL0,log_div (sqrt_pos.mpr hN0).ne' (rpow_pos_of_pos hL0 _).ne',
      log_sqrt hN0.le,log_rpow hL0,hlog]
    linarith
  have hQ {q : ℕ} (hq : q ∈ twinOuterPrimes X z y) :
      q.Prime ∧ ¬q∣2 ∧ z ≤ q ∧ 1 ≤ (0.4786-log q/L)/0.089 := by
    obtain ⟨hq,hnd⟩ := mem_filter.mp hq
    obtain ⟨_,hpr,hz',hy⟩ := mem_filter.mp hq
    have hp0 : (0:ℝ) < q := by exact_mod_cast hpr.pos
    have hu := log_lt_log hp0 hy
    change log (q:ℝ) < log (exp ((1/3)*L)) at hu
    rw [log_exp] at hu
    have h₁ := (div_lt_iff₀ hL0).mpr hu
    exact ⟨hpr,hnd,hz',(le_div_iff₀ (by norm_num)).mpr (by linarith)⟩
  have hsame := twin_sieve_eq_eligible hzN
  have hind (n : ℕ) : (if survives (twinSievePrimes X z) n then (1:ℝ) else 0) =
      (if ∀ p ∈ eligiblePrimes 2 z, ¬p∣n then (1:ℝ) else 0) := by
    by_cases h : survives (twinSievePrimes X z) n
    · have h' : ∀ p ∈ eligiblePrimes 2 z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_left h,ite_eq_left h']
    · have h' : ¬∀ p ∈ eligiblePrimes 2 z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_right h,ite_eq_right h']
  refine ⟨canRow_bounded 2 z _ false,fun _ _ => canRow_bounded 2 z _ true,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic 2 z _ false d hd
    have hs := canRow_support (tail_prod hpsi) 2 z (0.4786/0.089) false even_two h409 hz
      (by norm_num) d hd
    rw [hlogz,show (0.4786/0.089)*(0.089*L)=0.4786*L by ring] at hs
    exact ⟨mem_Icc.mpr ⟨hpos,hsup hs⟩,hcop⟩
  · intro q hq d hd
    obtain ⟨hpr,hnd,hzq,hpar⟩ := hQ hq
    obtain ⟨hd0,hcop,hsmall⟩ := canRow_arithmetic 2 z _ true d hd
    have hqd : q.Coprime d := hpr.coprime_iff_not_dvd.mpr
      (fun h => (not_lt_of_ge hzq) (hsmall q hpr h))
    have hs := canRow_support (tail_prod hpsi) 2 z _ true even_two h409 hz hpar d hd
    rw [hlogz,show ((0.4786-log q/L)/0.089)*(0.089*L)=0.4786*L-log q by field_simp] at hs
    have hs' := UpperSupport.distinguished_prime_support _ _ _
      (log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤q)) hs
    rw [←log_mul (by exact_mod_cast hpr.ne_zero) (by exact_mod_cast hd0.ne'),←Nat.cast_mul] at hs'
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hd0,hsup hs'⟩,
      Nat.Coprime.mul_left (hpr.coprime_iff_not_dvd.mpr hnd) hcop,hqd,hsmall⟩
  · intro p _
    exact (canRow_pointwise 2 z (0.4786/0.089) (p+2)).1.trans_eq (hind _).symm
  · intro q _ p _
    exact (hind _).trans_le (canRow_pointwise 2 z ((0.4786-log q/L)/0.089) (p+2)).2
  · exact actualMeanRow_lower_mass 2 z _ (by norm_num)
  · intro q hq
    exact actualMeanRow_upper_mass 2 z _ (hQ hq).2.2.2
theorem twin_ordinary_with_error (hpsi : IntegratedPsiBound) (X : ℕ) (hX : X ≠ 0)
    {L : ℝ} (hlog : log X = L) (hL : 4600 ≤ L) (κ E : ℝ) (hκ : 0≤κ) (hE : 0≤E)
    (hnum : 1.5*0.305*κ ≤ 0.74*67.8*E)
    (hap : ∀ d ∈ Finset.Icc 1 ⌊0.305*(√X/(L^3*√L))⌋₊, d.Coprime 2 →
      |((twinProgressionPrimes X d).card:ℝ)-((twinOrdinaryPrimes X).card:ℝ)/(d.totient:ℝ)| ≤
        κ*√X*L) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries 2*X/L^2) <
      ((twinSurvivors X (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes X (exp (0.089*L)) (exp ((1/3)*L)),
        (((twinSurvivors X (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hL0 : 0<L := by linarith
  have hA := twin_card_bounds hpsi X (hlog ▸ hL)
  rw [hlog] at hA
  apply twin_ordinary_from_rows_budget hpsi X _ hX hlog hL _ E
    (mul_nonneg (mul_nonneg hκ (sqrt_nonneg _)) hL0.le) _ hA hap _ _
    (twin_ordinary_rows_tight hpsi X hX hlog hL)
  have hs : 67.8 ≤ √L := by nlinarith [sq_sqrt hL0.le,sqrt_nonneg L]
  have hu := UpperErrors.singularSeries_gt 2
  have hlS := sqrt_pos.mpr hL0
  have hfactor : 1.5*0.305*κ/√L ≤ E*Manuscript.singularSeries 2 := by
    apply (div_le_iff₀ hlS).mpr
    exact hnum.trans (by
      calc
        _ = (0.74*E)*67.8 := by ring
        _ ≤ (Manuscript.singularSeries 2*E)*√L := mul_le_mul
          (mul_le_mul_of_nonneg_right hu.le hE) hs (by norm_num) (mul_nonneg (by linarith) hE)
        _ = _ := by ring)
  calc
    _ ≤ (3/2)*(0.305*(√X/(L^3*√L)))*(κ*√X*L) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)) (by positivity)
    _ = (1.5*0.305*κ/√L)*(X/L^2) := by
      field_simp; ring_nf; rw [sq_sqrt hN0.le]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hfactor (div_nonneg hN0.le (sq_nonneg L))
      convert h using 1; ring
end TwinSections
end

section
namespace ChenSections.UpperBranchFinal
open Real Finset UpperSupport UpperSupportProof UpperBranchCanonical UpperBranchCanonicalSwitch
open UpperBranchSwitchAssembly UpperBranchRawAP UpperBranchLowConductor
theorem switched_estimate (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N≠0) (he : Even N) {L : ℝ}
    (hlog : log N=L) (hL : 4600 ≤ L)
    (hpi : ∀ x:ℝ, exp (L/3) ≤ x → ((UpperProduct.primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x)
    (hap : ∀ (x:ℝ) (r:ℕ), exp (0.089*L) ≤ x → x ≤ N → 1<r → (r:ℝ)^2 ≤ x → PrimeAPEndpoint x r) :
    ((siftedSwitchedTriples N (exp (0.089*L)) (exp (L/3))).card:ℝ)/2 ≤
      (2.109+0.000007)*(Manuscript.singularSeries N*N/L^2) := by
  apply switched_from_row hpsi N hN he hlog hL hpi _ (switched_row N hN hlog hL)
  exact UpperBranchBlockBudget.block_error N (by exact_mod_cast Nat.pos_of_ne_zero hN) hlog hL _
    (fun d hd => UpperBranchCanonicalSwitch.switched_support hpsi N he hlog hL d hd) hap
theorem section_three_bounds (hpsi : IntegratedPsiBound) {center : ℝ → ℝ} (hAP : UniformAP center)
    (N : ℕ) (hN : N≠0) (he : Even N) (hL : 4600 ≤ log N)
    (hπ : |((UpperProduct.primesAtMost (N:ℝ)).card:ℝ)-center N| ≤ √N*log N/(8*Real.pi)) :
    let z := (N:ℝ)^(0.089:ℝ)
    let y := (N:ℝ)^(1/3:ℝ)
    let scale := Manuscript.singularSeries N*N/(log N)^2
    (11.2273-9.0704-0.00583)*scale < ((ordinarySurvivors N z).card:ℝ) -
        (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q∣m)).card:ℝ))/2 ∧
      ((siftedSwitchedTriples N z y).card:ℝ)/2 ≤ (2.1090+0.000007)*scale := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hn,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hn]; congr 1; ring
  dsimp only
  rw [hz,hy]
  constructor
  · simpa only [show (1/3:ℝ)*log N=log N/3 by ring] using ordinary_estimate hpsi N hN he rfl hL
      (UpperErrorPrimeCount.ordinary_card_bounds hpsi N hL)
      (ordinary_ap hAP N hN he rfl hL hπ)
  · rw [show (2.1090:ℝ)=2.109 by norm_num]
    exact switched_estimate hpsi N hN he rfl hL (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      (fun _ _ hx _ hr hrx => switched_endpoint hAP hL hx hr hrx)
end ChenSections.UpperBranchFinal
end

section
namespace TwinSections
open Real Finset ChenSections ChenSections.UpperBranchRect ChenSections.UpperBranchWeights
open ChenSections.UpperBranchProof ChenSections.UpperSupportProof ChenSections.UpperMassProof
open scoped Classical
theorem mem_twinSwitchedTriples {X : ℕ} {z y : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ twinSwitchedTriples X z y ↔
      (t.1 < X ∧ t.2.1 < X ∧ t.2.2 < X) ∧ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧ y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < X ∧
      (t.1*t.2.1*t.2.2).Coprime 2 ∧
      ∀ p ∈ (t.1*t.2.1*t.2.2 - 2).primeFactors, p ∣ 2 ∨ y ≤ (p : ℝ) := by
  unfold twinSwitchedTriples
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
def twinRectKeep (P : Finset ℕ) (v : ℕ × ℕ) : Prop :=
  ∀ p ∈ P, ¬Nat.ModEq p (v.1*v.2) 2
noncomputable def twinRectSifted (X : ℕ) (Z Y y : ℝ) (P : Finset ℕ) :=
  (rectPairs X Z Y y).filter (twinRectKeep P)
noncomputable def twinRectColumn (X : ℕ) (Z Y y : ℝ) (d : ℕ) :=
  (rectPairs X Z Y y).filter (fun v => Nat.ModEq d (v.1*v.2) 2)
noncomputable def twinBlockError (X : ℕ) (L : ℝ) (D : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ d ∈ D, |((twinRectColumn X (blockStart (exp (0.089*L)) i)
    (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)) d).card:ℝ)-
    ((rectPairs X (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i)
      (exp (L/3))).card:ℝ)/(d.totient:ℝ)|
structure TwinSwitchedRow (X : ℕ) (L : ℝ) (R : DivisorRow) : Prop where
  bounded : R.bounded
  upper : ∀ i ∈ occupied X (exp (0.089*L)) (exp (L/3)),
    ∀ v ∈ rectPairs X (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)),
      (if twinRectKeep (eligiblePrimes 2 (exp (L/3))) v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) 2)
  mass : R.mass ≤ UpperProduct.sieveProduct 2 (exp (L/3))*upperFunction (0.474/(1/3))
end TwinSections
end

section
namespace ChenSections.UpperBranchWide
open Real Finset UpperSupport UpperSupportProof UpperBranchCanonicalSwitch UpperBranchSwitchAssembly
open UpperErrorProjection UpperProduct
def NonprincipalPrimeBounds : Prop :=
  ∀ (x:ℝ) (d:ℕ), 0<x → 409.4≤log x → 1<d → (d:ℝ)^2≤x →
    ∀ χ : DirichletCharacter ℂ d, χ≠1 →
      ‖characterColumn (primesAtMost x) χ‖ ≤ (if 4600≤log x then 4.2 else 5)*√x*log x
theorem modulus_sq_le {N d : ℕ} {L : ℝ} (hL : 4600≤L)
    (hd : d≤⌊0.305*(√N/(L^3*√L))⌋₊) : (d:ℝ)^2 ≤ N := by
  have hL0 : 0<L := by linarith
  have h1 : 1≤√L := one_le_sqrt.mpr (by linarith)
  have h2 : 1≤L^3 := one_le_pow₀ (by linarith : 1≤L)
  have hh := (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  have h0 := div_le_self (sqrt_nonneg (N:ℝ)) (one_le_mul_of_one_le_of_one_le h2 h1)
  have hd' : (d:ℝ)≤√N := hh.trans ((mul_le_of_le_one_left (by positivity) (by norm_num : (0.305:ℝ)≤1)).trans h0)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))
theorem section_three_bounds (hpsi : IntegratedPsiBound) (hchar : NonprincipalPrimeBounds)
    (N : ℕ) (he : Even N) (hL : 4600≤log N) :
    let z := (N:ℝ)^(0.089:ℝ)
    let y := (N:ℝ)^(1/3:ℝ)
    let scale := Manuscript.singularSeries N*N/(log N)^2
    (11.2273-9.0704-0.0402)*scale < ((ordinarySurvivors N z).card:ℝ) -
        (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q∣m)).card:ℝ))/2 ∧
      ((siftedSwitchedTriples N z y).card:ℝ)/2 ≤ (2.1090+0.000007)*scale := by
  have hN : N≠0 := by rintro rfl; norm_num at hL
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlog : 0<log (N:ℝ) := by linarith
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hn,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hn]; congr 1; ring
  dsimp only
  rw [hz,hy]
  constructor
  · rw [show log (N:ℝ)/3=(1/3)*log N by ring]
    apply UpperBranchFlexible.ordinary_with_error hpsi N hN he rfl hL 4.4 0.0402
      (by norm_num) (by norm_num) (by norm_num)
    intro d hd hc
    obtain ⟨hd0,hdH⟩ := mem_Icc.mp hd
    by_cases h1 : d=1
    · subst d; simp; positivity
    have h2 : d≠2 := by rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
    have hd2 : (d:ℝ)^2 ≤ N := modulus_sq_le hL hdH
    have hdN : d≤N := by
      exact_mod_cast (show (d:ℝ) ≤ N by nlinarith [(show (1:ℝ)≤d by exact_mod_cast hd0),sq_nonneg ((d:ℝ)-1)])
    have hphi : 2 ≤ d.totient := by
      have hp := Nat.totient_pos.mpr hd0
      have hh : d.totient≠1 := by intro h; rcases Nat.totient_eq_one_iff.mp h with h|h <;> contradiction
      omega
    let _ : NeZero d := ⟨by omega⟩
    apply UpperErrorCharacterAP.ordinary_AP_of_closed_nonprincipal N d hc.symm hphi hdN hL
    intro χ hχ
    simpa only [ite_eq_left hL] using hchar N d hn (by linarith) (by omega) hd2 χ hχ
  · rw [show (2.1090:ℝ)=2.109 by norm_num]
    apply switched_from_row hpsi N hN he rfl hL (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      _ (switched_row N hN rfl hL)
    apply UpperBranchBlockBudget.block_error_of_windows N hn rfl hL _
      (fun d hd => UpperBranchCanonicalSwitch.switched_support hpsi N he rfl hL d hd)
    apply UpperBranchCharacterWindow.windows_of_prefix N hL
    intro x d hx hxN hd hd2 χ hχ
    have hx0 := (exp_pos _).trans_le hx
    have hl := log_le_log (exp_pos _) hx
    rw [log_exp] at hl
    have h409 : 409.4≤log x := by linarith
    have h := hchar x d hx0 h409 hd hd2 χ hχ
    split_ifs at h with hlarge
    · exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (4.2:ℝ)≤5) (sqrt_nonneg _)) (by linarith))
    · exact h
end ChenSections.UpperBranchWide
end

section
namespace TwinSections
open Real Finset ChenSections ChenSections.UpperSupport ChenSections.UpperBranchRect
open ChenSections.UpperBranchWeights ChenSections.UpperBranchProof
open ChenSections.UpperErrorProjection ChenSections.UpperErrorNonunits ChenSections.UpperErrorRect
open scoped Classical
private theorem ordered_products_eq' {r s r' s' : ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hrs : r ≤ s) (hrs' : r' ≤ s') (he : r*s=r'*s') : r=r' ∧ s=s' := by
  have hd : r ∣ r'*s' := he ▸ dvd_mul_right r s
  rcases hr.dvd_mul.mp hd with ha | hb
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hr').mp ha
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr.pos he⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hs').mp hb
    rw [mul_comm r' r] at he
    have h' := Nat.eq_of_mul_eq_mul_left hr.pos he
    omega
theorem twin_switch_into_rectangles (X : ℕ) {z y : ℝ} (hz : 0 < z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p ∣ 2) :
    (twinSwitchedTriples X z y).card ≤ ∑ i ∈ occupied X z y,
      (twinRectSifted X (blockStart z i) (blockEnd z y i) y P).card := by
  classical
  rw [← Finset.card_sigma]
  let encode (t : ℕ × ℕ × ℕ) : (i : ℕ) × (ℕ × ℕ) :=
    ⟨blockIndex z t.1,t.1,t.2.1*t.2.2⟩
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨q,r,s⟩ ht
    obtain ⟨⟨hqN',_,_⟩,hq,hr,hs,hqz,hqy,hry,hrs,hprod,_,hkeep⟩ := mem_twinSwitchedTriples.mp ht
    have hqN : q ∈ range X := Finset.mem_range.mpr hqN'
    have hm : q ∈ mediumPrimes X z y := Finset.mem_filter.mpr ⟨hqN,hq,hqz,hqy⟩
    have hrpos := hr.two_le
    have hspos := hs.two_le
    have hqp := hq.two_le
    change q*r*s < X at hprod
    have hrs2 : 2 ≤ r*s := by nlinarith
    have hqrs : 4 ≤ q*r*s := by
      rw [Nat.mul_assoc]; nlinarith
    have hn : r*s < X := by nlinarith
    have hblk := block_contains hz hqz hqy
    have hZ : 0 < blockStart z (blockIndex z q) := mul_pos hz (exp_pos _)
    have hnr : (↑(r*s) : ℝ) ≤ X/blockStart z (blockIndex z q) := by
      apply (le_div_iff₀ hZ).mpr
      calc
        _ ≤ (r*s:ℕ)*(q:ℝ) := mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ ≤ _ := by exact_mod_cast (show (r*s)*q ≤ X by nlinarith)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_image.mpr ⟨q,hm,rfl⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hqN,Finset.mem_range.mpr hn⟩,hq,hblk.1,hblk.2,hnr,r,s,hr,hs,hry,hrs,rfl⟩
    · intro p hp hcong
      obtain ⟨hpr,hpy,hnd⟩ := hP p hp
      change Nat.ModEq p (q*(r*s)) 2 at hcong
      rw [←Nat.mul_assoc] at hcong
      have hdiv := (Nat.modEq_iff_dvd' (by omega : 2 ≤ q*r*s)).mp hcong.symm
      rcases hkeep p (Nat.mem_primeFactors.mpr ⟨hpr,hdiv,(show q*r*s - 2 ≠ 0 by omega)⟩) with a|a
      · exact hnd a
      · exact (not_lt_of_ge a) hpy
  · rintro ⟨q,r,s⟩ ht ⟨q',r',s'⟩ ht' he
    obtain ⟨_,_,hr,hs,_,_,_,hrs,_⟩ := mem_twinSwitchedTriples.mp ht
    obtain ⟨_,_,hr',hs',_,_,_,hrs',_⟩ := mem_twinSwitchedTriples.mp ht'
    have same := congrArg (fun t : (i : ℕ) × (ℕ × ℕ) => t.2) he
    have hq := congrArg Prod.fst same
    have hn := congrArg Prod.snd same
    change q=q' at hq
    change r*s=r'*s' at hn
    obtain ⟨rfl,rfl⟩ := ordered_products_eq' hr hr' hs' hrs hrs' hn
    subst q'
    rfl
theorem twin_switched_charge (X : ℕ) (z y : ℝ) (hz : 0 < z) (P : Finset ℕ) (R : DivisorRow)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p∣2) (hR : R.bounded)
    (hpoint : ∀ i ∈ occupied X z y, ∀ v ∈ rectPairs X (blockStart z i) (blockEnd z y i) y,
      (if twinRectKeep P v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) 2)) :
    ((twinSwitchedTriples X z y).card:ℝ) ≤
      R.mass * (∑ i ∈ occupied X z y, ((rectPairs X (blockStart z i) (blockEnd z y i) y).card:ℝ)) +
      ∑ i ∈ occupied X z y, ∑ d ∈ R.divisors,
        |((twinRectColumn X (blockStart z i) (blockEnd z y i) y d).card:ℝ) -
         ((rectPairs X (blockStart z i) (blockEnd z y i) y).card:ℝ)/(d.totient:ℝ)| := by
  classical
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (twin_switch_into_rectangles X hz P hP)
  push_cast at hcard
  apply hcard.trans
  rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let A := rectPairs X (blockStart z i) (blockEnd z y i) y
  let dtest := fun (v : ℕ × ℕ) d => Nat.ModEq d (v.1*v.2) 2
  have hsum := Finset.sum_le_sum (hpoint i hi)
  have hcols := sum_of_divisor_columns A dtest R.divisors R.coefficient
  have hleft : (∑ v ∈ A, if twinRectKeep P v then (1:ℝ) else 0) =
      ((twinRectSifted X (blockStart z i) (blockEnd z y i) y P).card:ℝ) := by
    rw [←Finset.sum_filter]; simp [twinRectSifted,A]
  rw [hleft,hcols] at hsum
  apply hsum.trans
  unfold DivisorRow.mass
  rw [Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hcol : column A dtest d = ((twinRectColumn X (blockStart z i) (blockEnd z y i) y d).card:ℝ) := by
    unfold column twinRectColumn A dtest
    congr 2
    ext v
    simp
  rw [←hcol]
  change _ ≤ R.coefficient d/(d.totient:ℝ)*A.card + |column A dtest d - (A.card:ℝ)/(d.totient:ℝ)|
  have h := mul_le_mul_of_nonneg_right (hR _ hd) (abs_nonneg (column A dtest d - (A.card:ℝ)/(d.totient:ℝ)))
  rw [←abs_mul,one_mul] at h
  have bound := (le_abs_self _).trans h
  calc
    _ = R.coefficient d/(d.totient:ℝ)*A.card +
        R.coefficient d*(column A dtest d - (A.card:ℝ)/(d.totient:ℝ)) := by ring
    _ ≤ _ := add_le_add le_rfl bound
theorem twinRectColumn_error (X d : ℕ) [NeZero d] (hc : (2:ℕ).Coprime d)
    (Z Y y z : ℝ) (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) :
    |((twinRectColumn X Z Y y d).card:ℝ) - (rectPairs X Z Y y).card/(d.totient:ℝ)| ≤
      (1/(d.totient:ℝ)) * (∑ χ ∈ (@Finset.erase (DirichletCharacter ℂ d) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1),
        ‖characterColumn (primeColumn X Z Y) χ‖*‖characterColumn (semiprimeColumn X Z y) χ‖)
      + 2 * ⌊Y⌋₊ * ⌊(X:ℝ)/Z⌋₊ * d.primeFactors.card / (z*d.totient) := by
  have hZ := hz.trans_le hzZ
  let s := primeColumn X Z Y
  let t := semiprimeColumn X Z y
  have hs : s ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro q hq
    obtain ⟨_,hp,_,hu⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hp.one_le,Nat.le_floor hu.le⟩
  have ht : t ⊆ Finset.Icc 1 ⌊(X:ℝ)/Z⌋₊ := by
    intro n hn
    obtain ⟨_,hu,r,w,hr,hw,_,_,rfl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos hw.pos,Nat.le_floor hu⟩
  have hsr : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,hn,hl,_⟩ := Finset.mem_filter.mp hn
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
    exact hzZ.trans hl
  have htr : ∀ n ∈ t, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,_,r,w,hr,hw,hyr,hrw,rfl⟩ := Finset.mem_filter.mp hn
    rcases hp.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
      exact hzy.trans hyr
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hw).mp h
      exact (hzy.trans hyr).trans (by exact_mod_cast hrw)
  have h1 := rectangle_nonprincipal s t 2 d hc
  have h2 := full_center_cost s t (NeZero.ne d) hz hs ht hsr htr
  rw [abs_sub_comm] at h2
  have h3 := (abs_sub_le ((congruentPairs s t 2 d).card:ℝ) _ ((s.card:ℝ)*t.card/d.totient)).trans
    (add_le_add h1 h2)
  simp only [twinRectColumn, rectPairs_eq, Finset.card_product, Nat.cast_mul, congruentPairs, s, t] at h3 ⊢
  refine h3.trans_eq ?_
  congr 2
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
end TwinSections
end

section
namespace ChenSections.UpperBranchCharacterLift
open Finset Real DirichletCharacter UpperProduct UpperErrorProjection UpperErrorLowCharacter
theorem primitive_column {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime) :
    ‖characterColumn s χ‖ ≤ ‖characterColumn s χ.primitiveCharacter‖ + d.primeFactors.card := by
  classical
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have heq : characterColumn s χ =
      characterColumn (s.filter (fun p => p.Coprime d)) χ.primitiveCharacter := by
    unfold characterColumn
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime d
    · rw [ite_eq_left h]
      calc _ = (changeLevel χ.conductor_dvd_level χ.primitiveCharacter) (n:ZMod d) := by
                  rw [changeLevel_primitiveCharacter]
           _ = _ := by
                  simpa using changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level h.isCoprime
    · rw [ite_eq_right h]
      exact χ.map_nonunit (fun hu => h (ZMod.isUnit_iff_coprime _ _ |>.mp hu))
  rw [heq]
  exact drop_nonunits (NeZero.ne d) s hprime χ.primitiveCharacter
theorem three_le_of_nonprincipal {q : ℕ} (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) : 3 ≤ q := by
  classical
  by_contra! h
  have he : q = 2 := by omega
  subst q
  have hc : (univ : Finset (DirichletCharacter ℂ 2)).card ≤ 1 := by
    rw [card_univ,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  exact hn (card_le_one.mp hc χ (mem_univ _) 1 (mem_univ _))
theorem lifted_at {x E : ℝ} {d : ℕ} (hx : 0<x) (hl : 409.4≤log x) (hd : 1<d)
    (hd2 : (d:ℝ)^2≤x) (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (h : ∀ (r : ℕ) [NeZero r], 3≤r → (r:ℝ)^2≤x → ∀ ξ : DirichletCharacter ℂ r,
      ξ.IsPrimitive → ξ≠1 → ‖characterColumn (primesAtMost x) ξ‖ ≤ E*√x*log x) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ (E+0.1)*√x*log x := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 < χ.conductor := by
    have hne := χ.eq_one_iff_conductor_eq_one.not.mp hχ
    have hn := χ.conductor_ne_zero
    omega
  have hcle : χ.conductor ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hpr : χ.primitiveCharacter ≠ 1 := by
    intro he
    have hc := χ.primitiveCharacter_isPrimitive
    change χ.primitiveCharacter.conductor = χ.conductor at hc
    rw [he,conductor_one] at hc
    omega
  have hp := h χ.conductor (three_le_of_nonprincipal hc1 _ hpr)
    ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcle) 2).trans hd2)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hpr
  have hp' := primitive_column χ (primesAtMost x) (fun p hp => (mem_filter.mp hp).2)
  have hlog : 2*log d ≤ log x := by
    have hh := log_le_log (by positivity : 0 < (d:ℝ)^2) hd2
    simpa only [log_pow,Nat.cast_ofNat] using hh
  have hs : 10 ≤ √x := by
    rw [sqrt_eq_rpow,rpow_def_of_pos hx]
    linarith [Real.add_one_le_exp (log x*(1/2))]
  have hcost : (d.primeFactors.card:ℝ) ≤ 0.1*√x*log x := by
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ log x by linarith)
    linarith only [he,hlog,primeFactors_card_le d (NeZero.ne d)]
  calc _ ≤ E*√x*log x + 0.1*√x*log x := hp'.trans (add_le_add hp hcost)
       _ = _ := by ring
theorem nonprincipal_of_primitive
    (h : ∀ (x : ℝ) (r : ℕ) [NeZero r], 0<x → 409.4≤log x → 3≤r → (r:ℝ)^2≤x →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → χ≠1 →
        ‖characterColumn (primesAtMost x) χ‖ ≤
          (if 4600≤log x then 4.1 else 4.9)*√x*log x) :
    UpperBranchWide.NonprincipalPrimeBounds := by
  intro x d hx hl hd hd2 χ hχ
  have hh := lifted_at hx hl hd hd2 χ hχ (fun r _ => h x r hx hl)
  split_ifs at hh ⊢ with hlarge <;> linarith only [hh]
end ChenSections.UpperBranchCharacterLift
end

section
namespace TwinSections
open Real Finset ChenSections ChenSections.UpperSupport ChenSections.UpperSupportProof
open ChenSections.UpperBranchProof ChenSections.UpperBranchRect ChenSections.UpperBranchWeights
open ChenSections.UpperBranchMass ChenSections.UpperMassProof ChenSections.UpperProduct
open scoped Classical
theorem twin_switched_from_row (hpsi : IntegratedPsiBound)
    (X : ℕ) (hX : X ≠ 0) {L : ℝ} (hlog : log X=L) (hL : 4600 ≤ L)
    (hpi : ∀ x : ℝ, exp (L/3) ≤ x → ((primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x)
    (R : DivisorRow) (hrow : TwinSwitchedRow X L R)
    (hb : ∀ i ∈ occupied X (exp (0.089*L)) (exp (L/3)), twinBlockError X L R.divisors i ≤
        72*(√X/L^6)*√(1.0001*X)+26*(1.0001*X)*L^2*exp (-0.089*L/6)) :
    ((twinSwitchedTriples X (exp (0.089*L)) (exp (L/3))).card:ℝ)/2 ≤
      (2.109+0.000007)*(Manuscript.singularSeries 2*X/L^2) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let U := Manuscript.singularSeries 2
  let D := ∑ i ∈ occupied X z y, ((rectPairs X (blockStart z i) (blockEnd z y i) y).card:ℝ)
  let E := ∑ i ∈ occupied X z y, twinBlockError X L R.divisors i
  let I := (∫ u in (0.089:ℝ)..(1/3), log (2-3*u)/(u*(1-u))) + 2/L^2+
       (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)
  let scale := U*X/L^2
  let F := upperFunction (0.474/(1/3))
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hU : 0.74 < U := UpperErrors.singularSeries_gt 2
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hD0 : 0 ≤ D := sum_nonneg (fun i hi => Nat.cast_nonneg _)
  have hF : 0 ≤ F := upperFunction_nonneg (by constructor <;> norm_num [UpperSieveIntegrals.sieveParameter])
  have hfinite := twin_switched_charge X z y (exp_pos _) (eligiblePrimes 2 y) R
    (fun p hp => by
      obtain ⟨⟨hpr,hpy⟩,hnd⟩ := mem_eligible.mp hp
      exact ⟨hpr,hpy,hnd⟩) hrow.bounded hrow.upper
  change ((twinSwitchedTriples X z y).card:ℝ) ≤ R.mass*D+E at hfinite
  have hpairs := UpperBranchPairBudget.rectangular_pair_bound hpsi X hN0 hlog hL hpi
  change D ≤ (1.0001*(1+4/L)*X/L)*I at hpairs
  have hv := (twin_product_from_integratedPsi hpsi y (exp_pos _)
    (by dsimp [y]; rw [log_exp]; linarith)).2
  dsimp [y] at hv
  rw [log_exp,show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  have hmain := (main_budgets L hL).2.2
  rw [show (2.1090:ℝ)=2.109 by norm_num] at hmain
  change (1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I < 2.109 at hmain
  have hmass : R.mass*D/2 ≤ 2.109*scale := by
    calc
      _ ≤ ((1+10^(-10:ℤ))*U/(L/3)*F)*((1.0001*(1+4/L)*X/L)*I)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (hrow.mass.trans (mul_le_mul_of_nonneg_right hv hF)) hpairs hD0
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hF)
      _ = ((1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I)*scale := by unfold scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain.le hs.le
  have herr : E/2 < 0.000007*scale :=
    UpperBranchRectError.total_remainder hN0 hL hU.le (twinBlockError X L R.divisors) hb
  change ((twinSwitchedTriples X z y).card:ℝ)/2 ≤ (2.109+0.000007)*scale
  linarith only [hfinite,hmass,herr]
private theorem twin_modEq_indicator (x s : ℝ) (a b : ℕ) :
    (if twinRectKeep (eligiblePrimes 2 x) (a,b) then (1:ℝ) else 0) ≤
      divisorWeight (canRow 2 x s true).divisors (canRow 2 x s true).coefficient
        (fun d => Nat.ModEq d (a*b) 2) := by
  let m := if a*b ≤ 2 then 2-a*b else a*b-2
  have heq (d : ℕ) : Nat.ModEq d (a*b) 2 ↔ d ∣ m := by
    by_cases h : a*b ≤ 2
    · simpa only [m,ite_eq_left h] using (@Nat.modEq_iff_dvd' d (a*b) 2 h)
    · rw [show m=a*b-2 by simp [m,h],←Nat.modEq_iff_dvd' (by omega : 2≤a*b)]
      exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  have h := (canRow_pointwise 2 x s m).2
  simpa only [twinRectKeep,heq,DivisorRow.value] using h
theorem twin_switched_row (X : ℕ) (L : ℝ) :
    TwinSwitchedRow X L (canRow 2 (exp (L/3)) (0.474/(1/3)) true) :=
  ⟨canRow_bounded 2 _ _ true,fun _ _ v _ => twin_modEq_indicator _ _ v.1 v.2,
    actualMeanRow_upper_mass 2 _ _ (by norm_num)⟩
theorem twin_switched_support (hpsi : IntegratedPsiBound) (X : ℕ) {L : ℝ}
    (hlog : log X=L) (hL : 4600 ≤ L) (d : ℕ)
    (hd : d ∈ (canRow 2 (exp (L/3)) (0.474/(1/3)) true).divisors) :
    d ∈ Finset.Icc 1 ⌊√X/L^6⌋₊ ∧ Squarefree d ∧ Odd d := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic 2 _ _ true d hd
  have hoc := canRow_support (tail_prod hpsi) 2 (exp (L/3)) (0.474/(1/3)) true even_two
    (by rw [log_exp]; linarith) (one_lt_exp_iff.mpr (by positivity)) (by norm_num) d hd
  rw [log_exp,show (0.474/(1/3))*(L/3)=0.474*L by ring] at hoc
  have hh := hoc.trans_lt (UpperSupport.support_halfline L hL).2
  have hbound := modulus_below_H X d 6 1.5 (hlog ▸ hL) (by norm_num) (hlog ▸ hh)
  rw [hlog,show L^(6:ℝ)=L^6 by norm_cast] at hbound
  have hodd : Odd d := (Nat.coprime_two_right).mp hcop
  exact ⟨Finset.mem_Icc.mpr ⟨hpos,Nat.le_floor hbound.le⟩,canRow_squarefree 2 _ _ true d hd,hodd⟩
end TwinSections
end

section
namespace TwinSections
open Real Finset ChenSections ChenSections.UpperErrorRect ChenSections.UpperErrorProjection
open ChenSections.TailConductor ChenSections.UpperBranchRect
open scoped Classical
theorem twin_rect_to_primitive (N H : ℕ) (D : Finset ℕ) (Z Y y z L : ℝ)
    (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) (hY : 0 ≤ Y) (hH : 10 ≤ log H) (hH' : log H ≤ L/2)
    (hD : ∀ d ∈ D, 0<d ∧ Squarefree d ∧ Odd d ∧ d≤H) :
    (∑ d ∈ D, |((twinRectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)|) ≤
       (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, primitiveColumnCost
         (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
          (fun _ => 1) (fun _ => 1) s r) + 2*((N:ℝ)/Z*Y)*L^2/z := by
  let X := (N:ℝ)/Z
  let Q := primeColumn N Z Y
  let M := semiprimeColumn N Z y
  let value := fun (d:ℕ) => (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖characterColumn Q χ‖*‖characterColumn M χ‖)/(d.totient:ℝ)
  let W := X*Y
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) (hz.le.trans hzZ)
  have hL0 : 0 ≤ L := by linarith
  have hW : 0 ≤ W := mul_nonneg hX hY
  have hH0 : 0 ≤ log H := by linarith
  have hh := TailHarmonic.odd_reciprocal_totient hH D
    (fun d hd => ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2⟩)
  have hp := nonprincipal_to_primitive Q M (fun n => (n:ℤ)) (fun n => (n:ℤ))
    (fun _ => 1) (fun _ => 1) H D (fun d hd =>
      ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2⟩)
  have heq (d : ℕ) (χ : DirichletCharacter ℂ d) (T : Finset ℕ) :
      column T (fun n:ℕ => (n:ℤ)) (fun _ => (1:ℂ)) χ = characterColumn T χ := by
    simp [column,characterColumn]
  simp_rw [heq] at hp
  have hfloor : (⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ) ≤ W := by
    unfold W; rw [mul_comm X Y]
    exact mul_le_mul (Nat.floor_le hY) (Nat.floor_le hX) (Nat.cast_nonneg _) hY
  have hc (d : ℕ) (hd : d ∈ D) :
      |((twinRectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)| ≤
        value d + (2*W*L/z)*(1/(d.totient:ℝ)) := by
    obtain ⟨hpos,_,hodd,hDH⟩ := hD d hd
    have hcop : (2:ℕ).Coprime d := (Nat.coprime_two_left).mpr hodd
    let _ : NeZero d := ⟨hpos.ne'⟩
    have h := twinRectColumn_error N d hcop Z Y y z hz hzZ hzy
    have hlog := log_le_log (by exact_mod_cast hpos : 0<(d:ℝ)) (by exact_mod_cast hDH : (d:ℝ)≤H)
    have hw := (UpperProduct.primeFactors_card_le d hpos.ne').trans (show 2*log d ≤ L by linarith)
    have hp0 : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
    apply h.trans
    apply add_le_add
    · unfold value; rw [one_div_mul_eq_div]
    · calc
        _ = 2*((⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ))*d.primeFactors.card/(z*d.totient) := by ring
        _ ≤ 2*W*L/(z*d.totient) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hz hp0).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hw (Nat.cast_nonneg _)
            (by positivity)
        _ = _ := by field_simp
  have hsum := sum_le_sum hc
  rw [sum_add_distrib,←mul_sum] at hsum
  apply hsum.trans (add_le_add hp ?_)
  have hsum' := mul_le_mul_of_nonneg_left hh (show 0≤2*W*L/z by positivity)
  apply hsum'.trans
  change (2*W*L/z)*(1.1*log H) ≤ 2*W*L^2/z
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hz.le
  have hw := mul_le_mul_of_nonneg_left (show 1.1*log H ≤ L by linarith) (show 0 ≤ 2*W*L by positivity)
  nlinarith only [hw]
end TwinSections
namespace TwinSections
open Real Finset ChenSections ChenSections.TailConductor ChenSections.UpperBranchRect
open ChenSections.UpperErrorRect ChenSections.UpperBranchLowConductor ChenSections.UpperBranchBlockBudget
theorem twin_block_error_of_small_windows (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d)
    (hwin : SmallCharacterWindows N L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    twinBlockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let Z := blockStart z i
  let Y := blockEnd z y i
  let X := (N:ℝ)/Z
  let W := X*Y
  let H := ⌊√N/L^6⌋₊
  let R := exp (log Y/6)
  let value := fun s r => primitiveColumnCost (primeColumn N Z Y) (semiprimeColumn N Z y)
        (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r
  have hL0 : 0 < L := by linarith
  have hz : 1 ≤ z := one_le_exp (by positivity)
  obtain ⟨hzZ,hZY,hYy,hYX,ht,ht',hRZ,hW⟩ := UpperBranchGeometry.occupied_geometry N hN hlog hL i hi
  change z ≤ Z at hzZ
  change Z < Y at hZY
  change Y ≤ y at hYy
  change Y ≤ X at hYX
  change 0.089*L ≤ log Y at ht
  change log Y ≤ L at ht'
  change exp (log Y/3) ≤ Z at hRZ
  change W ≤ 1.0001*N at hW
  have hYpos : 0 < Y := (zero_lt_one.trans_le (hz.trans hzZ)).trans hZY
  have hXpos := hYpos.trans_le hYX
  have hWpos : 0 < W := mul_pos hXpos hYpos
  have hHN := UpperBranchGeometry.modulus_level N hN hlog hL
  change 10 ≤ log H ∧ log H ≤ L/2 at hHN
  have hHnn : 0 ≤ log H := by linarith [hHN.1]
  have hR1 : 1 ≤ R := one_le_exp (by linarith)
  have hYN : Y ≤ N := hYy.trans (by rw [←exp_log hN,hlog]; exact exp_le_exp.mpr (by linarith))
  have hrZ (r : ℕ) (hrR : (r:ℝ)<R) : (r:ℝ)^2 ≤ Z := by
    have hr' : (r:ℝ)^2 ≤ exp (log Y/3) := by
      have h : (r:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrR.le _
      apply h.trans_eq
      rw [show R^2=exp ((2:ℕ)*(log Y/6)) by rw [exp_nat_mul]]
      congr 1; push_cast; ring
    exact hr'.trans hRZ
  have hlogY := log_nonneg (hz.trans (hzZ.trans hZY.le))
  have hZpos : 0 < Z := zero_lt_one.trans_le (hz.trans hzZ)
  have hratio := log_le_log hYpos (show Y ≤ 1.0001*Z from min_le_left _ _)
  rw [log_mul (by norm_num) hZpos.ne'] at hratio
  have hZlog := log_le_log (exp_pos _) hzZ
  change log (exp (0.089*L)) ≤ log Z at hZlog
  rw [log_exp] at hZlog
  have hsmall (r : ℕ) (hr : 1 < r) (hrR : (r:ℝ) < R) : log r ≤ 0.167*log Z := by
    have hrlog := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hr : 0 < (r:ℝ)) hrR.le
    change log r ≤ log (exp (log Y/6)) at hrlog
    rw [log_exp] at hrlog
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]
  have hl := low_conductor_total_of_columns N H (y:=y) (2+10*√Y*log Y) (hz.trans hzZ)
    (zero_le_one.trans hR1) hHN.1 (by positivity) (fun s r hs hr hrR χ hc =>
      hwin Z Y hzZ hZY.le hYN s r hs hr (hrZ r hrR) (hsmall r hr hrR) χ hc)
  have hsqrt : exp (log Y/2)=√Y := by rw [←log_sqrt hYpos.le,exp_log (sqrt_pos.mpr hYpos)]
  have hthird := log_le_log hYpos hYy
  change log Y ≤ log (exp (L/3)) at hthird
  rw [log_exp] at hthird
  have hln := UpperBranchRectError.low_conductor_budget (X:=X) hXpos.le hL ht (by linarith) hHnn hHN.2
  rw [exp_log hYpos,hsqrt] at hln
  have hlow : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),
      value s r) ≤ 6*W*L^2*exp (-0.089*L/6) := hl.trans hln
  have hYY : (1:ℝ) ≤ Y := hz.trans (hzZ.trans hZY.le)
  have hXX : (1:ℝ) ≤ X := hYY.trans hYX
  have hh := total_large_conductor_nat (show 1 ≤ ⌊Y⌋₊ from Nat.le_floor (by simpa using hYY))
    (show 1 ≤ ⌊X⌋₊ from Nat.le_floor (by simpa using hXX)) (Nat.floor_le hYpos.le) (Nat.floor_le hXpos.le)
    hR1 hHN.1 (primeColumn N Z Y) (semiprimeColumn N Z y) (column_supports N Z Y y).1 (column_supports N Z Y y).2
  rw [mul_comm Y X,add_comm (√Y) (√X)] at hh
  have hhigh' := UpperBranchRectError.high_conductor_budget (X:=X) hL ht
    (show exp (log Y) ≤ X by rw [exp_log hYpos]; exact hYX) hHnn hHN.2
  rw [exp_log hYpos] at hhigh'
  have hhigh : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),
      value s r) ≤ 72*H*√W+18*W*L^2*exp (-0.089*L/6) := by
    apply hh.trans
    dsimp only [W,R]
    linarith only [hhigh']
  have hsplit : (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, value s r) =
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),value s r) +
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),value s r) := by
    rw [←sum_add_distrib]; apply sum_congr rfl
    intro s hs
    simpa only [not_le] using (sum_filter_add_sum_filter_not (conductors H s) (fun r:ℕ => R≤(r:ℝ)) (value s)).symm
  have hraw := twin_rect_to_primitive N H D Z Y y z L (exp_pos _) hzZ
    (hzZ.trans (hZY.le.trans hYy)) hYpos.le hHN.1 hHN.2 (fun d hd =>
      ⟨(mem_Icc.mp (hD d hd).1).1,(hD d hd).2.1,(hD d hd).2.2,(mem_Icc.mp (hD d hd).1).2⟩)
  change twinBlockError N L D i ≤ (∑ s ∈ cofactors H, ∑ r ∈ conductors H s,value s r)+2*W*L^2/z at hraw
  rw [hsplit] at hraw
  have hz' : 1/z ≤ exp (-0.089*L/6) := by
    rw [one_div,←exp_neg]; exact exp_le_exp.mpr (by linarith)
  have hdel : 2*W*L^2/z ≤ 2*W*L^2*exp (-0.089*L/6) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hz' (by positivity)
  have hnum : twinBlockError N L D i ≤ 72*H*√W + 26*W*L^2*exp (-0.089*L/6) := by
    linarith only [hraw,hlow,hhigh,hdel]
  apply hnum.trans; apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
      (sqrt_le_sqrt hW) (sqrt_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by norm_num)) (sq_nonneg L)) (exp_pos _).le
end TwinSections
end

section
namespace ChenSections.UpperBranchSmallConductor
open Real Finset Manuscript UpperSupport UpperSupportProof UpperErrorProjection UpperProduct
open UpperBranchCharacterLift
def PrimitivePrimeBounds : Prop :=
  (∀ (x : ℝ) (r : ℕ) [NeZero r], 0<x → 4600≤log x → 3≤r → (r:ℝ)^2≤x →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → χ≠1 →
      ‖characterColumn (primesAtMost x) χ‖ ≤ 4.1*√x*log x) ∧
  (∀ (x : ℝ) (r : ℕ) [NeZero r], 0<x → 409.4≤log x → 3≤r → log r≤0.167*log x →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → χ≠1 →
      ‖characterColumn (primesAtMost x) χ‖ ≤ 5*√x*log x)
theorem small_windows (h : PrimitivePrimeBounds) (N : ℕ) {L : ℝ} (hl : 4600≤L) :
    UpperBranchBlockBudget.SmallCharacterWindows N L := by
  intro Z Y hz hZY hYN s r hs hr _ hsmall χ hχ
  let _ : NeZero r := ⟨by omega⟩
  have hZ := (exp_pos _).trans_le hz
  have hY := hZ.trans_le hZY
  have hlogZ := log_le_log (exp_pos _) hz
  rw [log_exp] at hlogZ
  have hlogY := log_le_log hZ hZY
  have hz1 : 1≤Z := (one_le_exp (by linarith : 0≤0.089*L)).trans hz
  have hp : χ.IsPrimitive := by simpa [PrimitiveCharacters.primitiveFamily] using hχ
  have hn : χ≠1 := by
    intro he
    subst χ
    change (1:DirichletCharacter ℂ r).conductor=r at hp
    rw [DirichletCharacter.conductor_one] at hp
    omega
  have hr3 := three_le_of_nonprincipal hr χ hn
  have hh := UpperBranchCharacterWindow.rectangle_character_bound N r χ hz1 hZY hYN
    (h.2 Z r hZ (by linarith) hr3 hsmall χ hp hn)
    (h.2 Y r hY (by linarith) hr3 (by linarith) χ hp hn)
  have hdrop := UpperErrorLowCharacter.drop_nonunits hs.ne' (UpperErrorRect.primeColumn N Z Y)
    (fun n hn => (mem_filter.mp hn).2.1) χ
  apply hdrop.trans
  apply add_le_add _ le_rfl
  apply hh.trans
  exact le_mul_of_one_le_left (by have := log_nonneg (hz1.trans hZY); positivity)
    (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<r))
end ChenSections.UpperBranchSmallConductor
end

section
namespace ChenSections.UpperBranchMangoldt
open Real UpperErrorCharacterAbel
structure PrimitiveMangoldtBounds : Prop where
  endpoint (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 3≤q) (hp : χ.IsPrimitive) (hn : χ≠1) (x : ℝ) (hx : 0<x)
    (hl : 400≤log x) (hc : log q≤log x/2) :
      ‖mangoldtCharacter χ x‖ ≤ 4.05*sqrt x*(log x)^2
  interval (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 3≤q) (hp : χ.IsPrimitive) (hn : χ≠1) (t : ℝ) (ht : 0<t)
    (hl : 200≤log t) (hc : log q≤log t) :
      ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*(log t)^2
private theorem prime_prefix (h : PrimitiveMangoldtBounds) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive) (hn : χ≠1)
    {x B : ℝ} (hx : 0<x) (hl : 400≤log x) (hc : log q≤log x/2)
    (hm : 22≤(B-4.05)*log x) :
    ‖UpperErrorProjection.characterColumn (UpperProduct.primesAtMost x) χ‖ ≤ B*sqrt x*log x := by
  apply primes_from_mangoldt_budget χ hx hl hm (h.endpoint q χ hq hp hn x hx hl hc)
  intro t ht
  have hp0 := sqrt_pos.mpr hx
  have hh := log_le_log hp0 ht.1
  rw [log_sqrt hx.le] at hh
  exact h.interval q χ hq hp hn t (hp0.trans_le ht.1) (by linarith) (by linarith)
theorem primitive_prime_bounds (h : PrimitiveMangoldtBounds) :
    UpperBranchSmallConductor.PrimitivePrimeBounds := by
  constructor
  · intro x q _ hx hl hq hc χ hp hn
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
    have hh := log_le_log (pow_pos hq0 2) hc
    rw [log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact prime_prefix h χ hq hp hn hx (by linarith) (by linarith) (by linarith)
  · intro x q _ hx hl hq hc χ hp hn
    exact prime_prefix h χ hq hp hn hx (by linarith) (by linarith) (by linarith)
end ChenSections.UpperBranchMangoldt
end

section
namespace TwinSections
open Real ChenSections
noncomputable def upperScale (X : ℕ) : ℝ :=
  Manuscript.singularSeries 2 * X / (Real.log X)^2
noncomputable def cutZ (X : ℕ) : ℝ := Real.exp (0.089 * Real.log X)
noncomputable def cutY (X : ℕ) : ℝ := Real.exp (Real.log X / 3)
noncomputable def upperOrdinaryDifference (X : ℕ) : ℝ :=
  ((twinSurvivors X (cutZ X)).card : ℝ) -
    (∑ q ∈ UpperSupport.mediumPrimes X (cutZ X) (cutY X),
      (↑((twinSurvivors X (cutZ X)).filter (fun m => q ∣ m)).card : ℝ))/2
noncomputable def upperSwitchedHalfCharge (X : ℕ) : ℝ :=
  ((twinSwitchedTriples X (cutZ X) (cutY X)).card : ℝ)/2
noncomputable def upperResidual (X : ℕ) : ℝ :=
  2*X / cutZ X + cutY X + 1
def OrdinaryBranchBound : Prop :=
  ∀ X : ℕ, 4600 ≤ Real.log X →
    (11.2273-9.0704-0.0402) * upperScale X < upperOrdinaryDifference X
def SwitchedBranchBound : Prop :=
  ∀ X : ℕ, 4600 ≤ Real.log X →
    upperSwitchedHalfCharge X ≤ (2.109+0.000007) * upperScale X
theorem pos_of_log {X : ℕ} (hL : 4600 ≤ Real.log X) : 0 < (X : ℝ) := by
  by_contra! hn
  have hz : (X : ℝ) = 0 := le_antisymm hn (by positivity)
  rw [hz, Real.log_zero] at hL
  linarith
theorem twin_cutoffs (X : ℕ) (hL : 4600 ≤ Real.log X) :
    2 ≤ cutZ X ∧ 1 ≤ cutY X ∧ (X : ℝ) ≤ cutY X ^ 3 := by
  have hX := pos_of_log hL
  refine ⟨?_, ?_, ?_⟩
  · unfold cutZ; linarith [Real.add_one_le_exp (0.089 * Real.log X)]
  · unfold cutY; linarith [Real.add_one_le_exp (Real.log X / 3)]
  · unfold cutY
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (Real.log X / 3) = Real.log X by
      push_cast; ring, Real.exp_log hX]
theorem upperScale_nonneg (X : ℕ) : 0 ≤ upperScale X := by
  unfold upperScale
  exact div_nonneg (mul_nonneg (Manuscript.singularSeries_pos 2).le (by positivity))
    (sq_nonneg _)
theorem upperResidual_lt (X : ℕ) (hL : 4600 ≤ Real.log X) :
    upperResidual X < 0.0000003 * upperScale X := by
  have hN := pos_of_log hL
  have hlog : 0 < Real.log X := by linarith
  have ha : Real.exp (-0.089*Real.log X) = (cutZ X)⁻¹ := by
    rw [cutZ, ← Real.exp_neg]; ring_nf
  have hb : Real.exp (-(1-1/3)*Real.log X) = cutY X / X := by
    rw [cutY, show -(1-1/3)*Real.log X = Real.log X / 3 - Real.log X by ring,
      Real.exp_sub, Real.exp_log hN]
  have hc : Real.exp (-Real.log X) = (X : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  have herr := (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.74)).mp
    (UpperDecay.residual (Real.log X) hL)
  have hmajor := lt_trans herr (mul_lt_mul_of_pos_left (UpperErrors.singularSeries_gt 2)
    (by norm_num : (0:ℝ) < 0.0000003))
  rw [mul_comm ((Real.log X)^2)] at hmajor
  have he := (lt_div_iff₀ (sq_pos_of_pos hlog)).mpr hmajor
  have htimes := mul_lt_mul_of_pos_left he hN
  rw [ha,hb,hc] at htimes
  have hz : 0 < cutZ X := Real.exp_pos _
  unfold upperResidual upperScale
  convert htimes using 1 <;> field_simp
theorem upper_proposition_nat (ordinary : OrdinaryBranchBound)
    (switched : SwitchedBranchBound) (X : ℕ) (hL : 4600 ≤ Real.log X) :
    0.0059 * upperScale X < (twinCountedNat X).card := by
  obtain ⟨hz, hy, hcube⟩ := twin_cutoffs X hL
  have hc := tail_twin X _ _ hz hy hcube
  have hr := upperResidual_lt X hL
  unfold upperResidual at hr
  change upperOrdinaryDifference X - upperSwitchedHalfCharge X -
    2*X/cutZ X - cutY X - 1 ≤ ((twinCountedNat X).card : ℝ) at hc
  linarith only [hc, hr, ordinary X hL, switched X hL, upperScale_nonneg X]
theorem twinCountedNat_eq (x : ℝ) : twinCountedNat (⌊x⌋₊ + 3) = twinCounted x := by
  classical
  ext p
  rw [mem_twinCounted]
  unfold twinCountedNat
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, h2, hlt, hs, hl⟩; exact ⟨by omega, hp, h2, hs, hl⟩
  · rintro ⟨hle, hp, h2, hs, hl⟩; exact ⟨by omega, hp, h2, by omega, hs, hl⟩
theorem scale_mono (x : ℝ) (hx : 0 < x) (hL : 4600 ≤ Real.log x) :
    x / (Real.log x)^2 ≤ ((⌊x⌋₊ + 3 : ℕ) : ℝ) / (Real.log ((⌊x⌋₊ + 3 : ℕ) : ℝ))^2 := by
  set X : ℝ := ((⌊x⌋₊ + 3 : ℕ) : ℝ) with hXdef
  have hfl := Nat.floor_le hx.le
  have hfl2 := Nat.lt_floor_add_one x
  have hXlo : x + 2 ≤ X := by rw [hXdef]; push_cast; linarith
  have hXhi : X ≤ x + 3 := by rw [hXdef]; push_cast; linarith
  have hXpos : 0 < X := by linarith
  set a := Real.log x
  set b := Real.log X
  have hab : a ≤ b := Real.log_le_log hx (by linarith)
  have he : b - a ≤ X / x - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hXpos hx)
    rwa [Real.log_div hXpos.ne' hx.ne'] at this
  have hxe : x * (b - a) ≤ 3 := by
    have h1 : x * (X / x - 1) = X - x := by field_simp
    nlinarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp a
    rw [Real.exp_log hx] at this
    linarith
  have he3 : b - a ≤ 3 := by nlinarith
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : x * b^2 = x * a^2 + 2*a*(x*(b-a)) + (b-a)*(x*(b-a)) := by ring
  have h0 : 0 ≤ b - a := by linarith
  have h1 : 2*a*(x*(b-a)) ≤ 6*a := by nlinarith
  have h2 : (b-a)*(x*(b-a)) ≤ 9 := by nlinarith [mul_nonneg h0 (mul_nonneg hx.le h0)]
  nlinarith
theorem twin_upper_of_nat
    (hnat : ∀ X : ℕ, 4600 ≤ Real.log X → 0.0059 * upperScale X < (twinCountedNat X).card) :
    TwinUpperProposition 4600 := by
  intro x hL
  have hS := Manuscript.singularSeries_pos 2
  rcases lt_or_ge 0 x with hx | hx
  · set X : ℕ := ⌊x⌋₊ + 3
    have hXx : x ≤ (X : ℝ) := by
      have := Nat.lt_floor_add_one x; simp only [X]; push_cast; linarith
    have hLX : 4600 ≤ Real.log X := hL.trans (Real.log_le_log hx hXx)
    have h := hnat X hLX
    rw [twinCountedNat_eq] at h
    have hm := scale_mono x hx hL
    unfold upperScale at h
    calc 0.0059 * Manuscript.singularSeries 2 * x / (Real.log x)^2
        = 0.0059 * Manuscript.singularSeries 2 * (x / (Real.log x)^2) := by ring
      _ ≤ 0.0059 * Manuscript.singularSeries 2 * ((X : ℝ) / (Real.log X)^2) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 0.0059 * (Manuscript.singularSeries 2 * X / (Real.log X)^2) := by ring
      _ < _ := h
  · have hx0 : x ≠ 0 := by rintro rfl; rw [Real.log_zero] at hL; linarith
    have hneg : x < 0 := lt_of_le_of_ne hx hx0
    have : 0.0059 * Manuscript.singularSeries 2 * x / (Real.log x)^2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg)
        (by have : 0 < Real.log x := by linarith
            positivity)
    exact this.trans_le (Nat.cast_nonneg _)
theorem twin_upper_of_branches (ordinary : OrdinaryBranchBound)
    (switched : SwitchedBranchBound) : TwinUpperProposition 4600 :=
  twin_upper_of_nat (upper_proposition_nat ordinary switched)
end TwinSections
end

section
namespace TwinSections
open Real Finset ChenSections UpperSupport UpperSupportProof UpperProduct
open UpperBranchCharacterLift
private theorem twin_modulus_sq_le {N d : ℕ} {L : ℝ} (hL : 4600≤L)
    (hd : d≤⌊0.305*(√N/(L^3*√L))⌋₊) : (d:ℝ)^2 ≤ N := by
  have hL0 : 0<L := by linarith
  have h1 : 1≤√L := one_le_sqrt.mpr (by linarith)
  have h2 : 1≤L^3 := one_le_pow₀ (by linarith : 1≤L)
  have hh := (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  have h0 := div_le_self (sqrt_nonneg (N:ℝ)) (one_le_mul_of_one_le_of_one_le h2 h1)
  have hd' : (d:ℝ)≤√N := hh.trans ((mul_le_of_le_one_left (by positivity) (by norm_num : (0.305:ℝ)≤1)).trans h0)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))
theorem twin_ordinary_AP (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) (X : ℕ)
    (hL : 4600 ≤ log X) :
    ∀ d ∈ Finset.Icc 1 ⌊0.305*(√X/(log X^3*√(log X)))⌋₊, d.Coprime 2 →
      |((twinProgressionPrimes X d).card:ℝ)-((twinOrdinaryPrimes X).card:ℝ)/(d.totient:ℝ)| ≤
        4.4*√X*log X := by
  have hN : X ≠ 0 := by rintro rfl; norm_num at hL
  have hn : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  intro d hd hc
  obtain ⟨hd0, hdH⟩ := mem_Icc.mp hd
  by_cases h1 : d = 1
  · subst d; simp [twinProgressionPrimes]; positivity
  have h2 : d ≠ 2 := by rintro rfl; exact absurd hc (by decide)
  have hodd : ¬ 2 ∣ d := fun h => by
    have := Nat.dvd_gcd h (dvd_refl 2)
    rw [Nat.Coprime.gcd_eq_one hc] at this
    omega
  have hd2 := twin_modulus_sq_le hL hdH
  have hdN : d ≤ X := by
    exact_mod_cast (show (d:ℝ) ≤ X by
      nlinarith [show (1:ℝ) ≤ d by exact_mod_cast hd0, sq_nonneg ((d:ℝ)-1)])
  let _ : NeZero d := ⟨by omega⟩
  apply twin_AP_of_closed_nonprincipal X d (by omega) hodd hdN hL
  intro χ hχ
  have hh := lifted_at (E:=4.1) hn (by linarith) (by omega) hd2 χ hχ (fun r _ => hp.1 X r hn hL)
  rwa [show (4.1:ℝ)+0.1=4.2 by norm_num] at hh
theorem ordinary_branch (hpsi : IntegratedPsiBound)
    (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) (X : ℕ) (hL : 4600 ≤ Real.log X) :
    (11.2273-9.0704-0.0402) * (Manuscript.singularSeries 2 * X / (Real.log X)^2) <
      ((twinSurvivors X (Real.exp (0.089*Real.log X))).card : ℝ) -
      (∑ q ∈ UpperSupport.mediumPrimes X (Real.exp (0.089*Real.log X)) (Real.exp (Real.log X/3)),
        (((twinSurvivors X (Real.exp (0.089*Real.log X))).filter (fun m => q ∣ m)).card : ℝ))/2 := by
  have hN : X ≠ 0 := by rintro rfl; norm_num at hL
  rw [show Real.log X/3 = (1/3)*Real.log X by ring]
  exact twin_ordinary_with_error hpsi X hN rfl hL 4.4 0.0402 (by norm_num) (by norm_num)
    (by norm_num) (twin_ordinary_AP hp X hL)
end TwinSections
end

section
namespace TwinSections
open Real ChenSections ChenSections.UpperSupportProof
theorem switched_branch (hpsi : IntegratedPsiBound)
    (hp : UpperBranchSmallConductor.PrimitivePrimeBounds) (X : ℕ) (hL : 4600 ≤ Real.log X) :
    ((twinSwitchedTriples X (Real.exp (0.089*Real.log X)) (Real.exp (Real.log X/3))).card : ℝ)/2 ≤
      (2.109+0.000007) * (Manuscript.singularSeries 2 * X / (Real.log X)^2) := by
  have hX : X ≠ 0 := by rintro rfl; norm_num at hL
  have hn : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  exact twin_switched_from_row hpsi X hX rfl hL
    (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx) _ (twin_switched_row X _)
    (twin_block_error_of_small_windows X hn rfl hL _
      (fun d hd => twin_switched_support hpsi X rfl hL d hd)
      (UpperBranchSmallConductor.small_windows hp X hL))
end TwinSections
end

section
namespace TwinSections.BridgeMangoldt
open Real Finset Complex ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux
noncomputable section
private theorem exp_200_ge : (10 : ℝ) ^ 30 ≤ Real.exp 200 := by
  have h1 : (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100 := by norm_num
  have h2 : (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
  have h3 : (Real.exp 1) ^ 100 = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 100 ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
  linarith
private theorem nUpper_tail_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 340000 ≤ x)
    (hqx : (q : ℝ) ≤ x) :
    x * nUpper q (x ^ 2) / (x ^ 2) ^ 3 ≤ 0.002 := by
  have hx0 : 0 < x := by linarith
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
  have hn_le : nUpper q (x ^ 2) ≤ 3 * x ^ 2 * Real.sqrt x := by
    unfold nUpper
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pie : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [Real.pi_gt_three, h1]
    have hlog_qt : Real.log ((q : ℝ) * x ^ 2) ≤ 6 * Real.sqrt x := by
      have h1 : (q : ℝ) * x ^ 2 ≤ x ^ 3 := by nlinarith
      have h2 : Real.log ((q : ℝ) * x ^ 2) ≤ 3 * Real.log x := by
        calc Real.log ((q : ℝ) * x ^ 2) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h1
          _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
      linarith [h2, log_le_two_mul_sqrt hx0.le]
    have hlog1 : Real.log ((q : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤ 6 * Real.sqrt x :=
      (Real.log_le_log (by positivity) (div_le_self (by positivity) h2pie)).trans hlog_qt
    have hdiv3 : (x ^ 2 / Real.pi) * Real.log ((q : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤
        2 * x ^ 2 * Real.sqrt x := by
      have h3 : x ^ 2 / Real.pi ≤ x ^ 2 / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 3) hpi3.le
      calc (x ^ 2 / Real.pi) * Real.log ((q : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1))
          ≤ (x ^ 2 / Real.pi) * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ ≤ (x ^ 2 / 3) * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * x ^ 2 * Real.sqrt x := by ring
    have hx2 : (10 : ℝ) ≤ x ^ 2 := by nlinarith
    have hrem : 0.35 * Real.log ((q : ℝ) * x ^ 2) + 6.5 ≤ x ^ 2 * Real.sqrt x := by
      have h0 : 0.35 * (6 * Real.sqrt x) + 6.5 ≤ x ^ 2 * Real.sqrt x := by nlinarith
      linarith [h0, hlog_qt]
    linarith [hdiv3, hrem]
  have hn_nn : 0 ≤ nUpper q (x ^ 2) := by
    unfold nUpper
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hx2_ge20 : (20 : ℝ) ≤ (q : ℝ) * x ^ 2 := by nlinarith
    have h2pie : 2 * Real.pi * Real.exp 1 ≤ 20 := by
      have hpe : Real.pi * Real.exp 1 ≤ 3.1416 * 2.7183 :=
        mul_le_mul Real.pi_lt_d4.le (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by positivity)
      linarith
    have hl1 : 0 ≤ Real.log ((q : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      linarith
    have hl2 : 0 ≤ Real.log ((q : ℝ) * x ^ 2) := Real.log_nonneg (by linarith)
    have ht1 : 0 ≤ x ^ 2 / Real.pi * Real.log ((q : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) := by positivity
    linarith
  calc x * nUpper q (x ^ 2) / (x ^ 2) ^ 3
      ≤ x * (3 * x ^ 2 * Real.sqrt x) / (x ^ 2) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le hx0.le) (by positivity)
    _ = 3 * Real.sqrt x / x ^ 3 := by field_simp [hx0.ne']
    _ ≤ 3 * x / x ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 3 / x ^ 2 := by field_simp [hx0.ne']
    _ ≤ 3 / (340000 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    _ ≤ 0.002 := by norm_num
set_option maxHeartbeats 1600000 in
private theorem smooth_prim_bound (hGRH : GRHHyp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0 < x) (hl : 200 ≤ Real.log x) (hc : Real.log (q : ℝ) ≤ Real.log x) :
    let δ : ℝ := 2 / Real.sqrt x
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      0.8 * Real.sqrt x * (Real.log x) ^ 2 := by
  intro δ
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqx : (q : ℝ) ≤ x := by
    have := Real.exp_le_exp.mpr hc
    rwa [Real.exp_log hq_pos, Real.exp_log hx] at this
  have hx_big : (10 : ℝ) ^ 30 ≤ x := by
    have := Real.exp_le_exp.mpr hl
    rw [Real.exp_log hx] at this
    exact exp_200_ge.trans this
  have hx34 : 340000 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hsx_ge : (10 : ℝ) ^ 15 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ18 : δ ≤ 1 / 18 := by
    dsimp [δ]; rw [div_le_iff₀ (Real.sqrt_pos.mpr hx)]; linarith
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 le_rfl χ hp hx2 hδ0 hδ12 hT2
  have hlow_ub := zeroSum_bound_8 hq2
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx34 hqx hδ0 le_rfl hδ18 hx
    (le_mul_of_one_le_right hx.le (Real.one_le_exp hδ0.le))
  let U : ℝ := 2 / δ
  have hU_eq : U = Real.sqrt x := by
    dsimp [U, δ]
    have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hsq0]
  have hU36 : 36 ≤ U := by rw [hU_eq]; linarith
  have hUT : U ≤ T := by
    rw [hU_eq]
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx.le, by nlinarith⟩
    dsimp [T]; nlinarith
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hp h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt x * ((analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hxz := norm_cpow_of_re_eq_half hx (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hxz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χ.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp [w0]
    calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χ.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χ.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χ.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χ.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χ.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by
        rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χ.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χ.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χ.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 le_rfl χ hp (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 := by
    rw [hU_eq, Real.sq_sqrt hx.le]
    exact nUpper_tail_le (by omega) hx34 hqx
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 hU36
  have hzb := zeroSum_bound_36 hq2 le_rfl hU36
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.416 * Real.log U + 1.922 * Real.log (q : ℝ) + 11.232) := by
    have h1 : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h2 : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlogU : Real.log U = Real.log x / 2 := by rw [hU_eq, Real.log_sqrt hx.le]
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hpi : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
  have hquad : (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) ≤
      (1 / 3 : ℝ) * (5 / 8 * (Real.log x) ^ 2) := by
    rw [hlogU]
    have h1 : (Real.log x / 2) ^ 2 / 2 + Real.log (q : ℝ) * (Real.log x / 2) ≤ 5 / 8 * (Real.log x) ^ 2 := by
      nlinarith
    have h2 : 0 ≤ (Real.log x / 2) ^ 2 / 2 + Real.log (q : ℝ) * (Real.log x / 2) := by positivity
    calc _ ≤ (1 / 3 : ℝ) * ((Real.log x / 2) ^ 2 / 2 + Real.log (q : ℝ) * (Real.log x / 2)) :=
          mul_le_mul_of_nonneg_right hpi h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hinner : (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
      0.416 * Real.log U + 1.922 * Real.log (q : ℝ) + 11.232 ≤ 0.35 * (Real.log x) ^ 2 := by
    rw [hlogU] at hquad ⊢
    nlinarith
  have hfac : 1 + δ ^ 2 / 8 ≤ 2 := by nlinarith
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      0.7 * Real.sqrt x * (Real.log x) ^ 2 := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt x * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.416 * Real.log U + 1.922 * Real.log (q : ℝ) + 11.232)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt x * (2 * (0.35 * (Real.log x) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          have hnn : 0 ≤ (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
              0.416 * Real.log U + 1.922 * Real.log (q : ℝ) + 11.232 := by
            have := hzs_ub
            have h0 : 0 ≤ (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) := by
              have hz0 : 0 ≤ ∑ z ∈ Z, w0 z := Finset.sum_nonneg fun ρ _ => by dsimp [w0]; positivity
              linarith
            nlinarith
          nlinarith
      _ = 0.7 * Real.sqrt x * (Real.log x) ^ 2 := by ring
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z
  have hS_add : ‖S_prim + Zs‖ ≤ 0.1 * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (q : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + δ - 1 / 8)) := by
      linarith [hZ_bnd, hgm_tail, hlow_ub]
    have h2 : 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (q : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + δ - 1 / 8)) ≤
        10 * Real.log x + 20 := by linarith
    have h3 : 10 * Real.log x + 20 ≤ 0.1 * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
    linarith
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ 0.1 * Real.sqrt x * (Real.log x) ^ 2 + 0.7 * Real.sqrt x * (Real.log x) ^ 2 := add_le_add hS_add hzero_le
    _ = 0.8 * Real.sqrt x * (Real.log x) ^ 2 := by ring
private theorem unsmooth_diff_bound (hGRH : GRHHyp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) (hl : 200 ≤ Real.log x) :
    let δ : ℝ := 2 / Real.sqrt x
    ‖ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x -
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      Real.sqrt x * (Real.log x) ^ 2 := by
  intro δ
  have hx_big : (10 : ℝ) ^ 30 ≤ x := by
    have := Real.exp_le_exp.mpr hl
    rw [Real.exp_log hx] at this
    exact exp_200_ge.trans this
  have hsx_ge : (10 : ℝ) ^ 15 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ18 : δ ≤ 1 / 18 := by
    dsimp [δ]; rw [div_le_iff₀ (Real.sqrt_pos.mpr hx)]; linarith
  have hx_lo_pos : 0 < Real.exp (-δ) * x := by positivity
  have hx_hi_pos : 0 < Real.exp δ * x := by positivity
  have hN1_le_N0 : ⌊Real.exp (-δ) * x⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_mono (mul_le_of_le_one_left hx.le (Real.exp_le_one_iff.mpr (by linarith)))
  have hN0_le_N2 : ⌊x⌋₊ ≤ ⌊Real.exp δ * x⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_left hx.le (Real.one_le_exp hδ0.le))
  have hm_eq : ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        (if n ≤ ⌊x⌋₊ then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) else 0) := by
    unfold ChenSections.UpperErrorCharacterAbel.mangoldtCharacter
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n => n ≤ ⌊x⌋₊) = Finset.Icc 1 ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset]
    have hsplit : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hm_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
      ‖(if n ≤ ⌊x⌋₊ then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) else 0) -
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      if n ≤ ⌊Real.exp (-δ) * x⌋₊ then 0 else ArithmeticFunction.vonMangoldt n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    by_cases hle1 : n ≤ ⌊Real.exp (-δ) * x⌋₊
    · have hle0 : n ≤ ⌊x⌋₊ := hle1.trans hN1_le_N0
      have hnx : (n : ℝ) ≤ Real.exp (-δ) * x := (Nat.le_floor_iff hx_lo_pos.le).mp hle1
      have hlog : Real.log ((n : ℝ) / x) ≤ -δ := by
        rw [← Real.log_exp (-δ)]
        exact Real.log_le_log (div_pos hn_pos hx) ((div_le_iff₀ hx).mpr hnx)
      rw [if_pos hle0, if_pos hle1, smoothPhi_eq_one_of_le hlog, mul_one, sub_self, norm_zero]
    · rw [if_neg hle1]
      have hphi0 : 0 ≤ smoothPhi δ (Real.log ((n : ℝ) / x)) := smoothPhi_nonneg hδ0
      have hphi1 : smoothPhi δ (Real.log ((n : ℝ) / x)) ≤ 1 := smoothPhi_le_one hδ0
      have hL0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      by_cases hle0 : n ≤ ⌊x⌋₊
      · rw [if_pos hle0]
        have hfac : ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) -
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q) =
            ((ArithmeticFunction.vonMangoldt n * (1 - smoothPhi δ (Real.log ((n : ℝ) / x))) : ℝ) : ℂ) * χ (n : ZMod q) := by
          push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hL0 (by linarith))]
        calc ArithmeticFunction.vonMangoldt n * (1 - smoothPhi δ (Real.log ((n : ℝ) / x))) * ‖χ (n : ZMod q)‖
            ≤ ArithmeticFunction.vonMangoldt n * (1 - smoothPhi δ (Real.log ((n : ℝ) / x))) * 1 :=
              mul_le_mul_of_nonneg_left (χ.norm_le_one _) (mul_nonneg hL0 (by linarith))
          _ ≤ ArithmeticFunction.vonMangoldt n := by nlinarith
      · rw [if_neg hle0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hL0 hphi0)]
        calc ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) * ‖χ (n : ZMod q)‖
            ≤ ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) * 1 :=
              mul_le_mul_of_nonneg_left (χ.norm_le_one _) (mul_nonneg hL0 hphi0)
          _ ≤ ArithmeticFunction.vonMangoldt n := by nlinarith
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
      ((if n ≤ ⌊x⌋₊ then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) else 0) -
       ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q))‖ ≤
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp (-δ) * x⌋₊, ArithmeticFunction.vonMangoldt n) := by
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have hsub : Finset.Icc 1 ⌊Real.exp (-δ) * x⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp δ * x⌋₊ :=
      Finset.Icc_subset_Icc_right (hN1_le_N0.trans hN0_le_N2)
    have hsplit : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        if n ≤ ⌊Real.exp (-δ) * x⌋₊ then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp (-δ) * x⌋₊, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊, ArithmeticFunction.vonMangoldt n := by
      have h2 : ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-δ) * x⌋₊, ArithmeticFunction.vonMangoldt n =
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
            if n ≤ ⌊Real.exp (-δ) * x⌋₊ then ArithmeticFunction.vonMangoldt n else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    linarith
  have hRH := grh_implies_rh hGRH
  have hexp_neg_ge : (17 / 18 : ℝ) ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ); linarith
  have hexp_pos_le : Real.exp δ ≤ 2 := by
    have := exp_sub_one_le_of_nonneg_le_half hδ0.le (hδ18.trans (by norm_num))
    nlinarith
  have hlo73 : (73.2 : ℝ) ≤ Real.exp (-δ) * x := by nlinarith
  have hhi73 : (73.2 : ℝ) ≤ Real.exp δ * x := by
    have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le; nlinarith
  have hpsi_hi := (abs_le.mp (Conjectures.Goldbach.RhSchoenfeldPsi hRH (Real.exp δ * x) hhi73)).2
  have hpsi_lo := (abs_le.mp (Conjectures.Goldbach.RhSchoenfeldPsi hRH (Real.exp (-δ) * x) hlo73)).1
  have hdiff_exp : (Real.exp δ - Real.exp (-δ)) * x ≤ 6 * Real.sqrt x := by
    have h1 := exp_sub_one_le_of_nonneg_le_half hδ0.le (hδ18.trans (by norm_num))
    have h2 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    have h3 : Real.exp δ - Real.exp (-δ) ≤ 3 * δ := by nlinarith
    have h4 : δ * x = 2 * Real.sqrt x := by
      dsimp [δ]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      field_simp [hne]; linarith
    nlinarith
  have hsqrt_hi : Real.sqrt (Real.exp δ * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (Real.exp_pos _).le]
    have h1 : Real.sqrt (Real.exp δ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hsqrt_lo : Real.sqrt (Real.exp (-δ) * x) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_left hx.le (Real.exp_le_one_iff.mpr (by linarith)))
  have hlog_hi : Real.log (Real.exp δ * x) ≤ 1.1 * Real.log x := by
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]; linarith
  have hlog_lo : Real.log (Real.exp (-δ) * x) ≤ Real.log x := by
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]; linarith
  have hlog_hi_nn : 0 ≤ Real.log (Real.exp δ * x) := Real.log_nonneg (by linarith)
  have hlog_lo_nn : 0 ≤ Real.log (Real.exp (-δ) * x) := Real.log_nonneg (by linarith)
  have hpi24 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hs1 : Real.sqrt (Real.exp δ * x) * (Real.log (Real.exp δ * x)) ^ 2 / (8 * Real.pi) ≤
      0.2 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hsq : (Real.log (Real.exp δ * x)) ^ 2 ≤ (1.1 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlog_hi_nn hlog_hi 2
    have hnum : Real.sqrt (Real.exp δ * x) * (Real.log (Real.exp δ * x)) ^ 2 ≤
        (2 * Real.sqrt x) * (1.1 * Real.log x) ^ 2 :=
      mul_le_mul hsqrt_hi hsq (sq_nonneg _) (by positivity)
    calc _ ≤ (2 * Real.sqrt x * (1.1 * Real.log x) ^ 2) / 24 :=
          div_le_div₀ (by positivity) hnum (by norm_num) hpi24
      _ ≤ 0.2 * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith [Real.sqrt_nonneg x, sq_nonneg (Real.log x)]
  have hs2 : Real.sqrt (Real.exp (-δ) * x) * (Real.log (Real.exp (-δ) * x)) ^ 2 / (8 * Real.pi) ≤
      0.1 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hsq : (Real.log (Real.exp (-δ) * x)) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlog_lo_nn hlog_lo 2
    have hnum : Real.sqrt (Real.exp (-δ) * x) * (Real.log (Real.exp (-δ) * x)) ^ 2 ≤
        Real.sqrt x * (Real.log x) ^ 2 :=
      mul_le_mul hsqrt_lo hsq (sq_nonneg _) (Real.sqrt_nonneg _)
    calc _ ≤ (Real.sqrt x * (Real.log x) ^ 2) / 24 :=
          div_le_div₀ (by positivity) hnum (by norm_num) hpi24
      _ ≤ 0.1 * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith [Real.sqrt_nonneg x, sq_nonneg (Real.log x)]
  have h6 : 6 * Real.sqrt x ≤ 0.1 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hl2 : (60 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg x]
  linarith [hsum_le, hpsi_hi, hpsi_lo, hdiff_exp, hs1, hs2, h6]
theorem mangoldt_character_bound (hGRH : GRHHyp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0 < x) (hl : 200 ≤ Real.log x) (hc : Real.log (q : ℝ) ≤ Real.log x) :
    ‖ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x‖ ≤
      1.8 * Real.sqrt x * (Real.log x) ^ 2 := by
  let δ : ℝ := 2 / Real.sqrt x
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)
  have h1 := smooth_prim_bound hGRH χ hq hp hx hl hc
  have h2 := unsmooth_diff_bound hGRH χ hx hl
  have htri : ‖ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x‖ ≤
      ‖ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x - S_prim‖ + ‖S_prim‖ := by
    calc ‖ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x‖
        = ‖(ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x - S_prim) + S_prim‖ := by
          congr 1; ring
      _ ≤ ‖ChenSections.UpperErrorCharacterAbel.mangoldtCharacter χ x - S_prim‖ + ‖S_prim‖ :=
          norm_add_le _ _
  linarith [htri, h1, h2]
theorem primitive_mangoldt_bounds_of_grh (hGRH : GRHHyp) :
    ChenSections.UpperBranchMangoldt.PrimitiveMangoldtBounds where
  endpoint q _ χ hq hp _ x hx hl hc := by
    have h := mangoldt_character_bound hGRH χ hq hp hx (by linarith) (by linarith)
    nlinarith [Real.sqrt_nonneg x, sq_nonneg (Real.log x)]
  interval q _ χ hq hp _ t ht hl hc := by
    have h := mangoldt_character_bound hGRH χ hq hp ht hl hc
    nlinarith [Real.sqrt_nonneg t, sq_nonneg (Real.log t)]
end
end TwinSections.BridgeMangoldt
end

section
namespace TwinSections.FinalTarget
open Real Finset ChenSections TwinSections
theorem chen_tail_grh_proof
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ x : ℕ, 4600 ≤ Real.log (x : ℝ) →
      (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
        (((Finset.range (x + 1)).filter fun p =>
          p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ) := by
  have hp : UpperBranchSmallConductor.PrimitivePrimeBounds :=
    UpperBranchMangoldt.primitive_prime_bounds
      (TwinSections.BridgeMangoldt.primitive_mangoldt_bounds_of_grh hGRH)
  have hprop : TwinUpperProposition 4600 :=
    twin_upper_of_branches (fun X hL => ordinary_branch hGRH hp X hL)
      (fun X hL => switched_branch hGRH hp X hL)
  intro x hL
  have hstrict := hprop (x : ℝ) hL
  have hS : (0.74 : ℝ) < Manuscript.singularSeries 2 := UpperErrors.singularSeries_gt 2
  have hconst : (1 / 250 : ℝ) ≤ 0.0059 * Manuscript.singularSeries 2 := by linarith
  have hscale_nn : 0 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by positivity
  have h1 : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
      0.0059 * Manuscript.singularSeries 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hconst hscale_nn
  have hsub : twinCounted (x : ℝ) ⊆
      (Finset.range (x + 1)).filter fun p =>
        p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2 := by
    intro p hp_mem
    obtain ⟨hle, hp_prime, _, hsq, hlen⟩ := mem_twinCounted.mp hp_mem
    rw [Nat.floor_natCast] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime, hsq, hlen⟩
  have hcard : ((twinCounted (x : ℝ)).card : ℝ) ≤
      (((Finset.range (x + 1)).filter fun p =>
        p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith
end TwinSections.FinalTarget
theorem Conjectures.TwinPrimes.ChenTailGrh : (letI := Classical.propDecidable;
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4600 ≤ Real.log (x : ℝ) → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) := by
  intro hGRH x hL
  convert TwinSections.FinalTarget.chen_tail_grh_proof hGRH x hL
end

