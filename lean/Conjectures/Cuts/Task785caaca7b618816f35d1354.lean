import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones
open Classical
-- Finite Fourier helpers adapted from FrontierGrhMediumZones (Apache-2.0).
section LocalPrimeSquareFourierParseval

open scoped BigOperators ComplexConjugate
open Finset

namespace LocalPrimeSquareFourier

noncomputable section

set_option maxHeartbeats 1000000 in
private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖ ^ 2) =
      ∑ r : A, D r * ‖f r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

variable {q : ℕ} [NeZero q]

local instance : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

omit [NeZero q] in
set_option maxHeartbeats 1000000 in
private theorem char_conj_of_unit (χ : DirichletCharacter ℂ q) {r : ZMod q}
    (hr : IsUnit r) : conj (χ r) = χ r⁻¹ := by
  have hχr : χ r ≠ 0 := (hr.map χ).ne_zero
  have hi : χ r⁻¹ = (χ r)⁻¹ := by
    calc
      _ = χ r⁻¹ * (χ r * (χ r)⁻¹) := by rw [mul_inv_cancel₀ hχr, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit r hr, map_one, one_mul]
  exact (MulChar.star_apply' χ r).trans ((MulChar.inv_apply_eq_inv' χ r).trans hi.symm)

set_option maxHeartbeats 1000000 in
theorem multiplicative_energy (f : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, f r * χ r‖ ^ 2) =
      (q.totient : ℝ) * ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖f r‖ ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  have hParseval := norm_energy_of_columns (fun r (χ : DirichletCharacter ℂ q) => χ r)
    (fun r : ZMod q => if IsUnit r then (q.totient : ℝ) else 0)
    (f := f) (by
      intro r s
      by_cases hr : IsUnit r
      · simp only [char_conj_of_unit _ hr, ite_eq_left hr, Complex.ofReal_natCast]
        exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr s
      · simp [hr, MulChar.map_nonunit _ hr])
  rw [hParseval]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : IsUnit r <;> simp [hr]
private noncomputable def residueSum (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k

private noncomputable def residueError (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  residueSum I w r - if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0

set_option maxHeartbeats 1000000 in
private theorem sum_residueSum_mul (I : Finset ℕ) (w : ℕ → ℂ) (K : ZMod q → ℂ) :
    (∑ r : ZMod q, residueSum I w r * K r) =
      ∑ k ∈ I, w k * K (k : ZMod q) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
        w k * K (k : ZMod q) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [residueSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise I (fun k => (k : ZMod q)) _

set_option maxHeartbeats 1000000 in
private theorem residueError_character (I : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, residueError I w r * χ r) =
      (∑ k ∈ I, w k * χ (k : ZMod q)) - (if χ = 1 then (I.card : ℂ) else 0) := by
  classical
  unfold residueError
  simp only [sub_mul, Finset.sum_sub_distrib, sum_residueSum_mul]
  congr 1
  have hs : (∑ r : ZMod q, (if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0) * χ r) =
      ((I.card : ℂ) / (q.totient : ℂ)) * (∑ r : ZMod q, χ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : IsUnit r
    · simp [hr]
    · simp [hr, MulChar.map_nonunit χ hr]
  rw [hs]
  by_cases hχ : χ = 1
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, ite_eq_left rfl]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, ite_eq_right hχ]

end
end LocalPrimeSquareFourier
end LocalPrimeSquareFourierParseval

open Finset

namespace FocusPrimeSquareVariance

noncomputable section

private def row (w : ℕ → ℝ) (X p c j : ℕ) : ℝ :=
  ∑ m ∈ (range X).filter (fun m => m % (p^2) = c + p*j), w m

private def variance (w : ℕ → ℝ) (X p : ℕ) : ℝ :=
  ∑ c ∈ range p, ∑ j ∈ range p,
    (row w X p c j - (∑ k ∈ range p, row w X p c k) / (p : ℝ)) ^ 2

set_option maxHeartbeats 1000000 in
private theorem row_var_le (p : ℕ) (hp : 0 < p) (f : ℕ → ℝ) (a : ℝ) :
    (∑ j ∈ range p, (f j - (∑ k ∈ range p, f k) / (p : ℝ)) ^ 2) ≤
      ∑ j ∈ range p, (f j - a) ^ 2 := by
  let m : ℝ := (∑ k ∈ range p, f k) / (p : ℝ)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hzero : (∑ j ∈ range p, (f j - m)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    dsimp [m]
    field_simp
    ring
  have hs (j : ℕ) : (f j - a) ^ 2 = (f j - m)^2 + (2 * (m-a)) * (f j-m) + (m-a)^2 := by ring
  simp_rw [hs, sum_add_distrib, ← mul_sum, hzero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 1000000 in
private theorem range_square_sum (p : ℕ) (hp : 0 < p) [NeZero (p^2)] (f : ZMod (p^2) → ℝ) :
    (∑ c ∈ range p, ∑ j ∈ range p, f ((c + p*j : ℕ) : ZMod (p^2))) = ∑ r, f r := by
  classical
  rw [← Finset.sum_product']
  have hb (c j : ℕ) (hc : c < p) (hj : j < p) : c + p*j < p^2 := by
    rw [pow_two]
    nlinarith [Nat.mul_le_mul_left p (show j + 1 ≤ p by omega)]
  apply Finset.sum_bij (fun x _ => (((x.1 + p*x.2 : ℕ) : ZMod (p^2))))
  · exact fun _ _ => mem_univ _
  · rintro ⟨c,j⟩ h₁ ⟨d,k⟩ h₂ h
    have hc := mem_range.mp (mem_product.mp h₁).1
    have hj := mem_range.mp (mem_product.mp h₁).2
    have hd := mem_range.mp (mem_product.mp h₂).1
    have hk := mem_range.mp (mem_product.mp h₂).2
    have hv := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt (hb c j hc hj), ZMod.val_natCast_of_lt (hb d k hd hk)] at hv
    have hcd := congrArg (· % p) hv
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at hcd
    have hjk : j = k := by
      have he : p*j = p*k := by omega
      exact Nat.eq_of_mul_eq_mul_left hp he
    simp [hcd, hjk]
  · intro r _
    refine ⟨(r.val % p, r.val / p), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr ?_)⟩, ?_⟩
    · simpa [pow_two] using r.val_lt
    · rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  · intros
    rfl

set_option maxHeartbeats 1000000 in
private theorem nonunit_prefix_le (N p X : ℕ) (hp : p.Prime) (hN : 2 ≤ N)
    (hX : X ≤ N) [NeZero (p^2)] (hpN : p ≤ N) :
    (∑ m ∈ (range X).filter (fun m : ℕ => ¬ IsUnit (m : ZMod (p^2))),
      ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖) ≤ 2 * Real.log (N : ℝ) := by
  classical
  let J := (range X).filter (fun m : ℕ => ¬ IsUnit (m : ZMod (p^2)))
  let K := J.filter IsPrimePow
  let S := (range (Nat.log p N + 1)).image (fun k => p^k)
  have hK {m : ℕ} (hm : m ∈ K) : ∃ k : ℕ, k ≤ Nat.log p N ∧ p^k = m := by
    obtain ⟨hmJ,hmPow⟩ := mem_filter.mp hm
    obtain ⟨hmX,hmNU⟩ := mem_filter.mp hmJ
    obtain ⟨r,k,hr,hk,hrk⟩ := (isPrimePow_nat_iff m).mp hmPow
    have hd : p ∣ m := by
      rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2), not_not] at hmNU
      exact hmNU
    rw [← hrk] at hd
    have he : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
    subst r
    exact ⟨k, (Nat.le_log_iff_pow_le hp.one_lt (by omega : N ≠ 0)).mpr
      (hrk.symm ▸ ((mem_range.mp hmX).le.trans hX)), hrk⟩
  have hKS : K ⊆ S := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := hK hm
    exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
  have hcard : K.card ≤ Nat.log p N + 1 :=
    (card_le_card hKS).trans (card_image_le.trans_eq (card_range _))
  have hLp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hmul : ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_pow, ← Nat.cast_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.pow_pos hp.pos)
    exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hlog := Real.log_le_log (show 0 < (p : ℝ) by exact_mod_cast hp.pos)
    (show (p : ℝ) ≤ N by exact_mod_cast hpN)
  calc
    _ = ∑ m ∈ K, ArithmeticFunction.vonMangoldt m := by
      change (∑ m ∈ J, ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖) = _
      change _ = ∑ m ∈ J.filter IsPrimePow, ArithmeticFunction.vonMangoldt m
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : IsPrimePow m
      · simp [hm, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · simp [ArithmeticFunction.vonMangoldt_apply, hm]
    _ = ∑ _m ∈ K, Real.log (p : ℝ) := by
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨k,_,rfl⟩ := hK hm
      have hk : k ≠ 0 := by
        intro hzero
        have hh := (mem_filter.mp hm).2
        exact not_isPrimePow_one (by simpa only [hzero, pow_zero] using hh)
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ ≤ ((Nat.log p N + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hLp
    _ ≤ _ := by push_cast; linarith

set_option maxHeartbeats 1000000 in
private theorem variance_le_character {X p : ℕ} (hp : p.Prime) (B P : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ (p^2),
      ‖(∑ k ∈ range X, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod (p^2))) -
        (if χ = 1 then (X : ℂ) else 0)‖ ≤ B)
    (hnon : (∑ k ∈ (range X).filter (fun k : ℕ => ¬ IsUnit (k : ZMod (p^2))),
      ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖) ≤ P) :
    variance (fun m => ArithmeticFunction.vonMangoldt m) X p ≤ B^2 + P^2 := by
  classical
  letI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let I := range X
  let w : ℕ → ℂ := fun m => (ArithmeticFunction.vonMangoldt m : ℂ)
  let E := LocalPrimeSquareFourier.residueError (q := p^2) I w
  have hφ : 0 < ((p^2 : ℕ).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (p^2))
  have hCard : Fintype.card (DirichletCharacter ℂ (p^2)) = (p^2 : ℕ).totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (p^2)
  have hUnit : (∑ r ∈ (univ : Finset (ZMod (p^2))).filter IsUnit, ‖E r‖ ^ 2) ≤ B ^ 2 := by
    apply le_of_mul_le_mul_left _ hφ
    rw [← LocalPrimeSquareFourier.multiplicative_energy]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ (p^2), B ^ 2 := by
        refine sum_le_sum fun χ _ => ?_
        dsimp only [E]
        rw [LocalPrimeSquareFourier.residueError_character]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        by_cases hc : χ = 1 <;> simpa only [I, w, card_range, hc, ite_true, ite_false] using hχ χ
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, hCard]
  let V : Finset (ZMod (p^2)) := univ.filter (fun r => ¬ IsUnit r)
  have hV : (∑ r ∈ V, ‖E r‖) ≤ P := by
    calc
      _ ≤ ∑ r ∈ V, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod (p^2)) = r), ‖w k‖ := by
        refine sum_le_sum fun r hr => ?_
        have hr' : ¬ IsUnit r := (mem_filter.mp hr).2
        simpa [E, LocalPrimeSquareFourier.residueError, hr', LocalPrimeSquareFourier.residueSum] using
          norm_sum_le (I.filter (fun k : ℕ => (k : ZMod (p^2)) = r)) w
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod (p^2))), ‖w k‖ := by
        rw [sum_fiberwise_eq_sum_filter]
        simp [V]
      _ ≤ _ := by
        convert hnon using 1
        congr 1
        ext k
        simp only [I, mem_filter]
  have hNonUnit : (∑ r ∈ V, ‖E r‖ ^ 2) ≤ P ^ 2 :=
    (sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hV 2)
  let wR : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m
  let model (c : ℕ) : ℝ := if p ∣ c then 0 else (X : ℝ) / ((p^2 : ℕ).totient : ℝ)
  have hrow (c j : ℕ) (hc : c < p) (hj : j < p) :
      ‖E (((c + p*j : ℕ) : ZMod (p^2)))‖^2 = (row wR X p c j - model c)^2 := by
    have hlt : c + p*j < p^2 := by
      rw [pow_two]
      nlinarith [Nat.mul_le_mul_left p (show j + 1 ≤ p by omega)]
    have hres (m : ℕ) : ((m : ZMod (p^2)) = ((c + p*j : ℕ) : ZMod (p^2))) ↔
        m % p^2 = c + p*j := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hlt]
    have hunit : IsUnit ((c + p*j : ℕ) : ZMod (p^2)) ↔ ¬ p ∣ c := by
      rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)]
      rw [Nat.dvd_add_left (Nat.dvd_mul_right p j)]
    have he : E (((c + p*j : ℕ) : ZMod (p^2))) = ((row wR X p c j - model c : ℝ) : ℂ) := by
      simp only [E, LocalPrimeSquareFourier.residueError, LocalPrimeSquareFourier.residueSum, I, w, row,
        wR, model, hres, hunit, card_range, Complex.ofReal_sub, Complex.ofReal_sum]
      by_cases hpc : p ∣ c <;> simp [hpc]
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ c ∈ range p, ∑ j ∈ range p, (row wR X p c j - model c)^2 :=
      sum_le_sum fun c _ => row_var_le p hp.pos (row wR X p c) (model c)
    _ = ∑ c ∈ range p, ∑ j ∈ range p, ‖E (((c+p*j : ℕ) : ZMod (p^2)))‖ ^ 2 := by
      refine sum_congr rfl fun c hc => sum_congr rfl fun j hj => ?_
      exact (hrow c j (mem_range.mp hc) (mem_range.mp hj)).symm
    _ = ∑ r, ‖E r‖ ^ 2 := range_square_sum p hp.pos (fun r => ‖E r‖^2)
    _ = (∑ r ∈ (univ : Finset (ZMod (p^2))).filter IsUnit, ‖E r‖ ^ 2) +
        ∑ r ∈ V, ‖E r‖ ^ 2 := (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hUnit hNonUnit

def IntervalCharacterBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (n a b : ℕ), 2 ≤ n → a ≤ b → b ≤ n →
      ‖(∑ k ∈ Icc a b, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
        (if χ = 1 then ((Icc a b).card : ℂ) else 0)‖ ≤
      C * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2

set_option maxHeartbeats 1000000 in
private theorem log_budget (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
      1 ≤ Real.log (N : ℝ) ∧ K * (Real.log (N : ℝ))^4 ≤ (N : ℝ)^δ := by
  have hT := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hδ).bound (inv_pos.mpr hK)).filter_mono
    (show Filter.map (fun N : ℕ => (N : ℝ)) Filter.atTop ≤ Filter.atTop from
      tendsto_natCast_atTop_atTop)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_map.mp hT).and hlog)
  refine ⟨T, fun N hNT hN => ⟨(hT N hNT).2, ?_⟩⟩
  have hnorm := (hT N hNT).1
  have hlog₁ : 1 ≤ Real.log (N : ℝ) := (hT N hNT).2
  have hlog₀ : 0 ≤ Real.log (N : ℝ) := by linarith only [hlog₁]
  change ‖Real.log (N : ℝ) ^ (4 : ℝ)‖ ≤ K⁻¹ * ‖(N : ℝ)^δ‖ at hnorm
  have hpow : Real.log (N : ℝ) ^ (4 : ℝ) = Real.log (N : ℝ) ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 4
  rw [hpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hnorm
  calc
    _ ≤ K * (K⁻¹ * (N : ℝ)^δ) := mul_le_mul_of_nonneg_left hnorm hK.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]

set_option maxHeartbeats 1000000 in
private theorem character_log_budget {q N X : ℕ} [NeZero q]
    (C : ℝ) (hC : 0 < C) (hqN : q ≤ N) (hN : 2 ≤ N) (hX : X ≤ N)
    (χ : DirichletCharacter ℂ q)
    (hχ : ∀ a b : ℕ, a ≤ b → b ≤ N →
      ‖(∑ k ∈ Icc a b, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
        (if χ = 1 then ((Icc a b).card : ℂ) else 0)‖ ≤
      C * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2) :
    ‖(∑ k ∈ range X, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
      (if χ = 1 then (X : ℂ) else 0)‖ ≤
    C * Real.sqrt (N : ℝ) * (3 * Real.log (N : ℝ))^2 := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hqR : (q : ℝ) ≤ N := by exact_mod_cast hqN
  let L := Real.log (N : ℝ)
  by_cases hX₀ : X = 0
  · subst X
    simp only [range_zero, sum_empty, Nat.cast_zero, ite_self, sub_zero, norm_zero]
    positivity
  have heq : Icc 0 (X - 1) = range X := by
    ext k
    simp only [mem_Icc, Nat.zero_le, true_and, mem_range]
    omega
  have hbound := hχ 0 (X-1) (Nat.zero_le _) (by omega)
  rw [heq, card_range] at hbound
  apply hbound.trans
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos q))
  have hlog₀ : 0 ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog_le : Real.log (2 * (q : ℝ) * (N : ℝ)) ≤ 3*L := by
    rw [show (3:ℝ)*L = Real.log ((N:ℝ)^3) by simp [L, Real.log_pow]]
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ 2 * (N : ℝ) * N := by gcongr
      _ ≤ (N : ℝ) ^ 3 := by
        have hs := mul_nonneg (show 0 ≤ (N : ℝ)-2 by linarith) (sq_nonneg (N : ℝ))
        nlinarith only [hs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog_le 2) (by positivity)

set_option maxHeartbeats 1000000 in
private theorem square_log_budget (C N L : ℝ) (hN : 2 ≤ N) (hL : 1 ≤ L) :
    (C * Real.sqrt N * (3*L)^2)^2 + (2*L)^2 ≤ N * ((81*C^2 + 4)*L^4) := by
  have hN₀ : 0 ≤ N := by linarith
  have hlogSq : L^2 ≤ N*L^4 := by
    calc
      _ ≤ (L^2)^2 := by
        have hLsq : 1 ≤ L^2 := by simpa using pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) hL 2
        simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hLsq (sq_nonneg L)
      _ ≤ N*L^4 := by
        rw [show (L^2)^2 = (1:ℝ)*L^4 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    _ = 81*C^2*N*L^4 + 4*L^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hN₀]
      ring
    _ ≤ _ := by nlinarith only [hlogSq]

set_option maxHeartbeats 1000000 in
private theorem variance_le_log (hGRH : IntervalCharacterBound) :
    ∃ K : ℝ, 0 < K ∧ ∀ N p X : ℕ, 2 ≤ N → p.Prime → p^2 ≤ N → X ≤ N →
      1 ≤ Real.log (N : ℝ) →
      variance (fun m => ArithmeticFunction.vonMangoldt m) X p ≤ (N : ℝ) * (K * (Real.log (N : ℝ))^4) := by
  obtain ⟨C, hC, hCbound⟩ := hGRH
  let K : ℝ := 81*C^2 + 4
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro N p X hN hp hqN hX hL
  letI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpN : p ≤ N := (by simpa only [pow_two p] using Nat.le_mul_self p : p ≤ p^2).trans hqN
  let L := Real.log (N : ℝ)
  let B := C * Real.sqrt (N : ℝ) * (3*L)^2
  calc
    _ ≤ B^2 + (2*L)^2 := by
      apply variance_le_character hp
      · intro χ
        have hχ := character_log_budget C hC hqN hN hX χ
          (fun a b hab hb => hCbound (p^2) χ N a b hN hab hb)
        by_cases hc : χ = 1 <;> simpa only [B, L, hc, ite_true, ite_false] using hχ
      · convert nonunit_prefix_le N p X hp hN hX hpN using 1
        congr 1
        ext k
        simp only [mem_filter]
    _ ≤ _ := square_log_budget C N L (by exact_mod_cast hN) hL

set_option maxHeartbeats 1000000 in
theorem of_interval_character_bound (hGRH : IntervalCharacterBound) :
    let V := fun (w : ℕ → ℝ) (X p : ℕ) =>
      let row := fun (c j : ℕ) => ∑ m ∈ (Finset.range X).filter (fun (m : ℕ) => m % (p^2) = c + p*j), w m
      ∑ c ∈ Finset.range p, ∑ j ∈ Finset.range p,
        (row c j - (∑ k ∈ Finset.range p, row c k) / (p:ℝ))^2
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ N → p.Prime →
      (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 → ∀ X ≤ N,
        V (fun m => ArithmeticFunction.vonMangoldt m) X p ≤ (N:ℝ)^(1+δ) := by
  intro _ δ hδ
  obtain ⟨K, hK, hVar⟩ := variance_le_log hGRH
  obtain ⟨T, hT⟩ := log_budget K δ hK hδ
  refine ⟨T, ?_⟩
  intro N p hTN hN hp hlo _ X hX
  have hqN : p^2 ≤ N :=
    (by simpa only [pow_two (p^2)] using Nat.le_mul_self (p^2) : p^2 ≤ (p^2)^2).trans hlo
  calc
    _ ≤ (N : ℝ) * (K * (Real.log (N : ℝ))^4) := hVar N p X hN hp hqN hX (hT N hTN hN).1
    _ ≤ (N:ℝ) * (N:ℝ)^δ := mul_le_mul_of_nonneg_left (hT N hTN hN).2 (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity), Real.rpow_one]

end
end FocusPrimeSquareVariance

set_option maxHeartbeats 1000000 in
private theorem primeSquareCharacterBound (h : Goldbach.GRH) :
    FocusPrimeSquareVariance.IntervalCharacterBound := by
  obtain ⟨C, hC, hbound⟩ := GoldbachGRHCharacter.twistedMangoldtInterval h
  refine ⟨C, hC, ?_⟩
  intro q inst χ n a b hn hab hbn
  have hχ := hbound q χ n a b hn hab hbn
  by_cases hc : χ = 1 <;> simpa only [hc, ite_true, ite_false] using hχ

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Task785caaca7b618816f35d1354 : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) =>   have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => ∑ x6 ∈ Finset.range x2 with x6 % x3 ^ (2 : ℕ) = x4 + x3 * x5, x1 x6;   ∑ x5 ∈ Finset.range x3, ∑ x6 ∈ Finset.range x3, (x4 x5 x6 - (∑ x7 ∈ Finset.range x3, x4 x5 x7) / ↑x3) ^ (2 : ℕ); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → Nat.Prime x6 → (x6 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x5 → x5 ≤ (4 : ℕ) * (x6 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x12 ≤ x5, x1 (fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) x12 x6 ≤ ↑x5 ^ ((1 : ℝ) + x2)) := by
  exact FocusPrimeSquareVariance.of_interval_character_bound (primeSquareCharacterBound LFunction_eq_zero_re)
