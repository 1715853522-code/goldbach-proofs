import Mathlib

section

namespace RatiosDiagonal

theorem zeta_one_eq_real :
    riemannZeta 1 = ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 : ℝ) := by
  rw [riemannZeta_one]
  simp only [Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_log (by positivity : 0 ≤ 4 * Real.pi), Complex.ofReal_mul,
    Complex.ofReal_ofNat]

theorem zeta_one_negative : (riemannZeta 1).re < 0 := by
  rw [zeta_one_eq_real, Complex.ofReal_re]
  have hγ : Real.eulerMascheroniConstant < 1 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  have hlog : 1 < Real.log (4 * Real.pi) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4 * 2)).trans_le
      (mul_le_mul_of_nonneg_left Real.two_le_pi (by norm_num))
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hγ.trans hlog)) (by norm_num)

/-- At the real diagonal, u=r/p, v=r²/p with r=p^(-η) between zero and one. -/
theorem diagonal_factor_identity (p r : ℝ) (hp : 2 ≤ p) (hr : r ≤ 1) :
    ((1-r^2/p) * (1-2*r/p+r^2/p)) / (1-r/p)^2 =
      1 - (r*(1-r)/(p-r))^2 := by
  have hp0 : p ≠ 0 := by linarith
  have hpr : p-r ≠ 0 := by linarith
  have hone : 1-r/p ≠ 0 := by
    rw [← div_self hp0, ← sub_div]
    exact div_ne_zero hpr hp0
  field_simp [hp0, hpr, hone]
  ring

theorem diagonal_defect_bound (p r : ℝ) (hp : 2 ≤ p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ r*(1-r)/(p-r) ∧ r*(1-r)/(p-r) ≤ 1/(4*(p-1)) := by
  have hd : 0 < p-r := by linarith
  have hd' : 0 < 4*(p-1) := by linarith
  refine ⟨div_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr1)) hd.le, ?_⟩
  rw [div_le_div_iff₀ hd hd']
  have h := mul_le_mul_of_nonneg_right
    (show r*(1-r) ≤ 1/4 by nlinarith only [sq_nonneg (r-1/2)])
    hd'.le
  linarith only [h, hr1]

end RatiosDiagonal

end

section

open scoped BigOperators
open Finset Filter

namespace RatiosDiagonal

noncomputable section

/-- The Euler product appearing verbatim in L-goldbach-ratios-conditional-pointwise. -/
def frozenAq (q : ℕ) (a b c d : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
    ((1 - (p : ℂ) ^ (-c - d)) *
      (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) /
    ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1

private noncomputable def defect (q : ℕ) (η : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ p ∣ q then
    let r := (p : ℝ) ^ (-η)
    (r * (1 - r) / ((p : ℝ) - r)) ^ 2
  else 0

private theorem defect_nonneg (q : ℕ) (η : ℝ) (p : ℕ) : 0 ≤ defect q η p := by
  unfold defect
  split <;> positivity

private theorem defect_bound_of_active (η : ℝ) (hη : 0 ≤ η)
    (p : ℕ) (hp : p.Prime) :
    ((p : ℝ) ^ (-η) * (1 - (p : ℝ) ^ (-η)) /
      ((p : ℝ) - (p : ℝ) ^ (-η))) ^ 2 ≤ 1 / (16 * ((p : ℝ) - 1) ^ 2) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr1 := Real.rpow_le_one_of_one_le_of_nonpos (show (1 : ℝ) ≤ p by linarith)
    (neg_nonpos.mpr hη)
  obtain ⟨hl, hu⟩ := diagonal_defect_bound (p : ℝ) ((p : ℝ)^(-η)) hp'
    (Real.rpow_nonneg (by positivity) _) hr1
  apply (pow_le_pow_left₀ hl hu 2).trans_eq
  have hden : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem defect_summable (q : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    Summable (defect q η) := by
  apply (summable_nat_add_iff 1).mp
  have hs : Summable (fun n : ℕ ↦ (1 / 16 : ℝ) * ((n : ℝ)^2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left _
  apply Summable.of_nonneg_of_le (fun n ↦ defect_nonneg q η (n + 1)) _ hs
  intro n
  unfold defect
  split
  · rename_i h
    have hb := defect_bound_of_active η hη (n + 1) h.1
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      one_div, mul_inv_rev, mul_comm] using hb
  · positivity

private def telescope (n : ℕ) : ℝ := if n ≤ 1 then 1 else ((n : ℝ) - 1)⁻¹

private theorem telescope_nonneg (n : ℕ) : 0 ≤ telescope n := by
  unfold telescope
  split
  · positivity
  · rename_i hn
    exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega)))

private theorem defect_le_telescope (q : ℕ) (η : ℝ) (hη : 0 ≤ η) (p : ℕ) :
    defect q η p ≤ (1 / 8 : ℝ) * (telescope p - telescope (p + 1)) := by
  by_cases h0 : p ≤ 1
  · have hp : ¬p.Prime := fun hp ↦ (not_le_of_gt hp.one_lt) h0
    interval_cases p <;> norm_num [telescope, defect, hp]
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hpr : 0 < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
    field_simp
    ring
  have hnext : ¬p + 1 ≤ 1 := by omega
  simp only [telescope, h0, hnext, ite_false, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ht]
  by_cases ha : Nat.Prime p ∧ ¬ p ∣ q
  · rw [defect, ite_eq_left ha]
    apply (defect_bound_of_active η hη p ha.1).trans
    have he : (1 / 8 : ℝ) * (1 / (((p : ℝ) - 1) * (p : ℝ))) =
        1 / (8 * (((p : ℝ) - 1) * (p : ℝ))) := by
      field_simp
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith) hpr.le]
  · rw [defect, ite_eq_right ha]
    positivity

private theorem defect_sum_le (q : ℕ) (η : ℝ) (hη : 0 ≤ η) (s : Finset ℕ) :
    ∑ p ∈ s, defect q η p ≤ 1 / 8 := by
  obtain ⟨n, hn⟩ := exists_nat_subset_range s
  calc
    _ ≤ ∑ p ∈ range n, defect q η p :=
      sum_le_sum_of_subset_of_nonneg hn (fun p _ _ ↦ defect_nonneg q η p)
    _ ≤ ∑ p ∈ range n, (1 / 8 : ℝ) * (telescope p - telescope (p + 1)) :=
      sum_le_sum fun p _ ↦ defect_le_telescope q η hη p
    _ = (1 / 8 : ℝ) * (1 - telescope n) := by
      rw [← mul_sum, sum_range_sub']
      rfl
    _ ≤ _ := by linarith [telescope_nonneg n]

private theorem one_sub_sum_le_prod {ι : Type*} (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (s : Finset ι) :
    1 - (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, sub_zero, le_refl]
  | insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have hn := mul_nonneg (h0 x) (sum_nonneg fun i _ ↦ h0 i : 0 ≤ ∑ i ∈ s, f i)
    have hc := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 x))
    nlinarith only [hn, hc]

private theorem diagonal_aq_factor (q p : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    (if Nat.Prime p ∧ ¬ p ∣ q then
      let a : ℂ := 1 / 2
      let c : ℂ := ((1 / 2 + η : ℝ) : ℂ)
      ((1 - (p : ℂ) ^ (-c - c)) *
        (1 - (p : ℂ) ^ (-a - c) - (p : ℂ) ^ (-a - c) + (p : ℂ) ^ (-c - c))) /
      ((1 - (p : ℂ) ^ (-a - c)) * (1 - (p : ℂ) ^ (-a - c))) else 1) =
      ↑(1 - defect q η p) := by
  by_cases ha : Nat.Prime p ∧ ¬ p ∣ q
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast ha.1.two_le
    have hp : (0 : ℝ) < p := by linarith
    let r := (p : ℝ)^(-η)
    have hr : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hη)
    have huR : (p : ℝ) ^ (-η + (-1 : ℝ)) = r / p := by
      rw [Real.rpow_add hp, Real.rpow_neg_one, div_eq_mul_inv]
    have hvR : (p : ℝ) ^ ((-η + -η) + (-1 : ℝ)) = r^2 / p := by
      rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_neg_one, div_eq_mul_inv, pow_two]
    have he₁ : -(1 / 2 : ℂ) - ((1 / 2 + η : ℝ) : ℂ) = ((-η + (-1 : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have he₂ : -((1 / 2 + η : ℝ) : ℂ) - ((1 / 2 + η : ℝ) : ℂ) =
        (((-η + -η) + (-1 : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have hu : (p : ℂ) ^ ((-η + (-1 : ℝ) : ℝ) : ℂ) = ((r / p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp.le, huR]
    have hv : (p : ℂ) ^ (((-η + -η) + (-1 : ℝ) : ℝ) : ℂ) = ((r^2 / p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp.le, hvR]
    rw [ite_eq_left ha, defect, ite_eq_left ha]
    dsimp only
    rw [he₁, he₂, hu, hv]
    have hid := diagonal_factor_identity (p : ℝ) r hp2 hr
    have heq : ((1-r^2/p) * (1-r/p-r/p+r^2/p)) / ((1-r/p)*(1-r/p)) =
        1 - (r*(1-r)/(p-r))^2 := by
      rw [← hid]
      congr 1 <;> ring
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, r] using
      congrArg Complex.ofReal heq
  · rw [ite_eq_right ha, defect, ite_eq_right ha, sub_zero, Complex.ofReal_one]

/-- At the real diagonal the exact frozen Euler factor is a real number at least 7/8. -/
theorem frozenAq_diagonal (q : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    ∃ x : ℝ, (7 / 8 : ℝ) ≤ x ∧
      frozenAq q (1 / 2) (1 / 2) (↑(1 / 2 + η : ℝ)) (↑(1 / 2 + η : ℝ)) = (x : ℂ) := by
  have hs := defect_summable q η hη
  have hs' : Summable (fun p ↦ ‖defect q η p‖) := by
    simpa only [Real.norm_eq_abs, (abs_of_nonneg (defect_nonneg q η _))] using hs
  have hm : Multipliable (fun p ↦ 1 - defect q η p) :=
    multipliable_one_sub_of_summable hs'
  refine ⟨tprod (fun p : ℕ ↦ 1 - defect q η p), ?_, ?_⟩
  · apply ge_of_tendsto hm.hasProd
    apply Eventually.of_forall
    intro s
    have hd := defect_sum_le q η hη s
    have hprod := one_sub_sum_le_prod (defect q η) (defect_nonneg q η)
      (fun p ↦ by
        have h := defect_sum_le q η hη {p}
        rw [sum_singleton] at h
        linarith only [h]) s
    linarith only [hd, hprod]
  · unfold frozenAq
    simp_rw [diagonal_aq_factor q _ η hη]
    exact (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq

end
end RatiosDiagonal

end

section

open Complex Filter DirichletCharacter
open scoped Topology ComplexConjugate

namespace RatiosCharacters

noncomputable section

/-- The character family in the frozen Ratios hypothesis. -/
def prim (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)

@[simp] theorem mem_prim {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ ∈ prim q ↔ χ.IsPrimitive := by
  classical
  unfold prim
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- At prime level the only imprimitive character is the principal character. -/
theorem isPrimitive_iff_ne_one_of_prime {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) : χ.IsPrimitive ↔ χ ≠ 1 := by
  constructor
  · intro h hχ
    have hq1 : 1 ≠ q := hq.ne_one.symm
    change χ.conductor = q at h
    rw [hχ, DirichletCharacter.conductor_one] at h
    exact hq1 h
  · intro hχ
    rcases (Nat.dvd_prime hq).mp (DirichletCharacter.conductor_dvd_level χ) with hc | hc
    · exact False.elim (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc))
    · exact hc

/-- The frozen primitive-character family has size `q - 2` at prime level. -/
theorem prim_card_of_prime {q : ℕ} [NeZero q] (hq : Nat.Prime q) :
    (prim q).card = q - 2 := by
  classical
  have hprim : prim q = (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 := by
    ext χ
    rw [mem_prim, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨(isPrimitive_iff_ne_one_of_prime hq χ).mp h, Finset.mem_univ _⟩,
      fun h ↦ (isPrimitive_iff_ne_one_of_prime hq χ).mpr h.1⟩
  rw [hprim, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hq]
  omega

-- The analytic continuation argument below is adapted from
-- GoldbachPintzWeightedFormula.LFunction_inv_conj in FixedModulusZeroClassSquare.lean
-- (upstream git blame @tinys155, c2d487424a; Apache-2.0, upstream/LICENSE).
private theorem conj_LSeries_term {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    conj (LSeries.term (fun a : ℕ => χ (a : ZMod q)) s n)=
      LSeries.term (fun a : ℕ => χ⁻¹ (a : ZMod q)) (conj s) n := by
  by_cases hn : n=0
  · subst n
    simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,map_div₀]
    have hχ : conj (χ (n:ZMod q))=χ⁻¹ (n:ZMod q) := by
      simpa only [RCLike.star_def] using (MulChar.star_apply' χ (n:ZMod q))
    have hp : (n:ℂ).arg≠Real.pi := by
      rw [Complex.natCast_arg]
      exact Real.pi_ne_zero.symm
    have hW := Complex.conj_cpow (n:ℂ) (conj s) hp
    simp only [Complex.conj_natCast,Complex.conj_conj] at hW
    rw [hχ,←hW]

/-- Conjugation of a nonprincipal Dirichlet L-function carries the
character to its inverse. -/
private theorem LFunction_inv_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (s : ℂ) :
    χ⁻¹.LFunction (conj s)=conj (χ.LFunction s) := by
  let f : ℂ→ℂ := conj ∘ χ.LFunction ∘ conj
  have hi : χ⁻¹≠1 := by simpa using hχ
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro z _
    have hd : Differentiable ℂ f := fun v=>
      differentiableAt_conj_conj_iff.mpr ((differentiable_LFunction hχ) (conj v))
    exact hd.analyticAt z
  have hg : AnalyticOnNhd ℂ χ⁻¹.LFunction Set.univ :=
    fun z _=>(differentiable_LFunction hi).analyticAt z
  have hE : f =ᶠ[𝓝 (2:ℂ)] χ⁻¹.LFunction := by
    have hR : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), 1<z.re :=
      continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))
    filter_upwards [hR] with z hz
    have hz' : 1<(conj z).re := by simpa only [Complex.conj_re] using hz
    change conj (χ.LFunction (conj z))=(χ⁻¹).LFunction z
    rw [χ.LFunction_eq_LSeries hz',LFunction_eq_LSeries _ hz]
    unfold LSeries
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro n
    simpa only [Complex.conj_conj] using conj_LSeries_term χ (conj z) n
  have hG := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (Set.mem_univ (2:ℂ)) hE
    (Set.mem_univ (conj s))
  simpa [f,Function.comp_def] using hG.symm

/-- The frozen character star conjugates the value of the L-function at a real argument. -/
theorem LFunction_star_ofReal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (σ : ℝ) :
    (star χ).LFunction (σ : ℂ) = conj (χ.LFunction (σ : ℂ)) := by
  rw [MulChar.star_eq_inv]
  simpa only [Complex.conj_ofReal] using LFunction_inv_conj χ hχ (σ : ℂ)

/-- A real diagonal summand in the frozen genuine L-ratio sum has nonnegative real part. -/
theorem diagonal_ratio_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (σ : ℝ) :
    0 ≤ ((χ.LFunction (1 / 2) * (star χ).LFunction (1 / 2)) /
      (χ.LFunction (σ : ℂ) * (star χ).LFunction (σ : ℂ))).re := by
  have hhalf : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) := by
    norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hhalf, LFunction_star_ofReal χ hχ, LFunction_star_ofReal χ hχ,
    Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- The genuine real diagonal L-ratio sum has nonnegative real part at prime level. -/
theorem diagonal_ratio_sum_re_nonneg {q : ℕ} [NeZero q] (hq : Nat.Prime q) (σ : ℝ) :
    0 ≤ (∑ χ ∈ prim q, (χ.LFunction (1 / 2) * (star χ).LFunction (1 / 2)) /
      (χ.LFunction (σ : ℂ) * (star χ).LFunction (σ : ℂ))).re := by
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun χ hχ ↦ diagonal_ratio_re_nonneg χ
    ((isPrimitive_iff_ne_one_of_prime hq χ).mp ((mem_prim χ).mp hχ)) σ

/-- The parity counts in the frozen main term. -/
def Me (q e : ℕ) : ℕ := by
  classical
  exact ((prim q).filter (fun χ ↦ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card

/-- The factor from the functional equation in the frozen main term. -/
def Xqe (q e : ℕ) (s : ℂ) : ℂ :=
  ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) /
    Complex.Gamma ((s + (e : ℂ)) / 2)

/-- The dual main-term coefficient in the frozen statement. -/
def Hq (q : ℕ) (a b : ℂ) : ℂ :=
  (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b

private theorem parity_cases {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ (-1 : ZMod q) = 1 ∨ χ (-1 : ZMod q) = -1 := by
  have hs : χ (-1 : ZMod q) ^ 2 = 1 := by
    rw [← map_pow, neg_sq, one_pow, map_one]
  have hzero : (χ (-1 : ZMod q) - 1) * (χ (-1 : ZMod q) + 1) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hzero with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linear_combination h)

private theorem Me_zero_add_one (q : ℕ) : Me q 0 + Me q 1 = (prim q).card := by
  classical
  unfold Me
  simp only [pow_zero, pow_one]
  have hfilter :
      ((prim q).filter (fun χ ↦ χ (-1 : ZMod q) = -1)) =
        ((prim q).filter (fun χ ↦ ¬ χ (-1 : ZMod q) = 1)) := by
    ext χ
    simp only [Finset.mem_filter]
    apply and_congr_right'
    constructor
    · intro hh he
      rw [hh] at he
      norm_num at he
    · intro hh
      exact (parity_cases χ).resolve_left hh
  rw [hfilter]
  exact Finset.card_filter_add_card_filter_not _

private theorem Xqe_half (q e : ℕ) : Xqe q e (1 / 2) = 1 := by
  unfold Xqe
  rw [sub_self, Complex.cpow_zero, one_mul]
  rw [show (1 : ℂ) - 1 / 2 + e = 1 / 2 + e by ring]
  apply div_self
  apply Complex.Gamma_ne_zero_of_re_pos
  have h : ((1 / 2 + (e : ℂ)) / 2) = ↑((1 / 2 + (e : ℝ)) / 2) := by
    push_cast
    norm_num
  rw [h, Complex.ofReal_re]
  positivity

/-- At the real diagonal, every parity class contributes its count with coefficient one. -/
theorem Hq_half (q : ℕ) : Hq q (1 / 2) (1 / 2) = ((prim q).card : ℂ) := by
  unfold Hq
  rw [Xqe_half, Xqe_half]
  simp only [mul_one, ← Nat.cast_add, Me_zero_add_one]

end

end RatiosCharacters

end

section

open scoped ComplexConjugate

namespace RatiosDiagonal

noncomputable section

def zetaQ (q : ℕ) (s : ℂ) :=
  riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

private def zetaReal (x : ℝ) : ℝ := (riemannZeta (x : ℂ)).re

private theorem zeta_at_real (x : ℝ) : riemannZeta (x : ℂ) = (zetaReal x : ℂ) := by
  obtain ⟨u, hu⟩ := Complex.conj_eq_iff_real.mp
    (show conj (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) by
       rw [← riemannZeta_conj, Complex.conj_ofReal])
  unfold zetaReal
  rw [hu, Complex.ofReal_re]

private def removedFactor (q : ℕ) (x : ℝ) : ℝ := 1 - (q : ℝ) ^ (-x)

private theorem zetaQ_at_real {q : ℕ} (hq : q.Prime) (x : ℝ) :
    zetaQ q (x : ℂ) = ((zetaReal x * removedFactor q x : ℝ) : ℂ) := by
  unfold zetaQ removedFactor
  rw [hq.primeFactors, Finset.prod_singleton, zeta_at_real, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_neg, Complex.ofReal_natCast]

private theorem removedFactor_bounds {q : ℕ} (hq : q.Prime) {x : ℝ} (hx : 1 ≤ x) :
    1 / 2 ≤ removedFactor q x ∧ removedFactor q x ≤ 1 := by
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq1 : 1 ≤ (q : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hx)
  rw [Real.rpow_neg_one] at hpow
  have hinv : (q : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hq2
  have hpos := Real.rpow_pos_of_pos (show 0 < (q : ℝ) by linarith) (-x)
  unfold removedFactor
  exact ⟨by linarith only [hpow, hinv], by linarith only [hpos]⟩

/-- A positive lower bound for the last Euler factor gives a uniform negative diagonal. -/
theorem prime_diagonal_negative (σ b : ℝ) (hσ : 1/2 < σ) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), q.Prime → ∀ v : ℝ, b ≤ v →
      (zetaQ q (1 : ℂ) * zetaQ q ((2*σ : ℝ) : ℂ) /
        (zetaQ q ((1/2 + σ : ℝ) : ℂ))^2 * (v : ℂ)).re ≤ -c := by
  let U := -zetaReal 1
  let V := zetaReal (2*σ)
  let W := zetaReal (1/2+σ)
  have hU : 0 < U := by
    change 0 < -(riemannZeta ((1 : ℝ) : ℂ)).re
    simpa only [Complex.ofReal_one, neg_pos] using zeta_one_negative
  have hV : 0 < V := riemannZeta_re_pos_of_one_lt (by linarith)
  have hW : 0 < W := riemannZeta_re_pos_of_one_lt (by linarith)
  refine ⟨(U*V*b/4)/W^2, by positivity, ?_⟩
  intro q hq v hv
  let f := removedFactor q
  have hf1 := (removedFactor_bounds hq (show (1:ℝ) ≤ 1 from le_rfl)).1
  have hf2 := (removedFactor_bounds hq (show (1:ℝ) ≤ 2*σ by linarith)).1
  obtain ⟨hf3, hf3'⟩ := removedFactor_bounds hq (show (1:ℝ) ≤ 1/2+σ by linarith)
  have hden0 : 0 < W*f (1/2+σ) := mul_pos hW (by linarith only [hf3] : 0 < removedFactor q (1/2+σ))
  have hden : (W*f (1/2+σ))^2 ≤ W^2 :=
    pow_le_pow_left₀ hden0.le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf3' hW.le) 2
  have hnum : U*V*b/4 ≤ U*f 1 * (V*f (2*σ))*v := by
    have hA := mul_le_mul_of_nonneg_left hf1 hU.le
    have hB := mul_le_mul_of_nonneg_left hf2 hV.le
    have hAB := mul_le_mul hA hB (by positivity) (hA.trans' (by positivity))
    have hABv := mul_le_mul hAB hv hb.le (hAB.trans' (by positivity))
    linarith only [hABv]
  have hquot := div_le_div₀ (hnum.trans' (by positivity)) hnum (by positivity : 0 < (W*f (1/2+σ))^2) hden
  rw [← Complex.ofReal_one, zetaQ_at_real hq, zetaQ_at_real hq, zetaQ_at_real hq,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [show zetaReal 1 = -U by simp only [U, neg_neg]]
  change (-U*f 1*(V*f (2*σ)) / (W*f (1/2+σ))^2)*v ≤ -_
  calc
    _ = -(U*f 1*(V*f (2*σ))*v / (W*f (1/2+σ))^2) := by ring
    _ ≤ _ := neg_le_neg hquot

end
end RatiosDiagonal

end

section

namespace RatiosCharacters

/-- A sublinear real power is eventually smaller than a fixed multiple of the prime-level count. -/
theorem exists_prime_sublinear_lt (ω C c : ℝ) (hω : 0 < ω) (hC : 0 < C) (hc : 0 < c) :
    ∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧
      C * (q : ℝ) ^ (1 - ω + ω / 2) < c * ((q - 2 : ℕ) : ℝ) := by
  let d := ω / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < 2 * C / c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C / c) ^ d⁻¹)
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max 5 N)
  have hq5 : 5 ≤ q := (le_max_left _ _).trans hq
  have hqN : (N : ℝ) ≤ q := by exact_mod_cast (le_max_right 5 N).trans hq
  have hq5' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hq0 : 0 < (q : ℝ) := by linarith
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hb.le _) (hN.trans_le hqN) hd
  rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at hpow
  have hpow' : 2 * C < c * (q : ℝ) ^ d := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp hpow
  have hprod : (q : ℝ) ^ (1 - ω + ω / 2) * (q : ℝ) ^ d = (q : ℝ) := by
    rw [← Real.rpow_add hq0]
    rw [show 1 - ω + ω / 2 + d = 1 by dsimp [d]; ring, Real.rpow_one]
  have hgrowth := mul_lt_mul_of_pos_right hpow'
    (Real.rpow_pos_of_pos hq0 (1 - ω + ω / 2))
  have hhalf : (q : ℝ) / 2 ≤ ((q - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ q by omega), Nat.cast_ofNat]
    linarith only [hq5']
  refine ⟨q, hprime, hq5, ?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hhalf hc.le)
  rw [mul_assoc c, mul_comm ((q : ℝ) ^ d), hprod] at hgrowth
  linarith only [hgrowth]

end RatiosCharacters

end

section

open RatiosCharacters

namespace RatiosDiagonal

noncomputable section

def ratioZ (q : ℕ) (a b s t : ℂ) : ℂ :=
  zetaQ q (a+b) * zetaQ q (s+t) / (zetaQ q (a+t) * zetaQ q (b+s)) *
    frozenAq q a b s t

def model (q : ℕ) (a b s t : ℂ) : ℂ :=
  ((prim q).card : ℂ) * ratioZ q a b s t + Hq q a b * ratioZ q (1-b) (1-a) s t

def observed (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t)

theorem diagonal_error_lower (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], q.Prime →
    c * ((q-2 : ℕ) : ℝ) ≤
      ‖observed q (1/2) (1/2) (↑(1/2+η : ℝ)) (↑(1/2+η : ℝ)) -
       model q (1/2) (1/2) (↑(1/2+η : ℝ)) (↑(1/2+η : ℝ))‖ := by
  let σ : ℝ := 1/2+η
  obtain ⟨c, hc, hbound⟩ := prime_diagonal_negative σ (7/8) (by dsimp [σ]; linarith) (by norm_num)
  refine ⟨2*c, by positivity, ?_⟩
  intro q _ hq
  obtain ⟨v, hv, hA⟩ := frozenAq_diagonal q η hη.le
  have hz : (ratioZ q (1/2) (1/2) (σ : ℂ) (σ : ℂ)).re ≤ -c := by
    have hs : (σ : ℂ) + σ = ((2*σ : ℝ) : ℂ) := by push_cast; ring
    have ht : 1/2 + (σ : ℂ) = ((1/2+σ : ℝ) : ℂ) := by push_cast; ring
    unfold ratioZ
    rw [show (1/2:ℂ)+1/2 = 1 by norm_num, hs, ht, ← sq, hA]
    exact hbound q hq v hv
  have hm : (model q (1/2) (1/2) (σ : ℂ) (σ : ℂ)).re ≤
      -(2*c*((q-2 : ℕ) : ℝ)) := by
    unfold model
    rw [Hq_half, show 1 - (1/2 : ℂ) = 1/2 by norm_num, prim_card_of_prime hq]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (q-2))]
  have htrue := diagonal_ratio_sum_re_nonneg hq σ
  change 0 ≤ (observed q (1/2) (1/2) (σ : ℂ) σ).re at htrue
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re]
  linarith only [hm, htrue]

def frozenPrimeRatiosPremise (ω : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.Prime →
      ∀ (a b s t : ℂ), a.re = 1/2 → b.re = 1/2 → s.re = 1/2+η → t.re = 1/2+η →
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)) →
      ‖observed q a b s t - model q a b s t‖ ≤ C * (q : ℝ)^(1-ω+ε) *
        (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|))^B

/-- On the real diagonal the literal frozen premise fails for every positive saving. -/
theorem frozenPrimeRatiosPremise_false (ω : ℝ) (hω : 0 < ω) : ¬ frozenPrimeRatiosPremise ω := by
  rintro ⟨η₀, hη₀, B, _, hRC⟩
  let η := η₀ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η < η₀ := by dsimp [η]; linarith
  obtain ⟨C, hC, hupper⟩ := hRC η hη hη' (ω/2) (by positivity)
  obtain ⟨c, hc, hlower⟩ := diagonal_error_lower η hη
  obtain ⟨q, hq, hq5, hgap⟩ := exists_prime_sublinear_lt ω C c hω hC hc
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let σ : ℝ := 1/2 + η
  have hh : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
  have hhim : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hheight : max (max |(1/2:ℂ).im| |(1/2:ℂ).im|)
      (max |(σ:ℂ).im| |(σ:ℂ).im|) = 0 := by
    simp only [hhim, Complex.ofReal_im, abs_zero, max_self]
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_nonneg
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    linarith only [hq']
  have hu := hupper q hq (1/2) (1/2) (σ : ℂ) (σ : ℂ) hh hh rfl rfl
    (hheight.trans_le (mul_nonneg (by norm_num) hlog))
  rw [hheight, add_zero, Real.one_rpow, mul_one] at hu
  exact (not_lt_of_ge ((hlower q hq).trans hu)) hgap

end
end RatiosDiagonal

end

theorem Conjectures.Goldbach.RatiosPrimeConductorPointwise : (by
  classical
  exact let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let SS := fun N : ℕ => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let Mq := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1 - b) (1 - a) s t
    ∀ ω : ℝ, 0 < ω → ω ≤ 1 / 2 →
      (∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], Nat.Prime q → ∀ (a b s t : ℂ), a.re = 1 / 2 → b.re = 1 / 2 → s.re = 1 / 2 + η → t.re = 1 / 2 + η →
          max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)) →
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - Mq q a b s t‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B) →
      (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        |(∑ m ∈ Finset.range (N + 1), (ArithmeticFunction.vonMangoldt m : ℝ) * (ArithmeticFunction.vonMangoldt (N - m) : ℝ)) - (N : ℝ) * SS N| ≤ C * (N : ℝ) ^ (1 - ω + ε)) := by
  dsimp only
  intro ω hω _ hRC
  exact (RatiosDiagonal.frozenPrimeRatiosPremise_false ω hω hRC).elim
