import Mathlib
import Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit

open scoped BigOperators

namespace Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction_aux

local instance instFactPrime337 : Fact (Nat.Prime 337) := ⟨by norm_num⟩

/-! ### Section 1: Degree-7 tamely ramified extension E = Q_337(pi_0), pi_0^7 = 337 -/

noncomputable def poly337 : Polynomial (Padic 337) :=
  Polynomial.X ^ 7 - Polynomial.C (337 : Padic 337)

lemma poly337_monic : poly337.Monic := by
  unfold poly337
  exact Polynomial.monic_X_pow_sub_C (337 : Padic 337) (by decide)

lemma poly337_ne_zero : poly337 ≠ 0 := poly337_monic.ne_zero

lemma poly337_natDegree : poly337.natDegree = 7 := by
  unfold poly337
  exact Polynomial.natDegree_X_pow_sub_C (a := (337 : Padic 337))

def TameExt337 : Type := AdjoinRoot poly337

noncomputable instance tame_commRing : CommRing TameExt337 :=
  inferInstanceAs (CommRing (AdjoinRoot poly337))

noncomputable instance tame_algebra : Algebra (Padic 337) TameExt337 :=
  inferInstanceAs (Algebra (Padic 337) (AdjoinRoot poly337))

noncomputable def pb337 : PowerBasis (Padic 337) TameExt337 :=
  AdjoinRoot.powerBasis poly337_ne_zero

lemma pb337_dim : pb337.dim = 7 := by
  change poly337.natDegree = 7
  exact poly337_natDegree

noncomputable def pi0 : TameExt337 := pb337.gen

lemma pi0_pow_seven : pi0 ^ 7 = (337 : TameExt337) := by
  have hroot : Polynomial.aeval pi0 poly337 = 0 := by
    change Polynomial.aeval (AdjoinRoot.root poly337) poly337 = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root poly337
  unfold poly337 at hroot
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hroot
  exact sub_eq_zero.mp hroot

noncomputable def coordEquiv : TameExt337 ≃ₗ[Padic 337] (Fin 7 → Padic 337) :=
  pb337.basis.equivFun.trans (LinearEquiv.funCongrLeft (Padic 337) (Padic 337) (finCongr pb337_dim.symm))

noncomputable def coord (x : TameExt337) (i : Fin 7) : Padic 337 := coordEquiv x i

lemma tame_finrank : Module.finrank (Padic 337) TameExt337 = 7 := by
  rw [coordEquiv.finrank_eq, Module.finrank_fin_fun]

lemma coord_apply_eq (x : TameExt337) (i : Fin 7) :
    coord x i = pb337.basis.repr x (i.cast pb337_dim.symm) := rfl

lemma coord_eq_sum (x : TameExt337) :
    x = ∑ i : Fin 7, algebraMap (Padic 337) TameExt337 (coord x i) * pi0 ^ i.val := by
  conv_lhs => rw [← pb337.basis.sum_repr x]
  refine Finset.sum_bij (fun j _ => j.cast pb337_dim) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i _; exact ⟨i.cast pb337_dim.symm, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rw [Algebra.smul_def, pb337.basis_eq_pow, coord_apply_eq]
    have hcast : (j.cast pb337_dim).cast pb337_dim.symm = j := Fin.ext rfl
    rw [hcast]
    rfl

lemma coord_pi0_pow (m : Fin 7) (i : Fin 7) :
    coord (pi0 ^ m.val) i = if i = m then 1 else 0 := by
  rw [coord_apply_eq]
  have hbm : pi0 ^ m.val = pb337.basis (m.cast pb337_dim.symm) := by
    rw [pb337.basis_eq_pow]; rfl
  rw [hbm, Module.Basis.repr_self]
  by_cases him : i = m
  · subst him; simp
  · rw [Finsupp.single_eq_of_ne]
    · simp [him]
    · intro h
      have hv : i.val = m.val := by simpa using congrArg Fin.val h
      exact him (Fin.ext hv)

lemma coord_sum_basis (f : Fin 7 → Padic 337) (i : Fin 7) :
    coord (∑ j : Fin 7, algebraMap (Padic 337) TameExt337 (f j) * pi0 ^ j.val) i = f i := by
  have hsmul : ∑ j : Fin 7, algebraMap (Padic 337) TameExt337 (f j) * pi0 ^ j.val =
      ∑ j : Fin 7, f j • pi0 ^ j.val :=
    Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  rw [hsmul]
  change coordEquiv (∑ j : Fin 7, f j • pi0 ^ j.val) i = f i
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · have h1 := coord_pi0_pow i i
    simp only [ite_true] at h1
    change f i * coord (pi0 ^ i.val) i = f i
    rw [h1, mul_one]
  · intro j _ hji
    have h0 := coord_pi0_pow j i
    have hij : i ≠ j := fun h => hji h.symm
    simp only [hij, ite_false] at h0
    change f j * coord (pi0 ^ j.val) i = 0
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coord_algebraMap (c : Padic 337) (i : Fin 7) :
    coord (algebraMap (Padic 337) TameExt337 c) i = if i.val = 0 then c else 0 := by
  have h1 : algebraMap (Padic 337) TameExt337 c =
      ∑ j : Fin 7, algebraMap (Padic 337) TameExt337 (if j.val = 0 then c else 0) * pi0 ^ j.val := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
    · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  exact coord_sum_basis _ i

noncomputable def w337 (i : Fin 7) : ℝ := (337 : ℝ) ^ (-(i.val : ℝ) / 7)

lemma w337_pos (i : Fin 7) : 0 < w337 i := Real.rpow_pos_of_pos (by norm_num) _

lemma w337_le_one (i : Fin 7) : w337 i ≤ 1 := by
  unfold w337
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    linarith)

lemma w337_ge_min (i : Fin 7) : (337 : ℝ) ^ (-(6 : ℝ) / 7) ≤ w337 i := by
  unfold w337
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have : (i.val : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith)

noncomputable def tameNorm (x : TameExt337) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 7 => ‖coord x i‖ * w337 i)

lemma tameNorm_nonneg (x : TameExt337) : 0 ≤ tameNorm x := by
  unfold tameNorm
  exact le_trans (mul_nonneg (norm_nonneg _) (w337_pos _).le)
    (Finset.le_sup' (fun i : Fin 7 => ‖coord x i‖ * w337 i) (Finset.mem_univ ⟨0, by omega⟩))

lemma le_tameNorm (x : TameExt337) (i : Fin 7) : ‖coord x i‖ * w337 i ≤ tameNorm x :=
  Finset.le_sup' (fun j : Fin 7 => ‖coord x j‖ * w337 j) (Finset.mem_univ i)

lemma tameNorm_le_iff {x : TameExt337} {r : ℝ} :
    tameNorm x ≤ r ↔ ∀ i : Fin 7, ‖coord x i‖ * w337 i ≤ r := by
  unfold tameNorm
  simp [Finset.sup'_le_iff]

lemma tameNorm_zero : tameNorm 0 = 0 := by
  apply le_antisymm _ (tameNorm_nonneg 0)
  rw [tameNorm_le_iff]
  intro i
  have : coord 0 i = 0 := by simp [coord]
  rw [this, norm_zero, zero_mul]

lemma tameNorm_eq_zero_iff (x : TameExt337) : tameNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : ∀ i : Fin 7, coord x i = 0 := by
      intro i
      have hle : ‖coord x i‖ * w337 i ≤ 0 := by rw [← h]; exact le_tameNorm x i
      have hnonneg : 0 ≤ ‖coord x i‖ := norm_nonneg _
      have hpos : 0 < w337 i := w337_pos i
      have hnorm0 : ‖coord x i‖ = 0 := by nlinarith
      exact norm_eq_zero.mp hnorm0
    rw [coord_eq_sum x]
    simp [h0]
  · intro h; subst h; exact tameNorm_zero

lemma tameNorm_neg (x : TameExt337) : tameNorm (-x) = tameNorm x := by
  unfold tameNorm
  congr 1
  ext i
  have : coord (-x) i = -coord x i := by simp [coord]
  rw [this, norm_neg]

lemma tameNorm_add_le_max (x y : TameExt337) :
    tameNorm (x + y) ≤ max (tameNorm x) (tameNorm y) := by
  rw [tameNorm_le_iff]
  intro i
  have hadd : coord (x + y) i = coord x i + coord y i := by simp [coord]
  rw [hadd]
  have hu : ‖coord x i + coord y i‖ ≤ max ‖coord x i‖ ‖coord y i‖ :=
    IsUltrametricDist.norm_add_le_max _ _
  calc ‖coord x i + coord y i‖ * w337 i
      ≤ max ‖coord x i‖ ‖coord y i‖ * w337 i :=
        mul_le_mul_of_nonneg_right hu (w337_pos i).le
    _ = max (‖coord x i‖ * w337 i) (‖coord y i‖ * w337 i) :=
        max_mul_of_nonneg _ _ (w337_pos i).le
    _ ≤ max (tameNorm x) (tameNorm y) := max_le_max (le_tameNorm x i) (le_tameNorm y i)

lemma padic_weighted_norm_inj {a b : Padic 337} {i j : Fin 7} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : ‖a‖ * w337 i = ‖b‖ * w337 j) : i = j := by
  have ha_norm : ‖a‖ = (337 : ℝ) ^ (-(a.valuation : ℝ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation ha, ← Real.rpow_intCast]; norm_cast
  have hb_norm : ‖b‖ = (337 : ℝ) ^ (-(b.valuation : ℝ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hb, ← Real.rpow_intCast]; norm_cast
  rw [ha_norm, hb_norm, w337, w337, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)] at heq
  have hexp : -(a.valuation : ℝ) + -(i.val : ℝ) / 7 = -(b.valuation : ℝ) + -(j.val : ℝ) / 7 :=
    (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 337) (by norm_num : (337 : ℝ) ≠ 1)).mp heq
  have hmul7 : (7 : ℝ) * (a.valuation : ℝ) + (i.val : ℝ) = (7 : ℝ) * (b.valuation : ℝ) + (j.val : ℝ) := by
    linarith
  have hint : 7 * a.valuation + (i.val : ℤ) = 7 * b.valuation + (j.val : ℤ) := by
    exact_mod_cast hmul7
  exact Fin.ext (by omega)

lemma norm_337_padic : ‖(337 : Padic 337)‖ = (337 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 337))

lemma ultra_norm_sub_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma ultra_norm_add_eq_left {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le le_rfl h.le)
  · have h1 : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
      have ha : a = (a + b) + (-b) := by abel
      conv_lhs => rw [ha]
      simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · linarith

lemma ultra_norm_sum_lt {ι K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (S : Finset ι) (f : ι → K) {r : ℝ} (hr : 0 < r) (hf : ∀ i ∈ S, ‖f i‖ < r) :
    ‖∑ i ∈ S, f i‖ < r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
    exact max_lt (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma tameNorm_mul (x y : TameExt337) : tameNorm (x * y) = tameNorm x * tameNorm y := by
  by_cases hx : x = 0
  · subst hx; simp [tameNorm_zero]
  by_cases hy : y = 0
  · subst hy; simp [tameNorm_zero]
  have hx_pos : 0 < tameNorm x := lt_of_le_of_ne (tameNorm_nonneg x) (Ne.symm (mt (tameNorm_eq_zero_iff x).mp hx))
  have hy_pos : 0 < tameNorm y := lt_of_le_of_ne (tameNorm_nonneg y) (Ne.symm (mt (tameNorm_eq_zero_iff y).mp hy))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 7 => ‖coord x i‖ * w337 i)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin 7 => ‖coord y j‖ * w337 j)
  have hi₀_eq : ‖coord x i₀‖ * w337 i₀ = tameNorm x := hi₀.symm
  have hj₀_eq : ‖coord y j₀‖ * w337 j₀ = tameNorm y := hj₀.symm
  have hxi₀_ne : coord x i₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hi₀_eq; linarith
  have hyj₀_ne : coord y j₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hj₀_eq; linarith
  have hxi_lt : ∀ i : Fin 7, i ≠ i₀ → ‖coord x i‖ * w337 i < tameNorm x := by
    intro i hi
    refine lt_of_le_of_ne (le_tameNorm x i) fun heq => ?_
    by_cases h0 : coord x i = 0
    · rw [h0, norm_zero, zero_mul] at heq; linarith
    · exact hi (padic_weighted_norm_inj h0 hxi₀_ne (heq.trans hi₀_eq.symm))
  have hyj_lt : ∀ j : Fin 7, j ≠ j₀ → ‖coord y j‖ * w337 j < tameNorm y := by
    intro j hj
    refine lt_of_le_of_ne (le_tameNorm y j) fun heq => ?_
    by_cases h0 : coord y j = 0
    · rw [h0, norm_zero, zero_mul] at heq; linarith
    · exact hj (padic_weighted_norm_inj h0 hyj₀_ne (heq.trans hj₀_eq.symm))
  -- Expand x * y into Fin 7 coordinates without modulo operator
  let prodTerm : Fin 7 → Fin 7 → Padic 337 := fun i j =>
    if i.val + j.val < 7 then coord x i * coord y j else (337 : Padic 337) * coord x i * coord y j
  let prodIdx : Fin 7 → Fin 7 → Fin 7 := fun i j =>
    if h : i.val + j.val < 7 then ⟨i.val + j.val, h⟩
    else ⟨i.val + j.val - 7, by have := i.isLt; have := j.isLt; omega⟩
  have hxy_expand : x * y = ∑ k : Fin 7,
      algebraMap (Padic 337) TameExt337
        (∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 7 × Fin 7 => prodIdx ij.1 ij.2 = k),
          prodTerm ij.1 ij.2) * pi0 ^ k.val := by
    conv_lhs => rw [coord_eq_sum x, coord_eq_sum y]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hpart : ∀ ij : Fin 7 × Fin 7,
        (algebraMap (Padic 337) TameExt337 (coord x ij.1) * pi0 ^ ij.1.val) *
          (algebraMap (Padic 337) TameExt337 (coord y ij.2) * pi0 ^ ij.2.val) =
        algebraMap (Padic 337) TameExt337 (prodTerm ij.1 ij.2) * pi0 ^ (prodIdx ij.1 ij.2).val := by
      intro ⟨i, j⟩
      dsimp only [prodTerm, prodIdx]
      have hpow : pi0 ^ i.val * pi0 ^ j.val = pi0 ^ (i.val + j.val) := (pow_add pi0 _ _).symm
      by_cases hlt : i.val + j.val < 7
      · simp only [hlt, dite_true, ite_true, map_mul]
        calc algebraMap (Padic 337) TameExt337 (coord x i) * pi0 ^ i.val *
              (algebraMap (Padic 337) TameExt337 (coord y j) * pi0 ^ j.val)
            = algebraMap (Padic 337) TameExt337 (coord x i) *
              algebraMap (Padic 337) TameExt337 (coord y j) * (pi0 ^ i.val * pi0 ^ j.val) := by ring
          _ = _ := by rw [hpow]
      · simp only [hlt, dite_false, ite_false]
        have hsub : i.val + j.val = 7 + (i.val + j.val - 7) := by omega
        have hpow2 : pi0 ^ (i.val + j.val) = (337 : TameExt337) * pi0 ^ (i.val + j.val - 7) := by
          conv_lhs => rw [hsub]
          rw [pow_add, pi0_pow_seven]
        simp only [map_mul, map_ofNat]
        calc algebraMap (Padic 337) TameExt337 (coord x i) * pi0 ^ i.val *
              (algebraMap (Padic 337) TameExt337 (coord y j) * pi0 ^ j.val)
            = algebraMap (Padic 337) TameExt337 (coord x i) *
              algebraMap (Padic 337) TameExt337 (coord y j) * (pi0 ^ i.val * pi0 ^ j.val) := by ring
          _ = _ := by rw [hpow, hpow2]; ring
    simp_rw [hpart]
    have hgroup := Finset.sum_fiberwise_of_maps_to (s := Finset.univ ×ˢ Finset.univ)
      (t := Finset.univ) (g := fun ij : Fin 7 × Fin 7 => prodIdx ij.1 ij.2)
      (fun _ _ => Finset.mem_univ _)
      (f := fun ij : Fin 7 × Fin 7 => algebraMap (Padic 337) TameExt337 (prodTerm ij.1 ij.2) * pi0 ^ (prodIdx ij.1 ij.2).val)
    rw [← hgroup]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [(Finset.mem_filter.mp hij).2]
  have hcoord_xy : ∀ k : Fin 7, coord (x * y) k =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 7 × Fin 7 => prodIdx ij.1 ij.2 = k),
        prodTerm ij.1 ij.2 := by
    intro k
    rw [hxy_expand]
    exact coord_sum_basis _ k
  have hterm_norm : ∀ i j : Fin 7,
      ‖prodTerm i j‖ * w337 (prodIdx i j) = (‖coord x i‖ * w337 i) * (‖coord y j‖ * w337 j) := by
    intro i j
    dsimp only [prodTerm, prodIdx, w337]
    by_cases hlt : i.val + j.val < 7
    · simp only [hlt, dite_true, ite_true, norm_mul]
      have hexp : -((i.val + j.val : ℕ) : ℝ) / 7 = -(i.val : ℝ) / 7 + -(j.val : ℝ) / 7 := by
        push_cast; ring
      rw [hexp, Real.rpow_add (by norm_num)]
      ring
    · simp only [hlt, dite_false, ite_false, norm_mul, norm_337_padic]
      have hcast : ((i.val + j.val - 7 : ℕ) : ℝ) = (i.val : ℝ) + (j.val : ℝ) - 7 := by
        rw [Nat.cast_sub (by omega : 7 ≤ i.val + j.val)]
        push_cast; ring
      rw [hcast]
      have hinv : (337 : ℝ)⁻¹ = (337 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
      have hexp : (-1 : ℝ) + -((i.val : ℝ) + (j.val : ℝ) - 7) / 7 = -(i.val : ℝ) / 7 + -(j.val : ℝ) / 7 := by
        ring
      calc (337 : ℝ)⁻¹ * ‖coord x i‖ * ‖coord y j‖ *
            (337 : ℝ) ^ (-((i.val : ℝ) + (j.val : ℝ) - 7) / 7)
          = ‖coord x i‖ * ‖coord y j‖ *
            ((337 : ℝ) ^ (-1 : ℝ) * (337 : ℝ) ^ (-((i.val : ℝ) + (j.val : ℝ) - 7) / 7)) := by
            rw [hinv]; ring
        _ = ‖coord x i‖ * ‖coord y j‖ *
            ((337 : ℝ) ^ (-(i.val : ℝ) / 7) * (337 : ℝ) ^ (-(j.val : ℝ) / 7)) := by
            rw [← Real.rpow_add (by norm_num), hexp, Real.rpow_add (by norm_num)]
        _ = (‖coord x i‖ * (337 : ℝ) ^ (-(i.val : ℝ) / 7)) *
            (‖coord y j‖ * (337 : ℝ) ^ (-(j.val : ℝ) / 7)) := by ring
  -- Upper bound on every coordinate
  have hupper : tameNorm (x * y) ≤ tameNorm x * tameNorm y := by
    rw [tameNorm_le_iff]
    intro k
    rw [hcoord_xy k]
    set S := (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 7 × Fin 7 => prodIdx ij.1 ij.2 = k)
    have hsum_le : ‖∑ ij ∈ S, prodTerm ij.1 ij.2‖ ≤ tameNorm x * tameNorm y / w337 k := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hx_pos.le hy_pos.le) (w337_pos k).le) ?_
      intro ij hij
      have hidx : prodIdx ij.1 ij.2 = k := (Finset.mem_filter.mp hij).2
      rw [le_div_iff₀ (w337_pos k), ← hidx, hterm_norm]
      exact mul_le_mul (le_tameNorm x ij.1) (le_tameNorm y ij.2) (mul_nonneg (norm_nonneg _) (w337_pos _).le) hx_pos.le
    exact (le_div_iff₀ (w337_pos k)).mp hsum_le
  -- Lower bound on coordinate k₀ = prodIdx i₀ j₀
  set k₀ := prodIdx i₀ j₀
  have hlower : tameNorm x * tameNorm y ≤ tameNorm (x * y) := by
    refine le_trans ?_ (le_tameNorm (x * y) k₀)
    rw [hcoord_xy k₀]
    set S := (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 7 × Fin 7 => prodIdx ij.1 ij.2 = k₀)
    have hmem : (i₀, j₀) ∈ S := by
      simp [S, k₀]
    rw [← Finset.add_sum_erase S (fun ij => prodTerm ij.1 ij.2) hmem]
    have hmain_norm : ‖prodTerm i₀ j₀‖ = tameNorm x * tameNorm y / w337 k₀ := by
      rw [eq_div_iff (w337_pos k₀).ne']
      calc ‖prodTerm i₀ j₀‖ * w337 k₀
          = (‖coord x i₀‖ * w337 i₀) * (‖coord y j₀‖ * w337 j₀) := hterm_norm i₀ j₀
        _ = tameNorm x * tameNorm y := by rw [hi₀_eq, hj₀_eq]
    have hmain_pos : 0 < ‖prodTerm i₀ j₀‖ := by
      rw [hmain_norm]; exact div_pos (mul_pos hx_pos hy_pos) (w337_pos k₀)
    have hrest_lt : ‖∑ ij ∈ S.erase (i₀, j₀), prodTerm ij.1 ij.2‖ < ‖prodTerm i₀ j₀‖ := by
      refine ultra_norm_sum_lt (S.erase (i₀, j₀)) (fun ij => prodTerm ij.1 ij.2) hmain_pos ?_
      intro ij hij_mem
      have hne : ij ≠ (i₀, j₀) := (Finset.mem_erase.mp hij_mem).1
      have hidx : prodIdx ij.1 ij.2 = k₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hij_mem).2).2
      rw [hmain_norm, lt_div_iff₀ (w337_pos k₀), ← hidx, hterm_norm]
      by_cases hi : ij.1 = i₀
      · have hj : ij.2 ≠ j₀ := fun h => hne (Prod.ext hi h)
        rw [hi, hi₀_eq]
        exact mul_lt_mul_of_pos_left (hyj_lt ij.2 hj) hx_pos
      · nlinarith [hxi_lt ij.1 hi, le_tameNorm y ij.2,
          mul_nonneg (norm_nonneg (coord x ij.1)) (w337_pos ij.1).le,
          mul_nonneg (norm_nonneg (coord y ij.2)) (w337_pos ij.2).le]
    have heq_norm : ‖prodTerm i₀ j₀ + ∑ ij ∈ S.erase (i₀, j₀), prodTerm ij.1 ij.2‖ = ‖prodTerm i₀ j₀‖ :=
      ultra_norm_add_eq_left hrest_lt
    rw [heq_norm, hmain_norm, div_mul_cancel₀ _ (w337_pos k₀).ne']
  exact le_antisymm hupper hlower

lemma tameNorm_algebraMap (c : Padic 337) :
    tameNorm (algebraMap (Padic 337) TameExt337 c) = ‖c‖ := by
  apply le_antisymm
  · rw [tameNorm_le_iff]
    intro i
    rw [coord_algebraMap]
    by_cases hi : i.val = 0
    · simp only [hi, ite_true, w337, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, le_refl]
    · simp only [hi, ite_false, norm_zero, zero_mul, norm_nonneg]
  · have h0 := le_tameNorm (algebraMap (Padic 337) TameExt337 c) ⟨0, by omega⟩
    rw [coord_algebraMap] at h0
    simpa [w337] using h0

lemma tameNorm_pi0 : tameNorm pi0 = (337 : ℝ) ^ (-(1 : ℝ) / 7) := by
  apply le_antisymm
  · rw [tameNorm_le_iff]
    intro i
    have hc := coord_pi0_pow ⟨1, by omega⟩ i
    simp only [pow_one] at hc
    rw [hc]
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [w337]
    · simp only [hi, ite_false, norm_zero, zero_mul]
      exact (w337_pos ⟨1, by omega⟩).le
  · have h1 := le_tameNorm pi0 ⟨1, by omega⟩
    have hc := coord_pi0_pow ⟨1, by omega⟩ ⟨1, by omega⟩
    simp only [pow_one, ite_true] at hc
    rw [hc, norm_one, one_mul] at h1
    exact h1

instance tame_nontrivial : Nontrivial TameExt337 := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h01
  have hn1 : tameNorm (1 : TameExt337) = 1 := by
    simpa using tameNorm_algebraMap (1 : Padic 337)
  rw [← h01, tameNorm_zero] at hn1
  norm_num at hn1

instance tame_noZeroDivisors : NoZeroDivisors TameExt337 := by
  refine ⟨fun {a b} hab => ?_⟩
  have hmul := tameNorm_mul a b
  rw [hab, tameNorm_zero] at hmul
  rcases mul_eq_zero.mp hmul.symm with ha | hb
  · exact Or.inl ((tameNorm_eq_zero_iff a).mp ha)
  · exact Or.inr ((tameNorm_eq_zero_iff b).mp hb)

instance tame_isDomain : IsDomain TameExt337 := NoZeroDivisors.to_isDomain TameExt337

instance tame_finite : Module.Finite (Padic 337) TameExt337 :=
  Module.Finite.of_basis pb337.basis

lemma tame_isField : IsField TameExt337 := by
  have : Algebra.IsIntegral (Padic 337) TameExt337 := Algebra.IsIntegral.of_finite (Padic 337) TameExt337
  have hinj : Function.Injective (algebraMap (Padic 337) TameExt337) :=
    (algebraMap (Padic 337) TameExt337).injective
  exact (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField (Padic 337))

noncomputable instance tame_field : Field TameExt337 := by
  classical
  let invFn : TameExt337 → TameExt337 := fun x =>
    if h : x = 0 then 0 else (tame_isField.mul_inv_cancel h).choose
  have hinv_mul : ∀ x : TameExt337, x ≠ 0 → x * invFn x = 1 := fun x hx => by
    simp only [invFn, hx, dite_false]
    exact (tame_isField.mul_inv_cancel hx).choose_spec
  exact
    { tame_commRing with
      inv := invFn
      exists_pair_ne := tame_nontrivial.exists_pair_ne
      mul_inv_cancel := hinv_mul
      inv_zero := by simp [invFn]
      nnqsmul := _
      qsmul := _ }

noncomputable instance tame_normedField : NontriviallyNormedField TameExt337 :=
  { tame_field with
    norm := tameNorm
    dist := fun x y => tameNorm (x - y)
    dist_self := fun x => by simp [tameNorm_zero]
    dist_comm := fun x y => by rw [← neg_sub, tameNorm_neg]
    dist_triangle := fun x y z => by
      have h : x - z = (x - y) + (y - z) := by ring
      rw [h]
      exact (tameNorm_add_le_max _ _).trans (max_le_add_of_nonneg (tameNorm_nonneg _) (tameNorm_nonneg _))
    eq_of_dist_eq_zero := fun h => sub_eq_zero.mp ((tameNorm_eq_zero_iff _).mp h)
    dist_eq := fun x y => by
      have hneg : -x + y = -(x - y) := by ring
      change tameNorm (x - y) = tameNorm (-x + y)
      rw [hneg, tameNorm_neg]
    norm_mul := tameNorm_mul
    non_trivial := by
      refine ⟨algebraMap (Padic 337) TameExt337 (337 : Padic 337)⁻¹, ?_⟩
      rw [tameNorm_algebraMap, norm_inv, norm_337_padic, inv_inv]
      norm_num }

instance tame_ultrametric : IsUltrametricDist TameExt337 := by
  refine ⟨fun x y z => ?_⟩
  change tameNorm (x - z) ≤ max (tameNorm (x - y)) (tameNorm (y - z))
  have h : x - z = (x - y) + (y - z) := by ring
  rw [h]
  exact tameNorm_add_le_max _ _

noncomputable instance tame_normedAlgebra : NormedAlgebra (Padic 337) TameExt337 := by
  refine ⟨fun c x => ?_⟩
  rw [Algebra.smul_def]
  change tameNorm (algebraMap (Padic 337) TameExt337 c * x) ≤ ‖c‖ * tameNorm x
  rw [tameNorm_mul, tameNorm_algebraMap]

instance tame_charZero : CharZero TameExt337 :=
  charZero_of_injective_algebraMap (algebraMap (Padic 337) TameExt337).injective

lemma coordEquiv_norm_le (x : TameExt337) :
    ‖coordEquiv x‖ ≤ (337 : ℝ) ^ ((6 : ℝ) / 7) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg x))]
  intro i
  have h1 : ‖coord x i‖ * w337 i ≤ ‖x‖ := le_tameNorm x i
  have h2 : (337 : ℝ) ^ (-(6 : ℝ) / 7) ≤ w337 i := w337_ge_min i
  have h3 : ‖coord x i‖ * (337 : ℝ) ^ (-(6 : ℝ) / 7) ≤ ‖x‖ :=
    le_trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) h1
  have hmul : (337 : ℝ) ^ ((6 : ℝ) / 7) * (337 : ℝ) ^ (-(6 : ℝ) / 7) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 337) ((6 : ℝ) / 7))
  calc ‖coordEquiv x i‖ = ‖coord x i‖ * ((337 : ℝ) ^ ((6 : ℝ) / 7) * (337 : ℝ) ^ (-(6 : ℝ) / 7)) := by
        rw [hmul, mul_one]; rfl
    _ = (337 : ℝ) ^ ((6 : ℝ) / 7) * (‖coord x i‖ * (337 : ℝ) ^ (-(6 : ℝ) / 7)) := by ring
    _ ≤ (337 : ℝ) ^ ((6 : ℝ) / 7) * ‖x‖ := h4

lemma norm_le_coordEquiv (x : TameExt337) : ‖x‖ ≤ ‖coordEquiv x‖ := by
  change tameNorm x ≤ ‖coordEquiv x‖
  rw [tameNorm_le_iff]
  intro i
  calc ‖coord x i‖ * w337 i ≤ ‖coord x i‖ * 1 := mul_le_mul_of_nonneg_left (w337_le_one i) (norm_nonneg _)
    _ = ‖coordEquiv x i‖ := by rw [mul_one]; rfl
    _ ≤ ‖coordEquiv x‖ := norm_le_pi_norm (coordEquiv x) i

instance tame_complete : CompleteSpace TameExt337 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (fun n => coordEquiv (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hCpos : (0 : ℝ) < (337 : ℝ) ^ ((6 : ℝ) / 7) := Real.rpow_pos_of_pos (by norm_num) _
    obtain ⟨N, hN⟩ := hu (ε / (337 : ℝ) ^ ((6 : ℝ) / 7)) (div_pos hε hCpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc ‖coordEquiv (u m - u n)‖
        ≤ (337 : ℝ) ^ ((6 : ℝ) / 7) * ‖u m - u n‖ := coordEquiv_norm_le _
      _ < (337 : ℝ) ^ ((6 : ℝ) / 7) * (ε / (337 : ℝ) ^ ((6 : ℝ) / 7)) := by
          exact mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨coordEquiv.symm v, ?_⟩
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  calc ‖u n - coordEquiv.symm v‖
      ≤ ‖coordEquiv (u n - coordEquiv.symm v)‖ := norm_le_coordEquiv _
    _ = ‖coordEquiv (u n) - v‖ := by rw [map_sub, LinearEquiv.apply_symm_apply]
    _ < ε := by simpa [dist_eq_norm] using hN n hn

lemma tame_residue_field (x : TameExt337) (hx : ‖x‖ ≤ 1) :
    ∃ a : PadicInt 337, ‖x - algebraMap (Padic 337) TameExt337 (a : Padic 337)‖ ≤ ‖pi0‖ := by
  have h0 : ‖coord x ⟨0, by omega⟩‖ ≤ 1 := by
    have := le_tameNorm x ⟨0, by omega⟩
    have hw : w337 ⟨0, by omega⟩ = 1 := by simp [w337]
    rw [hw, mul_one] at this
    exact this.trans hx
  refine ⟨⟨coord x ⟨0, by omega⟩, h0⟩, ?_⟩
  change tameNorm (x - algebraMap (Padic 337) TameExt337 (coord x ⟨0, by omega⟩)) ≤ tameNorm pi0
  rw [tameNorm_pi0, tameNorm_le_iff]
  intro i
  have hsub : coord (x - algebraMap (Padic 337) TameExt337 (coord x ⟨0, by omega⟩)) i =
      coord x i - if i.val = 0 then coord x ⟨0, by omega⟩ else 0 := by
    have h1 : coord (x - algebraMap (Padic 337) TameExt337 (coord x ⟨0, by omega⟩)) i =
        coord x i - coord (algebraMap (Padic 337) TameExt337 (coord x ⟨0, by omega⟩)) i := by
      simp [coord]
    rw [h1, coord_algebraMap]
  rw [hsub]
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi']
    simp only [ite_true, sub_self, norm_zero, zero_mul]
    exact (w337_pos ⟨1, by omega⟩).le
  · simp only [hi, ite_false, sub_zero]
    by_cases hci : coord x i = 0
    · rw [hci, norm_zero, zero_mul]
      exact (w337_pos ⟨1, by omega⟩).le
    · have hle1 : ‖coord x i‖ * w337 i ≤ 1 := (le_tameNorm x i).trans hx
      have hnorm : ‖coord x i‖ = (337 : ℝ) ^ (-(coord x i).valuation : ℝ) := by
        rw [Padic.norm_eq_zpow_neg_valuation hci, ← Real.rpow_intCast]; norm_cast
      rw [hnorm, w337, ← Real.rpow_add (by norm_num)] at hle1
      have hexp : -(coord x i).valuation + -(i.val : ℝ) / 7 ≤ 0 := by
        by_contra hgt
        have hgt' : 0 < -(coord x i).valuation + -(i.val : ℝ) / 7 := not_le.mp hgt
        have hgt1 : (1 : ℝ) < (337 : ℝ) ^ (-(coord x i).valuation + -(i.val : ℝ) / 7) :=
          Real.one_lt_rpow (by norm_num) hgt'
        linarith
      have hval_nonneg : (0 : ℤ) ≤ (coord x i).valuation := by
        have hi7 : i.val < 7 := i.isLt
        have hi_lt1 : (i.val : ℝ) / 7 < 1 := by
          have : (i.val : ℝ) < 7 := by exact_mod_cast hi7
          linarith
        have hv_gt : (-1 : ℝ) < ((coord x i).valuation : ℝ) := by linarith
        have hv_gt_int : (-1 : ℤ) < (coord x i).valuation := by exact_mod_cast hv_gt
        omega
      have hnorm_le1 : ‖coord x i‖ ≤ 1 := by
        rw [hnorm]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have : (0 : ℝ) ≤ ((coord x i).valuation : ℝ) := by exact_mod_cast hval_nonneg
          linarith)
      have hw_le : w337 i ≤ (337 : ℝ) ^ (-(1 : ℝ) / 7) := by
        unfold w337
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by
            have : 1 ≤ i.val := Nat.pos_of_ne_zero hi
            exact_mod_cast this
          linarith)
      calc ‖coord x i‖ * w337 i ≤ 1 * (337 : ℝ) ^ (-(1 : ℝ) / 7) :=
            mul_le_mul hnorm_le1 hw_le (w337_pos i).le zero_le_one
        _ = (337 : ℝ) ^ (-(1 : ℝ) / 7) := one_mul _

/-! ### Section 2: Primitive 7th root of unity and 14th roots via Hensel's lemma -/

lemma padicInt_norm_natCast_of_not_dvd {n : ℕ} (hnd : ¬ 337 ∣ n) :
    ‖(n : PadicInt 337)‖ = 1 := by
  change ‖(n : Padic 337)‖ = 1
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd)

lemma padicInt_norm_natCast_le_inv_of_dvd {n : ℕ} (hd : 337 ∣ n) :
    ‖(n : PadicInt 337)‖ ≤ (337 : ℝ)⁻¹ := by
  rcases hd with ⟨k, rfl⟩
  rw [Nat.cast_mul, norm_mul]
  have hp : ‖((337 : ℕ) : PadicInt 337)‖ = (337 : ℝ)⁻¹ := by
    exact PadicInt.norm_p
  rw [hp]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

lemma exists_prim_root_7_padicInt : ∃ z : PadicInt 337, IsPrimitiveRoot z 7 := by
  let F : Polynomial (PadicInt 337) := Polynomial.X ^ 7 - 1
  have hF_eval : Polynomial.aeval (8 : PadicInt 337) F = (8 : PadicInt 337) ^ 7 - 1 := by
    simp [F]
  have hdF : Polynomial.derivative F = Polynomial.C (7 : PadicInt 337) * Polynomial.X ^ 6 := by
    simp [F, Polynomial.derivative_pow]
  have hdF_eval : Polynomial.aeval (8 : PadicInt 337) (Polynomial.derivative F) =
      (7 : PadicInt 337) * (8 : PadicInt 337) ^ 6 := by
    rw [hdF]; simp
  have hnum : ‖Polynomial.aeval (8 : PadicInt 337) F‖ ≤ (337 : ℝ)⁻¹ := by
    rw [hF_eval]
    have hEq : ((8 : PadicInt 337) ^ 7 - 1) = ((2097151 : ℕ) : PadicInt 337) := by norm_num
    rw [hEq]
    exact padicInt_norm_natCast_le_inv_of_dvd (by decide)
  have hden : ‖Polynomial.aeval (8 : PadicInt 337) (Polynomial.derivative F)‖ = 1 := by
    rw [hdF_eval]
    have hEq : (7 : PadicInt 337) * (8 : PadicInt 337) ^ 6 = ((1835008 : ℕ) : PadicInt 337) := by norm_num
    rw [hEq]
    exact padicInt_norm_natCast_of_not_dvd (by decide)
  have hcond : ‖Polynomial.aeval (8 : PadicInt 337) F‖ <
      ‖Polynomial.aeval (8 : PadicInt 337) (Polynomial.derivative F)‖ ^ 2 := by
    rw [hden, one_pow]
    exact lt_of_le_of_lt hnum (by norm_num)
  obtain ⟨z, hz_root, hz_near, _, _⟩ := hensels_lemma hcond
  have hz7 : z ^ 7 = 1 := by
    simp [F] at hz_root
    exact sub_eq_zero.mp hz_root
  have hz_ne1 : z ≠ 1 := by
    intro h1
    subst h1
    rw [hden] at hz_near
    have h7 : (1 : PadicInt 337) - 8 = -((7 : ℕ) : PadicInt 337) := by norm_num
    rw [h7, norm_neg, padicInt_norm_natCast_of_not_dvd (by decide)] at hz_near
    exact lt_irrefl 1 hz_near
  refine ⟨z, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hz7, fun l hl => ?_⟩
  by_contra hndvd
  have hcop : Nat.Coprime l 7 := (Nat.prime_seven.coprime_iff_not_dvd.mpr hndvd).symm
  have hbez := Nat.gcd_eq_gcd_ab l 7
  rw [hcop.gcd_eq_one] at hbez
  -- Use Euclidean / orderOf instead of signed Bezout on PadicInt
  have hord_dvd7 : orderOf z ∣ 7 := orderOf_dvd_of_pow_eq_one hz7
  have hord_dvd_l : orderOf z ∣ l := orderOf_dvd_of_pow_eq_one hl
  rcases Nat.prime_seven.eq_one_or_self_of_dvd _ hord_dvd7 with h1 | h7
  · exact hz_ne1 (orderOf_eq_one_iff.mp h1)
  · rw [h7] at hord_dvd_l
    exact hndvd hord_dvd_l

lemma exists_fourteenth_root_unit (u : PadicInt 337) (hu : ‖u - 1‖ ≤ (337 : ℝ)⁻¹) :
    ∃ alpha : PadicInt 337, IsUnit alpha ∧ alpha ^ 14 = u := by
  let F : Polynomial (PadicInt 337) := Polynomial.X ^ 14 - Polynomial.C u
  have hF_eval : Polynomial.aeval (1 : PadicInt 337) F = 1 - u := by simp [F]
  have hdF : Polynomial.derivative F = Polynomial.C (14 : PadicInt 337) * Polynomial.X ^ 13 := by
    simp [F, Polynomial.derivative_pow]
  have hdF_eval : Polynomial.aeval (1 : PadicInt 337) (Polynomial.derivative F) = (14 : PadicInt 337) := by
    rw [hdF]; simp
  have hden : ‖Polynomial.aeval (1 : PadicInt 337) (Polynomial.derivative F)‖ = 1 := by
    rw [hdF_eval]
    exact padicInt_norm_natCast_of_not_dvd (by decide)
  have hcond : ‖Polynomial.aeval (1 : PadicInt 337) F‖ <
      ‖Polynomial.aeval (1 : PadicInt 337) (Polynomial.derivative F)‖ ^ 2 := by
    rw [hF_eval, hden, one_pow, norm_sub_rev]
    exact lt_of_le_of_lt hu (by norm_num)
  obtain ⟨alpha, hroot, hnear, _, _⟩ := hensels_lemma hcond
  have ha14 : alpha ^ 14 = u := by
    simp [F] at hroot
    exact sub_eq_zero.mp hroot
  have hnorm1 : ‖alpha‖ = 1 := by
    rw [hden] at hnear
    have h1 : alpha = 1 + (alpha - 1) := by ring
    rw [h1]
    have hlt : ‖alpha - 1‖ < ‖(1 : PadicInt 337)‖ := by simpa using hnear
    simpa using ultra_norm_add_eq_left hlt
  have hunit : IsUnit alpha := PadicInt.isUnit_iff.mpr hnorm1
  exact ⟨alpha, hunit, ha14⟩

/-! ### Section 3: Dirichlet prime b, Frey j-invariant, and Tate parameter q -/

def freyJFun (a b : ℕ) : ℚ :=
  256 * ((a : ℚ) ^ 2 + a * b + (b : ℚ) ^ 2) ^ 3 / ((a : ℚ) * b * (a + b)) ^ 2

lemma exists_frey_prime (t : ℕ) :
    let a := 16 * 337 ^ (7 * t + 1)
    ∃ b : ℕ, b.Prime ∧ a ≤ b ∧ b ≡ 1 [MOD 337] ∧ Nat.Coprime a b := by
  dsimp only
  set a := 16 * 337 ^ (7 * t + 1)
  obtain ⟨b, hb_gt, hb_prime, hb_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a (q := 337) (a := 1) (by decide) (by decide)
  have ha_ge : 16 ≤ a := by
    have hpow : 1 ≤ 337 ^ (7 * t + 1) := Nat.one_le_pow _ _ (by decide)
    dsimp only [a]; nlinarith
  have hb_ne2 : b ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 b := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
    hb_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hb_prime).mp hd).symm
  have hcop16 : Nat.Coprime 16 b := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16]
    exact hcop2.pow_left 4
  have hnd337 : ¬ 337 ∣ b := by
    intro hd
    have h0 : b ≡ 0 [MOD 337] := Nat.modEq_zero_iff_dvd.mpr hd
    have h10 : 1 ≡ 0 [MOD 337] := hb_mod.symm.trans h0
    exact (by decide : ¬ 1 ≡ 0 [MOD 337]) h10
  have hcop337 : Nat.Coprime 337 b := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd337
  have hcop_a : Nat.Coprime a b := hcop16.mul_left (hcop337.pow_left _)
  exact ⟨b, hb_prime, le_of_lt hb_gt, hb_mod, hcop_a⟩

lemma padicInt_norm_sub_one_of_modEq_one {n : ℕ} (hn : n ≡ 1 [MOD 337]) :
    ‖(n : PadicInt 337) - 1‖ ≤ (337 : ℝ)⁻¹ := by
  have h1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    exact (by decide : ¬ 0 ≡ 1 [MOD 337]) hn
  have hdvd : 337 ∣ (n - 1) := (Nat.modEq_iff_dvd' h1).mp hn.symm
  have hsub : (n : PadicInt 337) - 1 = ((n - 1 : ℕ) : PadicInt 337) := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hsub]
  exact padicInt_norm_natCast_le_inv_of_dvd hdvd

lemma freyJ_inv_unit (t b : ℕ) (hb1 : b ≡ 1 [MOD 337]) :
    let a := 16 * 337 ^ (7 * t + 1)
    ∃ u₀ : PadicInt 337, ‖u₀ - 1‖ ≤ (337 : ℝ)⁻¹ ∧
      ((freyJFun a b : ℚ) : Padic 337) ≠ 0 ∧
      ((freyJFun a b : ℚ) : Padic 337)⁻¹ = (337 : Padic 337) ^ (14 * t + 2) * (u₀ : Padic 337) := by
  dsimp only
  set a := 16 * 337 ^ (7 * t + 1)
  set numN : ℕ := (a ^ 2 + a * b + b ^ 2) ^ 3
  set denN : ℕ := (b * (a + b)) ^ 2
  have ha_dvd : 337 ∣ a := by
    dsimp only [a]
    exact dvd_mul_of_dvd_right (dvd_pow_self 337 (by omega)) 16
  have ha_mod : a ≡ 0 [MOD 337] := Nat.modEq_zero_iff_dvd.mpr ha_dvd
  have hnum_mod : numN ≡ 1 [MOD 337] := by
    dsimp only [numN]
    have h1 : a ^ 2 + a * b + b ^ 2 ≡ 1 [MOD 337] := by
      have ha2 : a ^ 2 ≡ 0 [MOD 337] := by simpa using ha_mod.pow 2
      have hab : a * b ≡ 0 [MOD 337] := by simpa using ha_mod.mul_right b
      have hb2 : b ^ 2 ≡ 1 [MOD 337] := by simpa using hb1.pow 2
      simpa using (ha2.add hab).add hb2
    simpa using h1.pow 3
  have hden_mod : denN ≡ 1 [MOD 337] := by
    dsimp only [denN]
    have hab : a + b ≡ 1 [MOD 337] := by simpa using ha_mod.add hb1
    have h1 : b * (a + b) ≡ 1 [MOD 337] := by simpa using hb1.mul hab
    simpa using h1.pow 2
  have hnum_sub : ‖(numN : PadicInt 337) - 1‖ ≤ (337 : ℝ)⁻¹ :=
    padicInt_norm_sub_one_of_modEq_one hnum_mod
  have hden_sub : ‖(denN : PadicInt 337) - 1‖ ≤ (337 : ℝ)⁻¹ :=
    padicInt_norm_sub_one_of_modEq_one hden_mod
  have hnum_norm1 : ‖(numN : PadicInt 337)‖ = 1 := by
    have h1 : (numN : PadicInt 337) = 1 + ((numN : PadicInt 337) - 1) := by ring
    rw [h1]
    simpa using ultra_norm_add_eq_left (lt_of_le_of_lt hnum_sub (by norm_num : (337 : ℝ)⁻¹ < ‖(1 : PadicInt 337)‖))
  have hnum_unit : IsUnit (numN : PadicInt 337) := PadicInt.isUnit_iff.mpr hnum_norm1
  rcases hnum_unit with ⟨un, hun⟩
  let u₀ : PadicInt 337 := (denN : PadicInt 337) * (↑un⁻¹ : PadicInt 337)
  have hun_inv_mul : (↑un⁻¹ : PadicInt 337) * (↑un : PadicInt 337) = 1 := by
    simp
  have hu₀_sub : ‖u₀ - 1‖ ≤ (337 : ℝ)⁻¹ := by
    have hmul : (u₀ - 1) * (numN : PadicInt 337) =
        ((denN : PadicInt 337) - 1) - ((numN : PadicInt 337) - 1) := by
      dsimp only [u₀]
      rw [← hun]
      calc ((denN : PadicInt 337) * (↑un⁻¹ : PadicInt 337) - 1) * (↑un : PadicInt 337)
          = (denN : PadicInt 337) * ((↑un⁻¹ : PadicInt 337) * (↑un : PadicInt 337)) - (↑un : PadicInt 337) := by ring
        _ = (denN : PadicInt 337) - (↑un : PadicInt 337) := by rw [hun_inv_mul, mul_one]
        _ = ((denN : PadicInt 337) - 1) - ((↑un : PadicInt 337) - 1) := by ring
    have hnorm := congrArg norm hmul
    rw [norm_mul, hnum_norm1, mul_one] at hnorm
    rw [hnorm]
    exact (ultra_norm_sub_le_max _ _).trans (max_le hden_sub hnum_sub)
  have hJ_eq : freyJFun a b = (numN : ℚ) / ((337 : ℚ) ^ (14 * t + 2) * (denN : ℚ)) := by
    unfold freyJFun
    have ha_sq : (a : ℚ) ^ 2 = 256 * (337 : ℚ) ^ (14 * t + 2) := by
      dsimp only [a]
      push_cast
      rw [mul_pow, ← pow_mul]
      have hexp : (7 * t + 1) * 2 = 14 * t + 2 := by ring
      rw [hexp]
      norm_num
    have hnumQ : (numN : ℚ) = ((a : ℚ) ^ 2 + a * b + (b : ℚ) ^ 2) ^ 3 := by
      dsimp only [numN]; push_cast; rfl
    have hdenQ : (denN : ℚ) = ((b : ℚ) * ((a : ℚ) + b)) ^ 2 := by
      dsimp only [denN]; push_cast; rfl
    have hden_tot : ((a : ℚ) * b * (a + b)) ^ 2 = 256 * ((337 : ℚ) ^ (14 * t + 2) * (denN : ℚ)) := by
      rw [hdenQ]
      calc ((a : ℚ) * b * (a + b)) ^ 2 = (a : ℚ) ^ 2 * ((b : ℚ) * ((a : ℚ) + b)) ^ 2 := by ring
        _ = _ := by rw [ha_sq]; ring
    rw [hnumQ, hden_tot]
    have h256 : (256 : ℚ) ≠ 0 := by norm_num
    field_simp [h256]
  have h337_ne : ((337 : Padic 337) ^ (14 * t + 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnumP_ne : (numN : Padic 337) ≠ 0 := by
    intro h0
    have : ‖(numN : PadicInt 337)‖ = 0 := by change ‖(numN : Padic 337)‖ = 0; rw [h0, norm_zero]
    linarith
  have hdenP_ne : (denN : Padic 337) ≠ 0 := by
    have : denN ≠ 0 := by intro h0; rw [h0] at hden_mod; exact (by decide : ¬ 0 ≡ 1 [MOD 337]) hden_mod
    exact Nat.cast_ne_zero.mpr this
  have hJP : ((freyJFun a b : ℚ) : Padic 337) =
      (numN : Padic 337) / ((337 : Padic 337) ^ (14 * t + 2) * (denN : Padic 337)) := by
    rw [hJ_eq]
    push_cast
    rfl
  refine ⟨u₀, hu₀_sub, ?_, ?_⟩
  · rw [hJP]
    exact div_ne_zero hnumP_ne (mul_ne_zero h337_ne hdenP_ne)
  · rw [hJP, inv_div]
    have hu₀_val : (u₀ : Padic 337) = (denN : Padic 337) / (numN : Padic 337) := by
      have hmul : (u₀ : Padic 337) * (numN : Padic 337) = (denN : Padic 337) := by
        have h1 : u₀ * (numN : PadicInt 337) = (denN : PadicInt 337) := by
          dsimp only [u₀]
          rw [← hun, mul_assoc, hun_inv_mul, mul_one]
        have h2 := congrArg (fun x : PadicInt 337 => (x : Padic 337)) h1
        simpa [PadicInt.coe_mul] using h2
      exact (eq_div_iff hnumP_ne).mpr hmul
    rw [hu₀_val]
    ring

/-! ### Tate series e(q, n) and product u(q, n) on the closed ball ‖q‖ ≤ 337⁻¹ -/

def sigma3 (n : ℕ) : ℕ := (n + 1).divisors.sum (fun d => d ^ 3)

noncomputable def eTerm (q : Padic 337) (n : ℕ) : Padic 337 :=
  (sigma3 n : Padic 337) * q ^ (n + 1)

noncomputable def uTerm (q : Padic 337) (n : ℕ) : Padic 337 :=
  (1 - q ^ (n + 1)) ^ 24

lemma padic_norm_natCast_le_one (n : ℕ) : ‖(n : Padic 337)‖ ≤ 1 := by
  change ‖((n : PadicInt 337) : Padic 337)‖ ≤ 1
  exact PadicInt.norm_le_one _

lemma norm_eTerm_le (q : Padic 337) (n : ℕ) : ‖eTerm q n‖ ≤ ‖q‖ ^ (n + 1) := by
  unfold eTerm
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) (padic_norm_natCast_le_one _)

lemma summable_eTerm {q : Padic 337} (hq : ‖q‖ ≤ (337 : ℝ)⁻¹) : Summable (eTerm q) := by
  have hgeom : Summable (fun n : ℕ => ((337 : ℝ)⁻¹) ^ (n + 1)) := by
    have h0 : Summable (fun n : ℕ => ((337 : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    exact (h0.mul_left ((337 : ℝ)⁻¹)).congr fun n => by rw [pow_succ']
  refine Summable.of_norm_bounded hgeom fun n => ?_
  exact (norm_eTerm_le q n).trans (pow_le_pow_left₀ (norm_nonneg q) hq (n + 1))

lemma ultra_norm_tsum_le {K : Type*} [NormedAddCommGroup K] [IsUltrametricDist K]
    {f : ℕ → K} {r : ℝ} (hr : 0 ≤ r) (hs : Summable f) (hf : ∀ n, ‖f n‖ ≤ r) :
    ‖∑' n, f n‖ ≤ r := by
  have htend : Filter.Tendsto (fun s : Finset ℕ => ‖∑ n ∈ s, f n‖) Filter.atTop (nhds ‖∑' n, f n‖) :=
    hs.hasSum.norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun n _ => hf n)

lemma norm_tsum_eTerm_le {q : Padic 337} (hq : ‖q‖ ≤ (337 : ℝ)⁻¹) :
    ‖∑' n, eTerm q n‖ ≤ ‖q‖ := by
  refine ultra_norm_tsum_le (norm_nonneg q) (summable_eTerm hq) fun n => ?_
  refine (norm_eTerm_le q n).trans ?_
  have hq1 : ‖q‖ ≤ 1 := hq.trans (by norm_num)
  rw [pow_succ']
  exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq1)

lemma ultra_pow_sub_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg a) ha)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans ih

lemma norm_tsum_eTerm_sub_le {q₁ q₂ : Padic 337}
    (hq₁ : ‖q₁‖ ≤ (337 : ℝ)⁻¹) (hq₂ : ‖q₂‖ ≤ (337 : ℝ)⁻¹) :
    ‖(∑' n, eTerm q₁ n) - (∑' n, eTerm q₂ n)‖ ≤ ‖q₁ - q₂‖ := by
  rw [← (summable_eTerm hq₁).tsum_sub (summable_eTerm hq₂)]
  refine ultra_norm_tsum_le (norm_nonneg _) ((summable_eTerm hq₁).sub (summable_eTerm hq₂)) fun n => ?_
  unfold eTerm
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (padic_norm_natCast_le_one _)).trans
    (ultra_pow_sub_pow_le (hq₁.trans (by norm_num)) (hq₂.trans (by norm_num)) (n + 1))

lemma norm_uTerm_sub_one_le {q : Padic 337} (hq : ‖q‖ ≤ (337 : ℝ)⁻¹) (n : ℕ) :
    ‖uTerm q n - 1‖ ≤ ‖q‖ ^ (n + 1) := by
  unfold uTerm
  have h1 : ‖(1 : Padic 337) - q ^ (n + 1)‖ ≤ 1 := by
    refine (ultra_norm_sub_le_max _ _).trans (max_le (by simp) ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) (hq.trans (by norm_num))
  have h2 := ultra_pow_sub_pow_le h1 (by simp : ‖(1 : Padic 337)‖ ≤ 1) 24
  rw [one_pow] at h2
  have hsub : (1 : Padic 337) - q ^ (n + 1) - 1 = -(q ^ (n + 1)) := by ring
  rw [hsub, norm_neg, norm_pow] at h2
  exact h2

lemma norm_uTerm_eq_one {q : Padic 337} (hq : ‖q‖ ≤ (337 : ℝ)⁻¹) (n : ℕ) :
    ‖uTerm q n‖ = 1 := by
  have hlt : ‖uTerm q n - 1‖ < ‖(1 : Padic 337)‖ := by
    refine lt_of_le_of_lt (norm_uTerm_sub_one_le hq n) ?_
    rw [norm_one]
    have hpow : ‖q‖ ^ (n + 1) ≤ (337 : ℝ)⁻¹ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg q) hq (n + 1)
      have h2 : ((337 : ℝ)⁻¹) ^ (n + 1) ≤ (337 : ℝ)⁻¹ := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      exact h1.trans h2
    linarith
  have heq : uTerm q n = 1 + (uTerm q n - 1) := by ring
  rw [heq]
  simpa using ultra_norm_add_eq_left hlt

lemma ultra_finset_prod_sub_one_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Finset ℕ) (g : ℕ → K) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hg : ∀ n ∈ s, ‖g n - 1‖ ≤ δ) :
    ‖(∏ n ∈ s, g n) - 1‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ0
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hga : ‖g a - 1‖ ≤ δ := hg a (Finset.mem_insert_self a t)
    have hgt : ‖(∏ n ∈ t, g n) - 1‖ ≤ δ := ih fun n hn => hg n (Finset.mem_insert_of_mem hn)
    have hgn : ‖g a‖ ≤ 1 := by
      have : g a = 1 + (g a - 1) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (hga.trans hδ1))
    have hsplit : g a * (∏ n ∈ t, g n) - 1 = g a * ((∏ n ∈ t, g n) - 1) + (g a - 1) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hga)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hgn).trans hgt

lemma multipliable_uTerm_and_bounds {q : Padic 337} (hq : ‖q‖ ≤ (337 : ℝ)⁻¹) :
    Multipliable (uTerm q) ∧ ‖(∏' n, uTerm q n) - 1‖ ≤ ‖q‖ ∧ ‖∏' n, uTerm q n‖ = 1 := by
  let P : ℕ → Padic 337 := fun N => ∏ n ∈ Finset.range N, uTerm q n
  have hP_norm : ∀ N, ‖P N‖ = 1 := fun N => by
    dsimp only [P]
    rw [norm_prod]
    exact Finset.prod_eq_one fun n _ => norm_uTerm_eq_one hq n
  have hP_step : ∀ N, ‖P (N + 1) - P N‖ ≤ ((337 : ℝ)⁻¹) ^ (N + 1) := fun N => by
    dsimp only [P]
    rw [Finset.prod_range_succ, show (∏ x ∈ Finset.range N, uTerm q x) * uTerm q N -
        ∏ x ∈ Finset.range N, uTerm q x = (∏ x ∈ Finset.range N, uTerm q x) * (uTerm q N - 1) by ring,
      norm_mul, hP_norm N, one_mul]
    exact (norm_uTerm_sub_one_le hq N).trans (pow_le_pow_left₀ (norm_nonneg q) hq (N + 1))
  have hP_cauchy : CauchySeq P := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun N : ℕ => ((337 : ℝ)⁻¹) ^ (N + 1)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (337 : ℝ)⁻¹) (by norm_num)
      exact h0.comp (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    have hN' : ((337 : ℝ)⁻¹) ^ (N + 1) < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdiff : ∀ k, N ≤ k → ‖P k - P N‖ ≤ ((337 : ℝ)⁻¹) ^ (N + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsp : P (k + 1) - P N = (P (k + 1) - P k) + (P k - P N) := by ring
        rw [hsp]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        refine (hP_step k).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    rw [dist_eq_norm]
    have hmn : P m - P n = (P m - P N) - (P n - P N) := by ring
    rw [hmn]
    exact (ultra_norm_sub_le_max _ _).trans_lt (max_lt ((hdiff m hm).trans_lt hN') ((hdiff n hn).trans_lt hN'))
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hP_cauchy
  have hHasProd : HasProd (uTerm q) U := by
    change Filter.Tendsto (fun s : Finset ℕ => ∏ n ∈ s, uTerm q n) Filter.atTop (nhds U)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Filter.Tendsto (fun N : ℕ => ((337 : ℝ)⁻¹) ^ (N + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (337 : ℝ)⁻¹) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hU) ε hε
    let N := max N₁ N₂
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have hN1_lt : ((337 : ℝ)⁻¹) ^ (N + 1) < ε := by
      have h := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hN2_lt : ‖P N - U‖ < ε := by
      simpa [dist_eq_norm] using hN₂ N (le_max_right _ _)
    have hsplit_s : (∏ n ∈ s, uTerm q n) = P N * ∏ n ∈ s \ Finset.range N, uTerm q n := by
      dsimp only [P]
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
    have htail : ‖(∏ n ∈ s \ Finset.range N, uTerm q n) - 1‖ ≤ ((337 : ℝ)⁻¹) ^ (N + 1) := by
      refine ultra_finset_prod_sub_one_le (s \ Finset.range N) (uTerm q) (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num)) fun n hn => ?_
      have hge : N ≤ n := by
        have hnot : n ∉ Finset.range N := (Finset.mem_sdiff.mp hn).2
        rw [Finset.mem_range] at hnot
        omega
      refine (norm_uTerm_sub_one_le hq n).trans ?_
      exact (pow_le_pow_left₀ (norm_nonneg q) hq (n + 1)).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    have hclose : ‖(∏ n ∈ s, uTerm q n) - P N‖ ≤ ((337 : ℝ)⁻¹) ^ (N + 1) := by
      rw [hsplit_s, show P N * (∏ n ∈ s \ Finset.range N, uTerm q n) - P N =
          P N * ((∏ n ∈ s \ Finset.range N, uTerm q n) - 1) by ring, norm_mul, hP_norm N, one_mul]
      exact htail
    rw [dist_eq_norm, show (∏ n ∈ s, uTerm q n) - U = ((∏ n ∈ s, uTerm q n) - P N) + (P N - U) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hclose.trans_lt hN1_lt) hN2_lt)
  have hmult : Multipliable (uTerm q) := ⟨U, hHasProd⟩
  have htprod : (∏' n, uTerm q n) = U := hHasProd.tprod_eq
  have hU_sub : ‖U - 1‖ ≤ ‖q‖ := by
    have hP_sub : ∀ N, ‖P N - 1‖ ≤ ‖q‖ := fun N => by
      refine ultra_finset_prod_sub_one_le (Finset.range N) (uTerm q) (norm_nonneg q)
        (hq.trans (by norm_num)) fun n _ => ?_
      refine (norm_uTerm_sub_one_le hq n).trans ?_
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) (hq.trans (by norm_num)))
    have ht : Filter.Tendsto (fun N => ‖P N - 1‖) Filter.atTop (nhds ‖U - 1‖) :=
      (hU.sub tendsto_const_nhds).norm
    exact le_of_tendsto ht (Filter.Eventually.of_forall hP_sub)
  have hU_norm : ‖U‖ = 1 := by
    have hlt : ‖U - 1‖ < ‖(1 : Padic 337)‖ := lt_of_le_of_lt (hU_sub.trans hq) (by norm_num)
    have heq : U = 1 + (U - 1) := by ring
    rw [heq]
    simpa using ultra_norm_add_eq_left hlt
  rw [htprod]
  exact ⟨hmult, hU_sub, hU_norm⟩

lemma norm_tprod_uTerm_sub_le {q₁ q₂ : Padic 337}
    (hq₁ : ‖q₁‖ ≤ (337 : ℝ)⁻¹) (hq₂ : ‖q₂‖ ≤ (337 : ℝ)⁻¹) :
    ‖(∏' n, uTerm q₁ n) - (∏' n, uTerm q₂ n)‖ ≤ ‖q₁ - q₂‖ := by
  have h1 := (multipliable_uTerm_and_bounds hq₁).1.hasProd
  have h2 := (multipliable_uTerm_and_bounds hq₂).1.hasProd
  have hP1 : Filter.Tendsto (fun N => ∏ n ∈ Finset.range N, uTerm q₁ n) Filter.atTop (nhds (∏' n, uTerm q₁ n)) :=
    h1.comp (Filter.tendsto_finset_range)
  have hP2 : Filter.Tendsto (fun N => ∏ n ∈ Finset.range N, uTerm q₂ n) Filter.atTop (nhds (∏' n, uTerm q₂ n)) :=
    h2.comp (Filter.tendsto_finset_range)
  have hterm_lip : ∀ n, ‖uTerm q₁ n - uTerm q₂ n‖ ≤ ‖q₁ - q₂‖ := fun n => by
    unfold uTerm
    have ha : ‖(1 : Padic 337) - q₁ ^ (n + 1)‖ ≤ 1 := by
      refine (ultra_norm_sub_le_max _ _).trans (max_le (by simp) ?_)
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hq₁.trans (by norm_num))
    have hb : ‖(1 : Padic 337) - q₂ ^ (n + 1)‖ ≤ 1 := by
      refine (ultra_norm_sub_le_max _ _).trans (max_le (by simp) ?_)
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hq₂.trans (by norm_num))
    have hpow := ultra_pow_sub_pow_le ha hb 24
    have hsub : (1 - q₁ ^ (n + 1)) - (1 - q₂ ^ (n + 1)) = -(q₁ ^ (n + 1) - q₂ ^ (n + 1)) := by ring
    rw [hsub, norm_neg] at hpow
    exact hpow.trans (ultra_pow_sub_pow_le (hq₁.trans (by norm_num)) (hq₂.trans (by norm_num)) (n + 1))
  have hN_lip : ∀ N, ‖(∏ n ∈ Finset.range N, uTerm q₁ n) - (∏ n ∈ Finset.range N, uTerm q₂ n)‖ ≤ ‖q₁ - q₂‖ := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      set A₁ := ∏ n ∈ Finset.range k, uTerm q₁ n
      set A₂ := ∏ n ∈ Finset.range k, uTerm q₂ n
      have hsp : A₁ * uTerm q₁ k - A₂ * uTerm q₂ k = (A₁ - A₂) * uTerm q₁ k + A₂ * (uTerm q₁ k - uTerm q₂ k) := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_uTerm_eq_one hq₁ k, mul_one]; exact ih
      · have hA₂ : ‖A₂‖ = 1 := by
          dsimp only [A₂]; rw [norm_prod]
          exact Finset.prod_eq_one fun n _ => norm_uTerm_eq_one hq₂ n
        rw [norm_mul, hA₂, one_mul]; exact hterm_lip k
  exact le_of_tendsto (hP1.sub hP2).norm (Filter.Eventually.of_forall hN_lip)

lemma exists_tate_param (t b : ℕ) (hb1 : b ≡ 1 [MOD 337]) :
    let a := 16 * 337 ^ (7 * t + 1)
    ∃ (q : Padic 337) (uq : PadicInt 337),
      0 < ‖q‖ ∧ ‖q‖ < 1 ∧ Summable (eTerm q) ∧ Multipliable (uTerm q) ∧ (∏' n, uTerm q n) ≠ 0 ∧
      (1 + 240 * ∑' n, eTerm q n) ^ 3 = (freyJFun a b : Padic 337) * q * (∏' n, uTerm q n) ∧
      ‖q‖ = (337 : ℝ)⁻¹ ^ (14 * t + 2) ∧
      ‖uq - 1‖ ≤ (337 : ℝ)⁻¹ ∧
      q = (337 : Padic 337) ^ (14 * t + 2) * (uq : Padic 337) := by
  dsimp only
  set a := 16 * 337 ^ (7 * t + 1)
  obtain ⟨u₀, hu₀_sub, hJ_ne, hJ_inv⟩ := freyJ_inv_unit t b hb1
  set c : Padic 337 := (freyJFun a b : Padic 337)⁻¹
  have hu₀_norm : ‖(u₀ : Padic 337)‖ = 1 := by
    have hlt : ‖(u₀ : Padic 337) - 1‖ < ‖(1 : Padic 337)‖ := by
      have : ‖(u₀ : Padic 337) - 1‖ = ‖u₀ - 1‖ := rfl
      rw [this, norm_one]
      exact lt_of_le_of_lt hu₀_sub (by norm_num)
    have h1 : (u₀ : Padic 337) = 1 + ((u₀ : Padic 337) - 1) := by ring
    rw [h1]
    simpa using ultra_norm_add_eq_left hlt
  have hc_norm : ‖c‖ = (337 : ℝ)⁻¹ ^ (14 * t + 2) := by
    rw [hJ_inv, norm_mul, norm_pow, norm_337_padic, hu₀_norm, mul_one]
  have hc_le : ‖c‖ ≤ (337 : ℝ)⁻¹ := by
    rw [hc_norm, pow_succ']
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  -- Fixed point operator on the closed ball B = closedBall 0 (337⁻¹)
  let B : Set (Padic 337) := Metric.closedBall (0 : Padic 337) (337 : ℝ)⁻¹
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let numF : Padic 337 → Padic 337 := fun q => (1 + 240 * ∑' n, eTerm q n) ^ 3
  let denF : Padic 337 → Padic 337 := fun q => ∏' n, uTerm q n
  have hnumF_sub : ∀ q : Padic 337, ‖q‖ ≤ (337 : ℝ)⁻¹ → ‖numF q - 1‖ ≤ ‖q‖ := fun q hq => by
    dsimp only [numF]
    have hE : ‖240 * ∑' n, eTerm q n‖ ≤ ‖q‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (padic_norm_natCast_le_one 240)).trans (norm_tsum_eTerm_le hq)
    have h1 : ‖1 + 240 * ∑' n, eTerm q n‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (hE.trans (hq.trans (by norm_num))))
    have hpow := ultra_pow_sub_pow_le h1 (by simp : ‖(1 : Padic 337)‖ ≤ 1) 3
    rw [one_pow, show (1 : Padic 337) + 240 * ∑' n, eTerm q n - 1 = 240 * ∑' n, eTerm q n by ring] at hpow
    exact hpow.trans hE
  have hnumF_norm : ∀ q : Padic 337, ‖q‖ ≤ (337 : ℝ)⁻¹ → ‖numF q‖ = 1 := fun q hq => by
    have hlt : ‖numF q - 1‖ < ‖(1 : Padic 337)‖ := lt_of_le_of_lt ((hnumF_sub q hq).trans hq) (by norm_num)
    have heq : numF q = 1 + (numF q - 1) := by ring
    rw [heq]; simpa using ultra_norm_add_eq_left hlt
  have hnumF_lip : ∀ q₁ q₂ : Padic 337, ‖q₁‖ ≤ (337 : ℝ)⁻¹ → ‖q₂‖ ≤ (337 : ℝ)⁻¹ →
      ‖numF q₁ - numF q₂‖ ≤ ‖q₁ - q₂‖ := fun q₁ q₂ hq₁ hq₂ => by
    dsimp only [numF]
    have h1 : ‖1 + 240 * ∑' n, eTerm q₁ n‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (padic_norm_natCast_le_one 240)).trans
        ((norm_tsum_eTerm_le hq₁).trans (hq₁.trans (by norm_num)))
    have h2 : ‖1 + 240 * ∑' n, eTerm q₂ n‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (padic_norm_natCast_le_one 240)).trans
        ((norm_tsum_eTerm_le hq₂).trans (hq₂.trans (by norm_num)))
    have hpow := ultra_pow_sub_pow_le h1 h2 3
    have hsp : (1 + 240 * ∑' n, eTerm q₁ n) - (1 + 240 * ∑' n, eTerm q₂ n) =
        240 * ((∑' n, eTerm q₁ n) - (∑' n, eTerm q₂ n)) := by ring
    rw [hsp, norm_mul] at hpow
    exact hpow.trans ((mul_le_of_le_one_left (norm_nonneg _) (padic_norm_natCast_le_one 240)).trans
      (norm_tsum_eTerm_sub_le hq₁ hq₂))
  have hratio_sub : ∀ q : Padic 337, ‖q‖ ≤ (337 : ℝ)⁻¹ → ‖numF q / denF q - 1‖ ≤ ‖q‖ := fun q hq => by
    have hden_n : ‖denF q‖ = 1 := (multipliable_uTerm_and_bounds hq).2.2
    have hden_ne : denF q ≠ 0 := by intro h0; rw [h0, norm_zero] at hden_n; norm_num at hden_n
    have hsp : numF q / denF q - 1 = ((numF q - 1) - (denF q - 1)) / denF q := by
      field_simp [hden_ne]; ring
    rw [hsp, norm_div, hden_n, div_one]
    exact (ultra_norm_sub_le_max _ _).trans (max_le (hnumF_sub q hq) (multipliable_uTerm_and_bounds hq).2.1)
  have hPhi_mem : ∀ x : B, c * (numF x.val / denF x.val) ∈ B := fun x => by
    have hx : ‖x.val‖ ≤ (337 : ℝ)⁻¹ := mem_closedBall_zero_iff.mp x.property
    have hrat_n : ‖numF x.val / denF x.val‖ = 1 := by
      rw [norm_div, hnumF_norm x.val hx, (multipliable_uTerm_and_bounds hx).2.2, div_one]
    rw [mem_closedBall_zero_iff, norm_mul, hrat_n, mul_one]
    exact hc_le
  let Phi : B → B := fun x => ⟨c * (numF x.val / denF x.val), hPhi_mem x⟩
  let K337 : NNReal := ⟨(337 : ℝ)⁻¹, by positivity⟩
  have hcontr : ContractingWith K337 Phi := by
    refine ⟨show ((337 : ℝ)⁻¹) < 1 by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hx : ‖x.val‖ ≤ (337 : ℝ)⁻¹ := mem_closedBall_zero_iff.mp x.property
    have hy : ‖y.val‖ ≤ (337 : ℝ)⁻¹ := mem_closedBall_zero_iff.mp y.property
    have hdx : ‖denF x.val‖ = 1 := (multipliable_uTerm_and_bounds hx).2.2
    have hdy : ‖denF y.val‖ = 1 := (multipliable_uTerm_and_bounds hy).2.2
    have hdx_ne : denF x.val ≠ 0 := by intro h0; rw [h0, norm_zero] at hdx; norm_num at hdx
    have hdy_ne : denF y.val ≠ 0 := by intro h0; rw [h0, norm_zero] at hdy; norm_num at hdy
    change dist (c * (numF x.val / denF x.val)) (c * (numF y.val / denF y.val)) ≤
      (337 : ℝ)⁻¹ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
    have hsub_rat : numF x.val / denF x.val - numF y.val / denF y.val =
        ((numF x.val - numF y.val) * denF y.val + numF y.val * (denF y.val - denF x.val)) /
          (denF x.val * denF y.val) := by
      field_simp [hdx_ne, hdy_ne]; ring
    rw [hsub_rat, norm_div, norm_mul, hdx, hdy, mul_one, div_one]
    have hnum_le : ‖(numF x.val - numF y.val) * denF y.val + numF y.val * (denF y.val - denF x.val)‖ ≤
        ‖x.val - y.val‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, hdy, mul_one]; exact hnumF_lip x.val y.val hx hy
      · rw [norm_mul, hnumF_norm y.val hy, one_mul, norm_sub_rev]
        exact norm_tprod_uTerm_sub_le hx hy
    exact mul_le_mul hc_le hnum_le (norm_nonneg _) (by positivity)
  let qB : B := hcontr.fixedPoint Phi
  have hfix : Phi qB = qB := hcontr.fixedPoint_isFixedPt
  have hq_eq : c * (numF qB.val / denF qB.val) = qB.val := congrArg Subtype.val hfix
  have hq_le : ‖qB.val‖ ≤ (337 : ℝ)⁻¹ := mem_closedBall_zero_iff.mp qB.property
  have hmult_q := multipliable_uTerm_and_bounds hq_le
  have hden_ne : denF qB.val ≠ 0 := by
    intro h0; have := hmult_q.2.2; rw [show (∏' n, uTerm qB.val n) = denF qB.val from rfl, h0, norm_zero] at this
    norm_num at this
  have hrat_sub : ‖numF qB.val / denF qB.val - 1‖ ≤ (337 : ℝ)⁻¹ :=
    (hratio_sub qB.val hq_le).trans hq_le
  have hrat_le1 : ‖numF qB.val / denF qB.val‖ ≤ 1 := by
    rw [norm_div, hnumF_norm qB.val hq_le, hmult_q.2.2, div_one]
  let ratInt : PadicInt 337 := ⟨numF qB.val / denF qB.val, hrat_le1⟩
  let uq : PadicInt 337 := u₀ * ratInt
  have huq_sub : ‖uq - 1‖ ≤ (337 : ℝ)⁻¹ := by
    have hsp : uq - 1 = u₀ * (ratInt - 1) + (u₀ - 1) := by ring
    rw [hsp]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hu₀_sub)
    rw [norm_mul]
    have h1 : ‖u₀‖ ≤ 1 := PadicInt.norm_le_one u₀
    have h2 : ‖ratInt - 1‖ ≤ (337 : ℝ)⁻¹ := hrat_sub
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  have hq_factor : qB.val = (337 : Padic 337) ^ (14 * t + 2) * (uq : Padic 337) := by
    have hrat_coe : (ratInt : Padic 337) = numF qB.val / denF qB.val := rfl
    have huq_coe : (uq : Padic 337) = (u₀ : Padic 337) * (ratInt : Padic 337) := PadicInt.coe_mul u₀ ratInt
    rw [← hq_eq, huq_coe, hrat_coe, hJ_inv]
    ring
  have hq_norm : ‖qB.val‖ = (337 : ℝ)⁻¹ ^ (14 * t + 2) := by
    rw [← hq_eq, norm_mul, hc_norm, norm_div, hnumF_norm qB.val hq_le, hmult_q.2.2, div_one, mul_one]
  have htate_eq : (1 + 240 * ∑' n, eTerm qB.val n) ^ 3 = (freyJFun a b : Padic 337) * qB.val * (∏' n, uTerm qB.val n) := by
    change numF qB.val = (freyJFun a b : Padic 337) * qB.val * denF qB.val
    have h1 : (freyJFun a b : Padic 337) * qB.val = numF qB.val / denF qB.val := by
      conv_lhs => rw [← hq_eq]
      change (freyJFun a b : Padic 337) * ((freyJFun a b : Padic 337)⁻¹ * (numF qB.val / denF qB.val)) = _
      rw [← mul_assoc, mul_inv_cancel₀ hJ_ne, one_mul]
    rw [h1, div_mul_cancel₀ _ hden_ne]
  refine ⟨qB.val, uq, ?_, ?_, summable_eTerm hq_le, hmult_q.1, hden_ne, htate_eq, hq_norm, huq_sub, hq_factor⟩
  · rw [hq_norm]; positivity
  · exact lt_of_le_of_lt hq_le (by norm_num)

/-! ### Section 4: Closed subalgebra Z_337[r], closed ideal r*Z_337[r], and full orbit sandwich -/

noncomputable def emb337 : PadicInt 337 →+* TameExt337 :=
  (algebraMap (Padic 337) TameExt337).comp (PadicInt.subring 337).subtype

lemma emb337_apply (a : PadicInt 337) :
    emb337 a = algebraMap (Padic 337) TameExt337 (a : Padic 337) := rfl

lemma norm_emb337 (a : PadicInt 337) : ‖emb337 a‖ = ‖a‖ := by
  change tameNorm (algebraMap (Padic 337) TameExt337 (a : Padic 337)) = ‖(a : Padic 337)‖
  exact tameNorm_algebraMap (a : Padic 337)

lemma norm_emb337_le_one (a : PadicInt 337) : ‖emb337 a‖ ≤ 1 := by
  rw [norm_emb337]; exact PadicInt.norm_le_one a

lemma continuous_emb337 : Continuous emb337 := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_emb337]
  simpa [dist_eq_norm] using hy

lemma emb337_inj : Function.Injective emb337 := by
  intro a b h
  have h0 : emb337 (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hn : ‖a - b‖ = 0 := by rw [← norm_emb337, h0, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

lemma prim_root_7_unit_and_add_pow6 {z : PadicInt 337} (hz : IsPrimitiveRoot z 7) :
    IsUnit z ∧ IsUnit (z + z ^ 6) := by
  have hz7 : z ^ 7 = 1 := hz.pow_eq_one
  have hz_norm : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ 7 = 1 := by rw [← norm_pow, hz7, norm_one]
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [pow_le_one₀ h0 (PadicInt.norm_le_one z) (n := 6),
      pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6]
  refine ⟨PadicInt.isUnit_iff.mpr hz_norm, ?_⟩
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _)
  by_contra hlt
  have hlt1 : ‖z + z ^ 6‖ < 1 := not_le.mp hlt
  have hz2 : ‖z ^ 2 + 1‖ < 1 := by
    have heq : z * (z + z ^ 6) = z ^ 2 + 1 := by
      calc z * (z + z ^ 6) = z ^ 2 + z ^ 7 := by ring
        _ = z ^ 2 + 1 := by rw [hz7]
    rw [← heq, norm_mul, hz_norm, one_mul]
    exact hlt1
  have hz4 : ‖z ^ 4 - 1‖ < 1 := by
    have heq : z ^ 4 - 1 = (z ^ 2 - 1) * (z ^ 2 + 1) := by ring
    rw [heq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hz2
  have hz8 : ‖z ^ 8 - 1‖ < 1 := by
    have heq : z ^ 8 - 1 = (z ^ 4 + 1) * (z ^ 4 - 1) := by ring
    rw [heq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hz4
  have hz1 : ‖z - 1‖ < 1 := by
    have heq : z ^ 8 - 1 = z - 1 := by
      calc z ^ 8 - 1 = z ^ 7 * z - 1 := by ring
        _ = z - 1 := by rw [hz7, one_mul]
    rwa [heq] at hz8
  have hz2sub : ‖z ^ 2 - 1‖ < 1 := by
    have heq : z ^ 2 - 1 = (z + 1) * (z - 1) := by ring
    rw [heq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hz1
  have h2lt : ‖(2 : PadicInt 337)‖ < 1 := by
    have heq : (2 : PadicInt 337) = (z ^ 2 + 1) - (z ^ 2 - 1) := by ring
    rw [heq]
    exact (ultra_norm_sub_le_max _ _).trans_lt (max_lt hz2 hz2sub)
  have h2eq : ‖(2 : PadicInt 337)‖ = 1 := by
    simpa using padicInt_norm_natCast_of_not_dvd (n := 2) (by decide)
  linarith

lemma fourteenth_root_eq_unit_mul (z₀ : PadicInt 337) (hz₀ : IsPrimitiveRoot z₀ 7)
    {r y : TameExt337} (hr : r ≠ 0) (hy : y ^ 14 = r ^ 14) :
    ∃ u : PadicInt 337, IsUnit u ∧ y = emb337 u * r := by
  classical
  set w : TameExt337 := y / r
  have hw14 : w ^ 14 = 1 := by
    dsimp only [w]
    rw [div_pow, hy, div_self (pow_ne_zero 14 hr)]
  -- List all 14 distinct roots ± (emb337 z₀)^k of X^14 - 1 in the field TameExt337
  let rootFn : Fin 7 ⊕ Fin 7 → TameExt337 := fun s =>
    match s with
    | Sum.inl k => emb337 (z₀ ^ k.val)
    | Sum.inr k => emb337 (-(z₀ ^ k.val))
  have hrootFn_inj : Function.Injective rootFn := by
    have hpow_inj : ∀ k₁ k₂ : Fin 7, z₀ ^ k₁.val = z₀ ^ k₂.val → k₁ = k₂ := fun k₁ k₂ h =>
      Fin.ext (hz₀.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr k₁.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr k₂.isLt)) h)
    have hneg_ne : ∀ k₁ k₂ : Fin 7, z₀ ^ k₁.val ≠ -(z₀ ^ k₂.val) := by
      intro k₁ k₂ h
      have h7 := congrArg (fun x : PadicInt 337 => x ^ 7) h
      have hl : (z₀ ^ k₁.val) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz₀.pow_eq_one, one_pow]
      have hr7 : (-(z₀ ^ k₂.val)) ^ 7 = -1 := by
        rw [Odd.neg_pow (by decide : Odd 7), ← pow_mul, mul_comm, pow_mul, hz₀.pow_eq_one, one_pow]
      rw [hl, hr7] at h7
      have h2 : (2 : PadicInt 337) = 0 := by
        have : (1 : PadicInt 337) - (-1) = 0 := sub_eq_zero.mpr h7
        linear_combination this
      have hn2 : ‖(2 : PadicInt 337)‖ = 1 := by
        simpa using padicInt_norm_natCast_of_not_dvd (n := 2) (by decide)
      rw [h2, norm_zero] at hn2
      norm_num at hn2
    intro s₁ s₂ h
    cases s₁ with
    | inl k₁ =>
      cases s₂ with
      | inl k₂ => exact congrArg Sum.inl (hpow_inj k₁ k₂ (emb337_inj h))
      | inr k₂ => exact (hneg_ne k₁ k₂ (emb337_inj h)).elim
    | inr k₁ =>
      cases s₂ with
      | inl k₂ => exact (hneg_ne k₂ k₁ (emb337_inj h.symm)).elim
      | inr k₂ => exact congrArg Sum.inr (hpow_inj k₁ k₂ (neg_inj.mp (emb337_inj h)))
  let P14 : Polynomial TameExt337 := Polynomial.X ^ 14 - 1
  have hP14_ne : P14 ≠ 0 := (Polynomial.monic_X_pow_sub_C (1 : TameExt337) (by decide)).ne_zero
  have hP14_deg : P14.natDegree = 14 := Polynomial.natDegree_X_pow_sub_C (a := (1 : TameExt337))
  let S : Finset TameExt337 := Finset.univ.image rootFn
  have hS_card : S.card = 14 := by
    rw [Finset.card_image_of_injective _ hrootFn_inj]
    simp
  have hS_sub : S.val ⊆ P14.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨s, _, rfl⟩
    rw [Polynomial.mem_roots hP14_ne]
    simp only [P14, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    cases s with
    | inl k =>
      dsimp only [rootFn]
      rw [← map_pow, ← pow_mul, show k.val * 14 = 7 * (2 * k.val) by ring, pow_mul, hz₀.pow_eq_one,
        one_pow, map_one, sub_self]
    | inr k =>
      dsimp only [rootFn]
      rw [← map_pow, Even.neg_pow (by decide : Even 14), ← pow_mul,
        show k.val * 14 = 7 * (2 * k.val) by ring, pow_mul, hz₀.pow_eq_one, one_pow, map_one, sub_self]
  have hS_nodup : S.val.Nodup := S.nodup
  have hS_le_roots : S.val ≤ P14.roots := (Multiset.le_iff_subset hS_nodup).mpr hS_sub
  have hcard_le : P14.roots.card ≤ 14 := by
    calc P14.roots.card ≤ P14.natDegree := Polynomial.card_roots' P14
      _ = 14 := hP14_deg
  have hroots_eq : S.val = P14.roots := by
    apply Multiset.eq_of_le_of_card_le hS_le_roots
    rw [Finset.card_val, hS_card]
    exact hcard_le
  have hw_mem : w ∈ S := by
    rw [← Finset.mem_val, hroots_eq, Polynomial.mem_roots hP14_ne]
    simp [P14, hw14]
  rcases Finset.mem_image.mp hw_mem with ⟨s, _, hs_eq⟩
  have hu_z : IsUnit z₀ := (prim_root_7_unit_and_add_pow6 hz₀).1
  cases s with
  | inl k =>
    refine ⟨z₀ ^ k.val, hu_z.pow k.val, ?_⟩
    have : w = emb337 (z₀ ^ k.val) := hs_eq.symm
    dsimp only [w] at this
    exact (div_eq_iff hr).mp this
  | inr k =>
    refine ⟨-(z₀ ^ k.val), (hu_z.pow k.val).neg, ?_⟩
    have : w = emb337 (-(z₀ ^ k.val)) := hs_eq.symm
    dsimp only [w] at this
    exact (div_eq_iff hr).mp this

lemma norm_logTerm_coeff_le_one (n : ℕ) :
    ‖(337 : Padic 337) ^ n / ((n + 1 : ℕ) : Padic 337)‖ ≤ 1 := by
  have hpow_ge : n + 1 ≤ 337 ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have hval_le : multiplicity 337 (n + 1) ≤ n := by
    have hdvd : 337 ^ multiplicity 337 (n + 1) ∣ n + 1 := pow_multiplicity_dvd 337 (n + 1)
    have hle : 337 ^ multiplicity 337 (n + 1) ≤ 337 ^ n := (Nat.le_of_dvd (Nat.succ_pos n) hdvd).trans hpow_ge
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 337)).mp hle
  rw [norm_div, norm_pow, norm_337_padic, div_le_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))]
  have hden2 : ‖((n + 1 : ℕ) : Padic 337)‖ = (337 : ℝ) ^ (-(multiplicity 337 (n + 1) : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), Padic.valuation_natCast]
    rfl
  rw [hden2, show ((337 : ℝ)⁻¹) ^ n = (337 : ℝ) ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow]]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 337) (by omega)

noncomputable def thetaTerm (q x : TameExt337) (n : ℤ) : TameExt337 :=
  q ^ (n * (n + 1) / 2) * x ^ (2 * n + 1)

noncomputable def thetaFn (q x : TameExt337) : TameExt337 :=
  ∑' n : ℤ, thetaTerm q x n

noncomputable def logTermFn (x : TameExt337) (n : ℕ) : TameExt337 :=
  (-1 : TameExt337) ^ n * (337 * x) ^ (n + 1) / ((n + 1 : ℕ) : TameExt337)

noncomputable def tauFn (x : TameExt337) : TameExt337 :=
  (∑' n : ℕ, logTermFn x n) / 337

lemma tsum_mem_closed_addSubgroup {ι : Type*} {G : AddSubgroup TameExt337}
    (hG : IsClosed (G : Set TameExt337)) {f : ι → TameExt337} (hf : Summable f)
    (hmem : ∀ i, f i ∈ G) : (∑' i, f i) ∈ G := by
  have htend : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) Filter.atTop (nhds (∑' i, f i)) :=
    hf.hasSum
  exact hG.mem_of_tendsto htend (Filter.Eventually.of_forall fun s =>
    AddSubgroup.sum_mem G fun i _ => hmem i)

lemma full_orbit_bounds_at_t (z₀ : PadicInt 337) (hz₀ : IsPrimitiveRoot z₀ 7)
    (t : ℕ) (alpha : PadicInt 337) (hα : IsUnit alpha)
    (q : Padic 337) (hq_factor : q = (337 : Padic 337) ^ (14 * t + 2) * ((alpha ^ 14 : PadicInt 337) : Padic 337)) :
    let Q := algebraMap (Padic 337) TameExt337 q
    let r : TameExt337 := (337 : TameExt337) ^ t * emb337 alpha * pi0
    ∃ hr : 0 < ‖r‖,
      r ^ 14 = Q ∧
      let W := (IsUltrametricDist.closedBall_openAddSubgroup TameExt337 hr).toAddSubgroup
      let ratio := fun (y z : TameExt337) (i j : ℕ) => thetaFn Q (y ^ i * z) / thetaFn Q (y ^ j * z)
      let values : Set TameExt337 := {x |
        (∃ y : TameExt337, y ^ 14 = Q ∧ x = tauFn y) ∨
        ∃ (y : TameExt337) (z : PadicInt 337) (i j : ℕ), y ^ 14 = Q ∧
          IsPrimitiveRoot z 7 ∧ i < j ∧ j ≤ 3 ∧ x = tauFn (ratio y (emb337 z) i j)}
      let C := (AddSubgroup.closure {x : TameExt337 |
        ∃ (s : PadicInt 337) (v : TameExt337), v ∈ values ∧ x = emb337 s * v}).topologicalClosure
      (∀ (y : TameExt337) (z : PadicInt 337), y ^ 14 = Q → IsPrimitiveRoot z 7 →
        Summable (logTermFn y) ∧
        (∀ i : ℕ, i ≤ 3 → Summable (thetaTerm Q (y ^ i * emb337 z)) ∧ thetaFn Q (y ^ i * emb337 z) ≠ 0) ∧
        ∀ i j : ℕ, i < j → j ≤ 3 → Summable (logTermFn (ratio y (emb337 z) i j))) ∧
      C ≤ W ∧ 337 ^ (21 * t) ≤ C.relIndex W ∧ C.relIndex W ≤ 337 ^ (21 * t + 3) := by
  classical
  dsimp only
  set Q := algebraMap (Padic 337) TameExt337 q
  set r : TameExt337 := (337 : TameExt337) ^ t * emb337 alpha * pi0
  have hpi0_norm : ‖pi0‖ = (337 : ℝ) ^ (-(1 : ℝ) / 7) := tameNorm_pi0
  have hpi0_pos : 0 < ‖pi0‖ := by rw [hpi0_norm]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hpi0_lt1 : ‖pi0‖ < 1 := by
    rw [hpi0_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hα_norm : ‖emb337 alpha‖ = 1 := by
    rw [norm_emb337, PadicInt.isUnit_iff.mp hα]
  have h337E_norm : ‖(337 : TameExt337)‖ = (337 : ℝ)⁻¹ := by
    have heq : (337 : TameExt337) = algebraMap (Padic 337) TameExt337 (337 : Padic 337) :=
      (map_ofNat (algebraMap (Padic 337) TameExt337) 337).symm
    rw [heq]
    change tameNorm (algebraMap (Padic 337) TameExt337 (337 : Padic 337)) = (337 : ℝ)⁻¹
    rw [tameNorm_algebraMap, norm_337_padic]
  have hr_norm : ‖r‖ = (337 : ℝ)⁻¹ ^ t * ‖pi0‖ := by
    dsimp only [r]
    rw [norm_mul, norm_mul, norm_pow, h337E_norm, hα_norm, mul_one]
  have hr_pos : 0 < ‖r‖ := by rw [hr_norm]; exact mul_pos (by positivity) hpi0_pos
  have hr_lt1 : ‖r‖ < 1 := by
    rw [hr_norm]
    calc (337 : ℝ)⁻¹ ^ t * ‖pi0‖ ≤ 1 * ‖pi0‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) hpi0_pos.le
      _ = ‖pi0‖ := one_mul _
      _ < 1 := hpi0_lt1
  have hr_ne0 : r ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have h337e : emb337 (337 : PadicInt 337) = (337 : TameExt337) := map_ofNat emb337 337
  have hr7 : r ^ 7 = emb337 ((337 : PadicInt 337) ^ (7 * t + 1) * alpha ^ 7) := by
    dsimp only [r]
    rw [mul_pow, mul_pow, ← pow_mul, pi0_pow_seven, map_mul, map_pow, map_pow, h337e]
    rw [show t * 7 = 7 * t by ring, pow_succ]
    ring
  have hr14 : r ^ 14 = Q := by
    have hsq : r ^ 14 = (r ^ 7) ^ 2 := by ring
    rw [hsq, hr7, ← map_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show (7 * t + 1) * 2 = 14 * t + 2 by ring, show 7 * 2 = 14 by norm_num]
    dsimp only [Q, emb337]
    change (algebraMap (Padic 337) TameExt337)
        ((((337 : PadicInt 337) ^ (14 * t + 2) * alpha ^ 14 : PadicInt 337) : Padic 337)) =
      (algebraMap (Padic 337) TameExt337) q
    congr 1
    rw [hq_factor]
    push_cast
    rfl
  refine ⟨hr_pos, hr14, ?_⟩
  set W := (IsUltrametricDist.closedBall_openAddSubgroup TameExt337 hr_pos).toAddSubgroup
  let ratio : TameExt337 → TameExt337 → ℕ → ℕ → TameExt337 :=
    fun y z i j => thetaFn Q (y ^ i * z) / thetaFn Q (y ^ j * z)
  let values : Set TameExt337 := {x |
    (∃ y : TameExt337, y ^ 14 = Q ∧ x = tauFn y) ∨
    ∃ (y : TameExt337) (z : PadicInt 337) (i j : ℕ), y ^ 14 = Q ∧
      IsPrimitiveRoot z 7 ∧ i < j ∧ j ≤ 3 ∧ x = tauFn (ratio y (emb337 z) i j)}
  let C := (AddSubgroup.closure {x : TameExt337 |
    ∃ (s : PadicInt 337) (v : TameExt337), v ∈ values ∧ x = emb337 s * v}).topologicalClosure
  -- Define closed subalgebra A = Z_337[r] and closed ideal M = r * Z_337[r]
  let sR : PadicInt 337 := (337 : PadicInt 337) ^ (7 * t + 1) * alpha ^ 7
  have hr7' : r ^ 7 = emb337 sR := hr7
  let linA : (Fin 7 → PadicInt 337) → TameExt337 := fun a => ∑ m : Fin 7, emb337 (a m) * r ^ m.val
  let linM : (Fin 7 → PadicInt 337) → TameExt337 := fun a => ∑ m : Fin 7, emb337 (a m) * r ^ (m.val + 1)
  have hlinA_cont : Continuous linA := by
    have hterm : ∀ m : Fin 7, Continuous (fun a : Fin 7 → PadicInt 337 => emb337 (a m) * r ^ m.val) :=
      fun m => (continuous_emb337.comp (continuous_apply m)).mul continuous_const
    dsimp only [linA]
    simp_rw [Fin.sum_univ_seven]
    exact ((((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)).add (hterm 5)).add (hterm 6)
  have hlinM_cont : Continuous linM := by
    have hterm : ∀ m : Fin 7, Continuous (fun a : Fin 7 → PadicInt 337 => emb337 (a m) * r ^ (m.val + 1)) :=
      fun m => (continuous_emb337.comp (continuous_apply m)).mul continuous_const
    dsimp only [linM]
    simp_rw [Fin.sum_univ_seven]
    exact ((((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)).add (hterm 5)).add (hterm 6)
  have hA_closed : IsClosed (Set.range linA) := (isCompact_range hlinA_cont).isClosed
  have hM_closed : IsClosed (Set.range linM) := (isCompact_range hlinM_cont).isClosed
  let linAHom : (Fin 7 → PadicInt 337) →+ TameExt337 :=
    AddMonoidHom.mk' linA fun a b => by
      dsimp only [linA]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply, map_add, add_mul]
  let linMHom : (Fin 7 → PadicInt 337) →+ TameExt337 :=
    AddMonoidHom.mk' linM fun a b => by
      dsimp only [linM]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply, map_add, add_mul]
  let A_sub : AddSubgroup TameExt337 := AddSubgroup.copy linAHom.range (Set.range linA) rfl
  let M_sub : AddSubgroup TameExt337 := AddSubgroup.copy linMHom.range (Set.range linM) rfl
  have hA_add : ∀ {x y : TameExt337}, x ∈ A_sub → y ∈ A_sub → x + y ∈ A_sub := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add linAHom a b⟩
  have hA_emb : ∀ s : PadicInt 337, emb337 s ∈ A_sub := fun s => by
    refine ⟨fun m => if m.val = 0 then s else 0, ?_⟩
    dsimp only [linA]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
    · simp
    · intro m _ hm; have hm0 : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [hm0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_rpow : ∀ n : ℕ, r ^ n ∈ A_sub := by
    intro n
    have hdiv := Nat.div_add_mod n 7
    have hlt : Nat.mod n 7 < 7 := Nat.mod_lt n (by decide)
    refine ⟨fun m => if m.val = Nat.mod n 7 then sR ^ (n / 7) else 0, ?_⟩
    dsimp only [linA]
    rw [Finset.sum_eq_single (⟨Nat.mod n 7, hlt⟩ : Fin 7)]
    · simp only [ite_true, map_pow, ← hr7', ← pow_mul, ← pow_add]
      have : 7 * (n / 7) + Nat.mod n 7 = n := hdiv
      rw [this]
    · intro m _ hm
      have hne : m.val ≠ Nat.mod n 7 := fun h => hm (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_mul_emb : ∀ (s : PadicInt 337) {x : TameExt337}, x ∈ A_sub → emb337 s * x ∈ A_sub := by
    rintro s _ ⟨a, rfl⟩
    refine ⟨fun m => s * a m, ?_⟩
    dsimp only [linA]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul]; ring
  have hA_mul : ∀ {x y : TameExt337}, x ∈ A_sub → y ∈ A_sub → x * y ∈ A_sub := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    dsimp only [linA]
    rw [Finset.sum_mul_sum]
    refine AddSubgroup.sum_mem A_sub fun i _ => AddSubgroup.sum_mem A_sub fun j _ => ?_
    have heq : (emb337 (a i) * r ^ i.val) * (emb337 (b j) * r ^ j.val) =
        emb337 (a i * b j) * r ^ (i.val + j.val) := by rw [map_mul, pow_add]; ring
    rw [heq]
    exact hA_mul_emb _ (hA_rpow _)
  have hA_pow : ∀ {x : TameExt337}, x ∈ A_sub → ∀ n : ℕ, x ^ n ∈ A_sub := by
    intro x hx n
    induction n with
    | zero => simpa using hA_emb 1
    | succ k ih => rw [pow_succ]; exact hA_mul ih hx
  have hM_iff : ∀ x : TameExt337, x ∈ M_sub ↔ ∃ y ∈ A_sub, x = r * y := by
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨linA a, ⟨a, rfl⟩, ?_⟩
      dsimp only [linM, linA]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [pow_succ']; ring
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      dsimp only [linM, linA]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [pow_succ']; ring
  have hM_mul_A : ∀ {x y : TameExt337}, x ∈ A_sub → y ∈ M_sub → x * y ∈ M_sub := by
    intro x y hx hy
    rcases (hM_iff y).mp hy with ⟨z, hz, rfl⟩
    rw [hM_iff]
    exact ⟨x * z, hA_mul hx hz, by ring⟩
  have hM_rpow : ∀ n : ℕ, 1 ≤ n → r ^ n ∈ M_sub := by
    intro n hn
    rw [hM_iff]
    refine ⟨r ^ (n - 1), hA_rpow (n - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hM_le_A : ∀ {x : TameExt337}, x ∈ M_sub → x ∈ A_sub := by
    intro x hx
    rcases (hM_iff x).mp hx with ⟨y, hy, rfl⟩
    exact hA_mul (by simpa using hA_rpow 1) hy
  have hM_norm : ∀ {x : TameExt337}, x ∈ M_sub → ‖x‖ ≤ ‖r‖ := by
    rintro _ ⟨a, rfl⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr_pos.le fun m _ => ?_
    rw [norm_mul, norm_pow, pow_succ']
    calc ‖emb337 (a m)‖ * (‖r‖ * ‖r‖ ^ m.val)
        ≤ 1 * (‖r‖ * 1) := mul_le_mul (norm_emb337_le_one _)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_lt1.le) hr_pos.le)
          (mul_nonneg hr_pos.le (pow_nonneg hr_pos.le _)) zero_le_one
      _ = ‖r‖ := by ring
  have hinv_one_add : ∀ {δ : TameExt337}, δ ∈ M_sub → 1 + δ ≠ 0 ∧ (1 + δ)⁻¹ ∈ A_sub := by
    intro δ hδ
    have hδ_lt1 : ‖δ‖ < 1 := (hM_norm hδ).trans_lt hr_lt1
    have hne : 1 + δ ≠ 0 := by
      intro h0
      have h1 : ‖(1 : TameExt337) + δ‖ = 1 := by
        simpa using ultra_norm_add_eq_left (by simpa using hδ_lt1 : ‖δ‖ < ‖(1 : TameExt337)‖)
      rw [h0, norm_zero] at h1
      norm_num at h1
    refine ⟨hne, ?_⟩
    have hneg_lt : ‖-δ‖ < 1 := by rwa [norm_neg]
    have hgeom : HasSum (fun k : ℕ => (-δ) ^ k) (1 - (-δ))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hneg_lt
    have hinv_eq : (1 + δ)⁻¹ = ∑' k : ℕ, (-δ) ^ k := by
      rw [hgeom.tsum_eq]; congr 1; ring
    rw [hinv_eq]
    refine tsum_mem_closed_addSubgroup hA_closed hgeom.summable fun k => ?_
    exact hA_pow (A_sub.neg_mem (hM_le_A hδ)) k
  -- Helper: thetaTerm summability and unit-factorization in A_sub
  have htheta_data : ∀ (y : TameExt337) (z : PadicInt 337), y ^ 14 = Q → IsPrimitiveRoot z 7 →
      ∀ i : ℕ, i ≤ 3 →
        Summable (thetaTerm Q (y ^ i * emb337 z)) ∧
        ∃ u : PadicInt 337, IsUnit u ∧ ∃ δ ∈ M_sub,
          y ^ i * thetaFn Q (y ^ i * emb337 z) = emb337 u * (1 + δ) := by
    intro y z hyQ hz i hi3
    obtain ⟨uy, huy, hy_eq⟩ := fourteenth_root_eq_unit_mul z₀ hz₀ hr_ne0 (hyQ.trans hr14.symm)
    obtain ⟨hz_u, hz_sum_u⟩ := prim_root_7_unit_and_add_pow6 hz
    have hy_norm : ‖y‖ = ‖r‖ := by
      rw [hy_eq, norm_mul, norm_emb337, PadicInt.isUnit_iff.mp huy, one_mul]
    have hz_norm : ‖emb337 z‖ = 1 := by rw [norm_emb337, PadicInt.isUnit_iff.mp hz_u]
    have hQ_norm : ‖Q‖ = ‖r‖ ^ 14 := by rw [← hr14, norm_pow]
    have hx_norm : ‖y ^ i * emb337 z‖ = ‖r‖ ^ i := by
      rw [norm_mul, norm_pow, hy_norm, hz_norm, mul_one]
    have hterm_norm : ∀ n : ℤ, ‖thetaTerm Q (y ^ i * emb337 z) n‖ =
        ‖r‖ ^ (7 * n * (n + 1) + (i : ℤ) * (2 * n + 1)) := by
      intro n
      unfold thetaTerm
      rw [norm_mul, norm_zpow, norm_zpow, hQ_norm, hx_norm, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hr_pos.ne']
      congr 1
      have heven : 2 ∣ n * (n + 1) := Int.even_mul_succ_self n |>.two_dvd
      have hdiv2 : (14 : ℤ) * (n * (n + 1) / 2) = 7 * n * (n + 1) := by
        rcases heven with ⟨k, hk⟩
        rw [hk, Int.mul_ediv_cancel_left k (by decide)]
        linarith
      change (14 : ℤ) * (n * (n + 1) / 2) + (i : ℤ) * (2 * n + 1) =
        7 * n * (n + 1) + (i : ℤ) * (2 * n + 1)
      rw [hdiv2]
    have hsumm : Summable (thetaTerm Q (y ^ i * emb337 z)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · have hgeom : Summable (fun n : ℕ => ‖r‖ ^ n) :=
          summable_geometric_of_lt_one hr_pos.le hr_lt1
        refine Summable.of_norm_bounded hgeom fun n => ?_
        rw [hterm_norm n]
        have hexp : (n : ℤ) ≤ 7 * (n : ℤ) * ((n : ℤ) + 1) + (i : ℤ) * (2 * (n : ℤ) + 1) := by nlinarith
        rw [← zpow_natCast]
        exact zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le hexp
      · have hgeom : Summable (fun n : ℕ => ‖r‖ ^ n * ‖r‖ ^ (-4 : ℤ)) :=
          (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_right _
        refine Summable.of_norm_bounded hgeom fun n => ?_
        rw [hterm_norm (-(n : ℤ))]
        have hstep : (n : ℤ) - 4 ≤ 7 * (-(n : ℤ)) * (-(n : ℤ) + 1) + (i : ℤ) * (2 * (-(n : ℤ)) + 1) := by
          have hiZ : (i : ℤ) ≤ 3 := by exact_mod_cast hi3
          have h0Z : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
          rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
          · push_cast; linarith
          · push_cast; linarith
          · have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
            nlinarith
        have hrhs : ‖r‖ ^ n * ‖r‖ ^ (-4 : ℤ) = ‖r‖ ^ ((n : ℤ) - 4) := by
          rw [← zpow_natCast, ← zpow_add₀ hr_pos.ne', sub_eq_add_neg]
        rw [hrhs]
        exact zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le hstep
    refine ⟨hsumm, ?_⟩
    -- Helper: every shifted term y^i * thetaTerm Q (y^i * emb337 z) n with positive exponent lies in M_sub
    have hpow_unit_emb : ∀ (u : PadicInt 337), IsUnit u → ∀ m : ℤ, (emb337 u) ^ m ∈ A_sub := by
      rintro u ⟨uu, rfl⟩ m
      have h1 : (emb337 (uu : PadicInt 337)) ^ m = emb337 ((uu ^ m : (PadicInt 337)ˣ) : PadicInt 337) := by
        have hval := congrArg Units.val (map_zpow (Units.map emb337.toMonoidHom) uu m)
        rw [Units.val_zpow_eq_zpow_val] at hval
        exact hval.symm
      rw [h1]
      exact hA_emb _
    have hshift_mem_M : ∀ n : ℤ, 1 ≤ 7 * n * (n + 1) + (i : ℤ) * (2 * n + 2) →
        y ^ i * thetaTerm Q (y ^ i * emb337 z) n ∈ M_sub := by
      intro n hexp
      unfold thetaTerm
      have heven : 2 ∣ n * (n + 1) := Int.even_mul_succ_self n |>.two_dvd
      have hdiv2 : (14 : ℤ) * (n * (n + 1) / 2) = 7 * n * (n + 1) := by
        rcases heven with ⟨k, hk⟩
        rw [hk, Int.mul_ediv_cancel_left k (by decide)]; linarith
      have hexp_eq : 7 * n * (n + 1) + (i : ℤ) * (2 * n + 2) =
          ((Int.toNat (7 * n * (n + 1) + (i : ℤ) * (2 * n + 2)) : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      set eN : ℕ := Int.toNat (7 * n * (n + 1) + (i : ℤ) * (2 * n + 2))
      have heN1 : 1 ≤ eN := by
        dsimp only [eN]
        have : (1 : ℤ) ≤ (Int.toNat (7 * n * (n + 1) + (i : ℤ) * (2 * n + 2)) : ℤ) := by
          rw [← hexp_eq]; exact hexp
        exact_mod_cast this
      have hterm_eq : y ^ i * (Q ^ (n * (n + 1) / 2) * (y ^ i * emb337 z) ^ (2 * n + 1)) =
          ((emb337 uy) ^ ((i : ℤ) * (2 * n + 2)) * (emb337 z) ^ (2 * n + 1)) * r ^ eN := by
        rw [← hr14, hy_eq, mul_pow, mul_zpow, mul_zpow, ← zpow_natCast, ← zpow_natCast,
          ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        have hr_comb :
            r ^ (i : ℤ) * (r ^ ((14 : ℤ) * (n * (n + 1) / 2)) * r ^ ((i : ℤ) * (2 * n + 1))) =
              r ^ (eN : ℤ) := by
          rw [← zpow_add₀ hr_ne0, ← zpow_add₀ hr_ne0]
          congr 1
          rw [← hexp_eq, hdiv2]
          ring
        have huy_ne : emb337 uy ≠ 0 := by
          intro h0; have : ‖emb337 uy‖ = 0 := by rw [h0, norm_zero]
          rw [norm_emb337, PadicInt.isUnit_iff.mp huy] at this; norm_num at this
        have huy_comb :
            (emb337 uy) ^ (i : ℤ) * (emb337 uy) ^ ((i : ℤ) * (2 * n + 1)) =
              (emb337 uy) ^ ((i : ℤ) * (2 * n + 2)) := by
          rw [← zpow_add₀ huy_ne]; congr 1; ring
        rw [← zpow_natCast r eN]
        calc (emb337 uy) ^ (i : ℤ) * r ^ (i : ℤ) *
              (r ^ ((14 : ℤ) * (n * (n + 1) / 2)) *
                ((emb337 uy) ^ ((i : ℤ) * (2 * n + 1)) * r ^ ((i : ℤ) * (2 * n + 1)) *
                  (emb337 z) ^ (2 * n + 1)))
            = ((emb337 uy) ^ (i : ℤ) * (emb337 uy) ^ ((i : ℤ) * (2 * n + 1))) *
              (emb337 z) ^ (2 * n + 1) *
              (r ^ (i : ℤ) * (r ^ ((14 : ℤ) * (n * (n + 1) / 2)) * r ^ ((i : ℤ) * (2 * n + 1)))) := by ring
          _ = (emb337 uy) ^ ((i : ℤ) * (2 * n + 2)) * (emb337 z) ^ (2 * n + 1) * r ^ (eN : ℤ) := by
              rw [huy_comb, hr_comb]
      rw [hterm_eq]
      exact hM_mul_A (hA_mul (hpow_unit_emb uy huy _) (hpow_unit_emb z hz_u _)) (hM_rpow eN heN1)
    have hsumm_shift : Summable (fun n : ℤ => y ^ i * thetaTerm Q (y ^ i * emb337 z) n) :=
      hsumm.mul_left _
    have hz_inv_eq : (emb337 z) ^ (-1 : ℤ) = emb337 (z ^ 6) := by
      rw [zpow_neg_one]
      have hz_ne : emb337 z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
      apply mul_left_cancel₀ hz_ne
      rw [mul_inv_cancel₀ hz_ne, ← map_mul, show z * z ^ 6 = z ^ 7 by ring, hz.pow_eq_one, map_one]
    by_cases hi0 : i = 0
    · subst hi0
      -- i = 0: split off n = 0 and n = -1
      have hterm0 : thetaTerm Q (y ^ 0 * emb337 z) 0 = emb337 z := by simp [thetaTerm]
      have hterm_m1 : thetaTerm Q (y ^ 0 * emb337 z) (-1) = emb337 (z ^ 6) := by
        simp [thetaTerm, hz_inv_eq]
      let tailFn : ℤ → TameExt337 := fun n =>
        if n = 0 ∨ n = -1 then 0 else thetaTerm Q (y ^ 0 * emb337 z) n
      have htail_summ : Summable tailFn := by
        refine (hsumm.indicator ({0, -1} : Set ℤ)ᶜ).congr fun n => ?_
        by_cases h : n = 0 ∨ n = -1
        · simp [tailFn, h]
        · simp [tailFn, h]
      have hsplit : thetaFn Q (y ^ 0 * emb337 z) = emb337 (z + z ^ 6) + ∑' n : ℤ, tailFn n := by
        have hdecomp : ∀ n : ℤ, thetaTerm Q (y ^ 0 * emb337 z) n =
            (if n = 0 then emb337 z else 0) + (if n = -1 then emb337 (z ^ 6) else 0) + tailFn n := by
          intro n
          by_cases h0 : n = 0
          · subst h0; rw [hterm0]; simp [tailFn]
          · by_cases hm1 : n = -1
            · subst hm1; rw [hterm_m1]; simp [tailFn]
            · simp [tailFn, h0, hm1]
        have hs0 : Summable (fun n : ℤ => if n = (0 : ℤ) then emb337 z else 0) :=
          (hasSum_ite_eq (0 : ℤ) (emb337 z)).summable
        have hsm1 : Summable (fun n : ℤ => if n = (-1 : ℤ) then emb337 (z ^ 6) else 0) :=
          (hasSum_ite_eq (-1 : ℤ) (emb337 (z ^ 6))).summable
        unfold thetaFn
        rw [tsum_congr hdecomp, (hs0.add hsm1).tsum_add htail_summ, hs0.tsum_add hsm1,
          tsum_ite_eq, tsum_ite_eq, map_add]
      have htail_mem : (∑' n : ℤ, tailFn n) ∈ M_sub := by
        refine tsum_mem_closed_addSubgroup hM_closed htail_summ fun n => ?_
        by_cases h : n = 0 ∨ n = -1
        · simp [tailFn, h]
        · simp only [tailFn, h, ite_false]
          have hn_ge : 1 ≤ 7 * n * (n + 1) + (0 : ℤ) * (2 * n + 2) := by
            have h1 : n ≠ 0 := fun hn => h (Or.inl hn)
            have h2 : n ≠ -1 := fun hn => h (Or.inr hn)
            have hpos : 1 ≤ n * (n + 1) := by
              rcases lt_or_gt_of_ne h1 with hlt | hgt
              · have : n ≤ -2 := by omega
                nlinarith
              · nlinarith
            linarith
          simpa using hshift_mem_M n hn_ge
      rcases hz_sum_u with ⟨us, hus⟩
      refine ⟨z + z ^ 6, ⟨us, hus⟩, emb337 (↑us⁻¹ : PadicInt 337) * ∑' n : ℤ, tailFn n,
        hM_mul_A (hA_emb _) htail_mem, ?_⟩
      rw [hsplit, pow_zero, one_mul, mul_add, mul_one, ← mul_assoc, ← map_mul,
        ← hus, show (us : PadicInt 337) * (↑us⁻¹ : PadicInt 337) = 1 by simp, map_one, one_mul]
    · -- i ∈ {1, 2, 3}: split off n = -1
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hterm_m1 : y ^ i * thetaTerm Q (y ^ i * emb337 z) (-1) = emb337 (z ^ 6) := by
        unfold thetaTerm
        have hyi_ne : y ^ i ≠ 0 := pow_ne_zero i (norm_ne_zero_iff.mp (by rw [hy_norm]; exact hr_pos.ne'))
        have he1 : (-1 : ℤ) * (-1 + 1) / 2 = 0 := by norm_num
        have he2 : 2 * (-1 : ℤ) + 1 = -1 := by norm_num
        rw [he1, he2, zpow_zero, one_mul, zpow_neg_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ hyi_ne,
          one_mul, ← zpow_neg_one, hz_inv_eq]
      let tailFn : ℤ → TameExt337 := fun n =>
        if n = -1 then 0 else y ^ i * thetaTerm Q (y ^ i * emb337 z) n
      have htail_summ : Summable tailFn := by
        refine (hsumm_shift.indicator ({-1} : Set ℤ)ᶜ).congr fun n => ?_
        by_cases h : n = -1
        · simp [tailFn, h]
        · simp [tailFn, h]
      have hsplit : y ^ i * thetaFn Q (y ^ i * emb337 z) = emb337 (z ^ 6) + ∑' n : ℤ, tailFn n := by
        unfold thetaFn
        rw [← hsumm.tsum_mul_left]
        have hdecomp : ∀ n : ℤ, y ^ i * thetaTerm Q (y ^ i * emb337 z) n =
            (if n = -1 then emb337 (z ^ 6) else 0) + tailFn n := by
          intro n
          by_cases hm1 : n = -1
          · subst hm1; rw [hterm_m1]; simp [tailFn]
          · simp [tailFn, hm1]
        have hsm1 : Summable (fun n : ℤ => if n = (-1 : ℤ) then emb337 (z ^ 6) else 0) :=
          (hasSum_ite_eq (-1 : ℤ) (emb337 (z ^ 6))).summable
        rw [tsum_congr hdecomp, hsm1.tsum_add htail_summ, tsum_ite_eq]
      have htail_mem : (∑' n : ℤ, tailFn n) ∈ M_sub := by
        refine tsum_mem_closed_addSubgroup hM_closed htail_summ fun n => ?_
        by_cases hm1 : n = -1
        · simp [tailFn, hm1]
        · simp only [tailFn, hm1, ite_false]
          have hn_ge : 1 ≤ 7 * n * (n + 1) + (i : ℤ) * (2 * n + 2) := by
            have hi1Z : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
            have hi3Z : (i : ℤ) ≤ 3 := by exact_mod_cast hi3
            rcases (show n ≤ -2 ∨ n = 0 ∨ 1 ≤ n by omega) with hle | rfl | hge
            · nlinarith
            · nlinarith
            · nlinarith
          exact hshift_mem_M n hn_ge
      refine ⟨z ^ 6, hz_u.pow 6, emb337 z * ∑' n : ℤ, tailFn n, hM_mul_A (hA_emb z) htail_mem, ?_⟩
      rw [hsplit, mul_add, mul_one, ← mul_assoc, ← map_mul, show z ^ 6 * z = z ^ 7 by ring,
        hz.pow_eq_one, map_one, one_mul]
  -- Helper: logTerm summability and tauFn x ∈ M_sub for every x ∈ M_sub
  have hlog_and_tau : ∀ x : TameExt337, x ∈ M_sub → Summable (logTermFn x) ∧ tauFn x ∈ M_sub := by
    intro x hx
    have hx_norm : ‖x‖ ≤ ‖r‖ := hM_norm hx
    let coeffInt : ℕ → PadicInt 337 := fun n =>
      ⟨(337 : Padic 337) ^ n / ((n + 1 : ℕ) : Padic 337), norm_logTerm_coeff_le_one n⟩
    have hlog_eq : ∀ n : ℕ, logTermFn x n =
        (337 : TameExt337) * ((-1 : TameExt337) ^ n * emb337 (coeffInt n) * x ^ (n + 1)) := by
      intro n
      unfold logTermFn
      have hcoeff : emb337 (coeffInt n) = (337 : TameExt337) ^ n / ((n + 1 : ℕ) : TameExt337) := by
        change algebraMap (Padic 337) TameExt337 ((337 : Padic 337) ^ n / ((n + 1 : ℕ) : Padic 337)) = _
        rw [map_div₀, map_pow, map_natCast, map_ofNat]
      rw [hcoeff, mul_pow]
      have hn_ne : ((n + 1 : ℕ) : TameExt337) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn_ne]
      rw [pow_succ']
      ring
    have hterm_M : ∀ n : ℕ, (-1 : TameExt337) ^ n * emb337 (coeffInt n) * x ^ (n + 1) ∈ M_sub := by
      intro n
      have hxn : x ^ (n + 1) ∈ M_sub := by
        rw [pow_succ]
        exact hM_mul_A (hA_pow (hM_le_A hx) n) hx
      have hsign : (-1 : TameExt337) ^ n ∈ A_sub := hA_pow (A_sub.neg_mem (hA_emb 1)) n
      exact hM_mul_A (hA_mul hsign (hA_emb (coeffInt n))) hxn
    have hsumm_div : Summable (fun n : ℕ => (-1 : TameExt337) ^ n * emb337 (coeffInt n) * x ^ (n + 1)) := by
      have hgeom : Summable (fun n : ℕ => ‖r‖ ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left ‖r‖).congr fun n => by rw [pow_succ']
      refine Summable.of_norm_bounded hgeom fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) (norm_emb337_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg x) hx_norm (n + 1))
    have hsumm_log : Summable (logTermFn x) := (hsumm_div.mul_left (337 : TameExt337)).congr fun n => (hlog_eq n).symm
    have htau_eq : tauFn x = ∑' n : ℕ, (-1 : TameExt337) ^ n * emb337 (coeffInt n) * x ^ (n + 1) := by
      unfold tauFn
      rw [tsum_congr hlog_eq, hsumm_div.tsum_mul_left]
      have h337_ne : (337 : TameExt337) ≠ 0 := by norm_num
      exact mul_div_cancel_left₀ _ h337_ne
    refine ⟨hsumm_log, ?_⟩
    rw [htau_eq]
    exact tsum_mem_closed_addSubgroup hM_closed hsumm_div hterm_M
  -- Helper: every ratio y (emb337 z) i j (i < j ≤ 3) lies in M_sub
  have hr_mem_M : r ∈ M_sub := by simpa using hM_rpow 1 le_rfl
  have hratio_mem_M : ∀ (y : TameExt337) (z : PadicInt 337), y ^ 14 = Q → IsPrimitiveRoot z 7 →
      ∀ i j : ℕ, i < j → j ≤ 3 → ratio y (emb337 z) i j ∈ M_sub := by
    intro y z hyQ hz i j hij hj3
    obtain ⟨uy, huy, hy_eq⟩ := fourteenth_root_eq_unit_mul z₀ hz₀ hr_ne0 (hyQ.trans hr14.symm)
    obtain ⟨_, ui, hui, δi, hδi, hti⟩ := htheta_data y z hyQ hz i (by omega)
    obtain ⟨_, uj, huj, δj, hδj, htj⟩ := htheta_data y z hyQ hz j hj3
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_eq, norm_mul, norm_emb337, PadicInt.isUnit_iff.mp huy, one_mul]; exact hr_pos.ne')
    have hyi_ne : y ^ i ≠ 0 := pow_ne_zero i hy_ne
    have hyj_ne : y ^ j ≠ 0 := pow_ne_zero j hy_ne
    have hti' : thetaFn Q (y ^ i * emb337 z) = (y ^ i)⁻¹ * (emb337 ui * (1 + δi)) := by
      rw [← hti, inv_mul_cancel_left₀ hyi_ne]
    have htj' : thetaFn Q (y ^ j * emb337 z) = (y ^ j)⁻¹ * (emb337 uj * (1 + δj)) := by
      rw [← htj, inv_mul_cancel_left₀ hyj_ne]
    have hratio_eq : ratio y (emb337 z) i j =
        y ^ (j - i) * (emb337 ui * (1 + δi)) * (emb337 uj * (1 + δj))⁻¹ := by
      dsimp only [ratio]
      rw [hti', htj', div_eq_mul_inv, mul_inv, inv_inv]
      have hpow_sub : (y ^ i)⁻¹ * y ^ j = y ^ (j - i) := by
        have hji : j = i + (j - i) := by omega
        conv_lhs => rw [hji, pow_add]
        rw [inv_mul_cancel_left₀ hyi_ne]
      calc (y ^ i)⁻¹ * (emb337 ui * (1 + δi)) * (y ^ j * (emb337 uj * (1 + δj))⁻¹)
          = ((y ^ i)⁻¹ * y ^ j) * (emb337 ui * (1 + δi)) * (emb337 uj * (1 + δj))⁻¹ := by ring
        _ = y ^ (j - i) * (emb337 ui * (1 + δi)) * (emb337 uj * (1 + δj))⁻¹ := by rw [hpow_sub]
    rw [hratio_eq]
    have hy_M : y ∈ M_sub := by
      rw [hy_eq]; exact hM_mul_A (hA_emb uy) hr_mem_M
    have hy_ji_M : y ^ (j - i) ∈ M_sub := by
      have hge1 : 1 ≤ j - i := by omega
      rw [← Nat.sub_add_cancel hge1, pow_succ]
      exact hM_mul_A (hA_pow (hM_le_A hy_M) _) hy_M
    have hnum_A : emb337 ui * (1 + δi) ∈ A_sub :=
      hA_mul (hA_emb ui) (hA_add (hA_emb 1) (hM_le_A hδi))
    rcases huj with ⟨uu, huu⟩
    have huj_inv_A : (emb337 uj)⁻¹ ∈ A_sub := by
      have heq : (emb337 uj)⁻¹ = emb337 (↑uu⁻¹ : PadicInt 337) := by
        have hne : emb337 uj ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_emb337, ← huu, PadicInt.isUnit_iff.mp (Units.isUnit uu)]; norm_num)
        apply mul_left_cancel₀ hne
        rw [mul_inv_cancel₀ hne, ← map_mul, ← huu, show (uu : PadicInt 337) * (↑uu⁻¹ : PadicInt 337) = 1 by simp, map_one]
      rw [heq]; exact hA_emb _
    have hden_inv_A : (emb337 uj * (1 + δj))⁻¹ ∈ A_sub := by
      rw [mul_inv]
      exact hA_mul huj_inv_A (hinv_one_add hδj).2
    have heq2 : y ^ (j - i) * (emb337 ui * (1 + δi)) * (emb337 uj * (1 + δj))⁻¹ =
        ((emb337 ui * (1 + δi)) * (emb337 uj * (1 + δj))⁻¹) * y ^ (j - i) := by ring
    rw [heq2]
    exact hM_mul_A (hA_mul hnum_A hden_inv_A) hy_ji_M
  -- 1. Summability and nonvanishing conjunct
  have hconv : ∀ (y : TameExt337) (z : PadicInt 337), y ^ 14 = Q → IsPrimitiveRoot z 7 →
      Summable (logTermFn y) ∧
      (∀ i : ℕ, i ≤ 3 → Summable (thetaTerm Q (y ^ i * emb337 z)) ∧ thetaFn Q (y ^ i * emb337 z) ≠ 0) ∧
      ∀ i j : ℕ, i < j → j ≤ 3 → Summable (logTermFn (ratio y (emb337 z) i j)) := by
    intro y z hyQ hz
    obtain ⟨uy, _, hy_eq⟩ := fourteenth_root_eq_unit_mul z₀ hz₀ hr_ne0 (hyQ.trans hr14.symm)
    have hy_M : y ∈ M_sub := by rw [hy_eq]; exact hM_mul_A (hA_emb uy) hr_mem_M
    refine ⟨(hlog_and_tau y hy_M).1, ?_, ?_⟩
    · intro i hi3
      obtain ⟨hs, ui, hui, δi, hδi, hti⟩ := htheta_data y z hyQ hz i hi3
      refine ⟨hs, ?_⟩
      intro h0
      rw [h0, mul_zero] at hti
      have hui_ne : emb337 ui ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_emb337, PadicInt.isUnit_iff.mp hui]; norm_num)
      exact mul_ne_zero hui_ne (hinv_one_add hδi).1 hti.symm
    · intro i j hij hj3
      exact (hlog_and_tau _ (hratio_mem_M y z hyQ hz i j hij hj3)).1
  -- 2. Prove C ≤ M_sub
  have hC_le_M : C ≤ M_sub := by
    have hgen : {x : TameExt337 | ∃ (s : PadicInt 337) (v : TameExt337), v ∈ values ∧ x = emb337 s * v} ⊆ (M_sub : Set TameExt337) := by
      rintro _ ⟨s, v, hv, rfl⟩
      have hvM : v ∈ M_sub := by
        rcases hv with ⟨y, hyQ, rfl⟩ | ⟨y, z, i, j, hyQ, hz, hij, hj3, rfl⟩
        · obtain ⟨uy, _, hy_eq⟩ := fourteenth_root_eq_unit_mul z₀ hz₀ hr_ne0 (hyQ.trans hr14.symm)
          exact (hlog_and_tau y (by rw [hy_eq]; exact hM_mul_A (hA_emb uy) hr_mem_M)).2
        · exact (hlog_and_tau _ (hratio_mem_M y z hyQ hz i j hij hj3)).2
      exact hM_mul_A (hA_emb s) hvM
    have hclos : AddSubgroup.closure {x : TameExt337 | ∃ (s : PadicInt 337) (v : TameExt337), v ∈ values ∧ x = emb337 s * v} ≤ M_sub := by
      rw [AddSubgroup.closure_le]
      exact hgen
    exact hM_closed.closure_subset_iff.mpr hclos
  -- 3. Identify M_sub with the diagonal lattice M_diag of index 337^(21*t) in W
  let dM : Fin 7 → ℕ := fun m => m.val * t
  have hdiag := Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.diag_lattice_relIndex
    (p := 337) (e := 7) (K := TameExt337) (by norm_num : 0 < 7)
    (η := (1 : PadicInt 337)) isUnit_one
    (π := pi0) (by simpa [Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom] using pi0_pow_seven)
    hpi0_pos hpi0_lt1 (r := r) hr_pos (tame_residue_field) dM
  rcases hdiag with ⟨hMdiag_le_W, hMdiag_idx⟩
  let M_diag : AddSubgroup TameExt337 := AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 =>
    ∑ m : Fin 7, Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 (a m) *
      (Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 ((337 : PadicInt 337) ^ dM m) *
        (r * pi0 ^ m.val))))
  have hr_pow_basis : ∀ m : Fin 7,
      r ^ (m.val + 1) = emb337 (alpha ^ m.val) * (emb337 ((337 : PadicInt 337) ^ dM m) * (r * pi0 ^ m.val)) := by
    intro m
    have hrm : r ^ m.val = emb337 ((337 : PadicInt 337) ^ (m.val * t) * alpha ^ m.val) * pi0 ^ m.val := by
      dsimp only [r]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm t m.val, map_mul, map_pow, map_pow, h337e]
    rw [pow_succ', hrm, map_mul]
    dsimp only [dM]
    ring
  have hM_eq_diag : M_sub = M_diag := by
    rcases hα with ⟨uα, huα⟩
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨fun m => a m * alpha ^ m.val, ?_⟩
      dsimp only [linM]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hr_pow_basis m]
      change emb337 (a m * alpha ^ m.val) * (emb337 ((337 : PadicInt 337) ^ dM m) * (r * pi0 ^ m.val)) = _
      rw [map_mul]; ring
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨fun m => a m * (↑uα⁻¹ : PadicInt 337) ^ m.val, ?_⟩
      dsimp only [linM]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hr_pow_basis m]
      change emb337 (a m * (↑uα⁻¹ : PadicInt 337) ^ m.val) *
          (emb337 (alpha ^ m.val) * (emb337 ((337 : PadicInt 337) ^ dM m) * (r * pi0 ^ m.val))) =
        emb337 (a m) * (emb337 ((337 : PadicInt 337) ^ dM m) * (r * pi0 ^ m.val))
      rw [map_mul, mul_assoc, ← mul_assoc (emb337 ((↑uα⁻¹ : PadicInt 337) ^ m.val)), ← map_mul, ← mul_pow,
        ← huα, show (↑uα⁻¹ : PadicInt 337) * (uα : PadicInt 337) = 1 by simp, one_pow, map_one, one_mul]
  have hM_le_W : M_sub ≤ W := by rw [hM_eq_diag]; exact hMdiag_le_W
  have hsum_dM : ∑ m : Fin 7, dM m = 21 * t := by
    simp only [dM, Fin.sum_univ_seven]
    change 0 * t + 1 * t + 2 * t + 3 * t + 4 * t + 5 * t + 6 * t = 21 * t
    ring
  have hM_idx : M_sub.relIndex W = 337 ^ (21 * t) := by
    rw [hM_eq_diag, ← hsum_dM]; exact hMdiag_idx
  -- 4. Apply verified RedTeamTameThetaOrbitDeficit to get C_sub ≤ C with C_sub.relIndex W ≤ 337^(21*t+3)
  have hsub := Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit 337 TameExt337 pi0 (1 : PadicInt 337) alpha z₀ t
    (by decide : 7 < 337) isUnit_one hα hz₀
    (by simpa using pi0_pow_seven) hpi0_pos hpi0_lt1 tame_residue_field hr_pos hr_lt1
  rcases hsub with ⟨_, hCsub_le_W, hCsub_lo, hCsub_hi⟩
  -- Show C_sub ≤ C
  let yOrb : Fin 7 → TameExt337 := fun j => (emb337 z₀) ^ j.val * r
  have hyOrb_14 : ∀ j : Fin 7, (yOrb j) ^ 14 = Q := fun j => by
    dsimp only [yOrb]
    rw [mul_pow, ← pow_mul, ← map_pow, show j.val * 14 = 7 * (2 * j.val) by ring,
      pow_mul, hz₀.pow_eq_one, one_pow, map_one, one_mul, hr14]
  have hspan_le_C : ∀ (f : Fin 7 → TameExt337), (∀ j : Fin 7, f j ∈ values) →
      AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * f j)) ≤ C := by
    intro f hf
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    refine AddSubgroup.sum_mem C fun j _ => ?_
    exact subset_closure (AddSubgroup.subset_closure ⟨a j, f j, hf j, rfl⟩)
  have hCsub_le_C :
      (AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (yOrb j))) ⊔
       AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (thetaFn (r ^ 14) (emb337 z₀) / thetaFn (r ^ 14) ((yOrb j) ^ 2 * emb337 z₀)))) ⊔
       AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (thetaFn (r ^ 14) (yOrb j * emb337 z₀) / thetaFn (r ^ 14) ((yOrb j) ^ 2 * emb337 z₀))))) ≤ C := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact hspan_le_C _ fun j => Or.inl ⟨yOrb j, hyOrb_14 j, rfl⟩
    · refine hspan_le_C _ fun j => Or.inr ⟨yOrb j, z₀, 0, 2, hyOrb_14 j, hz₀, by decide, by decide, ?_⟩
      simp [ratio, hr14]
    · refine hspan_le_C _ fun j => Or.inr ⟨yOrb j, z₀, 1, 2, hyOrb_14 j, hz₀, by decide, by decide, ?_⟩
      simp [ratio, hr14]
  -- 5. Final divisibility sandwich C_sub ≤ C ≤ M_sub ≤ W
  have hC_le_W : C ≤ W := hC_le_M.trans hM_le_W
  have hdvd_hi : C.relIndex W ∣
      (AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (yOrb j))) ⊔
       AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (thetaFn (r ^ 14) (emb337 z₀) / thetaFn (r ^ 14) ((yOrb j) ^ 2 * emb337 z₀)))) ⊔
       AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (thetaFn (r ^ 14) (yOrb j * emb337 z₀) / thetaFn (r ^ 14) ((yOrb j) ^ 2 * emb337 z₀))))).relIndex W :=
    AddSubgroup.index_dvd_of_le (AddSubgroup.addSubgroupOf_mono W hCsub_le_C)
  have hdvd_lo : M_sub.relIndex W ∣ C.relIndex W :=
    AddSubgroup.index_dvd_of_le (AddSubgroup.addSubgroupOf_mono W hC_le_M)
  have hCsub_pos : 0 <
      (AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (yOrb j))) ⊔
       AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (thetaFn (r ^ 14) (emb337 z₀) / thetaFn (r ^ 14) ((yOrb j) ^ 2 * emb337 z₀)))) ⊔
       AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 => ∑ j : Fin 7, emb337 (a j) * tauFn (thetaFn (r ^ 14) (yOrb j * emb337 z₀) / thetaFn (r ^ 14) ((yOrb j) ^ 2 * emb337 z₀))))).relIndex W := by
    have hpos337 : 0 < 337 ^ (21 * t) := pow_pos (by decide) _
    exact lt_of_lt_of_le hpos337 hCsub_lo
  have hC_pos : 0 < C.relIndex W := Nat.pos_of_dvd_of_pos hdvd_hi hCsub_pos
  have hC_hi : C.relIndex W ≤ 337 ^ (21 * t + 3) :=
    (Nat.le_of_dvd hCsub_pos hdvd_hi).trans hCsub_hi
  have hC_lo : 337 ^ (21 * t) ≤ C.relIndex W := by
    rw [← hM_idx]
    exact Nat.le_of_dvd hC_pos hdvd_lo
  exact ⟨hconv, hC_le_W, hC_lo, hC_hi⟩

end Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction_aux

open Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction_aux in
theorem Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction :
by
  classical
  letI : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  exact
    let freyJ := fun (a b : ℕ) =>
      256 * ((a : ℚ)^2 + a*b + (b : ℚ)^2)^3 / ((a : ℚ)*b*(a+b))^2
    let tate := fun (q : Padic 337) (J : ℚ) =>
      let e := fun n : ℕ => (↑((n+1).divisors.sum (fun d => d^3)) : Padic 337) * q^(n+1)
      let u := fun n : ℕ => (1 - q^(n+1))^24
      0 < ‖q‖ ∧ ‖q‖ < 1 ∧ Summable e ∧ Multipliable u ∧ (∏' n : ℕ, u n) ≠ 0 ∧
        (1 + 240 * ∑' n : ℕ, e n)^3 = (J : Padic 337) * q * ∏' n : ℕ, u n
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : NormedAlgebra (Padic 337) E)
      (_ : CompleteSpace E) (_ : IsUltrametricDist E) (_ : CharZero E),
      Module.finrank (Padic 337) E = 7 ∧ ∃ π₀ : E, π₀ ^ 7 = 337 ∧
      let emb := fun (a : PadicInt 337) => algebraMap (Padic 337) E (a : Padic 337)
      let term := fun (q x : E) (n : ℤ) =>
        q^(n*(n+1)/2) * x^(2*n+1)
      let theta := fun (q x : E) => ∑' n : ℤ, term q x n
      let logTerm := fun (x : E) (n : ℕ) => (-1:E)^n * (337*x)^(n+1) / (↑(n+1) : E)
      let tau := fun (x : E) => (∑' n : ℕ, logTerm x n) / 337
      (∃ z : PadicInt 337, IsPrimitiveRoot z 7) ∧ ∀ t : ℕ,
        let a := 16 * 337^(7*t+1)
        ∃ b : ℕ, b.Prime ∧ a ≤ b ∧ b % 337 = 1 ∧ Nat.Coprime a b ∧
          ∃ q : Padic 337, tate q (freyJ a b) ∧ ‖q‖ = (337 : ℝ)⁻¹ ^ (14*t+2) ∧
            let Q := algebraMap (Padic 337) E q
            ∃ r : E, r^14 = Q ∧ ∃ hr : 0 < ‖r‖,
              let W := (IsUltrametricDist.closedBall_openAddSubgroup E hr).toAddSubgroup
              let ratio := fun (y z : E) (i j : ℕ) => theta Q (y^i*z) / theta Q (y^j*z)
              let values : Set E := {x |
                (∃ y : E, y^14 = Q ∧ x = tau y) ∨
                ∃ (y : E) (z : PadicInt 337) (i j : ℕ), y^14 = Q ∧
                  IsPrimitiveRoot z 7 ∧ i < j ∧ j ≤ 3 ∧ x = tau (ratio y (emb z) i j)}
              let C := (AddSubgroup.closure {x : E |
                ∃ (s : PadicInt 337) (v : E), v ∈ values ∧ x = emb s * v}).topologicalClosure
              (∀ (y : E) (z : PadicInt 337), y^14 = Q → IsPrimitiveRoot z 7 →
                Summable (logTerm y) ∧
                (∀ i : ℕ, i ≤ 3 → Summable (term Q (y^i*emb z)) ∧ theta Q (y^i*emb z) ≠ 0) ∧
                ∀ i j : ℕ, i < j → j ≤ 3 → Summable (logTerm (ratio y (emb z) i j))) ∧
              C ≤ W ∧ 337^(21*t) ≤ C.relIndex W ∧ C.relIndex W ≤ 337^(21*t+3) := by
  classical
  let : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  refine ⟨TameExt337, tame_normedField, tame_normedAlgebra, tame_complete, tame_ultrametric,
    tame_charZero, tame_finrank, pi0, pi0_pow_seven, exists_prim_root_7_padicInt, ?_⟩
  obtain ⟨z₀, hz₀⟩ := exists_prim_root_7_padicInt
  intro t
  obtain ⟨b, hb_prime, hab_le, hb_mod, hcop⟩ := exists_frey_prime t
  obtain ⟨q, uq, hq0, hq1, he_s, hu_m, hu_ne, htate_eq, hq_norm, huq_sub, hq_factor⟩ :=
    exists_tate_param t b hb_mod
  obtain ⟨alpha, hα, hα14⟩ := exists_fourteenth_root_unit uq huq_sub
  have hq_factor' : q = (337 : Padic 337) ^ (14 * t + 2) * ((alpha ^ 14 : PadicInt 337) : Padic 337) := by
    rw [hα14]; exact hq_factor
  obtain ⟨hr_pos, hr14, hconv, hC_le_W, hC_lo, hC_hi⟩ :=
    full_orbit_bounds_at_t z₀ hz₀ t alpha hα q hq_factor'
  refine ⟨b, hb_prime, hab_le, hb_mod, hcop, q,
    ⟨hq0, hq1, he_s, hu_m, hu_ne, htate_eq⟩, hq_norm,
    (337 : TameExt337) ^ t * emb337 alpha * pi0, hr14, hr_pos, hconv, hC_le_W, hC_lo, hC_hi⟩

