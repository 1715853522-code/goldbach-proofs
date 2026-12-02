import Mathlib

/-!
# Erdős problem 1152: almost everywhere divergence of polynomial interpolation

For every node array in the segment from -1 to 1 and every relative excess degree tending to
zero there is a continuous function such that every interpolating polynomial sequence within
the degree budget fails to converge to it almost everywhere.

This file is a single-file port to the pinned Mathlib of the public formal development
https://github.com/peilinliu66-dev/jsp957-erdos1152-formalization
at commit 4b34f9fbbcc6783a74176a40ff6df3e969ab44d6 (proof source 5f77404a2c8869efa1797a93862d5da170925977),
submitted there by peilinliu66-dev as JSP-000957. That repository records that its argument
continues a manuscript, Almost everywhere divergence of polynomial interpolation with
sublinear excess degree (Zenodo record 22549777), whose earlier public attribution is to
Qiyuan Gu, and that the mathematical sources include Erdős and Vértesi, Olevskii and
Ulanovskii, and Privalov. All mathematical content and the original formalization are due to
those authors. The changes made here are: merging the 104 modules in dependency order,
removing comments, renaming a few identifiers, repairing proofs for interface changes in the
pinned Mathlib, and adding the final bridge to the frozen statement.
-/

section
open Polynomial

namespace Erdos1152

noncomputable def nodePolynomial (Y : Finset ℝ) : ℝ[X] :=
  ∏ y ∈ Y, (X - C y)

theorem nodePolynomial_monic (Y : Finset ℝ) : (nodePolynomial Y).Monic := by
  exact monic_prod_X_sub_C id Y

@[simp] theorem nodePolynomial_natDegree (Y : Finset ℝ) :
    (nodePolynomial Y).natDegree = Y.card := by
  simp [nodePolynomial, natDegree_prod_of_monic, monic_X_sub_C]

@[simp] theorem nodePolynomial_eval (Y : Finset ℝ) (x : ℝ) :
    (nodePolynomial Y).eval x = ∏ y ∈ Y, (x - y) := by
  simp only [nodePolynomial, eval_prod, eval_sub, eval_X, eval_C]

theorem nodePolynomial_dvd_iff (Y : Finset ℝ) (p : ℝ[X]) :
    nodePolynomial Y ∣ p ↔ ∀ y ∈ Y, p.eval y = 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  change (Y.val.map fun y => X - C y).prod ∣ p ↔ _
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hp]
  rw [Finset.val_le_iff_val_subset]
  constructor
  · intro h y hy
    exact (mem_roots hp).1 (h hy)
  · intro h y hy
    exact (mem_roots hp).2 (h y hy)

theorem interpolation_correction (Y : Finset ℝ) (b p : ℝ[X]) (d : ℕ)
    (hb : b.natDegree  ≤  Y.card + d) (hp : p.natDegree  ≤  Y.card + d)
    (h : ∀ y ∈ Y, p.eval y = b.eval y) :
    ∃ q : ℝ[X], p = b + nodePolynomial Y * q ∧ q.natDegree  ≤  d := by
  have hdvd : nodePolynomial Y ∣ p - b := by
    apply (nodePolynomial_dvd_iff Y _).2
    intro y hy
    simp [h y hy]
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, ?_, ?_⟩
  · linear_combination hq
  · by_cases hq0 : q = 0
    · simp [hq0]
    have hdeg := natDegree_sub_le_of_le hp hb
    rw [hq, (nodePolynomial_monic Y).natDegree_mul' hq0,
      nodePolynomial_natDegree] at hdeg
    omega

theorem degree_budget_after_removal (X S : Finset ℝ) (r : ℕ) :
    X.card + r = (X \ S).card + (r + (X ∩ S).card) := by
  have := Finset.card_sdiff_add_card_inter X S
  omega

end Erdos1152
end

section
open Polynomial MeasureTheory Set Filter Topology

namespace Erdos1152

def RemezInequality : Prop :=
  ∀ (p : ℝ[X]) (E : Set ℝ) (H : ℝ), MeasurableSet E → E  ⊆  Icc (-1) 1 →
    0 < volume.real E → 0  ≤  H → (∀ x ∈ E, |p.eval x|  ≤  H) →
    ∀ z ∈ Icc (-1) 1, |p.eval z|  ≤  H * (8 / volume.real E) ^ p.natDegree

def RemezChebyshevInequality : Prop :=
  ∀ (p : ℝ[X]) (E : Set ℝ) (H : ℝ), MeasurableSet E → E  ⊆  Icc (-1) 1 →
    0 < volume.real E → 0  ≤  H → (∀ x ∈ E, |p.eval x|  ≤  H) →
    ∀ z ∈ Icc (-1) 1, |p.eval z|  ≤ 
      H * (Polynomial.Chebyshev.T ℝ (p.natDegree : ℤ)).eval (4 / volume.real E - 1)

private lemma chebyshev_le_two_mul_pow (n : ℕ) {x : ℝ} (hx : 1  ≤  x) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x  ≤  (2 * x) ^ n := by
  have ht : 0  ≤  (n : ℝ) * Real.arcosh x := mul_nonneg (Nat.cast_nonneg _) (Real.arcosh_nonneg hx)
  have he : Real.exp (Real.arcosh x)  ≤  2 * x := by
    rw [Real.exp_arcosh hx]
    have hs : Real.sqrt (x ^ 2 - 1)  ≤  x := by
      apply (Real.sqrt_le_left (by linarith)).mpr
      linarith
    linarith
  calc
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x = Real.cosh ((n : ℝ) * Real.arcosh x) := by
      conv_lhs => rw [← Real.cosh_arcosh hx]
      simp only [Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast]
    _  ≤  Real.exp ((n : ℝ) * Real.arcosh x) := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.mpr (show -((n : ℝ) * Real.arcosh x)  ≤  (n : ℝ) * Real.arcosh x by linarith)
      linarith
    _ = Real.exp (Real.arcosh x) ^ n := Real.exp_nat_mul _ _
    _  ≤  (2 * x) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem remezInequality_of_chebyshev (hR : RemezChebyshevInequality) : RemezInequality := by
  intro p E H hE hEsub hEpos hH hp z hz
  have hE2 : volume.real E  ≤  2 := by
    convert measureReal_mono (μ := volume) hEsub (by simp) using 1
    norm_num
  have hx : 1  ≤  4 / volume.real E - 1 := by
    have : 2  ≤  4 / volume.real E := (le_div_iff₀ hEpos).mpr (by linarith)
    linarith
  have hb := chebyshev_le_two_mul_pow p.natDegree hx
  have hc : 2 * (4 / volume.real E - 1)  ≤  8 / volume.real E := by ring_nf; linarith
  exact (hR p E H hE hEsub hEpos hH hp z hz).trans
    (mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_left₀ (by linarith) hc _)) hH)

noncomputable def cardinalPolynomial (Y : Finset ℝ) (z : ℝ) : ℝ[X] :=
  nodePolynomial (Y.erase z) * C ((nodePolynomial (Y.erase z)).eval z)⁻¹

private lemma nodePolynomial_erase_eval_ne_zero (Y : Finset ℝ) (z : ℝ) :
    (nodePolynomial (Y.erase z)).eval z ≠ 0 := by
  classical
  rw [nodePolynomial_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro y hy
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm

theorem cardinal_factorization (Y : Finset ℝ) (z : ℝ) (hz : z ∈ Y)
    (p : ℝ[X]) (d : ℕ) (hp : p.natDegree  ≤  Y.card + d)
    (hpz : p.eval z = 1) (hzero : ∀ y ∈ Y.erase z, p.eval y = 0) :
    ∃ T : ℝ[X], p = cardinalPolynomial Y z * T ∧ T.eval z = 1 ∧ T.natDegree  ≤  d + 1 := by
  classical
  obtain ⟨q, hq⟩ := (nodePolynomial_dvd_iff (Y.erase z) p).mpr hzero
  let c := (nodePolynomial (Y.erase z)).eval z
  have hc : c ≠ 0 := nodePolynomial_erase_eval_ne_zero Y z
  have hq0 : q ≠ 0 := by
    intro h
    simp [hq, h] at hpz
  refine ⟨C c * q, ?_, ?_, ?_⟩
  · change p = (nodePolynomial (Y.erase z) * C c⁻¹) * (C c * q)
    rw [mul_assoc, ← mul_assoc (C c⁻¹), ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    exact hq
  · rw [eval_mul, eval_C]
    simpa only [hq, eval_mul] using hpz
  · have hdeg : p.natDegree = (Y.erase z).card + q.natDegree := by
      rw [hq, (nodePolynomial_monic _).natDegree_mul' hq0, nodePolynomial_natDegree]
    have hcY : (Y.erase z).card + 1 = Y.card := Finset.card_erase_add_one hz
    calc
      (C c * q).natDegree  ≤  q.natDegree := natDegree_C_mul_le _ _
      _  ≤  d + 1 := by omega

theorem low_set_measure_lt_of_remez (hR : RemezInequality)
    (b T : ℝ[X]) (E : Set ℝ) (z H B μ : ℝ)
    (hE : MeasurableSet E) (hEsub : E  ⊆  Icc (-1) 1)
    (hz : z ∈ Icc (-1) 1) (hTz : T.eval z = 1)
    (hH : 0  ≤  H) (hB : 0 < B) (hμ : 0 < μ)
    (hgrowth : ∀ x ∈ E, B  ≤  |b.eval x|)
    (hsmall : H / B * (8 / μ) ^ T.natDegree < 1) :
    volume.real {x ∈ E | |(b * T).eval x|  ≤  H} < μ := by
  let L := {x ∈ E | |(b * T).eval x|  ≤  H}
  have hpmeas : MeasurableSet {x : ℝ | |(b * T).eval x|  ≤  H} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hLm : MeasurableSet L := hE.inter hpmeas
  have hLs : L  ⊆  Icc (-1) 1 := fun x hx => hEsub hx.1
  by_contra h
  have hlarge : μ  ≤  volume.real L := le_of_not_gt h
  have hlpos : 0 < volume.real L := hμ.trans_le hlarge
  have hbound : ∀ x ∈ L, |T.eval x|  ≤  H / B := by
    intro x hx
    apply (le_div_iff₀ hB).mpr
    have hp : |b.eval x| * |T.eval x|  ≤  H := by simpa [eval_mul, abs_mul] using hx.2
    nlinarith [hgrowth x hx.1, abs_nonneg (T.eval x)]
  have hr := hR T L (H / B) hLm hLs hlpos (div_nonneg hH hB.le) hbound z hz
  rw [hTz, abs_one] at hr
  have hpow : (8 / volume.real L) ^ T.natDegree  ≤  (8 / μ) ^ T.natDegree := by
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hμ hlarge) _
  have := mul_le_mul_of_nonneg_left hpow (div_nonneg hH hB.le)
  linarith

theorem eventually_remez_factor_lt_one (d : ℕ → ℕ) (H C η : ℝ)
    (hH : 0 < H) (hC : 0 < C) (hη : 0 < η)
    (hd : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, H / Real.exp (η * (n + 1)) * C ^ d n < 1 := by
  have hlim : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℝ) * Real.log C) atTop (𝓝 0) := by
    simpa using hd.mul_const (Real.log C)
  have he := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))
  have ht1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (η / 2) * (n + 1 : ℝ)) atTop atTop :=
    ht1.const_mul_atTop (by positivity)
  filter_upwards [he, ht.eventually (eventually_gt_atTop (Real.log H))] with n hn hlog
  have hnpos : (0 : ℝ) < n + 1 := by positivity
  have hdn : (d n : ℝ) * Real.log C < (η / 2) * (n + 1) := by
    apply (div_lt_iff₀ hnpos).mp
    simpa [div_mul_eq_mul_div] using hn
  have hl : Real.log H - η * (n + 1) + (d n : ℝ) * Real.log C < 0 := by linarith
  rw [← Real.exp_log hH, ← Real.exp_log hC, ← Real.exp_nat_mul,
    ← Real.exp_sub, ← Real.exp_add, Real.exp_lt_one_iff]
  exact hl

theorem eventually_cardinal_amplification (hR : RemezChebyshevInequality)
    (rows : ℕ → ℕ) (hrows : Tendsto rows atTop atTop)
    (Y : ℕ → Finset ℝ) (z : ℕ → ℝ) (d : ℕ → ℕ) (E : ℕ → Set ℝ)
    (hzY : ∀ n, z n ∈ Y n) (hz : ∀ n, z n ∈ Icc (-1) 1)
    (hE : ∀ n, MeasurableSet (E n)) (hEsub : ∀ n, E n  ⊆  Icc (-1) 1)
    (H η μ : ℝ) (hH : 0 < H) (hη : 0 < η) (hμ : 0 < μ) (hμ2 : μ  ≤  2)
    (hd : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (hgrowth : ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
      Real.exp (η * (rows n + 1))  ≤  |(cardinalPolynomial (Y n) (z n)).eval x|) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ[X], p.natDegree  ≤  (Y n).card + d (rows n) →
      p.eval (z n) = 1 → (∀ y ∈ (Y n).erase (z n), p.eval y = 0) →
      volume.real {x ∈ E n | |p.eval x|  ≤  H} < μ := by
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hd1 : Tendsto (fun n => ((d n + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [add_div, one_div] using hd.add (tendsto_inv_atTop_zero.comp ht)
  have hsmall := eventually_remez_factor_lt_one (fun n => d n + 1) H (8 / μ) η
    hH (by positivity) hη hd1
  filter_upwards [hgrowth, hrows.eventually hsmall] with n hgn hsn
  intro p hp hpz hpzero
  obtain ⟨T, hfactor, hTz, hTd⟩ := cardinal_factorization (Y n) (z n) (hzY n) p (d (rows n)) hp hpz hpzero
  rw [hfactor]
  apply low_set_measure_lt_of_remez (remezInequality_of_chebyshev hR) _ T (E n) (z n) H (Real.exp (η * (rows n + 1))) μ
    (hE n) (hEsub n) (hz n) hTz hH.le (Real.exp_pos _) hμ hgn
  have hC : 1  ≤  8 / μ := (le_div_iff₀ hμ).mpr (by linarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hTd)
    (by positivity)) hsn

theorem eventually_cardinal_amplification_of_measure_convergence
    (hR : RemezChebyshevInequality)
    (rows : ℕ → ℕ) (hrows : Tendsto rows atTop atTop)
    (Y : ℕ → Finset ℝ) (z : ℕ → ℝ) (d : ℕ → ℕ) (A : Set ℝ) (E : ℕ → Set ℝ)
    (hzY : ∀ n, z n ∈ Y n) (hz : ∀ n, z n ∈ Icc (-1) 1)
    (hAsub : A  ⊆  Icc (-1) 1)
    (hE : ∀ n, MeasurableSet (E n)) (hEsub : ∀ n, E n  ⊆  A)
    (H η : ℝ) (hH : 0 < H) (hη : 0 < η)
    (hd : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (hbad : Tendsto (fun n => volume.real (A \ E n)) atTop (𝓝 0))
    (hgrowth : ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
      Real.exp (η * (rows n + 1))  ≤  |(cardinalPolynomial (Y n) (z n)).eval x|)
    (μ : ℝ) (hμ : 0 < μ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ[X], p.natDegree  ≤  (Y n).card + d (rows n) →
      p.eval (z n) = 1 → (∀ y ∈ (Y n).erase (z n), p.eval y = 0) →
      volume.real {x ∈ A | |p.eval x|  ≤  H} < μ := by
  let ε := min (μ / 2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have he := eventually_cardinal_amplification hR rows hrows Y z d E hzY hz hE
    (fun n => (hEsub n).trans hAsub) H η ε hH hη hε
    ((min_le_right _ _).trans (by norm_num)) hd hgrowth
  filter_upwards [he, hbad.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < μ / 2))]
    with n hn hbn
  intro p hp hpz hpzero
  have hsmall := hn p hp hpz hpzero
  have hcover : {x ∈ A | |p.eval x|  ≤  H}  ⊆ 
      {x ∈ E n | |p.eval x|  ≤  H} ∪ (A \ E n) := by
    intro x hx
    by_cases he : x ∈ E n
    · exact Or.inl ⟨he, hx.2⟩
    · exact Or.inr ⟨hx.1, he⟩
  have hfinite : volume ({x ∈ E n | |p.eval x|  ≤  H} ∪ (A \ E n)) ≠ ⊤ :=
    measure_ne_top_of_subset (show _  ⊆  Icc (-1) 1 from
      fun x hx => hx.elim (fun h => hAsub (hEsub n h.1)) (fun h => hAsub h.1)) (by simp)
  have hb := (measureReal_mono hcover hfinite).trans (measureReal_union_le _ _)
  have heμ : ε  ≤  μ / 2 := min_le_left _ _
  linarith

end Erdos1152
end

section
open Polynomial

namespace Erdos1152

abbrev Segment := Set.Icc (-1 : ℝ) 1
abbrev ContinuousFunction := C(Segment, ℝ)

instance : Nonempty Segment := ⟨⟨0, by constructor <;> norm_num⟩⟩

structure NodeArray where
  node : (n : ℕ) → Fin (n + 1) → Segment
  injective : ∀ n, Function.Injective (node n)

namespace NodeArray

def Interpolates (X : NodeArray) (r : ℕ → ℕ) (f : ContinuousFunction)
    (n : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree  ≤  n + 1 + r n ∧ ∀ i, p.eval (X.node n i : ℝ) = f (X.node n i)

noncomputable def lagrange (X : NodeArray) (n : ℕ) (f : ContinuousFunction) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i => (X.node n i : ℝ)) (fun i => f (X.node n i))

theorem nodes_injective (X : NodeArray) (n : ℕ) :
    Function.Injective (fun i => (X.node n i : ℝ)) :=
  Subtype.val_injective.comp (X.injective n)

theorem lagrange_eval (X : NodeArray) (n : ℕ) (f : ContinuousFunction) (i : Fin (n + 1)) :
    (X.lagrange n f).eval (X.node n i : ℝ) = f (X.node n i) := by
  exact Lagrange.eval_interpolate_at_node _ (X.nodes_injective n).injOn (Finset.mem_univ i)

theorem lagrange_natDegree (X : NodeArray) (n : ℕ) (f : ContinuousFunction) :
    (X.lagrange n f).natDegree  ≤  n := by
  apply natDegree_le_of_degree_le
  simpa [lagrange] using Lagrange.degree_interpolate_le (s := Finset.univ)
    (fun i => f (X.node n i))
    (X.nodes_injective n).injOn

theorem lagrange_interpolates (X : NodeArray) (r : ℕ → ℕ) (n : ℕ)
    (f : ContinuousFunction) : X.Interpolates r f n (X.lagrange n f) :=
  ⟨(X.lagrange_natDegree n f).trans (by omega), X.lagrange_eval n f⟩

noncomputable def lagrangeBound (X : NodeArray) (n : ℕ) : ℝ :=
  ∑ i : Fin (n + 1),
    ‖(Lagrange.basis Finset.univ (fun j => (X.node n j : ℝ)) i).toContinuousMapOn Segment‖

theorem lagrangeBound_nonneg (X : NodeArray) (n : ℕ) : 0  ≤  X.lagrangeBound n :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem lagrange_eval_bound (X : NodeArray) (n : ℕ) (f : ContinuousFunction) (x : Segment) :
    |(X.lagrange n f).eval (x : ℝ)|  ≤  X.lagrangeBound n * ‖f‖ := by
  simp only [lagrange, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  calc
    _  ≤  ∑ i : Fin (n + 1), |f (X.node n i)| *
        |(Lagrange.basis Finset.univ (fun j => (X.node n j : ℝ)) i).eval (x : ℝ)| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun i => f (X.node n i) *
          (Lagrange.basis Finset.univ (fun j => (X.node n j : ℝ)) i).eval (x : ℝ)) Finset.univ
    _  ≤  ∑ i : Fin (n + 1), ‖f‖ *
        ‖(Lagrange.basis Finset.univ (fun j => (X.node n j : ℝ)) i).toContinuousMapOn Segment‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul (f.norm_coe_le_norm _) _ (abs_nonneg _) (norm_nonneg f)
      exact ContinuousMap.norm_coe_le_norm
        ((Lagrange.basis Finset.univ (fun j => (X.node n j : ℝ)) i).toContinuousMapOn Segment) x
    _ = _ := by simp [lagrangeBound, Finset.mul_sum, mul_comm]

end NodeArray

end Erdos1152
end

section
open Polynomial Set

namespace Erdos1152

structure FiniteData where
  domain : Finset Segment
  value : Segment → ℝ
  bounded : ∀ x ∈ domain, |value x|  ≤  1

namespace FiniteData

def Extends (a b : FiniteData) : Prop :=
  a.domain  ⊆  b.domain ∧ ∀ x ∈ a.domain, b.value x = a.value x

theorem Extends.refl (a : FiniteData) : a.Extends a := ⟨Subset.rfl, fun _ _ => rfl⟩

theorem Extends.trans {a b c : FiniteData} (hab : a.Extends b) (hbc : b.Extends c) :
    a.Extends c := by
  refine ⟨hab.1.trans hbc.1, fun x hx => ?_⟩
  rw [hbc.2 x (hab.1 hx), hab.2 x hx]

theorem exists_continuous_extension (a : FiniteData) :
    ∃ g : ContinuousFunction, ‖g‖  ≤  1 ∧ ∀ x ∈ a.domain, g x = a.value x := by
  let f : C(a.domain, ℝ) := ⟨fun x => a.value x, continuous_of_discreteTopology⟩
  have hf : ∀ x : a.domain, f x ∈ Icc (-1 : ℝ) 1 := by
    intro x
    exact abs_le.mp (a.bounded x x.property)
  obtain ⟨g, hg, he⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding hf
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by constructor <;> norm_num⟩)
    a.domain.finite_toSet.isClosed.isClosedEmbedding_subtypeVal
  refine ⟨g, ?_, ?_⟩
  · exact (ContinuousMap.norm_le g (by norm_num)).mpr (fun x => abs_le.mpr (hg x))
  · intro x hx
    exact congrFun he (⟨x, hx⟩ : a.domain)

noncomputable def append (a : FiniteData) (T : Finset Segment) (v : Segment → ℝ)
    (hv : ∀ x ∈ T \ a.domain, |v x|  ≤  1) : FiniteData where
  domain := a.domain ∪ T
  value x := if x ∈ a.domain then a.value x else v x
  bounded x hx := by
    classical
    by_cases ha : x ∈ a.domain
    · simpa [ha] using a.bounded x ha
    · have hxT : x ∈ T := (Finset.mem_union.mp hx).resolve_left ha
      simpa [ha] using hv x (Finset.mem_sdiff.mpr ⟨hxT, ha⟩)

theorem extends_append (a : FiniteData) (T : Finset Segment) (v : Segment → ℝ)
    (hv : ∀ x ∈ T \ a.domain, |v x|  ≤  1) : a.Extends (a.append T v hv) := by
  classical
  exact ⟨Finset.subset_union_left, fun x hx => by simp [append, hx]⟩

theorem append_new_value (a : FiniteData) (T : Finset Segment) (v : Segment → ℝ)
    (hv : ∀ x ∈ T \ a.domain, |v x|  ≤  1) {x : Segment} (hx : x ∉ a.domain) :
    (a.append T v hv).value x = v x := by
  classical
  simp [append, hx]

end FiniteData

end Erdos1152
end

section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace Erdos1152

def commonLowSet (s : Finset ℕ) (p : ℕ → ℝ[X]) (H : ℝ) : Set ℝ :=
  Segment ∩ {x | ∀ n ∈ s, |(p n).eval x|  ≤  H}

theorem commonLowSet_measurable (s : Finset ℕ) (p : ℕ → ℝ[X]) (H : ℝ) :
    MeasurableSet (commonLowSet s p H) := by
  have he : {x : ℝ | ∀ n ∈ s, |(p n).eval x|  ≤  H} =
      ⋂ n ∈ s, {x | |(p n).eval x|  ≤  H} := by ext x; simp
  unfold commonLowSet
  rw [he]
  exact measurableSet_Icc.inter (MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => isClosed_le (p n).continuous.abs continuous_const |>.measurableSet)

theorem commonLowSet_measure_ne_top (s : Finset ℕ) (p : ℕ → ℝ[X]) (H : ℝ) :
    volume (commonLowSet s p H) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left (by simp [Segment])

def FiniteObstruction (X : NodeArray) (r : ℕ → ℕ) (H : ℝ) (δ : ℝ≥0∞)
    (N : ℕ) (f : ContinuousFunction) : Prop :=
  ∃ s : Finset ℕ, (∀ n ∈ s, N  ≤  n) ∧
    ∀ p : ℕ → ℝ[X], (∀ n ∈ s, X.Interpolates r f n (p n)) →
      volume (commonLowSet s p H) < δ

def FiniteAmplification (X : NodeArray) (r : ℕ → ℕ) : Prop :=
  ∀ H : ℝ, 1 < H → ∀ δ : ℝ≥0∞, 0 < δ → ∀ N : ℕ,
    ∃ g : ContinuousFunction, ‖g‖  ≤  1 ∧ FiniteObstruction X r H δ N g

theorem finiteObstruction_interior (X : NodeArray) (r : ℕ → ℕ)
    {H M : ℝ} {δ : ℝ≥0∞} {N : ℕ} {f : ContinuousFunction}
    (hf : FiniteObstruction X r H δ N f) (hHM : M < H) :
    f ∈ interior {g | FiniteObstruction X r M δ N g} := by
  obtain ⟨s, hs, hf⟩ := hf
  let C := 1 + ∑ n ∈ s, X.lagrangeBound n
  have hC : 0 < C := by
    have := Finset.sum_nonneg (fun n (_ : n ∈ s) => X.lagrangeBound_nonneg n)
    dsimp [C]
    linarith
  have hCn (n : ℕ) (hn : n ∈ s) : X.lagrangeBound n  ≤  C := by
    have := Finset.single_le_sum (fun i (_ : i ∈ s) => X.lagrangeBound_nonneg i) hn
    dsimp [C]
    linarith
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds f (div_pos (sub_pos.mpr hHM) hC)) ?_
  intro g hg
  refine ⟨s, hs, ?_⟩
  intro p hp
  let q := fun n => p n - X.lagrange n (g - f)
  have hq : ∀ n ∈ s, X.Interpolates r f n (q n) := by
    intro n hn
    refine ⟨?_, ?_⟩
    · simpa only [q, max_self] using natDegree_sub_le_of_le (hp n hn).1
        ((X.lagrange_natDegree n (g - f)).trans (show n  ≤  n + 1 + r n by omega))
    intro i
    simp [q, eval_sub, X.lagrange_eval, (hp n hn).2 i]
  apply lt_of_le_of_lt (measure_mono ?_) (hf q hq)
  rintro x ⟨hx, hpx⟩
  refine ⟨hx, fun n hn => ?_⟩
  have hg' : ‖g - f‖ < (H - M) / C := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hg
  have hsmall : |(X.lagrange n (g - f)).eval x| < H - M := by
    calc
      _  ≤  X.lagrangeBound n * ‖g - f‖ := X.lagrange_eval_bound n (g - f) ⟨x, hx⟩
      _  ≤  C * ‖g - f‖ := mul_le_mul_of_nonneg_right (hCn n hn) (norm_nonneg _)
      _ < H - M := by nlinarith [(lt_div_iff₀ hC).mp hg']
  have htriangle := abs_sub ((p n).eval x) ((X.lagrange n (g - f)).eval x)
  change |(p n - X.lagrange n (g - f)).eval x|  ≤  H
  rw [eval_sub]
  linarith [hpx n hn]

end Erdos1152
end

section
open Polynomial Set

namespace Erdos1152

noncomputable def lowBoundaryCover (p : ℝ[X]) (H : ℝ) : Finset ℝ :=
  if p.natDegree = 0 then ∅
  else (p - C H).roots.toFinset ∪ (p - C (-H)).roots.toFinset

theorem lowBoundaryCover_card (p : ℝ[X]) (H : ℝ) :
    (lowBoundaryCover p H).card  ≤  2 * p.natDegree := by
  classical
  unfold lowBoundaryCover
  split_ifs with hp
  · simp
  · calc
      _  ≤  (p - C H).roots.toFinset.card + (p - C (-H)).roots.toFinset.card :=
        Finset.card_union_le _ _
      _  ≤  (p - C H).natDegree + (p - C (-H)).natDegree := add_le_add
          ((p - C H).roots.toFinset_card_le.trans (p - C H).card_roots')
          ((p - C (-H)).roots.toFinset_card_le.trans (p - C (-H)).card_roots')
      _ = _ := by simp; omega

theorem low_frontier_subset (p : ℝ[X]) (H : ℝ) :
    frontier {x : ℝ | |p.eval x|  ≤  H}  ⊆  (lowBoundaryCover p H : Set ℝ) := by
  classical
  by_cases hp : p.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hp
    rw [he]
    by_cases h : |p.coeff 0|  ≤  H <;> simp [h]
  · intro x hx
    have hlevel : |p.eval x| = H := by
      have := p.continuous.abs.frontier_preimage_subset (Iic H) hx
      simpa only [frontier_Iic, mem_preimage, mem_singleton_iff] using this
    have hpC (a : ℝ) : p - C a ≠ 0 := by
      intro h
      have := sub_eq_zero.mp h
      apply hp
      rw [this, natDegree_C]
    simp only [lowBoundaryCover, if_neg hp, Finset.coe_union, mem_union,
      Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hpC H), mem_roots (hpC (-H)),
      IsRoot, eval_sub, eval_C, sub_eq_zero]
    by_cases h : 0  ≤  p.eval x
    · left
      simpa [abs_of_nonneg h] using hlevel
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hlevel
      linarith

theorem commonLowSet_boundary_cover (s : Finset ℕ) (p : ℕ → ℝ[X]) (H : ℝ) :
    ∃ B : Finset ℝ, frontier (commonLowSet s p H)  ⊆  (B : Set ℝ) ∧
      B.card  ≤  2 + 2 * ∑ n ∈ s, (p n).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{-1, 1}, ?_, ?_⟩
    · simp only [commonLowSet, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        ofPred_true, inter_univ]
      rw [frontier_Icc]
      · simp
      · norm_num
    · norm_num
  | @insert n s hn ih =>
    obtain ⟨B, hB, hc⟩ := ih
    refine ⟨B ∪ lowBoundaryCover (p n) H, ?_, ?_⟩
    · have he : commonLowSet (insert n s) p H =
          commonLowSet s p H ∩ {x | |(p n).eval x|  ≤  H} := by
        ext x
        simp [commonLowSet]
        tauto
      rw [he]
      intro x hx
      rcases frontier_inter_subset _ _ hx with hx | hx
      · exact Finset.mem_union.mpr (Or.inl (hB hx.1))
      · exact Finset.mem_union.mpr (Or.inr (low_frontier_subset (p n) H hx.2))
    · have hb := lowBoundaryCover_card (p n) H
      have hu := Finset.card_union_le B (lowBoundaryCover (p n) H)
      rw [Finset.sum_insert hn]
      omega

end Erdos1152
end

section
open Polynomial MeasureTheory Set

namespace Erdos1152

structure Stage (X : NodeArray) where
  rows : Finset ℕ
  data : FiniteData
  nodes_mem : ∀ n ∈ rows, ∀ i, X.node n i ∈ data.domain

namespace Stage

def empty (X : NodeArray) : Stage X where
  rows := ∅
  data := ⟨∅, fun _ => 0, by simp⟩
  nodes_mem := by simp

def Extends {X : NodeArray} (S T : Stage X) : Prop :=
  S.rows  ⊆  T.rows ∧ S.data.Extends T.data

def Above {X : NodeArray} (S : Stage X) (N : ℕ) : Prop := ∀ n ∈ S.rows, N  ≤  n

def Fits {X : NodeArray} (S : Stage X) (r : ℕ → ℕ) (p : ℕ → ℝ[X]) : Prop :=
  ∀ n ∈ S.rows, (p n).natDegree  ≤  n + 1 + r n ∧
    ∀ i, (p n).eval (X.node n i : ℝ) = S.data.value (X.node n i)

theorem Extends.refl {X : NodeArray} (S : Stage X) : S.Extends S :=
  ⟨Subset.rfl, FiniteData.Extends.refl S.data⟩

theorem Extends.trans {X : NodeArray} {S T U : Stage X}
    (hST : S.Extends T) (hTU : T.Extends U) : S.Extends U :=
  ⟨hST.1.trans hTU.1, hST.2.trans hTU.2⟩

theorem Fits.restrict {X : NodeArray} {S T : Stage X} {r : ℕ → ℕ} {p : ℕ → ℝ[X]}
    (hp : T.Fits r p) (hST : S.Extends T) : S.Fits r p := by
  intro n hn
  refine ⟨(hp n (hST.1 hn)).1, fun i => ?_⟩
  rw [(hp n (hST.1 hn)).2 i, hST.2.2 _ (S.nodes_mem n hn i)]

theorem Extends.lowSet_subset {X : NodeArray} {S T : Stage X} (hST : S.Extends T)
    (p : ℕ → ℝ[X]) (H : ℝ) : commonLowSet T.rows p H  ⊆  commonLowSet S.rows p H := by
  rintro x ⟨hx, hpx⟩
  exact ⟨hx, fun n hn => hpx n (hST.1 hn)⟩

theorem boundary_cover {X : NodeArray} (S : Stage X) (r : ℕ → ℕ)
    (p : ℕ → ℝ[X]) (hp : S.Fits r p) (H : ℝ) :
    ∃ B : Finset ℝ, frontier (commonLowSet S.rows p H)  ⊆  (B : Set ℝ) ∧
      B.card  ≤  2 + 2 * ∑ n ∈ S.rows, (n + 1 + r n) := by
  obtain ⟨B, hB, hc⟩ := commonLowSet_boundary_cover S.rows p H
  refine ⟨B, hB, hc.trans ?_⟩
  gcongr with n hn
  exact (hp n hn).1

theorem continuous_extension_fits {X : NodeArray} (S : Stage X) (r : ℕ → ℕ) :
    ∃ g : ContinuousFunction, ‖g‖  ≤  1 ∧ ∀ p : ℕ → ℝ[X],
      (∀ n ∈ S.rows, X.Interpolates r g n (p n)) → S.Fits r p := by
  obtain ⟨g, hg, he⟩ := S.data.exists_continuous_extension
  refine ⟨g, hg, fun p hp n hn => ⟨(hp n hn).1, fun i => ?_⟩⟩
  rw [(hp n hn).2 i, he _ (S.nodes_mem n hn i)]

end Stage

end Erdos1152
end

section
open Polynomial MeasureTheory Set

namespace Erdos1152

def LocalIntervalData (X : NodeArray) (r : ℕ → ℕ) (H c a b : ℝ) : Prop :=
  ∀ S : Finset Segment, ∀ N : ℕ, ∃ n  ≥  N, ∃ v : Segment → ℝ,
    (∀ i, X.node n i ∉ S → |v (X.node n i)|  ≤  1) ∧
    ∀ p : ℝ[X], p.natDegree  ≤  n + 1 + r n →
      (∀ i, X.node n i ∉ S → p.eval (X.node n i : ℝ) = v (X.node n i)) →
      volume.real ({x | |p.eval x|  ≤  H} ∩ Ioo a b)  ≤  (1 - c) * volume.real (Ioo a b)

def LocalAmplification (X : NodeArray) (r : ℕ → ℕ) : Prop :=
  ∀ H : ℝ, 1 < H → ∃ c : ℝ, 0 < c ∧ c  ≤  1 ∧
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ ε > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧ LocalIntervalData X r H c (x - h) (x + h)

theorem LocalIntervalData.extend (X : NodeArray) (r : ℕ → ℕ) (H c a b : ℝ)
    (hlocal : LocalIntervalData X r H c a b) (N : ℕ) (S : Stage X) (hS : S.Above N) :
    ∃ T : Stage X, S.Extends T ∧ T.Above N ∧
      ∀ p : ℕ → ℝ[X], T.Fits r p →
        volume.real (commonLowSet T.rows p H ∩ Ioo a b)  ≤  (1 - c) * volume.real (Ioo a b) := by
  classical
  obtain ⟨n, hn, v, hv, hforce⟩ := hlocal S.data.domain N
  let Y := Finset.univ.image (X.node n)
  have hv' : ∀ x ∈ Y \ S.data.domain, |v x|  ≤  1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
    exact hv i (Finset.mem_sdiff.mp hx).2
  let D := S.data.append Y v hv'
  let T : Stage X := {
    rows := insert n S.rows
    data := D
    nodes_mem := by
      intro m hm i
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      · exact Finset.mem_union.mpr (Or.inl (S.nodes_mem m hm i)) }
  have hST : S.Extends T := ⟨Finset.subset_insert _ _, S.data.extends_append Y v hv'⟩
  refine ⟨T, hST, ?_, fun p hp => ?_⟩
  · intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hn
    · exact hS m hm
  · have hpn := hp n (Finset.mem_insert_self _ _)
    have hnvalues : ∀ i, X.node n i ∉ S.data.domain →
        (p n).eval (X.node n i : ℝ) = v (X.node n i) := by
      intro i hi
      rw [hpn.2 i]
      exact S.data.append_new_value Y v hv' hi
    apply le_trans (measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_right (by simp)))
      (hforce (p n) hpn.1 hnvalues)
    rintro x ⟨hx, hxab⟩
    exact ⟨hx.2 n (Finset.mem_insert_self _ _), hxab⟩

end Erdos1152
end

section
open MeasureTheory Set

namespace Erdos1152

def LocalAmplificationOn (X : NodeArray) (r : ℕ → ℕ) (A : Set ℝ) : Prop :=
  ∀ H : ℝ, 1 < H → ∃ c : ℝ, 0 < c ∧ c  ≤  1 ∧
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), x ∈ A → ∀ ε > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧ LocalIntervalData X r H c (x - h) (x + h)

abbrev LocalAmplificationAbove (X : NodeArray) (r : ℕ → ℕ) (A : Set ℝ) :=
  LocalAmplificationOn X r A

abbrev LocalAmplificationMinimal (X : NodeArray) (r : ℕ → ℕ) (A : Set ℝ) :=
  LocalAmplificationOn X r Aᶜ

theorem LocalIntervalData.mono_fraction {X : NodeArray} {r : ℕ → ℕ} {H c c' a b : ℝ}
    (h : LocalIntervalData X r H c a b) (hc : c'  ≤  c) :
    LocalIntervalData X r H c' a b := by
  intro S N
  obtain ⟨n, hn, v, hv, hp⟩ := h S N
  refine ⟨n, hn, v, hv, fun p hd he => (hp p hd he).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (measureReal_nonneg)

theorem localAmplification_of_above_minimal (X : NodeArray) (r : ℕ → ℕ) (A : Set ℝ)
    (ha : LocalAmplificationAbove X r A) (hm : LocalAmplificationMinimal X r A) :
    LocalAmplification X r := by
  intro H hH
  obtain ⟨ca, hca, hca1, hla⟩ := ha H hH
  obtain ⟨cm, hcm, hcm1, hlm⟩ := hm H hH
  refine ⟨min ca cm, lt_min hca hcm, (min_le_left _ _).trans hca1, ?_⟩
  filter_upwards [hla, hlm] with x hxa hxm
  intro ε hε
  by_cases hx : x ∈ A
  · obtain ⟨h, hh, hhe, hd⟩ := hxa hx ε hε
    exact ⟨h, hh, hhe, hd.mono_fraction (min_le_left _ _)⟩
  · obtain ⟨h, hh, hhe, hd⟩ := hxm hx ε hε
    exact ⟨h, hh, hhe, hd.mono_fraction (min_le_right _ _)⟩

end Erdos1152
end

section
open Polynomial MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace Erdos1152

noncomputable def unassignedNodes (X : NodeArray) (S : Finset Segment) (n : ℕ) : Finset ℝ :=
  ((Finset.univ.image (X.node n)) \ S).image Subtype.val

theorem mem_unassignedNodes (X : NodeArray) (S : Finset Segment) (n : ℕ) (y : ℝ) :
    y ∈ unassignedNodes X S n ↔ ∃ i, X.node n i ∉ S ∧ (X.node n i : ℝ) = y := by
  classical
  simp only [unassignedNodes, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨⟨i, rfl⟩, hi⟩, he⟩
    exact ⟨i, hi, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨X.node n i, ⟨⟨i, rfl⟩, hi⟩, he⟩

theorem unassignedNodes_card (X : NodeArray) (S : Finset Segment) (n : ℕ) :
    n + 1  ≤  (unassignedNodes X S n).card + S.card := by
  classical
  have h := Finset.card_le_card_sdiff_add_card
    (s := Finset.univ.image (X.node n)) (t := S)
  simpa [unassignedNodes, Finset.card_image_of_injective, X.injective n,
    Subtype.val_injective] using h

def CardinalGrowthOn (X : NodeArray) (A : Set ℝ) : Prop :=
  ∀ S : Finset Segment, ∃ rows : ℕ → ℕ, Tendsto rows atTop atTop ∧
    ∃ z : ℕ → ℝ, (∀ n, z n ∈ unassignedNodes X S (rows n)) ∧
    ∃ η : ℝ, 0 < η ∧ ∃ E : ℕ → Set ℝ,
      (∀ n, MeasurableSet (E n) ∧ E n  ⊆  A) ∧
      Tendsto (fun n => volume.real (A \ E n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
        Real.exp (η * (rows n + 1))  ≤ 
          |(cardinalPolynomial (unassignedNodes X S (rows n)) (z n)).eval x|

def CardinalGrowthCover (X : NodeArray) (A : Set ℝ) : Prop :=
  ∃ B : ℕ → Set ℝ, (∀ j, MeasurableSet (B j) ∧ B j  ⊆  Segment ∧ CardinalGrowthOn X (B j)) ∧
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), x ∈ A → ∃ j, x ∈ B j

private theorem sublinear_add_const (r : ℕ → ℕ) (C : ℕ)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((r n + C : ℕ) : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  simpa [add_div, div_eq_mul_inv, add_mul] using
    hr.add ((tendsto_inv_atTop_zero.comp ht).const_mul (C : ℝ))

theorem localIntervalData_of_cardinalGrowth (X : NodeArray) (r : ℕ → ℕ)
    (hR : RemezChebyshevInequality)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (A : Set ℝ) (hAsub : A  ⊆  Segment) (hg : CardinalGrowthOn X A)
    (H a b : ℝ) (hH : 0 < H) (hab : a < b)
    (hfill : volume.real (Ioo a b \ A)  ≤  volume.real (Ioo a b) / 4) :
    LocalIntervalData X r H (1 / 2) a b := by
  classical
  intro S N
  obtain ⟨rows, hrows, z, hz, η, hη, E, hE, hbad, hgrowth⟩ := hg S
  have hzseg (n : ℕ) : z n ∈ Segment := by
    obtain ⟨i, _, he⟩ := (mem_unassignedNodes X S (rows n) (z n)).mp (hz n)
    exact he ▸ (X.node (rows n) i).property
  have hlen : 0 < volume.real (Ioo a b) := by
    rw [Real.volume_real_Ioo_of_le hab.le]
    exact sub_pos.mpr hab
  have he := eventually_cardinal_amplification_of_measure_convergence hR rows hrows
    (fun n => unassignedNodes X S (rows n)) z (fun n => r n + S.card) A E hz hzseg
    hAsub (fun n => (hE n).1) (fun n => (hE n).2) H η hH hη
    (sublinear_add_const r S.card hr) hbad hgrowth (volume.real (Ioo a b) / 4) (by positivity)
  obtain ⟨j, hj, hjN⟩ := (he.and (hrows.eventually (eventually_ge_atTop N))).exists
  let v : Segment → ℝ := fun x => if (x : ℝ) = z j then 1 else 0
  refine ⟨rows j, hjN, v, ?_, ?_⟩
  · intro i hi
    dsimp [v]
    split_ifs <;> norm_num
  · intro p hp hv
    have hdeg : p.natDegree  ≤  (unassignedNodes X S (rows j)).card + (r (rows j) + S.card) := by
      have := unassignedNodes_card X S (rows j)
      omega
    have hpz : p.eval (z j) = 1 := by
      obtain ⟨i, hi, hiZ⟩ := (mem_unassignedNodes X S (rows j) (z j)).mp (hz j)
      simpa [v, hiZ] using hv i hi
    have hpzero : ∀ y ∈ (unassignedNodes X S (rows j)).erase (z j), p.eval y = 0 := by
      intro y hy
      obtain ⟨i, hi, hiy⟩ := (mem_unassignedNodes X S (rows j) y).mp (Finset.mem_of_mem_erase hy)
      simpa [v, hiy, Finset.ne_of_mem_erase hy] using hv i hi
    have hlow := hj p hdeg hpz hpzero
    have hcover : {x | |p.eval x|  ≤  H} ∩ Ioo a b  ⊆ 
        {x ∈ A | |p.eval x|  ≤  H} ∪ (Ioo a b \ A) := by
      intro x hx
      by_cases hxa : x ∈ A
      · exact Or.inl ⟨hxa, hx.1⟩
      · exact Or.inr ⟨hx.2, hxa⟩
    have hf1 : volume {x ∈ A | |p.eval x|  ≤  H} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hx => hAsub hx.1) (by simp [Segment])
    have hf2 : volume (Ioo a b \ A) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (by simp)
    have hb := (measureReal_mono hcover (measure_union_lt_top hf1.lt_top hf2.lt_top).ne).trans
      (measureReal_union_le _ _)
    linarith

theorem ae_small_interval_complement (A : Set ℝ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂volume.restrict A, ∀ ε > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧
        volume.real (Ioo (x - h) (x + h) \ A)  ≤ 
          volume.real (Ioo (x - h) (x + h)) / 4 := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume A 1] with x hx
  have hden := hx (fun _ : ℝ => x) id tendsto_id
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact mem_closedBall_self (by simpa using le_of_lt hh))
  have hr := (ENNReal.continuousAt_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hden
  simp only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one] at hr
  intro ε hε
  have hgt := hr.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have hlt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hratio, hh, hhe⟩ := (hgt.and (hpos.and hlt)).exists
  have hh' : 0 < h := hh
  refine ⟨h, hh', hhe.le, ?_⟩
  have hball : (volume (closedBall x h)).toReal = 2 * h := by
    rw [Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  have hae : (A ∩ Ioo (x - h) (x + h) : Set ℝ) =ᵐ[volume]
      (A ∩ closedBall x h : Set ℝ) := by
    filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := x - h) (b := x + h)] with y hy
    rw [Real.closedBall_eq_Icc]
    have hy' : y ∈ Ioo (x - h) (x + h) ↔ y ∈ Icc (x - h) (x + h) := by
      first | exact hy | exact Iff.of_eq hy
    first | apply propext | skip
    constructor
    · rintro ⟨hyA, hyI⟩
      exact ⟨hyA, hy'.mp hyI⟩
    · rintro ⟨hyA, hyI⟩
      exact ⟨hyA, hy'.mpr hyI⟩
  have hinter : volume.real (A ∩ Ioo (x - h) (x + h)) =
      (volume (A ∩ closedBall x h)).toReal := congrArg ENNReal.toReal (measure_congr hae)
  simp only [id_eq] at hratio
  rw [hball, ← hinter] at hratio
  have hlower := (lt_div_iff₀ (by positivity : 0 < 2 * h)).mp hratio
  have hsum := measureReal_inter_add_sdiff (μ := volume)
    (s := Ioo (x - h) (x + h)) hA (by simp)
  rw [inter_comm, Real.volume_real_Ioo_of_le (by linarith)] at hsum
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  linarith

theorem localAmplificationAbove_of_cardinalGrowthCover (X : NodeArray) (r : ℕ → ℕ)
    (hR : RemezChebyshevInequality)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (A : Set ℝ) (hg : CardinalGrowthCover X A) : LocalAmplificationAbove X r A := by
  obtain ⟨B, hB, hcover⟩ := hg
  have hd (j : ℕ) : ∀ᵐ x ∂volume, x ∈ B j → ∀ ε > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧
        volume.real (Ioo (x - h) (x + h) \ B j)  ≤ 
          volume.real (Ioo (x - h) (x + h)) / 4 :=
    ae_imp_of_ae_restrict (ae_small_interval_complement (B j) (hB j).1)
  have hdall := ae_all_iff.mpr hd
  intro H hH
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [hcover, ae_restrict_of_ae hdall] with x hx hdx
  intro hxa ε hε
  obtain ⟨j, hxj⟩ := hx hxa
  obtain ⟨h, hh, hhe, hfill⟩ := hdx j hxj ε hε
  refine ⟨h, hh, hhe, ?_⟩
  exact localIntervalData_of_cardinalGrowth X r hR hr (B j) (hB j).2.1 (hB j).2.2
    H (x - h) (x + h) (by linarith) (by linarith) hfill

end Erdos1152
end

section
open Polynomial Set
open scoped Classical

namespace Erdos1152.V3

noncomputable def truncatedLogKernel (ε x y : ℝ) : ℝ :=
  Real.log (max ε |x - y|)

theorem continuous_truncatedLogKernel (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => truncatedLogKernel ε p.1 p.2) := by
  unfold truncatedLogKernel
  apply Continuous.log
  · exact continuous_const.max ((continuous_fst.sub continuous_snd).abs)
  · intro p
    exact (lt_of_lt_of_le hε (le_max_left ε |p.1 - p.2|)).ne'

theorem log_abs_nodePolynomial_eval (U : Finset ℝ) (z : ℝ)
    (hz : ∀ y ∈ U, z ≠ y) :
    Real.log |(nodePolynomial U).eval z| = ∑ y ∈ U, Real.log |z - y| := by
  rw [nodePolynomial_eval, Finset.abs_prod]
  exact Real.log_prod (fun y hy => abs_ne_zero.mpr (sub_ne_zero.mpr (hz y hy)))

theorem log_node_product_le_truncated_sum_of_card_bound
    (Y U : Finset ℝ) (hUY : U  ⊆  Y) (z ε : ℝ)
    (hε : 0 < ε) (hε1 : ε  ≤  1) (hz : ∀ y ∈ U, z ≠ y)
    (D : ℕ) (hcard : Y.card  ≤  U.card + D) :
    Real.log |(nodePolynomial U).eval z|  ≤ 
      (∑ y ∈ Y, truncatedLogKernel ε z y) + (D : ℝ) * (-Real.log ε) := by
  classical
  rw [log_abs_nodePolynomial_eval U z hz]
  have hterm : ∀ y : ℝ, 0  ≤  truncatedLogKernel ε z y - Real.log ε := by
    intro y
    exact sub_nonneg.mpr (Real.log_le_log hε (le_max_left ε |z - y|))
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg hUY
    (fun y _ _ => hterm y)
  change (∑ y ∈ U, (truncatedLogKernel ε z y - Real.log ε))  ≤ 
    ∑ y ∈ Y, (truncatedLogKernel ε z y - Real.log ε) at hsubset
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsubset
  have hlog : (∑ y ∈ U, Real.log |z - y|)  ≤ 
      ∑ y ∈ U, truncatedLogKernel ε z y := by
    apply Finset.sum_le_sum
    intro y hy
    exact Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr (hz y hy)))
      (le_max_right ε |z - y|)
  have hεlog : 0  ≤  -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have hc : (Y.card : ℝ)  ≤  (U.card : ℝ) + (D : ℝ) := by exact_mod_cast hcard
  have hcost := mul_le_mul_of_nonneg_right hc hεlog
  nlinarith

end Erdos1152.V3
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V3

private theorem kernel_section_integrable
    (f : Segment × Segment → ℝ) (hf : Continuous f)
    (x : Segment) (μ : ProbabilityMeasure Segment) :
    Integrable (fun t => f (x, t)) (μ : Measure Segment) := by
  have hc : Continuous (fun t : Segment => f (x, t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_kernel_difference_le
    (f : Segment × Segment → ℝ) (hf : Continuous f)
    (μ : ProbabilityMeasure Segment) (x y : Segment) (C : ℝ)
    (hC : ∀ t : Segment, |f (x, t) - f (y, t)|  ≤  C) :
    |(∫ t, f (x, t) ∂(μ : Measure Segment)) -
       ∫ t, f (y, t) ∂(μ : Measure Segment)|  ≤  C := by
  have hbound : ∀ᵐ t ∂(μ : Measure Segment), ‖f (x, t) - f (y, t)‖  ≤  C :=
    Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hC t)
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure Segment)) hbound
  rw [integral_sub (kernel_section_integrable f hf x μ)
    (kernel_section_integrable f hf y μ)] at h
  simpa [Real.norm_eq_abs] using h

theorem weak_convergence_uniform_kernel
    (μs : ℕ → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs atTop (𝓝 μ))
    (f : Segment × Segment → ℝ) (hf : Continuous f) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : Segment,
      |(∫ t, f (x, t) ∂(μs n : Measure Segment)) -
         ∫ t, f (x, t) ∂(μ : Measure Segment)| < ε := by
  intro ε hε
  have huc : UniformContinuous f :=
    CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨A, _, hAfin, hcover⟩ :=
    finite_cover_balls_of_compact
      (isCompact_univ : IsCompact (Set.univ : Set Segment)) hδ
  have hpoint (y : Segment) :
      ∀ᶠ n : ℕ in atTop,
        |(∫ t, f (y, t) ∂(μs n : Measure Segment)) -
           ∫ t, f (y, t) ∂(μ : Measure Segment)| < ε / 4 := by
    let fy : C(Segment, ℝ) :=
      ⟨fun t => f (y, t), hf.comp (continuous_const.prodMk continuous_id)⟩
    have ht := ((ProbabilityMeasure.continuous_integral_continuousMap fy).tendsto μ).comp hμ
    have he := ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
    simpa [Metric.mem_ball, Real.dist_eq, fy] using he
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ y ∈ hAfin.toFinset,
      |(∫ t, f (y, t) ∂(μs n : Measure Segment)) -
         ∫ t, f (y, t) ∂(μ : Measure Segment)| < ε / 4 :=
    (eventually_all_finset hAfin.toFinset).mpr (fun y _ => hpoint y)
  filter_upwards [hfinite] with n hn
  intro x
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ A, dist x y < δ := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover (Set.mem_univ x)
  have hxykernel (t : Segment) : |f (x, t) - f (y, t)|  ≤  ε / 4 := by
    have hd : dist (x, t) (y, t) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxy
    simpa only [Real.dist_eq] using (hmod hd).le
  have hleft := integral_kernel_difference_le f hf (μs n) x y (ε / 4) hxykernel
  have hright := integral_kernel_difference_le f hf μ x y (ε / 4) hxykernel
  have hcenter := hn y (hAfin.mem_toFinset.mpr hy)
  have htri₁ := abs_sub_le
    (∫ t, f (x, t) ∂(μs n : Measure Segment))
    (∫ t, f (y, t) ∂(μs n : Measure Segment))
    (∫ t, f (x, t) ∂(μ : Measure Segment))
  have htri₂ := abs_sub_le
    (∫ t, f (y, t) ∂(μs n : Measure Segment))
    (∫ t, f (y, t) ∂(μ : Measure Segment))
    (∫ t, f (x, t) ∂(μ : Measure Segment))
  rw [abs_sub_comm (∫ t, f (y, t) ∂(μ : Measure Segment))
    (∫ t, f (x, t) ∂(μ : Measure Segment))] at htri₂
  linarith

theorem weak_convergence_uniform_truncated_log
    (μs : ℕ → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs atTop (𝓝 μ)) (τ : ℝ) (hτ : 0 < τ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : Segment,
      |(∫ t : Segment, truncatedLogKernel τ x t ∂(μs n : Measure Segment)) -
         ∫ t : Segment, truncatedLogKernel τ x t ∂(μ : Measure Segment)| < ε := by
  apply weak_convergence_uniform_kernel μs μ hμ
    (fun p : Segment × Segment => truncatedLogKernel τ p.1 p.2)
  exact (continuous_truncatedLogKernel τ hτ).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem exists_probability_weak_subsequence
    (μs : ℕ → ProbabilityMeasure Segment) :
    ∃ (rows : ℕ → ℕ), StrictMono rows ∧
      ∃ μ : ProbabilityMeasure Segment,
        Tendsto (fun j => μs (rows j)) atTop (𝓝 μ) := by
  obtain ⟨μ, _, rows, hrows, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure Segment))).tendsto_subseq
      (fun n => Set.mem_univ (μs n))
  exact ⟨rows, hrows, μ, hlim⟩

noncomputable def empiricalMeasure (X : NodeArray) (n : ℕ) : Measure Segment :=
  ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (X.node n i)

instance empiricalMeasure_isProbabilityMeasure (X : NodeArray) (n : ℕ) :
    IsProbabilityMeasure (empiricalMeasure X n) := by
  constructor
  have hn0 : (n + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hnt : (n + 1 : ℝ≥0∞) ≠ ⊤ := by simp
  simpa [empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply] using
    ENNReal.inv_mul_cancel hn0 hnt

noncomputable def empiricalProbability (X : NodeArray) (n : ℕ) :
    ProbabilityMeasure Segment :=
  ⟨empiricalMeasure X n, inferInstance⟩

theorem integral_empirical (X : NodeArray) (n : ℕ) (f : Segment → ℝ) :
    (∫ t, f t ∂empiricalMeasure X n) =
      (∑ i : Fin (n + 1), f (X.node n i)) / (n + 1 : ℝ) := by
  rw [empiricalMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, ENNReal.toReal_add, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem exists_empirical_weak_subsequence (X : NodeArray) :
    ∃ (rows : ℕ → ℕ), StrictMono rows ∧
      ∃ μ : ProbabilityMeasure Segment,
        Tendsto (fun j => empiricalProbability X (rows j)) atTop (𝓝 μ) :=
  exists_probability_weak_subsequence (empiricalProbability X)

end Erdos1152.V3
end

section
open Polynomial MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V3

noncomputable def finiteLogPotential (Y : Finset ℝ) (N x : ℝ) : ℝ :=
  (∑ y ∈ Y, Real.log |x - y|) / N

theorem measurable_finiteLogPotential (Y : Finset ℝ) (N : ℝ) :
    Measurable (finiteLogPotential Y N) := by
  unfold finiteLogPotential
  fun_prop

theorem exists_surviving_node (X D : Finset ℝ) (V : Set ℝ)
    (hcount : D.card < (X.filter fun x => x ∈ V).card) :
    ∃ z ∈ X \ D, z ∈ V := by
  classical
  by_contra! h
  have hsub : X.filter (fun x => x ∈ V)  ⊆  D := by
    intro z hz
    obtain ⟨hzX, hzV⟩ := Finset.mem_filter.mp hz
    by_contra hzD
    exact h z (Finset.mem_sdiff.mpr ⟨hzX, hzD⟩) hzV
  exact (not_le_of_gt hcount) (Finset.card_le_card hsub)

theorem exists_source_log_bound
    (X D : Finset ℝ) (V : Set ℝ) (N ε b δ : ℝ)
    (hε : 0 < ε) (hε1 : ε  ≤  1)
    (hcount : D.card < (X.filter fun x => x ∈ V).card)
    (htrunc : ∀ z ∈ X, z ∈ V →
      (∑ y ∈ X, truncatedLogKernel ε z y)  ≤  N * (b - δ))
    (hcost : ((D.card : ℝ) + 1) * (-Real.log ε)  ≤  N * δ) :
    ∃ z ∈ X \ D, z ∈ V ∧
      Real.log |(nodePolynomial ((X \ D).erase z)).eval z|  ≤  N * b := by
  classical
  obtain ⟨z, hz, hzV⟩ := exists_surviving_node X D V hcount
  refine ⟨z, hz, hzV, ?_⟩
  have hcard : X.card  ≤  ((X \ D).erase z).card + (D.card + 1) := by
    have h₁ := Finset.card_le_card_sdiff_add_card (s := X) (t := D)
    have h₂ := Finset.card_erase_of_mem hz
    omega
  have hlog := log_node_product_le_truncated_sum_of_card_bound
    X ((X \ D).erase z)
    ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
    z ε hε hε1
    (fun y hy => (Finset.ne_of_mem_erase hy).symm) (D.card + 1) hcard
  have ht := htrunc z (Finset.mem_sdiff.mp hz).1 hzV
  push_cast at hlog
  nlinarith

theorem log_numerator_eq (Y : Finset ℝ) (z x N : ℝ)
    (hz : z ∈ Y) (hx : x ∉ Y) (hN : N ≠ 0) :
    Real.log |(nodePolynomial (Y.erase z)).eval x| =
      N * finiteLogPotential Y N x - Real.log |x - z| := by
  have hn : ∀ y ∈ Y.erase z, x ≠ y := by
    intro y hy hxy
    exact hx (hxy.symm ▸ Finset.mem_of_mem_erase hy)
  rw [log_abs_nodePolynomial_eval _ _ hn]
  have hs := Finset.add_sum_erase Y (fun y => Real.log |x - y|) hz
  have hc : N * finiteLogPotential Y N x = ∑ y ∈ Y, Real.log |x - y| := by
    dsimp [finiteLogPotential]
    field_simp [hN]
  rw [hc]
  linarith

theorem cardinal_growth_of_potential_bounds
    (Y : Finset ℝ) (z x N b η : ℝ)
    (hY : ∀ y ∈ Y, y ∈ Segment) (hz : z ∈ Y)
    (hx : x ∈ Segment) (hxY : x ∉ Y) (hN : 0 < N)
    (hden : Real.log |(nodePolynomial (Y.erase z)).eval z|  ≤  N * b)
    (hnum : b + 2 * η  ≤  finiteLogPotential Y N x)
    (hpay : Real.log 2  ≤  η * N) :
    Real.exp (η * N)  ≤  |(cardinalPolynomial Y z).eval x| := by
  have hneq : x ≠ z := fun h => hxY (h.symm ▸ hz)
  have hzseg := hY z hz
  have hdist : |x - z|  ≤  2 := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2, hzseg.1, hzseg.2]
  have hlogdist : Real.log |x - z|  ≤  Real.log 2 :=
    Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hneq)) hdist
  have hid := log_numerator_eq Y z x N hz hxY hN.ne'
  have hnum' := mul_le_mul_of_nonneg_left hnum hN.le
  have hnonzero : (nodePolynomial (Y.erase z)).eval x ≠ 0 := by
    rw [nodePolynomial_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    apply sub_ne_zero.mpr
    intro hxy
    exact hxY (hxy.symm ▸ Finset.mem_of_mem_erase hy)
  have hdenzero : (nodePolynomial (Y.erase z)).eval z ≠ 0 := by
    rw [nodePolynomial_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have hgap : η * N + Real.log |(nodePolynomial (Y.erase z)).eval z|  ≤ 
      Real.log |(nodePolynomial (Y.erase z)).eval x| := by nlinarith
  have he := Real.exp_le_exp.mpr hgap
  rw [Real.exp_add, Real.exp_log (abs_pos.mpr hdenzero),
    Real.exp_log (abs_pos.mpr hnonzero)] at he
  have hratio : Real.exp (η * N)  ≤ 
      |(nodePolynomial (Y.erase z)).eval x| /
        |(nodePolynomial (Y.erase z)).eval z| :=
    (le_div_iff₀ (abs_pos.mpr hdenzero)).mpr he
  simpa only [cardinalPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    abs_mul, abs_inv, div_eq_mul_inv, mul_comm] using hratio

def highRegion (U : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  Segment ∩ {x | c  ≤  U x}

def cardinalGoodSet (U : ℝ → ℝ) (c η : ℝ) (Y : Finset ℝ) (N : ℝ) : Set ℝ :=
  {x ∈ highRegion U c | |finiteLogPotential Y N x - U x|  ≤  η} \ (Y : Set ℝ)

theorem measurable_highRegion (U : ℝ → ℝ) (hU : Measurable U) (c : ℝ) :
    MeasurableSet (highRegion U c) :=
  measurableSet_Icc.inter (measurableSet_le measurable_const hU)

theorem measurable_cardinalGoodSet (U : ℝ → ℝ) (hU : Measurable U)
    (c η : ℝ) (Y : Finset ℝ) (N : ℝ) :
    MeasurableSet (cardinalGoodSet U c η Y N) := by
  exact ((measurable_highRegion U hU c).inter
    (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_finiteLogPotential Y N).sub hU))
      measurable_const)).diff Y.finite_toSet.measurableSet

theorem cardinalGoodSet_subset (U : ℝ → ℝ) (c η : ℝ) (Y : Finset ℝ) (N : ℝ) :
    cardinalGoodSet U c η Y N  ⊆  highRegion U c :=
  fun _ hx => hx.1.1

theorem cardinalGoodSet_error_measure
    (U : ℝ → ℝ) (hU : Measurable U) (c η : ℝ)
    (Y : Finset ℝ) (N : ℝ) :
    ENNReal.ofReal η * volume (highRegion U c \ cardinalGoodSet U c η Y N)  ≤ 
      ∫⁻ x in Segment, ENNReal.ofReal |finiteLogPotential Y N x - U x| := by
  classical
  let F : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal |finiteLogPotential Y N x - U x|
  let Z : Set ℝ := {x | ENNReal.ofReal η  ≤  F x}
  have hF : Measurable F :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp ((measurable_finiteLogPotential Y N).sub hU))
  have hZ : MeasurableSet Z := measurableSet_le measurable_const hF
  have hcover : highRegion U c \ cardinalGoodSet U c η Y N  ⊆ 
      (Y : Set ℝ) ∪ (Z ∩ Segment) := by
    intro x hx
    by_cases hxy : x ∈ Y
    · exact Or.inl hxy
    · apply Or.inr
      have herr : η < |finiteLogPotential Y N x - U x| := by
        by_contra! he
        exact hx.2 ⟨⟨hx.1, he⟩, hxy⟩
      exact ⟨ENNReal.ofReal_le_ofReal herr.le, hx.1.1⟩
  have hmeasure : volume (highRegion U c \ cardinalGoodSet U c η Y N)  ≤ 
      (volume.restrict Segment) Z := by
    calc
      _  ≤  volume ((Y : Set ℝ) ∪ (Z ∩ Segment)) := measure_mono hcover
      _  ≤  volume (Y : Set ℝ) + volume (Z ∩ Segment) := measure_union_le _ _
      _ = (volume.restrict Segment) Z := by
        rw [Y.measure_zero volume, zero_add, Measure.restrict_apply hZ]
  exact (mul_le_mul_right hmeasure (ENNReal.ofReal η)).trans
    (mul_meas_ge_le_lintegral (μ := volume.restrict Segment) hF (ENNReal.ofReal η))

theorem finite_cardinal_growth_with_error_bound
    (X D : Finset ℝ) (V : Set ℝ) (U : ℝ → ℝ)
    (N ε b δ η : ℝ) (hN : 0 < N) (hε : 0 < ε) (hε1 : ε  ≤  1)
    (hU : Measurable U) (hX : ∀ x ∈ X, x ∈ Segment)
    (hcount : D.card < (X.filter fun x => x ∈ V).card)
    (htrunc : ∀ z ∈ X, z ∈ V →
      (∑ y ∈ X, truncatedLogKernel ε z y)  ≤  N * (b - δ))
    (hcost : ((D.card : ℝ) + 1) * (-Real.log ε)  ≤  N * δ)
    (hpay : Real.log 2  ≤  η * N) :
    ∃ z ∈ X \ D, z ∈ V ∧
      (∀ x ∈ cardinalGoodSet U (b + 3 * η) η (X \ D) N,
        Real.exp (η * N)  ≤  |(cardinalPolynomial (X \ D) z).eval x|) ∧
      ENNReal.ofReal η *
          volume (highRegion U (b + 3 * η) \
            cardinalGoodSet U (b + 3 * η) η (X \ D) N)  ≤ 
        ∫⁻ x in Segment,
          ENNReal.ofReal |finiteLogPotential (X \ D) N x - U x| := by
  obtain ⟨z, hz, hzV, hden⟩ :=
    exists_source_log_bound X D V N ε b δ hε hε1 hcount htrunc hcost
  refine ⟨z, hz, hzV, ?_, cardinalGoodSet_error_measure U hU _ _ _ _⟩
  intro x hx
  apply cardinal_growth_of_potential_bounds (X \ D) z x N b η
    (fun y hy => hX y (Finset.mem_sdiff.mp hy).1) hz
    hx.1.1.1 hx.2 hN hden ?_ hpay
  have hhigh : b + 3 * η  ≤  U x := hx.1.1.2
  have he := (abs_le.mp hx.1.2).1
  linarith

theorem high_multiplier_degree (X D : Finset ℝ) (z : ℝ) (p : ℝ[X])
    (r : ℕ) (hz : z ∈ X \ D) (hp : p.natDegree  ≤  X.card + r)
    (hpz : p.eval z = 1)
    (hpzero : ∀ y ∈ (X \ D).erase z, p.eval y = 0) :
    ∃ R : ℝ[X], p = cardinalPolynomial (X \ D) z * R ∧
      R.eval z = 1 ∧ R.natDegree  ≤  r + D.card + 1 := by
  have hcount := Finset.card_le_card_sdiff_add_card (s := X) (t := D)
  have hp' : p.natDegree  ≤  (X \ D).card + (r + D.card) := by omega
  exact cardinal_factorization (X \ D) z hz p (r + D.card) hp' hpz hpzero

theorem minimal_quotient_degree (X D : Finset ℝ) (F p : ℝ[X]) (r : ℕ)
    (hF : F.natDegree  ≤  (X \ D).card - 1)
    (hp : p.natDegree  ≤  X.card + r)
    (hvalues : ∀ y ∈ X \ D, p.eval y = F.eval y) :
    ∃ q : ℝ[X], p = F + nodePolynomial (X \ D) * q ∧
      q.natDegree  ≤  r + D.card := by
  have hcount := Finset.card_le_card_sdiff_add_card (s := X) (t := D)
  apply interpolation_correction (X \ D) F p (r + D.card)
  · omega
  · omega
  · exact hvalues

end Erdos1152.V3
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable abbrev baseMeasure : Measure ℝ := volume.restrict Segment
abbrev masterInterval : Set ℝ := Icc (-2 : ℝ) 2

noncomputable def cutoff (k : ℕ) : ℝ := (k + 1 : ℝ)⁻¹
noncomputable def logProfile (u : ℝ) : ℝ := Real.log |u|
noncomputable def truncProfile (k : ℕ) (u : ℝ) : ℝ :=
  Real.log (max (cutoff k) |u|)
noncomputable def truncationError (k : ℕ) (u : ℝ) : ℝ :=
  |truncProfile k u - logProfile u|
noncomputable def errorMass (k : ℕ) : ℝ :=
  ∫ u in masterInterval, truncationError k u
noncomputable def logMass : ℝ := ∫ u in masterInterval, |logProfile u|

theorem cutoff_pos (k : ℕ) : 0 < cutoff k := by
  unfold cutoff
  positivity

theorem cutoff_le_one (k : ℕ) : cutoff k  ≤  1 := by
  unfold cutoff
  apply inv_le_one_of_one_le₀
  have hk : (0 : ℝ)  ≤  k := Nat.cast_nonneg k
  linarith

theorem cutoff_tendsto_zero : Tendsto cutoff atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n : ℕ => by linarith) hn

theorem measurable_logProfile : Measurable logProfile := by
  unfold logProfile
  fun_prop

theorem continuous_truncProfile (k : ℕ) : Continuous (truncProfile k) := by
  unfold truncProfile
  exact (continuous_const.max continuous_abs).log
    (fun u => (lt_of_lt_of_le (cutoff_pos k) (le_max_left _ _)).ne')

theorem logProfile_integrable : IntegrableOn logProfile masterInterval := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (-2 : ℝ)  ≤  2)).mp
  change IntervalIntegrable (fun u => Real.log |u|) volume (-2) 2
  simpa only [Real.log_abs] using
    (intervalIntegral.intervalIntegrable_log' : IntervalIntegrable Real.log volume (-2) 2)

theorem truncProfile_integrable (k : ℕ) :
    IntegrableOn (truncProfile k) masterInterval :=
  (continuous_truncProfile k).continuousOn.integrableOn_compact isCompact_Icc

theorem truncationError_integrable (k : ℕ) :
    IntegrableOn (truncationError k) masterInterval :=
  ((truncProfile_integrable k).sub logProfile_integrable).abs

theorem truncationError_nonneg (k : ℕ) (u : ℝ) :
    0  ≤  truncationError k u := abs_nonneg _

theorem errorMass_nonneg (k : ℕ) : 0  ≤  errorMass k :=
  integral_nonneg (truncationError_nonneg k)

theorem logMass_nonneg : 0  ≤  logMass :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem truncationError_le_log (k : ℕ) (u : ℝ) (hu : u ≠ 0) :
    truncationError k u  ≤  |logProfile u| := by
  by_cases hh : cutoff k  ≤  |u|
  · simp [truncationError, truncProfile, logProfile, max_eq_right hh]
  · have hsmall : |u|  ≤  cutoff k := le_of_lt (lt_of_not_ge hh)
    have hlow := Real.log_le_log (abs_pos.mpr hu) hsmall
    have htop := Real.log_nonpos (cutoff_pos k).le (cutoff_le_one k)
    have hu1 : |u|  ≤  1 := hsmall.trans (cutoff_le_one k)
    have hlog := Real.log_nonpos (abs_nonneg u) hu1
    simp only [truncationError, truncProfile, logProfile, max_eq_left hsmall]
    rw [abs_of_nonneg (sub_nonneg.mpr hlow), abs_of_nonpos hlog]
    linarith

theorem truncationError_tendsto_zero (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun k => truncationError k u) atTop (𝓝 0) := by
  have he := cutoff_tendsto_zero.eventually (gt_mem_nhds (abs_pos.mpr hu))
  have hz : ∀ᶠ k : ℕ in atTop, truncationError k u = 0 := by
    filter_upwards [he] with k hk
    simp [truncationError, truncProfile, logProfile, max_eq_right hk.le]
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hz) tendsto_const_nhds

theorem errorMass_tendsto_zero : Tendsto errorMass atTop (𝓝 0) := by
  have hneq : ∀ᵐ u ∂volume.restrict masterInterval, u ≠ (0 : ℝ) :=
    ae_restrict_of_ae (volume.ae_ne 0)
  have hlim : ∀ᵐ u ∂volume.restrict masterInterval,
      Tendsto (fun k => truncationError k u) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hneq] with u hu
    exact truncationError_tendsto_zero u hu
  have hbound (k : ℕ) : ∀ᵐ u ∂volume.restrict masterInterval,
      ‖truncationError k u‖  ≤  |logProfile u| := by
    filter_upwards [hneq] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (truncationError_nonneg k u)]
      using truncationError_le_log k u hu
  change Tendsto (fun k => ∫ u in masterInterval, truncationError k u) atTop (𝓝 0)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun u => |logProfile u|)
      (fun k => (truncationError_integrable k).aestronglyMeasurable)
      logProfile_integrable.abs hbound hlim

theorem shifted_profile_bound (f : ℝ → ℝ)
    (hf : IntegrableOn f masterInterval) (hf0 : ∀ u, 0  ≤  f u)
    (t : Segment) :
    Integrable (fun x : ℝ => f (x - (t : ℝ))) baseMeasure ∧
      (∫ x, f (x - (t : ℝ)) ∂baseMeasure)  ≤  ∫ u in masterInterval, f u := by
  let F : ℝ → ℝ := masterInterval.indicator f
  have hF : Integrable F volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf
  have hFt : Integrable (fun x : ℝ => F (x - (t : ℝ))) volume := hF.comp_sub_right t
  have hmem (x : ℝ) (hx : x ∈ Segment) : x - (t : ℝ) ∈ masterInterval := by
    constructor <;> linarith [hx.1, hx.2, t.property.1, t.property.2]
  have heq : (fun x : ℝ => f (x - (t : ℝ))) =ᵐ[baseMeasure]
      fun x => F (x - (t : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (Set.indicator_of_mem (hmem x hx) f).symm
  have hft : Integrable (fun x : ℝ => f (x - (t : ℝ))) baseMeasure :=
    hFt.integrableOn.congr heq.symm
  refine ⟨hft, ?_⟩
  have hI : Integrable (Segment.indicator (fun x : ℝ => f (x - (t : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hft
  have hF0 (x : ℝ) : 0  ≤  F x := by
    by_cases hx : x ∈ masterInterval
    · simpa only [F, Set.indicator_of_mem hx] using hf0 x
    · simp only [F, Set.indicator_of_notMem hx, le_refl]
  have hle (x : ℝ) : Segment.indicator (fun x : ℝ => f (x - (t : ℝ))) x  ≤ 
      F (x - (t : ℝ)) := by
    by_cases hx : x ∈ Segment
    · simp only [Set.indicator_of_mem hx, F, Set.indicator_of_mem (hmem x hx), le_refl]
    · simpa only [Set.indicator_of_notMem hx] using hF0 (x - (t : ℝ))
  calc
    _ = ∫ x, Segment.indicator (fun x : ℝ => f (x - (t : ℝ))) x :=
      (integral_indicator measurableSet_Icc).symm
    _  ≤  ∫ x, F (x - (t : ℝ)) := integral_mono hI hFt hle
    _ = ∫ u in masterInterval, f u := by
      rw [integral_sub_right_eq_self, integral_indicator measurableSet_Icc]

theorem shifted_profile_integrable_product
    (μ : ProbabilityMeasure Segment) (f : ℝ → ℝ)
    (hm : Measurable f) (hi : IntegrableOn f masterInterval) :
    Integrable (fun p : ℝ × Segment => f (p.1 - (p.2 : ℝ)))
      (baseMeasure.prod (μ : Measure Segment)) := by
  have hmeas : Measurable (fun p : ℝ × Segment => f (p.1 - (p.2 : ℝ))) := by
    exact hm.comp (measurable_fst.sub (measurable_subtype_coe.comp measurable_snd))
  have hsource (t : Segment) :=
    shifted_profile_bound (fun u => |f u|) hi.abs (fun _ => abs_nonneg _) t
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    refine (hsource t).1.mono' ?_ ?_
    · exact (hm.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    · filter_upwards with x
      simp only [Real.norm_eq_abs, le_refl]
  · have hms : AEStronglyMeasurable
        (fun t : Segment => ∫ x, ‖f (x - (t : ℝ))‖ ∂baseMeasure)
        (μ : Measure Segment) :=
      hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    apply (integrable_const (∫ u in masterInterval, |f u|)).mono' hms
    filter_upwards with t
    have h0 : 0  ≤  ∫ x, ‖f (x - (t : ℝ))‖ ∂baseMeasure :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simpa only [Real.norm_eq_abs] using (hsource t).2

noncomputable def potential (μ : ProbabilityMeasure Segment) (x : ℝ) : ℝ :=
  ∫ t : Segment, logProfile (x - (t : ℝ)) ∂(μ : Measure Segment)

noncomputable def truncPotential (μ : ProbabilityMeasure Segment) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t : Segment, truncProfile k (x - (t : ℝ)) ∂(μ : Measure Segment)

theorem measurable_potential (μ : ProbabilityMeasure Segment) : Measurable (potential μ) := by
  have hm : Measurable (fun p : ℝ × Segment => logProfile (p.1 - (p.2 : ℝ))) := by
    exact measurable_logProfile.comp
      (measurable_fst.sub (measurable_subtype_coe.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_truncPotential (μ : ProbabilityMeasure Segment) (k : ℕ) :
    Measurable (truncPotential μ k) := by
  have hm : Measurable (fun p : ℝ × Segment => truncProfile k (p.1 - (p.2 : ℝ))) := by
    exact (continuous_truncProfile k).measurable.comp
      (measurable_fst.sub (measurable_subtype_coe.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem log_integrable_product (μ : ProbabilityMeasure Segment) :
    Integrable (fun p : ℝ × Segment => logProfile (p.1 - (p.2 : ℝ)))
      (baseMeasure.prod (μ : Measure Segment)) :=
  shifted_profile_integrable_product μ logProfile measurable_logProfile logProfile_integrable

theorem trunc_integrable_product (μ : ProbabilityMeasure Segment) (k : ℕ) :
    Integrable (fun p : ℝ × Segment => truncProfile k (p.1 - (p.2 : ℝ)))
      (baseMeasure.prod (μ : Measure Segment)) :=
  shifted_profile_integrable_product μ (truncProfile k)
    (continuous_truncProfile k).measurable (truncProfile_integrable k)

theorem integrable_potential (μ : ProbabilityMeasure Segment) :
    Integrable (potential μ) baseMeasure := (log_integrable_product μ).integral_prod_left

theorem integrable_truncPotential (μ : ProbabilityMeasure Segment) (k : ℕ) :
    Integrable (truncPotential μ k) baseMeasure :=
  (trunc_integrable_product μ k).integral_prod_left

theorem potential_truncation_L1 (μ : ProbabilityMeasure Segment) (k : ℕ) :
    (∫ x, |truncPotential μ k x - potential μ x| ∂baseMeasure)  ≤  errorMass k := by
  have ht := trunc_integrable_product μ k
  have hl := log_integrable_product μ
  have hd := ht.sub hl
  have hda := hd.abs
  have hpoint : ∀ᵐ x ∂baseMeasure,
      |truncPotential μ k x - potential μ x|  ≤ 
        ∫ t : Segment, |truncProfile k (x - (t : ℝ)) - logProfile (x - (t : ℝ))|
          ∂(μ : Measure Segment) := by
    filter_upwards [ht.prod_right_ae, hl.prod_right_ae] with x htx hlx
    rw [truncPotential, potential, ← integral_sub htx hlx]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm
        (fun t : Segment => truncProfile k (x - (t : ℝ)) - logProfile (x - (t : ℝ))))
  calc
    _  ≤  ∫ x, ∫ t : Segment,
        |truncProfile k (x - (t : ℝ)) - logProfile (x - (t : ℝ))|
          ∂(μ : Measure Segment) ∂baseMeasure :=
      integral_mono_ae ((integrable_truncPotential μ k).sub (integrable_potential μ)).abs
        hda.integral_prod_left hpoint
    _ = ∫ t : Segment, ∫ x,
        |truncProfile k (x - (t : ℝ)) - logProfile (x - (t : ℝ))|
          ∂baseMeasure ∂(μ : Measure Segment) := integral_integral_swap hda
    _  ≤  ∫ _t : Segment, errorMass k ∂(μ : Measure Segment) := by
      apply integral_mono_ae hda.integral_prod_right (integrable_const _)
      filter_upwards with t
      exact (shifted_profile_bound (truncationError k) (truncationError_integrable k)
        (truncationError_nonneg k) t).2
    _ = errorMass k := by simp

@[simp] theorem baseMeasure_mass : baseMeasure.real Set.univ = 2 := by
  norm_num [baseMeasure, Measure.real, Segment, Real.volume_Icc]

theorem weak_convergence_potential_L1
    (μs : ℕ → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => ∫ x, |potential (μs n) x - potential μ x| ∂baseMeasure)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ :=
    (errorMass_tendsto_zero.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).exists
  have hu := V3.weak_convergence_uniform_truncated_log μs μ hμ
    (cutoff k) (cutoff_pos k) (ε / 8) (by positivity)
  filter_upwards [hu] with n hn
  have hmid : (∫ x,
      |truncPotential (μs n) k x - truncPotential μ k x| ∂baseMeasure)  ≤  2 * (ε / 8) := by
    calc
      _  ≤  ∫ _x, ε / 8 ∂baseMeasure := by
        apply integral_mono_ae
          ((integrable_truncPotential (μs n) k).sub (integrable_truncPotential μ k)).abs
          (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        change |truncPotential (μs n) k x - truncPotential μ k x|  ≤  ε / 8
        simpa only [truncPotential, truncProfile, V3.truncatedLogKernel, sub_zero]
          using (hn (⟨x, hx⟩ : Segment)).le
      _ = 2 * (ε / 8) := by norm_num [integral_const, smul_eq_mul]
  have hleft : (∫ x,
      |potential (μs n) x - truncPotential (μs n) k x| ∂baseMeasure)  ≤  errorMass k := by
    simpa only [abs_sub_comm] using potential_truncation_L1 (μs n) k
  have hright := potential_truncation_L1 μ k
  have htri : (∫ x, |potential (μs n) x - potential μ x| ∂baseMeasure)  ≤ 
      (∫ x, |potential (μs n) x - truncPotential (μs n) k x| ∂baseMeasure) +
      (∫ x, |truncPotential (μs n) k x - truncPotential μ k x| ∂baseMeasure) +
      (∫ x, |truncPotential μ k x - potential μ x| ∂baseMeasure) := by
    have h₁ : Integrable (fun x =>
        |potential (μs n) x - truncPotential (μs n) k x|) baseMeasure :=
      ((integrable_potential (μs n)).sub (integrable_truncPotential (μs n) k)).abs
    have h₂ : Integrable (fun x =>
        |truncPotential (μs n) k x - truncPotential μ k x|) baseMeasure :=
      ((integrable_truncPotential (μs n) k).sub (integrable_truncPotential μ k)).abs
    have h₃ : Integrable (fun x =>
        |truncPotential μ k x - potential μ x|) baseMeasure :=
      ((integrable_truncPotential μ k).sub (integrable_potential μ)).abs
    have h₁₂ : Integrable (fun x =>
        |potential (μs n) x - truncPotential (μs n) k x| +
          |truncPotential (μs n) k x - truncPotential μ k x|) baseMeasure := h₁.add h₂
    rw [← integral_add h₁ h₂, ← integral_add h₁₂ h₃]
    apply integral_mono
      ((integrable_potential (μs n)).sub (integrable_potential μ)).abs
      (((((integrable_potential (μs n)).sub (integrable_truncPotential (μs n) k)).abs).add
        (((integrable_truncPotential (μs n) k).sub (integrable_truncPotential μ k)).abs)).add
        (((integrable_truncPotential μ k).sub (integrable_potential μ)).abs))
    intro x
    simp only [Pi.add_apply, Pi.sub_apply]
    have h1 := abs_sub_le (potential (μs n) x) (truncPotential (μs n) k x) (potential μ x)
    have h2 := abs_sub_le (truncPotential (μs n) k x) (truncPotential μ k x) (potential μ x)
    linarith
  have h0 : 0  ≤  ∫ x, |potential (μs n) x - potential μ x| ∂baseMeasure :=
    integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def rowNodes (X : NodeArray) (n : ℕ) : Finset ℝ :=
  Finset.univ.image (fun i => (X.node n i : ℝ))

noncomputable def deletedReal (S : Finset Segment) : Finset ℝ :=
  S.image Subtype.val

@[simp] theorem mem_rowNodes (X : NodeArray) (n : ℕ) (x : ℝ) :
    x ∈ rowNodes X n ↔ ∃ i, (X.node n i : ℝ) = x := by
  simp [rowNodes]

@[simp] theorem rowNodes_card (X : NodeArray) (n : ℕ) : (rowNodes X n).card = n + 1 := by
  simp only [rowNodes, Finset.card_image_of_injective _ (X.nodes_injective n),
    Finset.card_univ, Fintype.card_fin]

theorem rowNodes_subset (X : NodeArray) (n : ℕ) : (rowNodes X n : Set ℝ)  ⊆  Segment := by
  intro x hx
  obtain ⟨i, rfl⟩ := (mem_rowNodes X n x).mp hx
  exact (X.node n i).property

@[simp] theorem deletedReal_card (S : Finset Segment) : (deletedReal S).card = S.card := by
  exact Finset.card_image_of_injective _ Subtype.val_injective

@[simp] theorem coe_mem_deletedReal (S : Finset Segment) (x : Segment) :
    (x : ℝ) ∈ deletedReal S ↔ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    exact (Subtype.val_injective he) ▸ hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem unassignedNodes_eq_sdiff (X : NodeArray) (S : Finset Segment) (n : ℕ) :
    unassignedNodes X S n = rowNodes X n \ deletedReal S := by
  ext x
  rw [mem_unassignedNodes, Finset.mem_sdiff, mem_rowNodes]
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨⟨i, he⟩, ?_⟩
    intro hx
    apply hi
    apply (coe_mem_deletedReal S (X.node n i)).mp
    simpa only [he] using hx
  · rintro ⟨⟨i, he⟩, hx⟩
    refine ⟨i, ?_, he⟩
    intro hi
    apply hx
    have hm := (coe_mem_deletedReal S (X.node n i)).mpr hi
    simpa only [he] using hm

theorem log_source_integrable (t : Segment) :
    Integrable (fun x : ℝ => logProfile (x - (t : ℝ))) baseMeasure := by
  have ha := (shifted_profile_bound (fun u => |logProfile u|)
    logProfile_integrable.abs (fun _ => abs_nonneg _) t).1
  refine ha.mono' ?_ ?_
  · exact (measurable_logProfile.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  · filter_upwards with x
    simp only [Real.norm_eq_abs, le_refl]

theorem log_source_L1_bound (t : Segment) :
    (∫ x, |logProfile (x - (t : ℝ))| ∂baseMeasure)  ≤  logMass :=
  (shifted_profile_bound (fun u => |logProfile u|)
    logProfile_integrable.abs (fun _ => abs_nonneg _) t).2

theorem finitePotential_integrable (Y : Finset ℝ) (N : ℝ)
    (hY : ∀ y ∈ Y, y ∈ Segment) :
    Integrable (V3.finiteLogPotential Y N) baseMeasure := by
  have hi : Integrable (fun x : ℝ => ∑ y ∈ Y, logProfile (x - y)) baseMeasure :=
    integrable_finsetSum Y (fun y hy => log_source_integrable ⟨y, hY y hy⟩)
  change Integrable (fun x => (∑ y ∈ Y, Real.log |x - y|) / N) baseMeasure
  simpa only [logProfile] using hi.div_const N

theorem finitePotential_L1_bound (Y : Finset ℝ) (N : ℝ) (hN : 0 < N)
    (hY : ∀ y ∈ Y, y ∈ Segment) :
    (∫ x, |V3.finiteLogPotential Y N x| ∂baseMeasure)  ≤ 
      (Y.card : ℝ) * logMass / N := by
  have hi (y : ℝ) (hy : y ∈ Y) :
      Integrable (fun x : ℝ => |logProfile (x - y)|) baseMeasure :=
    (log_source_integrable ⟨y, hY y hy⟩).abs
  calc
    _  ≤  ∫ x, (∑ y ∈ Y, |logProfile (x - y)|) / N ∂baseMeasure := by
      apply integral_mono (finitePotential_integrable Y N hY).abs
        ((integrable_finsetSum Y hi).div_const N)
      intro x
      dsimp only [V3.finiteLogPotential, logProfile]
      rw [abs_div, abs_of_pos hN]
      exact div_le_div_of_nonneg_right
        (Finset.abs_sum_le_sum_abs (fun y => Real.log |x - y|) Y) hN.le
    _ = (∑ y ∈ Y, ∫ x, |logProfile (x - y)| ∂baseMeasure) / N := by
      rw [integral_div, integral_finsetSum Y hi]
    _  ≤  (∑ _y ∈ Y, logMass) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      apply Finset.sum_le_sum
      intro y hy
      exact log_source_L1_bound ⟨y, hY y hy⟩
    _ = (Y.card : ℝ) * logMass / N := by simp

theorem potential_empirical (X : NodeArray) (n : ℕ) (x : ℝ) :
    potential (V3.empiricalProbability X n) x =
      V3.finiteLogPotential (rowNodes X n) (n + 1 : ℝ) x := by
  change (∫ t : Segment, logProfile (x - (t : ℝ)) ∂V3.empiricalMeasure X n) = _
  rw [V3.integral_empirical]
  unfold V3.finiteLogPotential rowNodes
  rw [Finset.sum_image (fun _ _ _ _ h => X.nodes_injective n h)]
  rfl

theorem truncPotential_empirical (X : NodeArray) (n k : ℕ) (x : ℝ) :
    truncPotential (V3.empiricalProbability X n) k x =
      (∑ y ∈ rowNodes X n, V3.truncatedLogKernel (cutoff k) x y) / (n + 1 : ℝ) := by
  change (∫ t : Segment, truncProfile k (x - (t : ℝ)) ∂V3.empiricalMeasure X n) = _
  rw [V3.integral_empirical]
  unfold rowNodes
  rw [Finset.sum_image (fun _ _ _ _ h => X.nodes_injective n h)]
  rfl

theorem finitePotential_sdiff_sub (Y D : Finset ℝ) (N x : ℝ) :
    V3.finiteLogPotential (Y \ D) N x - V3.finiteLogPotential Y N x =
      -V3.finiteLogPotential (Y ∩ D) N x := by
  have hdisj : Disjoint (Y \ D) (Y ∩ D) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hz).2
  have hunion : (Y \ D) ∪ (Y ∩ D) = Y := by
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hs := Finset.sum_union (f := fun y => Real.log |x - y|) hdisj
  rw [hunion] at hs
  dsimp only [V3.finiteLogPotential]
  rw [hs]
  ring

theorem finitePotential_deletion_L1 (Y D : Finset ℝ) (N : ℝ) (hN : 0 < N)
    (hY : ∀ y ∈ Y, y ∈ Segment) :
    (∫ x, |V3.finiteLogPotential (Y \ D) N x - V3.finiteLogPotential Y N x|
      ∂baseMeasure)  ≤  (D.card : ℝ) * logMass / N := by
  simp_rw [finitePotential_sdiff_sub, abs_neg]
  apply (finitePotential_L1_bound (Y ∩ D) N hN
    (fun y hy => hY y (Finset.mem_inter.mp hy).1)).trans
  apply div_le_div_of_nonneg_right _ hN.le
  apply mul_le_mul_of_nonneg_right _ logMass_nonneg
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : Y ∩ D  ⊆  D)

theorem integral_abs_sub_triangle (f g h : ℝ → ℝ)
    (hf : Integrable f baseMeasure) (hg : Integrable g baseMeasure)
    (hh : Integrable h baseMeasure) :
    (∫ x, |f x - h x| ∂baseMeasure)  ≤ 
      (∫ x, |f x - g x| ∂baseMeasure) + (∫ x, |g x - h x| ∂baseMeasure) := by
  have hfg : Integrable (fun x => |f x - g x|) baseMeasure := (hf.sub hg).abs
  have hgh : Integrable (fun x => |g x - h x|) baseMeasure := (hg.sub hh).abs
  rw [← integral_add hfg hgh]
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun x => abs_sub_le (f x) (g x) (h x))

theorem rows_size_tendsto_atTop (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop) :
    Tendsto (fun j => (rows j + 1 : ℝ)) atTop atTop := by
  have hn : Tendsto (fun j => (rows j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  exact tendsto_atTop_mono (fun j => by linarith) hn

theorem unassigned_potential_L1
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (S : Finset Segment) :
    Tendsto (fun j => ∫ x,
      |V3.finiteLogPotential (unassignedNodes X S (rows j)) (rows j + 1 : ℝ) x -
        potential μ x| ∂baseMeasure) atTop (𝓝 0) := by
  have hfull := weak_convergence_potential_L1
    (fun j => V3.empiricalProbability X (rows j)) μ hμ
  have hsmall : Tendsto (fun j => (S.card : ℝ) * logMass / (rows j + 1 : ℝ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (rows_size_tendsto_atTop rows hr)).const_mul
        ((S.card : ℝ) * logMass)
  have hupper := hsmall.add hfull
  simp only [zero_add] at hupper
  apply squeeze_zero
    (fun j => integral_nonneg (fun _ => abs_nonneg _)) _ hupper
  intro j
  have hy : ∀ y ∈ unassignedNodes X S (rows j), y ∈ Segment := by
    rw [unassignedNodes_eq_sdiff]
    exact fun y hy => rowNodes_subset X (rows j) (Finset.mem_sdiff.mp hy).1
  have htri := integral_abs_sub_triangle
    (V3.finiteLogPotential (unassignedNodes X S (rows j)) (rows j + 1 : ℝ))
    (potential (V3.empiricalProbability X (rows j))) (potential μ)
    (finitePotential_integrable _ _ hy)
    (integrable_potential _) (integrable_potential μ)
  apply htri.trans
  apply add_le_add_left
  simpa only [unassignedNodes_eq_sdiff, potential_empirical, deletedReal_card] using
    finitePotential_deletion_L1 (rowNodes X (rows j)) (deletedReal S)
      (rows j + 1 : ℝ) (by positivity) (rowNodes_subset X (rows j))

theorem unassigned_error_lintegral_tendsto_zero
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (S : Finset Segment) :
    Tendsto (fun j => ∫⁻ x in Segment,
      ENNReal.ofReal |V3.finiteLogPotential (unassignedNodes X S (rows j))
        (rows j + 1 : ℝ) x - potential μ x|) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.tendsto 0 |>.comp
    (unassigned_potential_L1 X rows hr μ hμ S)
  simp only [ENNReal.ofReal_zero] at h
  convert h using 1
  ext j
  have hY : ∀ y ∈ unassignedNodes X S (rows j), y ∈ Segment := by
    rw [unassignedNodes_eq_sdiff]
    exact fun y hy => rowNodes_subset X (rows j) (Finset.mem_sdiff.mp hy).1
  exact (ofReal_integral_eq_lintegral_ofReal
    ((finitePotential_integrable _ _ hY).sub (integrable_potential μ)).abs
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).symm

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem continuous_truncPotential (μ : ProbabilityMeasure Segment) (k : ℕ) :
    Continuous (truncPotential μ k) := by
  have hc : Continuous
      (Function.uncurry (fun (x : ℝ) (t : Segment) => truncProfile k (x - (t : ℝ)))) :=
    (continuous_truncProfile k).comp
      (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))
  change Continuous (fun x => ∫ t : Segment, truncProfile k (x - (t : ℝ)) ∂(μ : Measure Segment))
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := (μ : Measure Segment)) hc
      (isCompact_univ : IsCompact (Set.univ : Set Segment)))

theorem empirical_mass_eq_node_count (X : NodeArray) (n : ℕ)
    (V : Set ℝ) (hV : MeasurableSet V) :
    (V3.empiricalMeasure X n).real (Subtype.val ⁻¹' V) =
      (((rowNodes X n).filter (fun x => x ∈ V)).card : ℝ) / (n + 1 : ℝ) := by
  classical
  let f : Segment → ℝ := (Subtype.val ⁻¹' V).indicator (fun _ => 1)
  have hf := V3.integral_empirical X n f
  have hleft : (∫ t, f t ∂V3.empiricalMeasure X n) =
      (V3.empiricalMeasure X n).real (Subtype.val ⁻¹' V) := by
    rw [show f = (Subtype.val ⁻¹' V).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator (hV.preimage measurable_subtype_coe)]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.restrict_apply_univ,
      Measure.real]
  have hsum : (∑ i : Fin (n + 1), f (X.node n i)) =
      (((rowNodes X n).filter (fun x => x ∈ V)).card : ℝ) := by
    have himage : (∑ x ∈ rowNodes X n, if x ∈ V then (1 : ℝ) else 0) =
        ∑ i : Fin (n + 1), if (X.node n i : ℝ) ∈ V then (1 : ℝ) else 0 := by
      exact Finset.sum_image (fun _ _ _ _ h => X.nodes_injective n h)
    have hsum' : (∑ i : Fin (n + 1), f (X.node n i)) =
        ∑ x ∈ rowNodes X n, if x ∈ V then (1 : ℝ) else 0 := by
      simpa only [f, Set.indicator, Set.mem_preimage] using himage.symm
    rw [hsum']
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rwa [hleft, hsum] at hf

theorem eventually_positive_linear_node_count
    (X : NodeArray) (rows : ℕ → ℕ) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (V : Set ℝ) (hV : IsOpen V)
    (hmass : 0 < (μ : Measure Segment) (Subtype.val ⁻¹' V)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * (rows j + 1 : ℝ) <
        (((rowNodes X (rows j)).filter (fun x => x ∈ V)).card : ℝ) := by
  let v : ℝ := (μ : Measure Segment).real (Subtype.val ⁻¹' V)
  have hv : 0 < v := ENNReal.toReal_pos hmass.ne' (measure_ne_top _ _)
  have hc : 0 < v / 2 := by positivity
  have hopen : IsOpen (Subtype.val ⁻¹' V : Set Segment) := hV.preimage continuous_subtype_val
  have hn := μ.toMeasure_add_pos_gt_mem_nhds hopen (ENNReal.ofReal_pos.mpr hc)
  refine ⟨v / 2, hc, ?_⟩
  filter_upwards [hμ.eventually hn] with j hj
  have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (by finiteness :
      (V3.empiricalProbability X (rows j)).toMeasure (Subtype.val ⁻¹' V) +
        ENNReal.ofReal (v / 2) ≠ ⊤)).mpr hj
  have hmass' : v < (V3.empiricalMeasure X (rows j)).real (Subtype.val ⁻¹' V) + v / 2 := by
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.le] at ht
    exact ht
  rw [empirical_mass_eq_node_count X (rows j) V hV.measurableSet] at hmass'
  have hfrac : v / 2 <
      (((rowNodes X (rows j)).filter (fun x => x ∈ V)).card : ℝ) / (rows j + 1 : ℝ) := by
    linarith
  exact (lt_div_iff₀ (by positivity : (0 : ℝ) < rows j + 1)).mp hfrac

theorem eventually_more_nodes_than_finite_set
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (V : Set ℝ) (hV : IsOpen V)
    (hmass : 0 < (μ : Measure Segment) (Subtype.val ⁻¹' V)) (D : ℕ) :
    ∀ᶠ j : ℕ in atTop, D < ((rowNodes X (rows j)).filter (fun x => x ∈ V)).card := by
  obtain ⟨c, hc, hcount⟩ := eventually_positive_linear_node_count X rows μ hμ V hV hmass
  have hlarge := (rows_size_tendsto_atTop rows hr).eventually
    (eventually_gt_atTop ((D : ℝ) / c))
  filter_upwards [hcount, hlarge] with j hj hN
  have hd : (D : ℝ) < (rows j + 1 : ℝ) * c := (div_lt_iff₀ hc).mp hN
  have hlt : (D : ℝ) <
      (((rowNodes X (rows j)).filter (fun x => x ∈ V)).card : ℝ) := by nlinarith
  exact_mod_cast hlt

noncomputable def sourceRegion (μ : ProbabilityMeasure Segment) (k : ℕ) (b η : ℝ) : Set ℝ :=
  {x | truncPotential μ k x < b - 2 * η}

theorem isOpen_sourceRegion (μ : ProbabilityMeasure Segment) (k : ℕ) (b η : ℝ) :
    IsOpen (sourceRegion μ k b η) :=
  isOpen_lt (continuous_truncPotential μ k) continuous_const

theorem eventually_finite_source_hypotheses
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (k : ℕ) (b η : ℝ) (hη : 0 < η)
    (hmass : 0 < (μ : Measure Segment) (Subtype.val ⁻¹' sourceRegion μ k b η))
    (S : Finset Segment) :
    ∀ᶠ j : ℕ in atTop,
      (deletedReal S).card < ((rowNodes X (rows j)).filter
        (fun x => x ∈ sourceRegion μ k b η)).card ∧
      (∀ z ∈ rowNodes X (rows j), z ∈ sourceRegion μ k b η →
        (∑ y ∈ rowNodes X (rows j), V3.truncatedLogKernel (cutoff k) z y)  ≤ 
          (rows j + 1 : ℝ) * (b - η)) ∧
      (((deletedReal S).card : ℝ) + 1) * (-Real.log (cutoff k))  ≤ 
        (rows j + 1 : ℝ) * η ∧
      Real.log 2  ≤  η * (rows j + 1 : ℝ) := by
  have hcount := eventually_more_nodes_than_finite_set X rows hr μ hμ
    (sourceRegion μ k b η) (isOpen_sourceRegion μ k b η) hmass (deletedReal S).card
  have hunif := V3.weak_convergence_uniform_truncated_log
    (fun j => V3.empiricalProbability X (rows j)) μ hμ (cutoff k) (cutoff_pos k) η hη
  have hcost := (rows_size_tendsto_atTop rows hr).eventually
    (eventually_ge_atTop ((((deletedReal S).card : ℝ) + 1) * (-Real.log (cutoff k)) / η))
  have hpay := (rows_size_tendsto_atTop rows hr).eventually
    (eventually_ge_atTop (Real.log 2 / η))
  filter_upwards [hcount, hunif, hcost, hpay] with j hj hU hC hP
  refine ⟨hj, ?_, ?_, ?_⟩
  · intro z hz hzV
    have hzseg := rowNodes_subset X (rows j) hz
    have he : |truncPotential (V3.empiricalProbability X (rows j)) k z -
        truncPotential μ k z| < η := by
      simpa only [truncPotential, truncProfile, V3.truncatedLogKernel] using
        hU (⟨z, hzseg⟩ : Segment)
    have hzlow : truncPotential μ k z < b - 2 * η := hzV
    have hnum : truncPotential (V3.empiricalProbability X (rows j)) k z  ≤  b - η := by
      have := (abs_lt.mp he).2
      linarith
    rw [truncPotential_empirical] at hnum
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < rows j + 1)).mp hnum
    simpa only [mul_comm] using h
  · exact (div_le_iff₀ hη).mp hC
  · have h := (div_le_iff₀ hη).mp hP
    simpa only [mul_comm] using h

end Erdos1152.V4
end

section
open MeasureTheory Set Finset
open scoped Classical
namespace Erdos1152

private def intervalUnion (s : Finset ℝ) (δ : ℝ) : Set ℝ :=
  ⋃ y ∈ s, Ioo (y - δ) (y + δ)

private theorem intervalUnion_insert (s : Finset ℝ) (a δ : ℝ) :
    intervalUnion (insert a s) δ = Ioo (a - δ) (a + δ) ∪ intervalUnion s δ := by
  ext x
  simp only [intervalUnion, mem_iUnion, mem_union]
  aesop

private theorem intervalUnion_measure (s : Finset ℝ) (δ : ℝ) (hδ : 0  ≤  δ) :
    volume (intervalUnion s δ) ≠ ⊤ ∧
      volume.real (intervalUnion s δ)  ≤  2 * δ * s.card := by
  induction s using Finset.induction_on with
  | empty => simp [intervalUnion]
  | @insert a s ha ih =>
      rw [intervalUnion_insert]
      refine ⟨(measure_union_lt_top (by simp) ih.1.lt_top).ne, ?_⟩
      have hlen : volume.real (Ioo (a - δ) (a + δ)) = 2 * δ := by
        rw [Real.volume_real_Ioo_of_le (by linarith)]
        ring
      calc
        volume.real (Ioo (a - δ) (a + δ) ∪ intervalUnion s δ)
             ≤  volume.real (Ioo (a - δ) (a + δ)) +
                volume.real (intervalUnion s δ) := measureReal_union_le _ _
        _  ≤  2 * δ * (insert a s).card := by
          rw [hlen, Finset.card_insert_of_notMem ha]
          push_cast
          nlinarith [ih.2]

theorem exists_separated_samples (E : Set ℝ) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    2 * δ * n < volume.real E →
      ∃ s : Finset ℝ, s.card = n ∧ (↑s : Set ℝ)  ⊆  E ∧
        (↑s : Set ℝ).Pairwise (fun x y => δ  ≤  |x - y|) := by
  classical
  induction n with
  | zero =>
      intro _
      exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
      intro hbudget
      have hbudget' : 2 * δ * n < volume.real E := by
        push_cast at hbudget
        nlinarith
      obtain ⟨s, hs, hsE, hsep⟩ := ih hbudget'
      have hU := intervalUnion_measure s δ hδ.le
      have hex : ∃ x ∈ E, x ∉ intervalUnion s δ := by
        by_contra! hcover
        have hm := measureReal_mono hcover hU.1
        have hb := hU.2
        rw [hs] at hb
        linarith
      obtain ⟨x, hxE, hxU⟩ := hex
      have hdist (y : ℝ) (hy : y ∈ s) : δ  ≤  |x - y| := by
        by_contra h
        have habs := abs_lt.mp (lt_of_not_ge h)
        apply hxU
        simp only [intervalUnion, mem_iUnion]
        exact ⟨y, hy, by constructor <;> linarith⟩
      have hxs : x ∉ s := by
        intro hx
        have h := hdist x hx
        simp only [sub_self, abs_zero] at h
        linarith
      refine ⟨insert x s, by simp [hxs, hs], ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxE
        · exact hsE hy
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact (hab rfl).elim
          · exact hdist b hbS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · simpa only [abs_sub_comm] using hdist a haS
          · exact hsep haS hbS hab

theorem separated_mono_gap {d : ℕ} (x : Fin (d + 1) → ℝ) (δ : ℝ)
    (hmono : StrictMono x) (hsep : ∀ i j, i ≠ j → δ  ≤  |x i - x j|) :
    ∀ i j, δ * |(i.val : ℝ) - j.val|  ≤  |x i - x j| := by
  have hm : Monotone (fun i => x i - δ * i.val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi : i.castSucc < i.succ := by simp
    have hs := hsep i.succ i.castSucc (ne_of_gt hi)
    rw [abs_of_pos (sub_pos.mpr (hmono hi))] at hs
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith
  intro i j
  rcases le_total i j with hij | hji
  · have hx := hmono.monotone hij
    have hv : (i.val : ℝ)  ≤  j.val := by exact_mod_cast hij
    have hh := hm hij
    rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hv)]
    dsimp at hh
    nlinarith
  · have hx := hmono.monotone hji
    have hv : (j.val : ℝ)  ≤  i.val := by exact_mod_cast hji
    have hh := hm hji
    rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hv)]
    dsimp at hh
    nlinarith

theorem exists_sorted_samples (E : Set ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hmeasure : volume.real E = μ) (d : ℕ) :
    ∃ x : Fin (d + 1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ E) ∧
      ∀ i j, (μ / (4 * (d + 1 : ℝ))) * |(i.val : ℝ) - j.val|  ≤  |x i - x j| := by
  classical
  let δ : ℝ := μ / (4 * (d + 1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcancel : 2 * δ * (d + 1 : ℕ) = μ / 2 := by
    dsimp [δ]
    push_cast
    field_simp
    ring
  have hbudget : 2 * δ * (d + 1 : ℕ) < volume.real E := by
    rw [hcancel, hmeasure]
    linarith
  obtain ⟨s, hs, hsE, hsep⟩ := exists_separated_samples E δ hδ (d + 1) hbudget
  let x : Fin (d + 1) → ℝ := s.orderEmbOfFin hs
  have hxmem (i : Fin (d + 1)) : x i ∈ s := s.orderEmbOfFin_mem hs i
  have hxmono : StrictMono x := (s.orderEmbOfFin hs).strictMono
  refine ⟨x, hxmono, fun i => hsE (hxmem i), ?_⟩
  exact separated_mono_gap x δ hxmono
    (fun i j hij => hsep (hxmem i) (hxmem j) (hxmono.injective.ne hij))
end Erdos1152
end

section
open Polynomial Finset Set
open scoped Classical
namespace Erdos1152

private theorem rising_factorial_product (n : ℕ) :
    (∏ j ∈ Finset.range n, ((j : ℝ) + 1)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem descending_gap_product (n : ℕ) :
    (∏ j ∈ Finset.range n, |(n : ℝ) - j|) = (n.factorial : ℝ) := by
  calc
    _ = ∏ j ∈ Finset.range n, (((n - 1 - j : ℕ) : ℝ) + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hjr : (j : ℝ) < n := by exact_mod_cast hjn
      have hnat : (n - 1 - j) + 1 + j = n := by omega
      have hr : ((n - 1 - j : ℕ) : ℝ) + 1 + j = n := by exact_mod_cast hnat
      rw [abs_of_nonneg (by linarith)]
      linarith
    _ = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) :=
      Finset.prod_range_reflect (fun j : ℕ => (j : ℝ) + 1) n
    _ = (n.factorial : ℝ) := rising_factorial_product n

private theorem natural_gap_product (d i : ℕ) (hi : i  ≤  d) :
    (∏ j ∈ (range (d + 1)).erase i, |(i : ℝ) - j|) =
      (i.factorial : ℝ) * ((d - i).factorial : ℝ) := by
  induction d generalizing i with
  | zero =>
      have hi0 : i = 0 := by omega
      subst i
      simp
  | succ d ih =>
      by_cases hid : i  ≤  d
      · have hset : (range (d + 1 + 1)).erase i =
            insert (d + 1) ((range (d + 1)).erase i) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
          omega
        rw [hset, prod_insert (by simp), ih i hid]
        have hnonpos : (i : ℝ) - (d + 1 : ℕ)  ≤  0 := by
          have hcast : (i : ℝ)  ≤  d := by exact_mod_cast hid
          push_cast
          linarith
        rw [abs_of_nonpos hnonpos,
          show d + 1 - i = (d - i) + 1 by omega, Nat.factorial_succ]
        push_cast
        rw [Nat.cast_sub hid]
        ring
      · have hie : i = d + 1 := by omega
        subst i
        have hset : (range (d + 1 + 1)).erase (d + 1) = range (d + 1) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
        rw [hset, descending_gap_product]
        simp

private theorem prod_fin_erase_eq (n : ℕ) (i : Fin n) (f : ℕ → ℝ) :
    (∏ j ∈ (univ : Finset (Fin n)).erase i, f j.val) =
      ∏ j ∈ (range n).erase i.val, f j := by
  apply Finset.prod_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    exact mem_erase.mpr ⟨(fun h => hj (Fin.ext h)), mem_range.mpr j.isLt⟩
  · intro j hj k hk hjk
    exact Fin.ext hjk
  · intro j hj
    obtain ⟨hji, hjn⟩ := mem_erase.mp hj
    refine ⟨⟨j, mem_range.mp hjn⟩, ?_, rfl⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hji (congrArg Fin.val h)
  · intro j hj
    rfl

theorem fin_gap_product (d : ℕ) (i : Fin (d + 1)) :
    (∏ j ∈ (univ : Finset (Fin (d + 1))).erase i, |(i.val : ℝ) - j.val|) =
      (i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ) := by
  rw [prod_fin_erase_eq (d + 1) i (fun j => |(i.val : ℝ) - j|)]
  exact natural_gap_product d i.val (by omega)

theorem sum_inverse_factorials (d : ℕ) :
    (∑ i : Fin (d + 1), (1 : ℝ) /
      ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ))) =
      (2 : ℝ) ^ d / (d.factorial : ℝ) := by
  have hdf : (d.factorial : ℝ) ≠ 0 := by positivity
  have heach (i : Fin (d + 1)) :
      (1 : ℝ) / ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ)) =
        (d.choose i.val : ℝ) / (d.factorial : ℝ) := by
    have hi : i.val  ≤  d := by omega
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_mul_factorial_mul_factorial hi)
    push_cast at h
    apply (div_eq_div_iff (by positivity) hdf).mpr
    nlinarith [h]
  simp_rw [heach]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (d.choose i : ℝ)) (d + 1)]
  congr 1
  exact_mod_cast Nat.sum_range_choose d

theorem eval_bound_of_separated_nodes (p : ℝ[X]) (d : ℕ) (hp : p.natDegree  ≤  d)
    (x : Fin (d + 1) → ℝ) (hmono : StrictMono x) (δ H : ℝ)
    (hδ : 0 < δ) (hH : 0  ≤  H) (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hgap : ∀ i j, δ * |(i.val : ℝ) - j.val|  ≤  |x i - x j|)
    (hval : ∀ i, |p.eval (x i)|  ≤  H) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    |p.eval z|  ≤  H * (4 / δ) ^ d / (d.factorial : ℝ) := by
  classical
  have hbasis (i : Fin (d + 1)) :
      |(Lagrange.basis univ x i).eval z|  ≤  (2 / δ) ^ d /
        ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ)) := by
    let s := (univ : Finset (Fin (d + 1))).erase i
    have hcard : s.card = d := by simp [s]
    have hnum : (∏ j ∈ s, |z - x j|)  ≤  (2 : ℝ) ^ d := by
      calc
        _  ≤  ∏ _j ∈ s, (2 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro j hj; positivity
          · intro j hj
            apply abs_le.mpr
            constructor <;> linarith [(hx j).1, (hx j).2, hz.1, hz.2]
        _ = _ := by simp [hcard]
    have hden : δ ^ d * ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ))  ≤ 
        ∏ j ∈ s, |x i - x j| := by
      calc
        _ = ∏ j ∈ s, δ * |(i.val : ℝ) - j.val| := by
          rw [prod_mul_distrib, prod_const, hcard]
          rw [show (∏ j ∈ s, |(i.val : ℝ) - j.val|) =
            (i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ) from fin_gap_product d i]
        _  ≤  _ := Finset.prod_le_prod₀ (fun j hj => mul_nonneg hδ.le (abs_nonneg _))
          (fun j hj => hgap i j)
    have hdpos : 0 < δ ^ d * ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ)) := by
      positivity
    have hrepr : |(Lagrange.basis univ x i).eval z| =
        (∏ j ∈ s, |z - x j|) / (∏ j ∈ s, |x i - x j|) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
        eval_sub, eval_X, Finset.abs_prod, abs_mul, abs_inv]
      change (∏ j ∈ s, |x i - x j|⁻¹ * |z - x j|) = _
      rw [prod_mul_distrib, prod_inv_distrib]
      ring
    rw [hrepr]
    calc
      _  ≤  (2 : ℝ) ^ d / (∏ j ∈ s, |x i - x j|) :=
        div_le_div_of_nonneg_right hnum (le_of_lt (hdpos.trans_le hden))
      _  ≤  (2 : ℝ) ^ d / (δ ^ d *
          ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hdpos hden
      _ = _ := by rw [div_pow]; ring
  have hdeg : p.degree < (univ : Finset (Fin (d + 1))).card := by
    simp only [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt p.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have heq := Lagrange.eq_interpolate hmono.injective.injOn hdeg
  have heval := congrArg (fun q : ℝ[X] => q.eval z) heq
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at heval
  calc
    |p.eval z| = |∑ i : Fin (d + 1), p.eval (x i) * (Lagrange.basis univ x i).eval z| :=
      congrArg abs heval
    _  ≤  ∑ i : Fin (d + 1), |p.eval (x i) * (Lagrange.basis univ x i).eval z| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ i : Fin (d + 1), H * ((2 / δ) ^ d /
        ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ))) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hval i) (hbasis i) (abs_nonneg _) hH
    _ = H * (2 / δ) ^ d * (∑ i : Fin (d + 1), (1 : ℝ) /
        ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ = H * (4 / δ) ^ d / (d.factorial : ℝ) := by
      rw [sum_inverse_factorials]
      rw [show (4 : ℝ) / δ = (2 / δ) * 2 by ring, mul_pow]
      ring
end Erdos1152
end

section
open Polynomial MeasureTheory Set
open scoped Classical

namespace Erdos1152

noncomputable def coarseRemezConstant : ℝ := 32 * Real.exp 1

theorem coarseRemezConstant_pos : 0 < coarseRemezConstant := by
  unfold coarseRemezConstant
  positivity

theorem two_le_coarseRemezConstant : 2  ≤  coarseRemezConstant := by
  have h := Real.one_le_exp (by norm_num : (0 : ℝ)  ≤  1)
  dsimp [coarseRemezConstant]
  linarith

private theorem factorial_cancellation (d : ℕ) :
    ((d + 1 : ℝ) ^ d) / (d.factorial : ℝ)  ≤  (2 * Real.exp 1) ^ d := by
  by_cases hd : d = 0
  · subst d
    norm_num
  · have hd1 : 1  ≤  d := Nat.one_le_iff_ne_zero.mpr hd
    have hd1r : (1 : ℝ)  ≤  d := by exact_mod_cast hd1
    have hbase : (d + 1 : ℝ)  ≤  2 * d := by linarith
    have hexp := Real.pow_div_factorial_le_exp (d : ℝ)
      (Nat.cast_nonneg d : (0 : ℝ)  ≤  d) d
    have he : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
      simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) d
    calc
      (d + 1 : ℝ) ^ d / (d.factorial : ℝ)
           ≤  (2 * (d : ℝ)) ^ d / (d.factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hbase d) (by positivity)
      _ = (2 : ℝ) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
        rw [mul_pow]
        ring
      _  ≤  (2 : ℝ) ^ d * Real.exp (d : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * Real.exp 1) ^ d := by rw [he, mul_pow]

theorem coarse_remez (p : ℝ[X]) (E : Set ℝ) (H : ℝ)
    (_hE : MeasurableSet E) (hEsub : E  ⊆  Icc (-1 : ℝ) 1)
    (hμ : 0 < volume.real E) (hH : 0  ≤  H)
    (hval : ∀ x ∈ E, |p.eval x|  ≤  H) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    |p.eval z|  ≤  H * (coarseRemezConstant / volume.real E) ^ p.natDegree := by
  let μ : ℝ := volume.real E
  let d : ℕ := p.natDegree
  obtain ⟨x, hxmono, hxE, hxgap⟩ := exists_sorted_samples E μ hμ rfl d
  let δ : ℝ := μ / (4 * (d + 1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsep := eval_bound_of_separated_nodes p d le_rfl x hxmono δ H hδ hH
    (fun i => hEsub (hxE i)) hxgap (fun i => hval (x i) (hxE i)) z hz
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hn0 : (d + 1 : ℝ) ≠ 0 := by positivity
  have hδval : (4 : ℝ) / δ = (16 / μ) * (d + 1) := by
    dsimp [δ]
    field_simp [hμ0, hn0]
    <;> ring
  have hfact := factorial_cancellation d
  calc
    |p.eval z|  ≤  H * (4 / δ) ^ d / (d.factorial : ℝ) := hsep
    _ = H * (16 / μ) ^ d * ((d + 1 : ℝ) ^ d / (d.factorial : ℝ)) := by
      rw [hδval, mul_pow]
      ring
    _  ≤  H * (16 / μ) ^ d * (2 * Real.exp 1) ^ d :=
      mul_le_mul_of_nonneg_left hfact (by positivity)
    _ = H * (coarseRemezConstant / volume.real E) ^ p.natDegree := by
      dsimp [coarseRemezConstant, μ, d]
      rw [show (32 * Real.exp 1) / volume.real E =
        (16 / volume.real E) * (2 * Real.exp 1) by ring,
        mul_pow (16 / volume.real E) (2 * Real.exp 1)]
      ring

end Erdos1152
end

section
open Polynomial MeasureTheory Set Filter Topology
namespace Erdos1152

theorem low_set_measure_lt_of_coarse_remez
    (b T : ℝ[X]) (E : Set ℝ) (z H B μ : ℝ)
    (hE : MeasurableSet E) (hEsub : E  ⊆  Icc (-1) 1)
    (hz : z ∈ Icc (-1) 1) (hTz : T.eval z = 1)
    (hH : 0  ≤  H) (hB : 0 < B) (hμ : 0 < μ)
    (hgrowth : ∀ x ∈ E, B  ≤  |b.eval x|)
    (hsmall : H / B * (coarseRemezConstant / μ) ^ T.natDegree < 1) :
    volume.real {x ∈ E | |(b * T).eval x|  ≤  H} < μ := by
  let L := {x ∈ E | |(b * T).eval x|  ≤  H}
  have hpmeas : MeasurableSet {x : ℝ | |(b * T).eval x|  ≤  H} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hLm : MeasurableSet L := hE.inter hpmeas
  have hLs : L  ⊆  Icc (-1) 1 := fun x hx => hEsub hx.1
  by_contra h
  have hlarge : μ  ≤  volume.real L := le_of_not_gt h
  have hlpos : 0 < volume.real L := hμ.trans_le hlarge
  have hbound : ∀ x ∈ L, |T.eval x|  ≤  H / B := by
    intro x hx
    apply (le_div_iff₀ hB).mpr
    have hp : |b.eval x| * |T.eval x|  ≤  H := by simpa [eval_mul, abs_mul] using hx.2
    nlinarith [hgrowth x hx.1, abs_nonneg (T.eval x)]
  have hr := coarse_remez T L (H / B) hLm hLs hlpos (div_nonneg hH hB.le) hbound z hz
  rw [hTz, abs_one] at hr
  have hpow : (coarseRemezConstant / volume.real L) ^ T.natDegree  ≤  (coarseRemezConstant / μ) ^ T.natDegree := by
    exact pow_le_pow_left₀ (div_nonneg coarseRemezConstant_pos.le hlpos.le) (div_le_div_of_nonneg_left coarseRemezConstant_pos.le hμ hlarge) _
  have := mul_le_mul_of_nonneg_left hpow (div_nonneg hH hB.le)
  linarith

theorem eventually_cardinal_amplification_coarse
    (rows : ℕ → ℕ) (hrows : Tendsto rows atTop atTop)
    (Y : ℕ → Finset ℝ) (z : ℕ → ℝ) (d : ℕ → ℕ) (E : ℕ → Set ℝ)
    (hzY : ∀ n, z n ∈ Y n) (hz : ∀ n, z n ∈ Icc (-1) 1)
    (hE : ∀ n, MeasurableSet (E n)) (hEsub : ∀ n, E n  ⊆  Icc (-1) 1)
    (H η μ : ℝ) (hH : 0 < H) (hη : 0 < η) (hμ : 0 < μ) (hμ2 : μ  ≤  2)
    (hd : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (hgrowth : ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
      Real.exp (η * (rows n + 1))  ≤  |(cardinalPolynomial (Y n) (z n)).eval x|) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ[X], p.natDegree  ≤  (Y n).card + d (rows n) →
      p.eval (z n) = 1 → (∀ y ∈ (Y n).erase (z n), p.eval y = 0) →
      volume.real {x ∈ E n | |p.eval x|  ≤  H} < μ := by
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hd1 : Tendsto (fun n => ((d n + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [add_div, one_div] using hd.add (tendsto_inv_atTop_zero.comp ht)
  have hsmall := eventually_remez_factor_lt_one (fun n => d n + 1) H (coarseRemezConstant / μ) η
    hH (div_pos coarseRemezConstant_pos hμ) hη hd1
  filter_upwards [hgrowth, hrows.eventually hsmall] with n hgn hsn
  intro p hp hpz hpzero
  obtain ⟨T, hfactor, hTz, hTd⟩ := cardinal_factorization (Y n) (z n) (hzY n) p (d (rows n)) hp hpz hpzero
  rw [hfactor]
  apply low_set_measure_lt_of_coarse_remez _ T (E n) (z n) H (Real.exp (η * (rows n + 1))) μ
    (hE n) (hEsub n) (hz n) hTz hH.le (Real.exp_pos _) hμ hgn
  have hC : 1  ≤  coarseRemezConstant / μ :=
    (le_div_iff₀ hμ).mpr (by linarith [two_le_coarseRemezConstant])
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hTd)
    (by positivity)) hsn

theorem eventually_cardinal_amplification_of_measure_convergence_coarse
    (rows : ℕ → ℕ) (hrows : Tendsto rows atTop atTop)
    (Y : ℕ → Finset ℝ) (z : ℕ → ℝ) (d : ℕ → ℕ) (A : Set ℝ) (E : ℕ → Set ℝ)
    (hzY : ∀ n, z n ∈ Y n) (hz : ∀ n, z n ∈ Icc (-1) 1)
    (hAsub : A  ⊆  Icc (-1) 1)
    (hE : ∀ n, MeasurableSet (E n)) (hEsub : ∀ n, E n  ⊆  A)
    (H η : ℝ) (hH : 0 < H) (hη : 0 < η)
    (hd : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (hbad : Tendsto (fun n => volume.real (A \ E n)) atTop (𝓝 0))
    (hgrowth : ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
      Real.exp (η * (rows n + 1))  ≤  |(cardinalPolynomial (Y n) (z n)).eval x|)
    (μ : ℝ) (hμ : 0 < μ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ[X], p.natDegree  ≤  (Y n).card + d (rows n) →
      p.eval (z n) = 1 → (∀ y ∈ (Y n).erase (z n), p.eval y = 0) →
      volume.real {x ∈ A | |p.eval x|  ≤  H} < μ := by
  let ε := min (μ / 2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have he := eventually_cardinal_amplification_coarse rows hrows Y z d E hzY hz hE
    (fun n => (hEsub n).trans hAsub) H η ε hH hη hε
    ((min_le_right _ _).trans (by norm_num)) hd hgrowth
  filter_upwards [he, hbad.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < μ / 2))]
    with n hn hbn
  intro p hp hpz hpzero
  have hsmall := hn p hp hpz hpzero
  have hcover : {x ∈ A | |p.eval x|  ≤  H}  ⊆ 
      {x ∈ E n | |p.eval x|  ≤  H} ∪ (A \ E n) := by
    intro x hx
    by_cases he : x ∈ E n
    · exact Or.inl ⟨he, hx.2⟩
    · exact Or.inr ⟨hx.1, he⟩
  have hfinite : volume ({x ∈ E n | |p.eval x|  ≤  H} ∪ (A \ E n)) ≠ ⊤ :=
    measure_ne_top_of_subset (show _  ⊆  Icc (-1) 1 from
      fun x hx => hx.elim (fun h => hAsub (hEsub n h.1)) (fun h => hAsub h.1)) (by simp)
  have hb := (measureReal_mono hcover hfinite).trans (measureReal_union_le _ _)
  have heμ : ε  ≤  μ / 2 := min_le_left _ _
  linarith

end Erdos1152
end

section
open Polynomial MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Erdos1152

private theorem coarse_sublinear_add_const (r : ℕ → ℕ) (C : ℕ)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((r n + C : ℕ) : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  simpa [add_div, div_eq_mul_inv, add_mul] using
    hr.add ((tendsto_inv_atTop_zero.comp ht).const_mul (C : ℝ))

theorem localIntervalData_of_cardinalGrowth_coarse (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (A : Set ℝ) (hAsub : A  ⊆  Segment) (hg : CardinalGrowthOn X A)
    (H a b : ℝ) (hH : 0 < H) (hab : a < b)
    (hfill : volume.real (Ioo a b \ A)  ≤  volume.real (Ioo a b) / 4) :
    LocalIntervalData X r H (1 / 2) a b := by
  classical
  intro S N
  obtain ⟨rows, hrows, z, hz, η, hη, E, hE, hbad, hgrowth⟩ := hg S
  have hzseg (n : ℕ) : z n ∈ Segment := by
    obtain ⟨i, _, he⟩ := (mem_unassignedNodes X S (rows n) (z n)).mp (hz n)
    exact he ▸ (X.node (rows n) i).property
  have hlen : 0 < volume.real (Ioo a b) := by
    rw [Real.volume_real_Ioo_of_le hab.le]
    exact sub_pos.mpr hab
  have he := eventually_cardinal_amplification_of_measure_convergence_coarse rows hrows
    (fun n => unassignedNodes X S (rows n)) z (fun n => r n + S.card) A E hz hzseg
    hAsub (fun n => (hE n).1) (fun n => (hE n).2) H η hH hη
    (coarse_sublinear_add_const r S.card hr) hbad hgrowth (volume.real (Ioo a b) / 4) (by positivity)
  obtain ⟨j, hj, hjN⟩ := (he.and (hrows.eventually (eventually_ge_atTop N))).exists
  let v : Segment → ℝ := fun x => if (x : ℝ) = z j then 1 else 0
  refine ⟨rows j, hjN, v, ?_, ?_⟩
  · intro i hi
    dsimp [v]
    split_ifs <;> norm_num
  · intro p hp hv
    have hdeg : p.natDegree  ≤  (unassignedNodes X S (rows j)).card + (r (rows j) + S.card) := by
      have := unassignedNodes_card X S (rows j)
      omega
    have hpz : p.eval (z j) = 1 := by
      obtain ⟨i, hi, hiZ⟩ := (mem_unassignedNodes X S (rows j) (z j)).mp (hz j)
      simpa [v, hiZ] using hv i hi
    have hpzero : ∀ y ∈ (unassignedNodes X S (rows j)).erase (z j), p.eval y = 0 := by
      intro y hy
      obtain ⟨i, hi, hiy⟩ := (mem_unassignedNodes X S (rows j) y).mp (Finset.mem_of_mem_erase hy)
      simpa [v, hiy, Finset.ne_of_mem_erase hy] using hv i hi
    have hlow := hj p hdeg hpz hpzero
    have hcover : {x | |p.eval x|  ≤  H} ∩ Ioo a b  ⊆ 
        {x ∈ A | |p.eval x|  ≤  H} ∪ (Ioo a b \ A) := by
      intro x hx
      by_cases hxa : x ∈ A
      · exact Or.inl ⟨hxa, hx.1⟩
      · exact Or.inr ⟨hx.2, hxa⟩
    have hf1 : volume {x ∈ A | |p.eval x|  ≤  H} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hx => hAsub hx.1) (by simp [Segment])
    have hf2 : volume (Ioo a b \ A) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (by simp)
    have hb := (measureReal_mono hcover (measure_union_lt_top hf1.lt_top hf2.lt_top).ne).trans
      (measureReal_union_le _ _)
    linarith

theorem localAmplificationAbove_of_cardinalGrowthCover_coarse (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (A : Set ℝ) (hg : CardinalGrowthCover X A) : LocalAmplificationAbove X r A := by
  obtain ⟨B, hB, hcover⟩ := hg
  have hd (j : ℕ) : ∀ᵐ x ∂volume, x ∈ B j → ∀ ε > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧
        volume.real (Ioo (x - h) (x + h) \ B j)  ≤ 
          volume.real (Ioo (x - h) (x + h)) / 4 :=
    ae_imp_of_ae_restrict (ae_small_interval_complement (B j) (hB j).1)
  have hdall := ae_all_iff.mpr hd
  intro H hH
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [hcover, ae_restrict_of_ae hdall] with x hx hdx
  intro hxa ε hε
  obtain ⟨j, hxj⟩ := hx hxa
  obtain ⟨h, hh, hhe, hfill⟩ := hdx j hxj ε hε
  refine ⟨h, hh, hhe, ?_⟩
  exact localIntervalData_of_cardinalGrowth_coarse X r hr (B j) (hB j).2.1 (hB j).2.2
    H (x - h) (x + h) (by linarith) (by linarith) hfill

end Erdos1152
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem cardinalGoodSet_bad_tendsto_zero
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (S : Finset Segment) (c η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => volume.real
      (V3.highRegion (potential μ) c \
        V3.cardinalGoodSet (potential μ) c η (unassignedNodes X S (rows j))
          (rows j + 1 : ℝ))) atTop (𝓝 0) := by
  have hlim := (unassigned_potential_L1 X rows hr μ hμ S).div_const η
  simp only [zero_div] at hlim
  apply squeeze_zero (fun j => ENNReal.toReal_nonneg) _ hlim
  intro j
  let Y := unassignedNodes X S (rows j)
  let e : ℝ → ℝ := fun x =>
    |V3.finiteLogPotential Y (rows j + 1 : ℝ) x - potential μ x|
  have hY : ∀ y ∈ Y, y ∈ Segment := by
    intro y hy
    rw [show Y = rowNodes X (rows j) \ deletedReal S from
      unassignedNodes_eq_sdiff X S (rows j)] at hy
    exact rowNodes_subset X (rows j) (Finset.mem_sdiff.mp hy).1
  have he : Integrable e baseMeasure :=
    ((finitePotential_integrable Y (rows j + 1 : ℝ) hY).sub
      (integrable_potential μ)).abs
  have he0 : 0  ≤  ∫ x, e x ∂baseMeasure := integral_nonneg (fun _ => abs_nonneg _)
  have her : (∫⁻ x in Segment, ENNReal.ofReal (e x)) =
      ENNReal.ofReal (∫ x, e x ∂baseMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal he
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).symm
  have hineq := V3.cardinalGoodSet_error_measure (potential μ)
    (measurable_potential μ) c η Y (rows j + 1 : ℝ)
  change ENNReal.ofReal η * volume
      (V3.highRegion (potential μ) c \ V3.cardinalGoodSet (potential μ) c η Y
        (rows j + 1 : ℝ))  ≤  ∫⁻ x in Segment, ENNReal.ofReal (e x) at hineq
  rw [her] at hineq
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le,
    ENNReal.toReal_ofReal he0] at hreal
  apply (le_div_iff₀ hη).mpr
  simpa only [Measure.real, mul_comm] using hreal

theorem cardinalGrowthOn_potential_layer
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (k : ℕ) (b η : ℝ) (hη : 0 < η)
    (hmass : 0 < (μ : Measure Segment) (Subtype.val ⁻¹' sourceRegion μ k b η)) :
    CardinalGrowthOn X (V3.highRegion (potential μ) (b + 3 * η)) := by
  classical
  intro S
  have hf := eventually_finite_source_hypotheses X rows hr μ hμ k b η hη hmass S
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hf
  let tail : ℕ → ℕ := fun j => j + j₀
  have ht : Tendsto tail atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp [tail]; omega) tendsto_id
  let ns : ℕ → ℕ := fun j => rows (tail j)
  have hns : Tendsto ns atTop atTop := hr.comp ht
  have hμns : Tendsto (fun j => V3.empiricalProbability X (ns j)) atTop (𝓝 μ) :=
    hμ.comp ht
  have hsource (j : ℕ) : ∃ z ∈ unassignedNodes X S (ns j),
      ∀ x ∈ V3.cardinalGoodSet (potential μ) (b + 3 * η) η
        (unassignedNodes X S (ns j)) (ns j + 1 : ℝ),
        Real.exp (η * (ns j + 1 : ℝ))  ≤ 
          |(cardinalPolynomial (unassignedNodes X S (ns j)) z).eval x| := by
    obtain ⟨hc, hu, hcost, hp⟩ := hj₀ (tail j) (by dsimp [tail]; omega)
    obtain ⟨z, hz, _, hgrow, _⟩ := V3.finite_cardinal_growth_with_error_bound
      (rowNodes X (ns j)) (deletedReal S) (sourceRegion μ k b η) (potential μ)
      (ns j + 1 : ℝ) (cutoff k) b η η (by positivity) (cutoff_pos k)
      (cutoff_le_one k) (measurable_potential μ) (fun x hx => rowNodes_subset X (ns j) hx)
      hc hu hcost hp
    refine ⟨z, ?_, ?_⟩
    · simpa only [unassignedNodes_eq_sdiff] using hz
    · simpa only [unassignedNodes_eq_sdiff] using hgrow
  choose z hz hzg using hsource
  let E : ℕ → Set ℝ := fun j => V3.cardinalGoodSet (potential μ) (b + 3 * η) η
    (unassignedNodes X S (ns j)) (ns j + 1 : ℝ)
  refine ⟨ns, hns, z, hz, η, hη, E, ?_, ?_, ?_⟩
  · intro j
    exact ⟨V3.measurable_cardinalGoodSet (potential μ) (measurable_potential μ) _ _ _ _,
      V3.cardinalGoodSet_subset _ _ _ _ _⟩
  · exact cardinalGoodSet_bad_tendsto_zero X ns hns μ hμns S (b + 3 * η) η hη
  · exact Filter.Eventually.of_forall hzg

theorem cardinalGrowthOn_empty (X : NodeArray) : CardinalGrowthOn X ∅ := by
  classical
  intro S
  let rows : ℕ → ℕ := fun j => j + S.card
  have hr : Tendsto rows atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp [rows]; omega) tendsto_id
  have hne (j : ℕ) : (unassignedNodes X S (rows j)).Nonempty := by
    have hc := unassignedNodes_card X S (rows j)
    apply Finset.card_pos.mp
    dsimp [rows] at hc ⊢
    omega
  choose z hz using hne
  refine ⟨rows, hr, z, hz, 1, by norm_num, fun _ => ∅, ?_, ?_, ?_⟩
  · intro j
    exact ⟨MeasurableSet.empty, Set.Subset.rfl⟩
  · simpa only [Set.sdiff_self, measureReal_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · filter_upwards with j x hx
    exact False.elim hx

abbrev LevelIndex := ℕ × ℚ × ℚ

def ValidLevel (μ : ProbabilityMeasure Segment) (q : LevelIndex) : Prop :=
  0 < (q.2.2 : ℝ) ∧
    0 < (μ : Measure Segment)
      (Subtype.val ⁻¹' sourceRegion μ q.1 (q.2.1 : ℝ) (q.2.2 : ℝ))

noncomputable def potentialLayer (μ : ProbabilityMeasure Segment) (q : LevelIndex) : Set ℝ :=
  if ValidLevel μ q then V3.highRegion (potential μ) ((q.2.1 : ℝ) + 3 * (q.2.2 : ℝ))
  else ∅

noncomputable def highPotentialRegion (μ : ProbabilityMeasure Segment) : Set ℝ :=
  ⋃ q : LevelIndex, potentialLayer μ q

theorem measurable_potentialLayer (μ : ProbabilityMeasure Segment) (q : LevelIndex) :
    MeasurableSet (potentialLayer μ q) := by
  classical
  unfold potentialLayer
  split_ifs
  · exact V3.measurable_highRegion _ (measurable_potential μ) _
  · exact MeasurableSet.empty

theorem potentialLayer_subset (μ : ProbabilityMeasure Segment) (q : LevelIndex) :
    potentialLayer μ q  ⊆  Segment := by
  classical
  unfold potentialLayer
  split_ifs
  · exact fun _ hx => hx.1
  · exact empty_subset _

theorem measurable_highPotentialRegion (μ : ProbabilityMeasure Segment) :
    MeasurableSet (highPotentialRegion μ) :=
  MeasurableSet.iUnion (measurable_potentialLayer μ)

theorem highPotentialRegion_subset (μ : ProbabilityMeasure Segment) :
    highPotentialRegion μ  ⊆  Segment := by
  intro x hx
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
  exact potentialLayer_subset μ q hq

theorem cardinalGrowthOn_all_layers
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (q : LevelIndex) : CardinalGrowthOn X (potentialLayer μ q) := by
  classical
  by_cases hq : ValidLevel μ q
  · rw [potentialLayer, if_pos hq]
    exact cardinalGrowthOn_potential_layer X rows hr μ hμ q.1 _ _ hq.1 hq.2
  · rw [potentialLayer, if_neg hq]
    exact cardinalGrowthOn_empty X

theorem cardinalGrowthCover_of_weak_limit
    (X : NodeArray) (rows : ℕ → ℕ) (hr : Tendsto rows atTop atTop)
    (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ)) :
    CardinalGrowthCover X (highPotentialRegion μ) := by
  classical
  let qn : ℕ → LevelIndex := fun n => (Encodable.decode (α := LevelIndex) n).getD (0, 0, 0)
  let B : ℕ → Set ℝ := fun n => potentialLayer μ (qn n)
  refine ⟨B, ?_, ?_⟩
  · intro n
    exact ⟨measurable_potentialLayer μ (qn n), potentialLayer_subset μ (qn n),
      cardinalGrowthOn_all_layers X rows hr μ hμ (qn n)⟩
  · filter_upwards with x hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    refine ⟨Encodable.encode q, ?_⟩
    simpa only [B, qn, Encodable.encodek, Option.getD_some] using hq

noncomputable def canonicalRows (X : NodeArray) : ℕ → ℕ :=
  Classical.choose (V3.exists_empirical_weak_subsequence X)

noncomputable def canonicalMeasure (X : NodeArray) : ProbabilityMeasure Segment :=
  Classical.choose (Classical.choose_spec (V3.exists_empirical_weak_subsequence X)).2

theorem canonicalRows_strictMono (X : NodeArray) : StrictMono (canonicalRows X) :=
  (Classical.choose_spec (V3.exists_empirical_weak_subsequence X)).1

theorem canonicalRows_tendsto (X : NodeArray) :
    Tendsto (canonicalRows X) atTop atTop := (canonicalRows_strictMono X).tendsto_atTop

theorem canonicalMeasure_weak (X : NodeArray) :
    Tendsto (fun j => V3.empiricalProbability X (canonicalRows X j)) atTop
      (𝓝 (canonicalMeasure X)) :=
  Classical.choose_spec ((Classical.choose_spec
    (V3.exists_empirical_weak_subsequence X)).2)

noncomputable def canonicalHighRegion (X : NodeArray) : Set ℝ :=
  highPotentialRegion (canonicalMeasure X)

theorem cardinalGrowthCover_canonical (X : NodeArray) :
    CardinalGrowthCover X (canonicalHighRegion X) :=
  cardinalGrowthCover_of_weak_limit X (canonicalRows X) (canonicalRows_tendsto X)
    (canonicalMeasure X) (canonicalMeasure_weak X)

theorem localAmplificationAbove_canonical (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0)) :
    LocalAmplificationAbove X r (canonicalHighRegion X) :=
  localAmplificationAbove_of_cardinalGrowthCover_coarse X r hr
    (canonicalHighRegion X) (cardinalGrowthCover_canonical X)

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

def SourceLevel (μ : ProbabilityMeasure Segment) (c : ℝ) : Prop :=
  ∃ k : ℕ, 0 < (μ : Measure Segment) {t | truncPotential μ k (t : ℝ) < c}

noncomputable def sourceValues (μ : ProbabilityMeasure Segment) : Set EReal :=
  ((↑) : ℝ → EReal) '' {c | SourceLevel μ c}

noncomputable def potentialFloor (μ : ProbabilityMeasure Segment) : EReal :=
  sInf (sourceValues μ)

noncomputable def extendedPotential (μ : ProbabilityMeasure Segment) (x : ℝ) : EReal :=
  ⨅ k : ℕ, (truncPotential μ k x : EReal)

theorem integrable_trunc_section (μ : ProbabilityMeasure Segment) (k : ℕ) (x : ℝ) :
    Integrable (fun t : Segment => truncProfile k (x - (t : ℝ))) (μ : Measure Segment) :=
  ((continuous_truncProfile k).comp (continuous_const.sub continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem cutoff_antitone : Antitone cutoff := by
  intro k l hkl
  unfold cutoff
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)

theorem truncProfile_antitone (u : ℝ) : Antitone (fun k => truncProfile k u) := by
  intro k l hkl
  unfold truncProfile
  apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos l) (le_max_left _ _))
  exact max_le_max (cutoff_antitone hkl) le_rfl

theorem truncPotential_antitone (μ : ProbabilityMeasure Segment) (x : ℝ) :
    Antitone (fun k => truncPotential μ k x) := by
  intro k l hkl
  exact integral_mono (integrable_trunc_section μ l x) (integrable_trunc_section μ k x)
    (fun t => truncProfile_antitone (x - (t : ℝ)) hkl)

theorem extendedPotential_limit (μ : ProbabilityMeasure Segment) (x : ℝ) :
    Tendsto (fun k => (truncPotential μ k x : EReal)) atTop
      (𝓝 (extendedPotential μ x)) := by
  apply tendsto_atTop_iInf
  intro k l hkl
  exact EReal.coe_le_coe_iff.mpr (truncPotential_antitone μ x hkl)

theorem truncProfile_abs_le_log (k : ℕ) (u : ℝ) (hu : u ≠ 0) :
    |truncProfile k u|  ≤  |logProfile u| := by
  by_cases hh : cutoff k  ≤  |u|
  · simp only [truncProfile, logProfile, max_eq_right hh, le_refl]
  · have huτ : |u|  ≤  cutoff k := (lt_of_not_ge hh).le
    have hlo := Real.log_le_log (abs_pos.mpr hu) huτ
    have hnonpos := Real.log_nonpos (cutoff_pos k).le (cutoff_le_one k)
    have hnonpos' := Real.log_nonpos (abs_nonneg u) (huτ.trans (cutoff_le_one k))
    simp only [truncProfile, logProfile, max_eq_left huτ,
      abs_of_nonpos hnonpos, abs_of_nonpos hnonpos']
    linarith

theorem truncProfile_tendsto_log (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun k => truncProfile k u) atTop (𝓝 (logProfile u)) := by
  have he := cutoff_tendsto_zero.eventually (gt_mem_nhds (abs_pos.mpr hu))
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with k hk
  simp only [truncProfile, logProfile, max_eq_right hk.le]

theorem ae_source_off_diagonal (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, ∀ᵐ t : Segment ∂(μ : Measure Segment), x ≠ (t : ℝ) := by
  rw [Measure.ae_ae_comm]
  · exact Filter.Eventually.of_forall (fun t =>
      ae_restrict_of_ae (Measure.ae_ne volume (t : ℝ)))
  · exact (measurableSet_eq_fun measurable_fst
      (measurable_subtype_coe.comp measurable_snd)).compl

theorem ae_truncPotential_tendsto (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,
      Tendsto (fun k => truncPotential μ k x) atTop (𝓝 (potential μ x)) := by
  filter_upwards [(log_integrable_product μ).prod_right_ae, ae_source_off_diagonal μ]
    with x hx hdiag
  apply tendsto_integral_of_dominated_convergence (fun t : Segment => |logProfile (x - t)|)
  · intro k
    exact (integrable_trunc_section μ k x).aestronglyMeasurable
  · exact hx.abs
  · intro k
    filter_upwards [hdiag] with t ht
    simpa only [Real.norm_eq_abs] using truncProfile_abs_le_log k (x - t)
      (sub_ne_zero.mpr ht)
  · filter_upwards [hdiag] with t ht
    exact truncProfile_tendsto_log (x - t) (sub_ne_zero.mpr ht)

theorem ae_extendedPotential_eq (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, extendedPotential μ x = (potential μ x : EReal) := by
  filter_upwards [ae_truncPotential_tendsto μ] with x hx
  exact tendsto_nhds_unique (extendedPotential_limit μ x)
    (EReal.tendsto_coe.mpr hx)

theorem potentialFloor_lt_iff (μ : ProbabilityMeasure Segment) (u : ℝ) :
    potentialFloor μ < (u : EReal) ↔ ∃ c : ℝ, SourceLevel μ c ∧ c < u := by
  change sInf (sourceValues μ) < (u : EReal) ↔ _
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨v, ⟨c, hc, rfl⟩, hcu⟩
    exact ⟨c, hc, EReal.coe_lt_coe_iff.mp hcu⟩
  · rintro ⟨c, hc, hcu⟩
    exact ⟨(c : EReal), ⟨c, hc, rfl⟩, EReal.coe_lt_coe_iff.mpr hcu⟩

theorem SourceLevel.mono {μ : ProbabilityMeasure Segment} {c d : ℝ}
    (hc : SourceLevel μ c) (hcd : c  ≤  d) : SourceLevel μ d := by
  obtain ⟨k, hk⟩ := hc
  exact ⟨k, hk.trans_le (measure_mono (fun t ht => ht.trans_le hcd))⟩

theorem mem_highPotentialRegion_iff (μ : ProbabilityMeasure Segment) (x : ℝ) :
    x ∈ highPotentialRegion μ ↔ x ∈ Segment ∧ potentialFloor μ < (potential μ x : EReal) := by
  classical
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    by_cases hv : ValidLevel μ q
    · rw [potentialLayer, if_pos hv] at hq
      refine ⟨hq.1, (potentialFloor_lt_iff μ _).mpr ?_⟩
      refine ⟨(q.2.1 : ℝ) - 2 * (q.2.2 : ℝ), ⟨q.1, hv.2⟩, ?_⟩
      have hhigh : (q.2.1 : ℝ) + 3 * (q.2.2 : ℝ)  ≤  potential μ x := hq.2
      linarith [hv.1]
    · simpa only [potentialLayer, if_neg hv, Set.mem_empty_iff_false] using hq
  · rintro ⟨hx, hfloor⟩
    obtain ⟨c, ⟨k, hc⟩, hcx⟩ := (potentialFloor_lt_iff μ _).mp hfloor
    obtain ⟨ηq, hη0, hηbound⟩ := exists_rat_btwn (by linarith : (0 : ℝ) < (potential μ x - c) / 10)
    obtain ⟨bq, hcb, hbx⟩ := exists_rat_btwn
      (by linarith : c + 2 * (ηq : ℝ) < potential μ x - 3 * (ηq : ℝ))
    let q : LevelIndex := (k, bq, ηq)
    have hmass : 0 < (μ : Measure Segment)
        (Subtype.val ⁻¹' sourceRegion μ k (bq : ℝ) (ηq : ℝ)) := by
      apply hc.trans_le
      apply measure_mono
      intro t ht
      change truncPotential μ k (t : ℝ) < c at ht
      change truncPotential μ k (t : ℝ) < (bq : ℝ) - 2 * (ηq : ℝ)
      linarith
    have hv : ValidLevel μ q := ⟨hη0, hmass⟩
    apply Set.mem_iUnion.mpr
    refine ⟨q, ?_⟩
    rw [potentialLayer, if_pos hv]
    exact ⟨hx, by dsimp [q]; linarith⟩

theorem highPotentialRegion_eq_threshold (μ : ProbabilityMeasure Segment) :
    highPotentialRegion μ = Segment ∩ {x | potentialFloor μ < (potential μ x : EReal)} := by
  ext x
  exact mem_highPotentialRegion_iff μ x

theorem highPotentialRegion_of_floor_bot (μ : ProbabilityMeasure Segment)
    (ha : potentialFloor μ = ⊥) : highPotentialRegion μ = Segment := by
  ext x
  rw [mem_highPotentialRegion_iff, ha]
  simp

theorem ae_highPotentialRegion_iff_extended (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,
      x ∈ highPotentialRegion μ ↔ potentialFloor μ < extendedPotential μ x := by
  filter_upwards [ae_extendedPotential_eq μ, ae_restrict_mem measurableSet_Icc]
    with x hx hxseg
  rw [mem_highPotentialRegion_iff, hx]
  exact and_iff_right hxseg

theorem localAmplificationMinimal_floor_bot (X : NodeArray) (r : ℕ → ℕ)
    (ha : potentialFloor (canonicalMeasure X) = ⊥) :
    LocalAmplificationMinimal X r (canonicalHighRegion X) := by
  have hG : canonicalHighRegion X = Segment :=
    highPotentialRegion_of_floor_bot (canonicalMeasure X) ha
  intro H hH
  refine ⟨1, by norm_num, le_rfl, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  intro hxc
  have hxG : x ∈ canonicalHighRegion X := by
    rw [hG]
    exact ⟨hx.1.le, hx.2.le⟩
  exact False.elim (hxc hxG)

theorem potentialFloor_ne_top (μ : ProbabilityMeasure Segment) : potentialFloor μ ≠ ⊤ := by
  have hbound (t : Segment) : truncPotential μ 0 (t : ℝ)  ≤  Real.log 2 := by
    calc
      _  ≤  ∫ _z : Segment, Real.log 2 ∂(μ : Measure Segment) := by
        apply integral_mono (integrable_trunc_section μ 0 t) (integrable_const _)
        intro z
        apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos 0) (le_max_left _ _))
        apply max_le
        · exact (cutoff_le_one 0).trans (by norm_num)
        · apply abs_le.mpr
          constructor <;> linarith [t.property.1, t.property.2, z.property.1, z.property.2]
      _ = Real.log 2 := by simp
  have hs : SourceLevel μ (Real.log 2 + 1) := by
    refine ⟨0, ?_⟩
    have heq : {t : Segment | truncPotential μ 0 t < Real.log 2 + 1} = Set.univ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      linarith [hbound t]
    rw [heq]
    simp
  have hle : potentialFloor μ  ≤  ((Real.log 2 + 1 : ℝ) : EReal) :=
    sInf_le ⟨Real.log 2 + 1, hs, rfl⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

theorem potentialFloor_le_trunc_at_support (μ : ProbabilityMeasure Segment)
    (t : Segment) (ht : t ∈ (μ : Measure Segment).support) (k : ℕ) :
    potentialFloor μ  ≤  (truncPotential μ k (t : ℝ) : EReal) := by
  by_contra! hlt
  obtain ⟨c, hc₁, hc₂⟩ := EReal.exists_between_coe_real hlt
  have htc : truncPotential μ k (t : ℝ) < c := EReal.coe_lt_coe_iff.mp hc₁
  have hopen : IsOpen {z : Segment | truncPotential μ k (z : ℝ) < c} :=
    isOpen_lt ((continuous_truncPotential μ k).comp continuous_subtype_val) continuous_const
  have hmass := (Measure.mem_support_iff_forall t).mp ht _ (hopen.mem_nhds htc)
  have hle : potentialFloor μ  ≤  (c : EReal) := sInf_le ⟨c, ⟨k, hmass⟩, rfl⟩
  exact (not_le_of_gt hc₂) hle

theorem potentialFloor_le_extended_at_support (μ : ProbabilityMeasure Segment)
    (t : Segment) (ht : t ∈ (μ : Measure Segment).support) :
    potentialFloor μ  ≤  extendedPotential μ t :=
  le_iInf (fun k => potentialFloor_le_trunc_at_support μ t ht k)

theorem potentialFloor_eq_iInf_support (μ : ProbabilityMeasure Segment) :
    potentialFloor μ =
      ⨅ (t : Segment) (_ : t ∈ (μ : Measure Segment).support), extendedPotential μ t := by
  apply le_antisymm
  · exact le_iInf (fun t => le_iInf (fun ht => potentialFloor_le_extended_at_support μ t ht))
  · apply le_sInf
    rintro v ⟨c, ⟨k, hk⟩, rfl⟩
    obtain ⟨t, htc, hts⟩ := Measure.nonempty_inter_support_of_pos hk
    calc
      _  ≤  extendedPotential μ t := iInf_le_of_le t (iInf_le _ hts)
      _  ≤  (truncPotential μ k t : EReal) := iInf_le _ k
      _  ≤  (c : EReal) := EReal.coe_le_coe_iff.mpr htc.le

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def supportReal (μ : ProbabilityMeasure Segment) : Set ℝ :=
  Subtype.val '' (μ : Measure Segment).support

theorem supportReal_compact (μ : ProbabilityMeasure Segment) : IsCompact (supportReal μ) :=
  (Measure.isClosed_support.isCompact).image continuous_subtype_val

theorem supportReal_nonempty (μ : ProbabilityMeasure Segment) : (supportReal μ).Nonempty := by
  have hp : 0 < (μ : Measure Segment) Set.univ := by simp
  obtain ⟨t, _, ht⟩ := Measure.nonempty_inter_support_of_pos hp
  exact ⟨(t : ℝ), ⟨t, ht, rfl⟩⟩

theorem ae_mem_supportReal (μ : ProbabilityMeasure Segment) :
    ∀ᵐ t : Segment ∂(μ : Measure Segment), (t : ℝ) ∈ supportReal μ := by
  filter_upwards [Measure.support_mem_ae (μ := (μ : Measure Segment))] with t ht
  exact ⟨t, ht, rfl⟩

theorem potentialFloor_le_trunc_supportReal (μ : ProbabilityMeasure Segment)
    (x : ℝ) (hx : x ∈ supportReal μ) (k : ℕ) :
    potentialFloor μ  ≤  (truncPotential μ k x : EReal) := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact potentialFloor_le_trunc_at_support μ t ht k

theorem log_section_integrable_away (μ : ProbabilityMeasure Segment) (x d : ℝ)
    (hd : 0 < d) (haway : ∀ᵐ t : Segment ∂(μ : Measure Segment), d  ≤  |x - t|) :
    Integrable (fun t : Segment => logProfile (x - t)) (μ : Measure Segment) := by
  obtain ⟨k, hk⟩ := (cutoff_tendsto_zero.eventually (gt_mem_nhds hd)).exists
  apply (integrable_trunc_section μ k x).congr
  filter_upwards [haway] with t ht
  simp only [truncProfile, logProfile, max_eq_right (hk.le.trans ht)]

theorem extendedPotential_eq_potential_away (μ : ProbabilityMeasure Segment) (x d : ℝ)
    (hd : 0 < d) (haway : ∀ᵐ t : Segment ∂(μ : Measure Segment), d  ≤  |x - t|) :
    extendedPotential μ x = (potential μ x : EReal) := by
  have he : ∀ᶠ k in atTop, truncPotential μ k x = potential μ x := by
    filter_upwards [cutoff_tendsto_zero.eventually (gt_mem_nhds hd)] with k hk
    apply integral_congr_ae
    filter_upwards [haway] with t ht
    simp only [truncProfile, logProfile, max_eq_right (hk.le.trans ht)]
  have hlim : Tendsto (fun k => (truncPotential μ k x : EReal)) atTop
      (𝓝 (potential μ x : EReal)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    rw [hk]
  exact tendsto_nhds_unique (extendedPotential_limit μ x) hlim

theorem gap_distance (a b x t : ℝ) (hx : x ∈ Ioo a b)
    (ht : t  ≤  a ∨ b  ≤  t) : min (x - a) (b - x)  ≤  |x - t| := by
  rcases ht with ht | ht
  · rw [abs_of_nonneg (by linarith [hx.1] : 0  ≤  x - t)]
    exact (min_le_left _ _).trans (by linarith)
  · rw [abs_of_nonpos (by linarith [hx.2] : x - t  ≤  0)]
    exact (min_le_right _ _).trans (by linarith)

theorem logProfile_gap_jensen (a b y z t lam_ θ : ℝ)
    (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b) (ht : t  ≤  a ∨ b  ≤  t)
    (hlam_ : 0  ≤  lam_) (hθ : 0  ≤  θ) (hsum : lam_ + θ = 1) :
    lam_ * logProfile (y - t) + θ * logProfile (z - t)  ≤ 
      logProfile (lam_ * y + θ * z - t) := by
  rcases ht with ht | ht
  · have hy' : 0 < y - t := by linarith [hy.1]
    have hz' : 0 < z - t := by linarith [hz.1]
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 hy' hz' hlam_ hθ hsum
    have hp : 0 < lam_ * (y - t) + θ * (z - t) := by
      by_cases hzero : lam_ = 0
      · have hθone : θ = 1 := by linarith
        simpa only [hzero, hθone, zero_mul, one_mul, zero_add] using hz'
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (lt_of_le_of_ne hlam_ (Ne.symm hzero)) hy') (mul_nonneg hθ hz'.le)
    have he : lam_ * (y - t) + θ * (z - t) = lam_ * y + θ * z - t := by
      calc
        _ = lam_ * y + θ * z - (lam_ + θ) * t := by ring
        _ = _ := by rw [hsum]; ring
    simp only [smul_eq_mul] at hc
    simp only [logProfile, abs_of_pos hy', abs_of_pos hz']
    rw [← he, abs_of_pos hp]
    exact hc
  · have hy' : 0 < t - y := by linarith [hy.2]
    have hz' : 0 < t - z := by linarith [hz.2]
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 hy' hz' hlam_ hθ hsum
    have hp : 0 < lam_ * (t - y) + θ * (t - z) := by
      by_cases hzero : lam_ = 0
      · have hθone : θ = 1 := by linarith
        simpa only [hzero, hθone, zero_mul, one_mul, zero_add] using hz'
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (lt_of_le_of_ne hlam_ (Ne.symm hzero)) hy') (mul_nonneg hθ hz'.le)
    have he : lam_ * (t - y) + θ * (t - z) = -(lam_ * y + θ * z - t) := by
      calc
        _ = (lam_ + θ) * t - (lam_ * y + θ * z) := by ring
        _ = _ := by rw [hsum]; ring
    simp only [smul_eq_mul] at hc
    simp only [logProfile, abs_of_neg (by linarith : y - t < 0),
      abs_of_neg (by linarith : z - t < 0)]
    have habs : |lam_ * y + θ * z - t| = lam_ * (t - y) + θ * (t - z) := by
      rw [he, abs_of_neg (by linarith : lam_ * y + θ * z - t < 0)]
    rw [habs]
    have hc' : lam_ * Real.log (t - y) + θ * Real.log (t - z)  ≤ 
        Real.log (lam_ * (t - y) + θ * (t - z)) := hc
    simpa only [neg_sub] using hc'

theorem potential_concave_gap (μ : ProbabilityMeasure Segment) (a b : ℝ)
    (hgap : ∀ᵐ t : Segment ∂(μ : Measure Segment), (t : ℝ)  ≤  a ∨ b  ≤  t) :
    ConcaveOn ℝ (Ioo a b) (potential μ) := by
  refine ⟨convex_Ioo a b, ?_⟩
  intro y hy z hz lam_ θ hlam_ hθ hsum
  have hw : lam_ * y + θ * z ∈ Ioo a b := by
    simpa only [smul_eq_mul] using (convex_Ioo a b) hy hz hlam_ hθ hsum
  have hi (x : ℝ) (hx : x ∈ Ioo a b) :
      Integrable (fun t : Segment => logProfile (x - t)) (μ : Measure Segment) := by
    apply log_section_integrable_away μ x (min (x - a) (b - x))
      (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    filter_upwards [hgap] with t ht
    exact gap_distance a b x t hx ht
  simp only [smul_eq_mul]
  rw [potential, potential, potential, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi y hy).const_mul lam_) ((hi z hz).const_mul θ)]
  apply integral_mono_ae (((hi y hy).const_mul lam_).add ((hi z hz).const_mul θ)) (hi _ hw)
  filter_upwards [hgap] with t ht
  exact logProfile_gap_jensen a b y z t lam_ θ hy hz ht hlam_ hθ hsum

theorem left_endpoint_log_bound (a b t δ : ℝ) (k : ℕ)
    (hab : a < b) (hδ : 0 < δ) (hδsmall : δ  ≤  (b - a) / 4)
    (hk : cutoff k  ≤  δ) (ht : t  ≤  a ∨ b  ≤  t) :
    truncProfile k (a - t) + Real.log (1 - δ / (b - a))  ≤  logProfile (a + δ - t) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hc : 0 < 1 - δ / (b - a) := by rw [sub_pos, div_lt_one hd]; linarith
  have hc1 : 1 - δ / (b - a)  ≤  1 := by
    have := div_nonneg hδ.le hd.le
    linarith
  have hlogc := Real.log_nonpos hc.le hc1
  rcases ht with ht | ht
  · have hraw : 0 < a + δ - t := by linarith
    have hmax : max (cutoff k) |a - t|  ≤  |a + δ - t| := by
      rw [abs_of_nonneg (by linarith : 0  ≤  a - t), abs_of_pos hraw]
      exact max_le (by linarith) (by linarith)
    have hlog := Real.log_le_log (lt_of_lt_of_le (cutoff_pos k) (le_max_left _ _)) hmax
    dsimp only [truncProfile, logProfile]
    linarith
  · have hta : 0 < t - a := by linarith
    have hbase : max (cutoff k) |a - t| = t - a := by
      rw [abs_of_nonpos (by linarith : a - t  ≤  0), neg_sub]
      apply max_eq_right
      linarith
    have hraw : 0 < t - a - δ := by linarith
    have hprod : (1 - δ / (b - a)) * (t - a)  ≤  t - a - δ := by
      have hquot : δ  ≤  (δ / (b - a)) * (t - a) := by
        have hm := mul_le_mul_of_nonneg_left (show b - a  ≤  t - a by linarith)
          (div_nonneg hδ.le hd.le)
        have he : (δ / (b - a)) * (b - a) = δ := div_mul_cancel₀ δ hd.ne'
        linarith
      nlinarith
    have hlog := Real.log_le_log (mul_pos hc hta) hprod
    rw [Real.log_mul hc.ne' hta.ne'] at hlog
    dsimp only [truncProfile, logProfile]
    rw [hbase, abs_of_neg (by linarith : a + δ - t < 0)]
    rw [show -(a + δ - t) = t - a - δ by ring]
    linarith

theorem right_endpoint_log_bound (a b t δ : ℝ) (k : ℕ)
    (hab : a < b) (hδ : 0 < δ) (hδsmall : δ  ≤  (b - a) / 4)
    (hk : cutoff k  ≤  δ) (ht : t  ≤  a ∨ b  ≤  t) :
    truncProfile k (b - t) + Real.log (1 - δ / (b - a))  ≤  logProfile (b - δ - t) := by
  have h := left_endpoint_log_bound (-b) (-a) (-t) δ k (by linarith) hδ
    (by linarith) hk (ht.elim (fun h => Or.inr (by linarith)) (fun h => Or.inl (by linarith)))
  have hleft : truncProfile k (-b - -t) = truncProfile k (b - t) := by
    unfold truncProfile
    rw [show -b - -t = -(b - t) by ring, abs_neg]
  have hright : logProfile (-b + δ - -t) = logProfile (b - δ - t) := by
    unfold logProfile
    rw [show -b + δ - -t = -(b - δ - t) by ring, abs_neg]
  simpa only [hleft, hright, show -a - -b = b - a by ring] using h

theorem potential_ge_of_gap_endpoint_bounds (μ : ProbabilityMeasure Segment)
    (a b x A : ℝ) (hax : a < x) (hxb : x < b)
    (hgap : ∀ᵐ t : Segment ∂(μ : Measure Segment), (t : ℝ)  ≤  a ∨ b  ≤  t)
    (ha : ∀ k, A  ≤  truncPotential μ k a) (hb : ∀ k, A  ≤  truncPotential μ k b) :
    A  ≤  potential μ x := by
  let δ : ℕ → ℝ := fun n => (b - a) / (n + 4 : ℝ)
  have hd : 0 < b - a := by linarith
  have hδpos (n : ℕ) : 0 < δ n := div_pos hd (by positivity)
  have hδsmall (n : ℕ) : δ n  ≤  (b - a) / 4 := by
    apply div_le_div_of_nonneg_left hd.le (by norm_num)
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n + 4 : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    simpa only [δ, Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hN).const_mul (b - a)
  have he : ∀ᶠ n : ℕ in atTop, δ n < min (x - a) (b - x) :=
    hδlim.eventually (gt_mem_nhds (lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb)))
  have hloglim : Tendsto (fun n => A + Real.log (1 - δ n / (b - a))) atTop (𝓝 A) := by
    have ht0 : Tendsto (fun n => 1 - δ n / (b - a)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [zero_div, sub_zero] using (hδlim.div_const (b - a)).const_sub 1
    have ht := ht0.log (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Real.log_one, add_zero] using ht.const_add A
  apply le_of_tendsto hloglim
  filter_upwards [he] with n hn
  let y := a + δ n
  let z := b - δ n
  have hy : y ∈ Ioo a b := ⟨by dsimp [y]; linarith [hδpos n], by dsimp [y]; linarith [hδsmall n]⟩
  have hz : z ∈ Ioo a b := ⟨by dsimp [z]; linarith [hδsmall n], by dsimp [z]; linarith [hδpos n]⟩
  have hyx : y < x := by dsimp [y]; have := hn.trans_le (min_le_left _ _); linarith
  have hxz : x < z := by dsimp [z]; have := hn.trans_le (min_le_right _ _); linarith
  obtain ⟨k, hk⟩ := (cutoff_tendsto_zero.eventually (gt_mem_nhds (hδpos n))).exists
  have hi (w : ℝ) (hw : w ∈ Ioo a b) :=
    log_section_integrable_away μ w (min (w - a) (b - w))
      (lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2))
      (hgap.mono (fun t ht => gap_distance a b w t hw ht))
  have hylow : A + Real.log (1 - δ n / (b - a))  ≤  potential μ y := by
    calc
      _  ≤  truncPotential μ k a + Real.log (1 - δ n / (b - a)) := by linarith [ha k]
      _ = ∫ t : Segment, truncProfile k (a - t) + Real.log (1 - δ n / (b - a))
          ∂(μ : Measure Segment) := by rw [integral_add (integrable_trunc_section μ k a) (integrable_const _)]; simp [truncPotential]
      _  ≤  potential μ y := by
        apply integral_mono_ae ((integrable_trunc_section μ k a).add (integrable_const _)) (hi y hy)
        filter_upwards [hgap] with t ht
        exact left_endpoint_log_bound a b t (δ n) k (by linarith) (hδpos n) (hδsmall n) hk.le ht
  have hzlow : A + Real.log (1 - δ n / (b - a))  ≤  potential μ z := by
    calc
      _  ≤  truncPotential μ k b + Real.log (1 - δ n / (b - a)) := by linarith [hb k]
      _ = ∫ t : Segment, truncProfile k (b - t) + Real.log (1 - δ n / (b - a))
          ∂(μ : Measure Segment) := by rw [integral_add (integrable_trunc_section μ k b) (integrable_const _)]; simp [truncPotential]
      _  ≤  potential μ z := by
        apply integral_mono_ae ((integrable_trunc_section μ k b).add (integrable_const _)) (hi z hz)
        filter_upwards [hgap] with t ht
        exact right_endpoint_log_bound a b t (δ n) k (by linarith) (hδpos n) (hδsmall n) hk.le ht
  let lam_ : ℝ := (z - x) / (z - y)
  let θ : ℝ := (x - y) / (z - y)
  have hzy : 0 < z - y := by linarith
  have hlam_ : 0  ≤  lam_ := (div_pos (sub_pos.mpr hxz) hzy).le
  have hθ : 0  ≤  θ := (div_pos (sub_pos.mpr hyx) hzy).le
  have hsum : lam_ + θ = 1 := by dsimp [lam_, θ]; field_simp [hzy.ne']; ring
  have hw : lam_ * y + θ * z = x := by dsimp [lam_, θ]; field_simp [hzy.ne']; ring
  have hj := (potential_concave_gap μ a b hgap).2 hy hz hlam_ hθ hsum
  simp only [smul_eq_mul, hw] at hj
  have hl := mul_le_mul_of_nonneg_left hylow hlam_
  have hr := mul_le_mul_of_nonneg_left hzlow hθ
  have heq : lam_ * (A + Real.log (1 - δ n / (b - a))) +
      θ * (A + Real.log (1 - δ n / (b - a))) =
      A + Real.log (1 - δ n / (b - a)) := by
    rw [← add_mul, hsum, one_mul]
  linarith

theorem compact_support_gap (K : Set ℝ) (hK : IsCompact K) (hne : K.Nonempty)
    (x : ℝ) (hx : x ∉ K) :
    (∃ a ∈ K, a < x ∧ ∀ t ∈ K, t  ≤  a) ∨
    (∃ b ∈ K, x < b ∧ ∀ t ∈ K, b  ≤  t) ∨
    (∃ a ∈ K, ∃ b ∈ K, a < x ∧ x < b ∧ ∀ t ∈ K, t  ≤  a ∨ b  ≤  t) := by
  by_cases hleft : (K ∩ Iic x).Nonempty
  · obtain ⟨a, ha, hmax⟩ := (hK.inter_right isClosed_Iic).exists_isMaxOn hleft continuousOn_id
    have hax : a < x := lt_of_le_of_ne ha.2 (fun he => hx (he ▸ ha.1))
    by_cases hright : (K ∩ Ici x).Nonempty
    · obtain ⟨b, hb, hmin⟩ := (hK.inter_right isClosed_Ici).exists_isMinOn hright continuousOn_id
      have hxb : x < b := lt_of_le_of_ne hb.2 (fun he => hx (he.symm ▸ hb.1))
      refine Or.inr (Or.inr ⟨a, ha.1, b, hb.1, hax, hxb, ?_⟩)
      intro t ht
      rcases le_total t x with htx | hxt
      · exact Or.inl (hmax ⟨ht, htx⟩)
      · exact Or.inr (hmin ⟨ht, hxt⟩)
    · refine Or.inl ⟨a, ha.1, hax, ?_⟩
      intro t ht
      have htx : t  ≤  x := by
        by_contra! h
        exact hright ⟨t, ht, h.le⟩
      exact hmax ⟨ht, htx⟩
  · obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
    have hxb : x < b := by
      by_contra! h
      exact hleft ⟨b, hb, h⟩
    exact Or.inr (Or.inl ⟨b, hb, hxb, fun t ht => hmin ht⟩)

theorem potential_ge_left_of_support (μ : ProbabilityMeasure Segment) (x b A : ℝ)
    (hxb : x < b) (hs : ∀ᵐ t : Segment ∂(μ : Measure Segment), b  ≤  (t : ℝ))
    (hb : ∀ k, A  ≤  truncPotential μ k b) : A  ≤  potential μ x := by
  obtain ⟨k, hk⟩ := (cutoff_tendsto_zero.eventually (gt_mem_nhds (sub_pos.mpr hxb))).exists
  have haway : ∀ᵐ t : Segment ∂(μ : Measure Segment), b - x  ≤  |x - t| := by
    filter_upwards [hs] with t ht
    rw [abs_of_neg (by linarith : x - t < 0)]
    linarith
  apply (hb k).trans
  apply integral_mono_ae (integrable_trunc_section μ k b)
    (log_section_integrable_away μ x (b - x) (sub_pos.mpr hxb) haway)
  filter_upwards [hs] with t ht
  apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos k) (le_max_left _ _))
  rw [abs_of_nonpos (by linarith : b - t  ≤  0), abs_of_neg (by linarith : x - t < 0)]
  exact max_le (by linarith) (by linarith)

theorem potential_ge_right_of_support (μ : ProbabilityMeasure Segment) (a x A : ℝ)
    (hax : a < x) (hs : ∀ᵐ t : Segment ∂(μ : Measure Segment), (t : ℝ)  ≤  a)
    (ha : ∀ k, A  ≤  truncPotential μ k a) : A  ≤  potential μ x := by
  obtain ⟨k, hk⟩ := (cutoff_tendsto_zero.eventually (gt_mem_nhds (sub_pos.mpr hax))).exists
  have haway : ∀ᵐ t : Segment ∂(μ : Measure Segment), x - a  ≤  |x - t| := by
    filter_upwards [hs] with t ht
    rw [abs_of_pos (by linarith : 0 < x - t)]
    linarith
  apply (ha k).trans
  apply integral_mono_ae (integrable_trunc_section μ k a)
    (log_section_integrable_away μ x (x - a) (sub_pos.mpr hax) haway)
  filter_upwards [hs] with t ht
  apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos k) (le_max_left _ _))
  rw [abs_of_nonneg (by linarith : 0  ≤  a - t), abs_of_pos (by linarith : 0 < x - t)]
  exact max_le (by linarith) (by linarith)

theorem potentialFloor_le_extended (μ : ProbabilityMeasure Segment) (x : ℝ) :
    potentialFloor μ  ≤  extendedPotential μ x := by
  by_cases hx : x ∈ supportReal μ
  · obtain ⟨t, ht, rfl⟩ := hx
    exact potentialFloor_le_extended_at_support μ t ht
  · have hclosed := (supportReal_compact μ).isClosed
    have hdist : ∃ d > (0 : ℝ), ∀ t ∈ supportReal μ, d  ≤  |x - t| := by
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
      refine ⟨d, hd, ?_⟩
      intro t ht
      by_contra! h
      have htball : t ∈ Metric.ball x d := by
        simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using h
      exact hball htball ht
    obtain ⟨d, hd, hdist⟩ := hdist
    have haway := (ae_mem_supportReal μ).mono (fun t ht => hdist t ht)
    rw [extendedPotential_eq_potential_away μ x d hd haway]
    by_contra! hlt
    obtain ⟨A, hPA, hAF⟩ := EReal.exists_between_coe_real hlt
    have hbound (t : ℝ) (ht : t ∈ supportReal μ) (k : ℕ) : A  ≤  truncPotential μ k t := by
      exact EReal.coe_le_coe_iff.mp (hAF.le.trans (potentialFloor_le_trunc_supportReal μ t ht k))
    have hreal : potential μ x < A := EReal.coe_lt_coe_iff.mp hPA
    rcases compact_support_gap (supportReal μ) (supportReal_compact μ)
      (supportReal_nonempty μ) x hx with hL | hR | hG
    · obtain ⟨a, ha, hax, hs⟩ := hL
      have hlow := potential_ge_right_of_support μ a x A hax
        ((ae_mem_supportReal μ).mono (fun t ht => hs t ht)) (hbound a ha)
      linarith
    · obtain ⟨b, hb, hxb, hs⟩ := hR
      have hlow := potential_ge_left_of_support μ x b A hxb
        ((ae_mem_supportReal μ).mono (fun t ht => hs t ht)) (hbound b hb)
      linarith
    · obtain ⟨a, ha, b, hb, hax, hxb, hs⟩ := hG
      have hlow := potential_ge_of_gap_endpoint_bounds μ a b x A hax hxb
        ((ae_mem_supportReal μ).mono (fun t ht => hs t ht)) (hbound a ha) (hbound b hb)
      linarith

theorem ae_compl_high_is_minimum (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, x ∉ highPotentialRegion μ →
      extendedPotential μ x = potentialFloor μ := by
  filter_upwards [ae_highPotentialRegion_iff_extended μ] with x hx hnot
  have hle : extendedPotential μ x  ≤  potentialFloor μ :=
    le_of_not_gt (fun h => hnot (hx.mpr h))
  exact hle.antisymm (potentialFloor_le_extended μ x)

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Complex InnerProductSpace Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def holPotential (μ : ProbabilityMeasure Segment) (z : ℂ) : ℂ :=
  ∫ t : Segment, Complex.log (z - ((t : ℝ) : ℂ)) ∂(μ : Measure Segment)

noncomputable def regularPotential (μ : ProbabilityMeasure Segment) (z : ℂ) : ℝ :=
  (holPotential μ z).re

def upperHalf : Set ℂ := {z | 0 < z.im}

theorem isOpen_upperHalf : IsOpen upperHalf :=
  isOpen_lt continuous_const Complex.continuous_im

theorem upper_source_slit (z : ℂ) (hz : 0 < z.im) (t : Segment) :
    z - ((t : ℝ) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact Or.inr (by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hz.ne')

theorem upper_source_ne_zero (z : ℂ) (hz : 0 < z.im) (t : Segment) :
    z - ((t : ℝ) : ℂ) ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hi
  exact hz.ne' hi

theorem continuous_complexLog_section (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) :
    Continuous (fun t : Segment => Complex.log (z - ((t : ℝ) : ℂ))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : Continuous (fun t : Segment => z - ((t : ℝ) : ℂ)) :=
    continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)
  exact (Complex.hasDerivAt_log (upper_source_slit z hz t)).continuousAt.comp
    (f := fun t : Segment => z - ((t : ℝ) : ℂ)) (x := t) hc.continuousAt

theorem integrable_complexLog_section (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun t : Segment => Complex.log (z - ((t : ℝ) : ℂ))) (μ : Measure Segment) :=
  (continuous_complexLog_section μ z hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem continuous_inverse_section (z : ℂ) (hz : 0 < z.im) :
    Continuous (fun t : Segment => (z - ((t : ℝ) : ℂ))⁻¹) := by
  exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).inv₀
    (fun t => upper_source_ne_zero z hz t)

theorem integrable_inverse_section (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun t : Segment => (z - ((t : ℝ) : ℂ))⁻¹) (μ : Measure Segment) :=
  (continuous_inverse_section z hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem im_lower_of_mem_upper_ball {z w : ℂ} (hz : 0 < z.im)
    (hw : w ∈ ball z (z.im / 2)) : z.im / 2 < w.im := by
  have hd : ‖w - z‖ < z.im / 2 := by simpa only [mem_ball, dist_eq_norm] using hw
  have hi := (abs_le.mp (Complex.abs_im_le_norm (w - z))).1
  simp only [Complex.sub_im] at hi
  linarith

theorem hasDerivAt_holPotential (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (holPotential μ)
      (∫ t : Segment, (z - ((t : ℝ) : ℂ))⁻¹ ∂(μ : Measure Segment)) z := by
  have hball : ball z (z.im / 2) ∈ 𝓝 z := ball_mem_nhds z (by positivity)
  have hpos (w : ℂ) (hw : w ∈ ball z (z.im / 2)) : 0 < w.im :=
    (by positivity : (0 : ℝ) < z.im / 2).trans (im_lower_of_mem_upper_ball hz hw)
  change HasDerivAt (fun w => ∫ t : Segment, Complex.log (w - ((t : ℝ) : ℂ))
    ∂(μ : Measure Segment)) _ z
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w (t : Segment) => (w - ((t : ℝ) : ℂ))⁻¹)
    (bound := fun _ : Segment => 2 / z.im) hball ?_
    (integrable_complexLog_section μ z hz)
    (integrable_inverse_section μ z hz).aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · filter_upwards [hball] with w hw
    exact (integrable_complexLog_section μ w (hpos w hw)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t w hw
    have hnorm : z.im / 2  ≤  ‖w - ((t : ℝ) : ℂ)‖ := by
      have hi := Complex.abs_im_le_norm (w - ((t : ℝ) : ℂ))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero,
        abs_of_pos (hpos w hw)] at hi
      exact (im_lower_of_mem_upper_ball hz hw).le.trans hi
    calc
      ‖(w - ((t : ℝ) : ℂ))⁻¹‖ = 1 / ‖w - ((t : ℝ) : ℂ)‖ := by simp [one_div]
      _  ≤  1 / (z.im / 2) := one_div_le_one_div_of_le (by positivity) hnorm
      _ = 2 / z.im := by field_simp
  · apply Filter.Eventually.of_forall
    intro t w hw
    simpa only [mul_one, Function.comp_def, id_eq] using
      (Complex.hasDerivAt_log (upper_source_slit w (hpos w hw) t)).comp w
        ((hasDerivAt_id w).sub_const ((t : ℝ) : ℂ))

theorem analyticOnNhd_holPotential (μ : ProbabilityMeasure Segment) :
    AnalyticOnNhd ℂ (holPotential μ) upperHalf := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_upperHalf
  intro z hz
  exact (hasDerivAt_holPotential μ z hz).differentiableAt.differentiableWithinAt

theorem harmonic_regularPotential (μ : ProbabilityMeasure Segment) :
    HarmonicOnNhd (regularPotential μ) upperHalf := by
  intro z hz
  exact (analyticOnNhd_holPotential μ z hz).harmonicAt_re

theorem harmonic_regularPotential_sub (μ : ProbabilityMeasure Segment) (A : ℝ) :
    HarmonicOnNhd (fun z => regularPotential μ z - A) upperHalf := by
  intro z hz
  simpa only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re, regularPotential] using
    ((analyticOnNhd_holPotential μ z hz).sub
      (analyticAt_const (v := (A : ℂ)))).harmonicAt_re

theorem regularPotential_eq_integral_log_norm (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) :
    regularPotential μ z =
      ∫ t : Segment, Real.log ‖z - ((t : ℝ) : ℂ)‖ ∂(μ : Measure Segment) := by
  unfold regularPotential holPotential
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm
    Complex.reCLM (integrable_complexLog_section μ z hz)]
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.log_re]

theorem integrable_log_norm_section (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun t : Segment => Real.log ‖z - ((t : ℝ) : ℂ)‖) (μ : Measure Segment) := by
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.log_re] using
    Complex.reCLM.integrable_comp (integrable_complexLog_section μ z hz)

theorem potentialFloor_le_log_two (μ : ProbabilityMeasure Segment) :
    potentialFloor μ  ≤  (Real.log 2 : EReal) := by
  by_contra! hfloor
  obtain ⟨c, hc₁, hc₂⟩ := EReal.exists_between_coe_real hfloor
  have hlog : Real.log 2 < c := EReal.coe_lt_coe_iff.mp hc₁
  have hbound (t : Segment) : truncPotential μ 0 t  ≤  Real.log 2 := by
    calc
      _  ≤  ∫ _z : Segment, Real.log 2 ∂(μ : Measure Segment) := by
        apply integral_mono (integrable_trunc_section μ 0 t) (integrable_const _)
        intro z
        apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos 0) (le_max_left _ _))
        apply max_le
        · exact (cutoff_le_one 0).trans (by norm_num)
        · apply abs_le.mpr
          constructor <;> linarith [t.property.1, t.property.2, z.property.1, z.property.2]
      _ = Real.log 2 := by simp
  have hs : SourceLevel μ c := by
    refine ⟨0, ?_⟩
    have heq : {t : Segment | truncPotential μ 0 t < c} = Set.univ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (hbound t).trans_lt hlog
    rw [heq]
    simp
  exact (not_le_of_gt hc₂) (sInf_le ⟨c, hs, rfl⟩)

theorem floor_le_regularPotential (μ : ProbabilityMeasure Segment) (A : ℝ)
    (hA : (A : EReal)  ≤  potentialFloor μ) (z : ℂ) (hz : 0 < z.im) :
    A  ≤  regularPotential μ z := by
  obtain ⟨k, hk⟩ := (cutoff_tendsto_zero.eventually (gt_mem_nhds hz)).exists
  have hlo : A  ≤  truncPotential μ k z.re :=
    EReal.coe_le_coe_iff.mp (hA.trans ((potentialFloor_le_extended μ z.re).trans
      (iInf_le _ k)))
  apply hlo.trans
  rw [regularPotential_eq_integral_log_norm μ z hz]
  apply integral_mono (integrable_trunc_section μ k z.re) (integrable_log_norm_section μ z hz)
  intro t
  apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos k) (le_max_left _ _))
  apply max_le
  · have hi := Complex.abs_im_le_norm (z - ((t : ℝ) : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] at hi
    exact hk.le.trans hi
  · simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm (z - ((t : ℝ) : ℂ))

theorem regularPotential_ge_log_height (μ : ProbabilityMeasure Segment)
    (z : ℂ) (hz : 0 < z.im) : Real.log z.im  ≤  regularPotential μ z := by
  rw [regularPotential_eq_integral_log_norm μ z hz]
  calc
    Real.log z.im = ∫ _t : Segment, Real.log z.im ∂(μ : Measure Segment) := by simp
    _  ≤  _ := by
      apply integral_mono (integrable_const _) (integrable_log_norm_section μ z hz)
      intro t
      apply Real.log_le_log hz
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] using
        Complex.abs_im_le_norm (z - ((t : ℝ) : ℂ))

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Complex InnerProductSpace Metric Real
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem disk_harnack_lower (f : ℂ → ℝ) (c w : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : HarmonicOnNhd f (closedBall c R))
    (h0 : ∀ z ∈ closedBall c R, 0  ≤  f z) (hw : w ∈ ball c R) :
    ((R - ‖w - c‖) / (R + ‖w - c‖)) * f c  ≤  f w := by
  let l := (R - ‖w - c‖) / (R + ‖w - c‖)
  have hcont : ContinuousOn f (closedBall c R) :=
    fun z hz => (hf z hz).1.continuousAt.continuousWithinAt
  have hsphere : sphere c |R|  ⊆  closedBall c R := by
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  have hcs : ContinuousOn f (sphere c |R|) := hcont.mono hsphere
  have hkp : ContinuousOn (poissonKernel c w) (sphere c |R|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (by
        rw [abs_of_pos hR]
        exact fun h => Metric.sphere_disjoint_ball.ne_of_mem h hw rfl))
  have hleft : CircleIntegrable (fun z => l * f z) c R :=
    (hcs.const_mul l).circleIntegrable'
  have hright : CircleIntegrable (fun z => poissonKernel c w z * f z) c R :=
    (hkp.mul hcs).circleIntegrable'
  have hm := circleAverage_mono hleft hright (fun z hz => by
    apply mul_le_mul_of_nonneg_right _ (h0 z (hsphere hz))
    change l  ≤  poissonKernel c w z
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact le_re_herglotzRieszKernel (by simpa only [abs_of_pos hR] using hz) hw)
  have hmean : circleAverage f c R = f c := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa only [abs_of_pos hR] using hf
  change circleAverage (l • f) c R  ≤  circleAverage (poissonKernel c w • f) c R at hm
  rw [circleAverage_smul, hmean, hf.circleAverage_poissonKernel_smul hw,
    smul_eq_mul] at hm
  exact hm

noncomputable def verticalPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem verticalPoint_re (x y : ℝ) : (verticalPoint x y).re = x := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_im (x y : ℝ) : (verticalPoint x y).im = y := by
  simp [verticalPoint]

theorem norm_verticalPoint_sub (x y z : ℝ) :
    ‖verticalPoint x y - verticalPoint x z‖ = |y - z| := by
  have he : verticalPoint x y - verticalPoint x z = ((y - z : ℝ) : ℂ) * Complex.I := by
    unfold verticalPoint
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem regularPotential_boundary_lower (μ : ProbabilityMeasure Segment)
    (A : ℝ) (hA : (A : EReal)  ≤  potentialFloor μ)
    (x y : ℝ) (hy : 0 < y) (hy1 : y  ≤  1) :
    (Real.log 2 / 16) * y  ≤  regularPotential μ (verticalPoint x y) - A := by
  let c := verticalPoint x 4
  let w := verticalPoint x y
  let R : ℝ := 4 - y / 2
  let f : ℂ → ℝ := fun z => regularPotential μ z - A
  have hR : 0 < R := by dsimp [R]; linarith
  have hr : ‖w - c‖ = 4 - y := by
    rw [show w - c = verticalPoint x y - verticalPoint x 4 from rfl,
      norm_verticalPoint_sub, abs_of_nonpos (by linarith : y - 4  ≤  0)]
    ring
  have hw : w ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, hr]
    dsimp [R]
    linarith
  have hs : closedBall c R  ⊆  upperHalf := by
    intro z hz
    have hd : ‖z - c‖  ≤  R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hi := (abs_le.mp (Complex.abs_im_le_norm (z - c))).1
    simp only [Complex.sub_im, c, verticalPoint_im] at hi
    change 0 < z.im
    dsimp [R] at hd
    linarith
  have hf : HarmonicOnNhd f (closedBall c R) :=
    (harmonic_regularPotential_sub μ A).mono hs
  have hf0 : ∀ z ∈ closedBall c R, 0  ≤  f z := by
    intro z hz
    exact sub_nonneg.mpr (floor_le_regularPotential μ A hA z (hs hz))
  have hA2 : A  ≤  Real.log 2 :=
    EReal.coe_le_coe_iff.mp (hA.trans (potentialFloor_le_log_two μ))
  have hc4 : Real.log 4  ≤  regularPotential μ c := by
    simpa only [c, verticalPoint_im] using
      regularPotential_ge_log_height μ c (by simp [c])
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) * 2) := by norm_num
      _ = Real.log 2 + Real.log 2 := Real.log_mul (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by ring
  have hc : Real.log 2  ≤  f c := by dsimp [f]; rw [hlog4] at hc4; linarith
  have hc0 : 0  ≤  f c := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hc
  have hk : y / 16  ≤  (R - ‖w - c‖) / (R + ‖w - c‖) := by
    rw [hr]
    dsimp [R]
    apply (le_div_iff₀ (by linarith : 0 < 4 - y / 2 + (4 - y))).mpr
    nlinarith [sq_nonneg y]
  calc
    (Real.log 2 / 16) * y = (y / 16) * Real.log 2 := by ring
    _  ≤  (y / 16) * f c := mul_le_mul_of_nonneg_left hc (by positivity)
    _  ≤  ((R - ‖w - c‖) / (R + ‖w - c‖)) * f c :=
      mul_le_mul_of_nonneg_right hk hc0
    _  ≤  f w := disk_harnack_lower f c w R hR hf hf0 hw

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Complex Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def poissonSlope (x y : ℝ) (t : Segment) : ℝ :=
  y / ((x - (t : ℝ)) ^ 2 + y ^ 2)

def sourceBall (x r : ℝ) : Set Segment := {t | |x - (t : ℝ)| < r}

theorem measurable_sourceBall (x r : ℝ) : MeasurableSet (sourceBall x r) :=
  (isOpen_lt ((continuous_const.sub continuous_subtype_val).abs) continuous_const).measurableSet

theorem poissonSlope_nonneg (x y : ℝ) (hy : 0  ≤  y) (t : Segment) :
    0  ≤  poissonSlope x y t := div_nonneg hy (by positivity)

theorem integrable_poissonSlope (lam_ : Measure Segment) [IsFiniteMeasure lam_]
    (x y : ℝ) (hy : 0 < y) : Integrable (poissonSlope x y) lam_ := by
  have hc : Continuous (poissonSlope x y) := by
    unfold poissonSlope
    apply continuous_const.div
      (((continuous_const.sub continuous_subtype_val).pow 2).add continuous_const)
    intro t
    have hh : 0 < (x - (t : ℝ)) ^ 2 + y ^ 2 := by positivity
    exact hh.ne'
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem poissonSlope_dyadic_majorant (x y : ℝ) (hy : 0 < y) (t : Segment) :
    ENNReal.ofReal (poissonSlope x y t)  ≤ 
      ∑' k : ℕ, (sourceBall x ((2 : ℝ)^k * y)).indicator
        (fun _ => ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k)) t := by
  let d := |x - (t : ℝ)|
  have hd0 : 0  ≤  d := abs_nonneg _
  have hex : ∃ k : ℕ, d < (2 : ℝ)^k * y := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (d / y) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, (div_lt_iff₀ hy).mp hk⟩
  let k := Nat.find hex
  have hk : t ∈ sourceBall x ((2 : ℝ)^k * y) := Nat.find_spec hex
  have hscalar : poissonSlope x y t  ≤  (4 / y) * (1 / 4 : ℝ)^k := by
    cases he : k with
    | zero =>
        have hden : 0 < (x - (t : ℝ))^2 + y^2 := by positivity
        have hsmall : poissonSlope x y t  ≤  1 / y := by
          unfold poissonSlope
          apply (div_le_div_iff₀ hden hy).mpr
          nlinarith [sq_nonneg (x - (t : ℝ))]
        simpa only [he, pow_zero, mul_one] using hsmall.trans
          (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ)  ≤  4) hy.le)
    | succ n =>
        have hnear : (2 : ℝ)^n * y  ≤  d := by
          by_contra! hh
          have hmin : Nat.find hex  ≤  n := Nat.find_min' hex hh
          have hkval : Nat.find hex = n + 1 := he
          omega
        have hsq : ((2 : ℝ)^n * y)^2  ≤  d^2 :=
          sq_le_sq₀ (by positivity) hd0 |>.mpr hnear
        have hden : 0 < (x - (t : ℝ))^2 + y^2 := by positivity
        have hsmall : poissonSlope x y t  ≤  1 / (y * ((2 : ℝ)^n)^2) := by
          unfold poissonSlope
          apply (div_le_div_iff₀ hden (by positivity)).mpr
          dsimp [d] at hsq
          rw [sq_abs] at hsq
          nlinarith [sq_nonneg y]
        have hpow : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by
          calc
            ((2 : ℝ)^n)^2 = ((2 : ℝ)^2)^n := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              omega
            _ = (4 : ℝ)^n := by norm_num
        have heq : 1 / (y * ((2 : ℝ)^n)^2) = (4 / y) * (1 / 4 : ℝ)^(n+1) := by
          rw [hpow, pow_succ, one_div_pow]
          field_simp <;> ring
        simpa only [he, Nat.succ_eq_add_one, ← heq] using hsmall
  calc
    ENNReal.ofReal (poissonSlope x y t)  ≤ 
        ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k) := ENNReal.ofReal_le_ofReal hscalar
    _ = (sourceBall x ((2 : ℝ)^k * y)).indicator
        (fun _ => ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k)) t :=
      (Set.indicator_of_mem hk (fun _ : Segment => ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k))).symm
    _  ≤  _ := ENNReal.le_tsum (f := fun k : ℕ => (sourceBall x ((2 : ℝ)^k * y)).indicator
        (fun _ => ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k)) t) k

theorem poissonSlope_integral_le_of_ball_growth (lam_ : Measure Segment) [IsFiniteMeasure lam_]
    (x y c : ℝ) (hy : 0 < y) (hc : 0  ≤  c)
    (hball : ∀ r > 0, lam_ (sourceBall x r)  ≤  ENNReal.ofReal (c * r)) :
    (∫ t, poissonSlope x y t ∂lam_)  ≤  8 * c := by
  let F : ℕ → Segment → ℝ≥0∞ := fun k =>
    (sourceBall x ((2 : ℝ)^k * y)).indicator
      (fun _ => ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k))
  have hFm (k : ℕ) : Measurable (F k) :=
    measurable_const.indicator (measurable_sourceBall _ _)
  have hs : HasSum (fun k : ℕ => 4 * c * (1 / 2 : ℝ)^k) (8 * c) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ)  ≤  1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (4 * c)
    have hv : (4 * c) * (1 - (1 / 2 : ℝ))⁻¹ = 8 * c := by norm_num <;> ring
    rw [hv] at hg
    exact hg
  have hlin : (∫⁻ t, ENNReal.ofReal (poissonSlope x y t) ∂lam_)  ≤  ENNReal.ofReal (8 * c) := by
    calc
      _  ≤  ∫⁻ t, ∑' k : ℕ, F k t ∂lam_ :=
        lintegral_mono (poissonSlope_dyadic_majorant x y hy)
      _ = ∑' k : ℕ, ∫⁻ t, F k t ∂lam_ := lintegral_tsum (fun k => (hFm k).aemeasurable)
      _  ≤  ∑' k : ℕ, ENNReal.ofReal (4 * c * (1 / 2 : ℝ)^k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        dsimp [F]
        rw [lintegral_indicator (measurable_sourceBall _ _), lintegral_const,
          Measure.restrict_apply_univ]
        calc
          _  ≤  ENNReal.ofReal ((4 / y) * (1 / 4 : ℝ)^k) *
              ENNReal.ofReal (c * ((2 : ℝ)^k * y)) :=
            mul_le_mul_right (hball _ (by positivity)) _
          _ = ENNReal.ofReal (4 * c * (1 / 2 : ℝ)^k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            calc
              _ = 4 * c * ((1 / 4 : ℝ)^k * (2 : ℝ)^k) := by field_simp <;> ring
              _ = _ := by rw [← mul_pow]; norm_num
      _ = ENNReal.ofReal (8 * c) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_poissonSlope lam_ x y hy)
    (Filter.Eventually.of_forall (poissonSlope_nonneg x y hy.le))] at hlin
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (poissonSlope_nonneg x y hy.le)),
    ENNReal.toReal_ofReal (by positivity : 0  ≤  8 * c)] using h

theorem nearSource_ball_growth (μ : ProbabilityMeasure Segment) (x R c : ℝ)
    (hR : 0 < R) (hc : 0  ≤  c)
    (hg : ∀ r, 0 < r → r  ≤  R →
      (μ : Measure Segment) (sourceBall x r)  ≤  ENNReal.ofReal (c * r)) :
    ∀ r > 0, ((μ : Measure Segment).restrict (sourceBall x R)) (sourceBall x r)
       ≤  ENNReal.ofReal (c * r) := by
  intro r hr
  rw [Measure.restrict_apply (measurable_sourceBall _ _)]
  by_cases h : r  ≤  R
  · exact (measure_mono Set.inter_subset_left).trans (hg r hr h)
  · calc
      _  ≤  (μ : Measure Segment) (sourceBall x R) := measure_mono Set.inter_subset_right
      _  ≤  ENNReal.ofReal (c * R) := hg R hR le_rfl
      _  ≤  ENNReal.ofReal (c * r) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) hc)

theorem poissonSlope_integral_le_local (μ : ProbabilityMeasure Segment) (x y R c : ℝ)
    (hy : 0 < y) (hR : 0 < R) (hc : 0  ≤  c)
    (hg : ∀ r, 0 < r → r  ≤  R →
      (μ : Measure Segment) (sourceBall x r)  ≤  ENNReal.ofReal (c * r)) :
    (∫ t, poissonSlope x y t ∂(μ : Measure Segment))  ≤  8 * c + y / R^2 := by
  have hm := measurable_sourceBall x R
  rw [← integral_add_compl hm (integrable_poissonSlope (μ : Measure Segment) x y hy)]
  apply add_le_add
  · exact poissonSlope_integral_le_of_ball_growth _ x y c hy hc
      (nearSource_ball_growth μ x R c hR hc hg)
  · calc
      _  ≤  ∫ _t : Segment in (sourceBall x R)ᶜ, y / R^2 ∂(μ : Measure Segment) := by
        apply integral_mono_ae
          ((integrable_poissonSlope (μ : Measure Segment) x y hy).restrict)
          (integrable_const _)
        filter_upwards [ae_restrict_mem hm.compl] with t ht
        have hd : R  ≤  |x - (t : ℝ)| := le_of_not_gt ht
        have hsq : R^2  ≤  (x - (t : ℝ))^2 := by nlinarith [sq_abs (x - (t : ℝ))]
        unfold poissonSlope
        apply div_le_div_of_nonneg_left hy.le (by positivity)
        nlinarith [sq_nonneg y]
      _ = (μ : Measure Segment).real (sourceBall x R)ᶜ * (y / R^2) := by
        simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      _  ≤  y / R^2 := by
        apply mul_le_of_le_one_left (by positivity)
        exact measureReal_le_one

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Complex Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def verticalLog (d y : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (d^2 + y^2)

noncomputable def verticalRegular (μ : ProbabilityMeasure Segment) (x y : ℝ) : ℝ :=
  ∫ t : Segment, verticalLog (x - (t : ℝ)) y ∂(μ : Measure Segment)

@[simp] theorem verticalLog_zero (d : ℝ) : verticalLog d 0 = logProfile d := by
  simp only [verticalLog, show (0 : ℝ)^2 = 0 by norm_num, add_zero,
    Real.log_pow, logProfile, Real.log_abs]
  ring

@[simp] theorem verticalRegular_zero (μ : ProbabilityMeasure Segment) (x : ℝ) :
    verticalRegular μ x 0 = potential μ x := by
  simp only [verticalRegular, verticalLog_zero, potential]

theorem verticalLog_eq_log_norm (x y : ℝ) (t : Segment) :
    verticalLog (x - (t : ℝ)) y = Real.log ‖verticalPoint x y - ((t : ℝ) : ℂ)‖ := by
  have hn : ‖verticalPoint x y - ((t : ℝ) : ℂ)‖^2 = (x - (t : ℝ))^2 + y^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, verticalPoint_re, verticalPoint_im]
    ring
  unfold verticalLog
  rw [← hn, Real.log_pow]
  ring

theorem verticalRegular_eq (μ : ProbabilityMeasure Segment) (x y : ℝ) (hy : 0 < y) :
    verticalRegular μ x y = regularPotential μ (verticalPoint x y) := by
  rw [regularPotential_eq_integral_log_norm μ _ (by simpa using hy)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (verticalLog_eq_log_norm x y)

theorem integrable_verticalLog (μ : ProbabilityMeasure Segment) (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t : Segment => verticalLog (x - (t : ℝ)) y) (μ : Measure Segment) := by
  simp_rw [verticalLog_eq_log_norm]
  exact integrable_log_norm_section μ _ (by simpa using hy)

theorem hasDerivAt_verticalLog (d y : ℝ) (hy : 0 < y) :
    HasDerivAt (verticalLog d) (y / (d^2 + y^2)) y := by
  have hden : d^2 + y^2 ≠ 0 := (by positivity : 0 < d^2 + y^2).ne'
  convert! ((((hasDerivAt_id y).pow 2).const_add (d^2)).log hden).const_mul (1 / 2 : ℝ)
    using 1 <;> simp only [verticalLog, Pi.pow_apply, id_eq, pow_one, mul_one] <;> ring

theorem hasDerivAt_verticalRegular (μ : ProbabilityMeasure Segment) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (verticalRegular μ x)
      (∫ t, poissonSlope x y t ∂(μ : Measure Segment)) y := by
  have hb : ball y (y / 2) ∈ 𝓝 y := ball_mem_nhds y (by positivity)
  have hpos (v : ℝ) (hv : v ∈ ball y (y / 2)) : y / 2 < v := by
    have hdist : |v - y| < y / 2 := by simpa only [mem_ball, Real.dist_eq] using hv
    linarith [(abs_lt.mp hdist).1]
  unfold verticalRegular
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun v t => poissonSlope x v t) (bound := fun _ : Segment => 2 / y)
    hb ?_ (integrable_verticalLog μ x y hy)
    (integrable_poissonSlope (μ : Measure Segment) x y hy).aestronglyMeasurable
    ?_ (integrable_const _) ?_).2
  · filter_upwards [hb] with v hv
    exact (integrable_verticalLog μ x v (by linarith [hpos v hv])).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t v hv
    have hv0 : 0 < v := by linarith [hpos v hv]
    rw [Real.norm_eq_abs, abs_of_nonneg (poissonSlope_nonneg x v hv0.le t)]
    have hh : poissonSlope x v t  ≤  1 / v := by
      unfold poissonSlope
      apply (div_le_div_iff₀ (by positivity) hv0).mpr
      nlinarith [sq_nonneg (x - (t : ℝ))]
    calc
      _  ≤  1 / v := hh
      _  ≤  1 / (y / 2) := one_div_le_one_div_of_le (by positivity) (hpos v hv).le
      _ = 2 / y := by field_simp
  · apply Filter.Eventually.of_forall
    intro t v hv
    exact hasDerivAt_verticalLog (x - (t : ℝ)) v (by linarith [hpos v hv])

theorem verticalLog_abs_bound (d y : ℝ) (hd : d ≠ 0)
    (hd2 : |d|  ≤  2) (hy : |y|  ≤  1) :
    |verticalLog d y|  ≤  |logProfile d| + Real.log 3 := by
  have hdpos : 0 < d^2 := sq_pos_of_ne_zero hd
  have hlower : logProfile d  ≤  verticalLog d y := by
    have hh := Real.log_le_log hdpos (by nlinarith [sq_nonneg y] : d^2  ≤  d^2 + y^2)
    have h0 : (1 / 2 : ℝ) * Real.log (d^2) = logProfile d := by
      rw [Real.log_pow, logProfile, Real.log_abs]
      ring
    unfold verticalLog
    linarith
  have hu : d^2 + y^2  ≤  9 := by
    have hd' := (abs_le.mp hd2)
    have hy' := (abs_le.mp hy)
    nlinarith [sq_nonneg (2 - d), sq_nonneg (2 + d), sq_nonneg (1 - y), sq_nonneg (1 + y)]
  have hupper : verticalLog d y  ≤  Real.log 3 := by
    have hh := Real.log_le_log (by positivity : 0 < d^2 + y^2) hu
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      calc
        Real.log (9 : ℝ) = Real.log ((3 : ℝ)^2) := by norm_num
        _ = _ := by rw [Real.log_pow]; norm_num
    rw [h9] at hh
    unfold verticalLog
    linarith
  apply abs_le.mpr
  have h3 : 0  ≤  Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  exact ⟨by linarith [neg_abs_le (logProfile d)], by linarith [abs_nonneg (logProfile d)]⟩

theorem continuousAt_verticalRegular_zero (μ : ProbabilityMeasure Segment)
    (x : Segment)
    (hi : Integrable (fun t : Segment => logProfile ((x : ℝ) - (t : ℝ))) (μ : Measure Segment))
    (hd : ∀ᵐ t : Segment ∂(μ : Measure Segment), (x : ℝ) ≠ (t : ℝ)) :
    ContinuousAt (verticalRegular μ x) 0 := by
  unfold verticalRegular
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : Segment => |logProfile ((x : ℝ) - (t : ℝ))| + Real.log 3)
  · apply Filter.Eventually.of_forall
    intro y
    have hm : Measurable (fun t : Segment => verticalLog ((x : ℝ) - (t : ℝ)) y) := by
      unfold verticalLog
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with y hy
    filter_upwards [hd] with t ht
    rw [Real.norm_eq_abs]
    apply verticalLog_abs_bound _ y (sub_ne_zero.mpr ht)
    · apply abs_le.mpr
      constructor <;> linarith [x.property.1, x.property.2, t.property.1, t.property.2]
    · have hy' : |y| < 1 := by
        simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hy
      exact hy'.le
  · exact hi.abs.add (integrable_const _)
  · filter_upwards [hd] with t ht
    unfold verticalLog
    apply ContinuousAt.const_mul
    apply ContinuousAt.log
    · fun_prop
    · simpa only [pow_two, mul_zero, add_zero] using
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)).ne'

noncomputable def densityObstructionConstant : ℝ := Real.log 2 / 512

theorem densityObstructionConstant_pos : 0 < densityObstructionConstant :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem minimum_has_large_source_ball (μ : ProbabilityMeasure Segment)
    (x : Segment) (A : ℝ) (hA : potentialFloor μ = (A : EReal))
    (hxA : potential μ x = A)
    (hi : Integrable (fun t : Segment => logProfile ((x : ℝ) - (t : ℝ))) (μ : Measure Segment))
    (hd : ∀ᵐ t : Segment ∂(μ : Measure Segment), (x : ℝ) ≠ (t : ℝ))
    (R : ℝ) (hR : 0 < R) :
    ∃ r, 0 < r ∧ r  ≤  R ∧
      ENNReal.ofReal (densityObstructionConstant * r) <
        (μ : Measure Segment) (sourceBall x r) := by
  by_contra! hsmall
  let c := densityObstructionConstant
  have hc : 0 < c := densityObstructionConstant_pos
  let y := min 1 (c * R^2)
  have hy : 0 < y := lt_min (by norm_num) (by positivity)
  have hy1 : y  ≤  1 := min_le_left _ _
  have hyc : y / R^2  ≤  c := by
    apply (div_le_iff₀ (by positivity : 0 < R^2)).mpr
    exact min_le_right _ _
  have hcont : ContinuousOn (verticalRegular μ x) (Icc 0 y) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with he | hp
    · subst z
      exact (continuousAt_verticalRegular_zero μ x hi hd).continuousWithinAt
    · exact (hasDerivAt_verticalRegular μ x z hp).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hder⟩ := exists_hasDerivAt_eq_slope
    (verticalRegular μ x) (fun z => ∫ t, poissonSlope x z t ∂(μ : Measure Segment))
    hy hcont (fun z hz => hasDerivAt_verticalRegular μ x z hz.1)
  have hupper := poissonSlope_integral_le_local μ x z R c hz.1 hR hc.le hsmall
  have hzsmall : z / R^2  ≤  c :=
    (div_le_div_of_nonneg_right hz.2.le (sq_nonneg R)).trans hyc
  have hylow := regularPotential_boundary_lower μ A (by rw [hA]) x y hy hy1
  rw [← verticalRegular_eq μ x y hy] at hylow
  rw [verticalRegular_zero, hxA, sub_zero] at hder
  have hl : (Real.log 2 / 16)  ≤ 
      (verticalRegular μ x y - A) / y := (le_div_iff₀ hy).mpr hylow
  rw [← hder] at hl
  have hcdef : 32 * c = Real.log 2 / 16 := by dsimp [c, densityObstructionConstant]; ring
  nlinarith

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def realSourceProbability (μ : ProbabilityMeasure Segment) : ProbabilityMeasure ℝ :=
  μ.map (Subtype.val : Segment → ℝ)

noncomputable def realSource (μ : ProbabilityMeasure Segment) : Measure ℝ :=
  (realSourceProbability μ : Measure ℝ)

instance realSource_isProbabilityMeasure (μ : ProbabilityMeasure Segment) :
    IsProbabilityMeasure (realSource μ) := by
  unfold realSource
  infer_instance

noncomputable def sourceDensity (μ : ProbabilityMeasure Segment) (x : ℝ) : ℝ :=
  ((realSource μ).rnDeriv volume x).toReal

theorem sourceDensity_nonneg (μ : ProbabilityMeasure Segment) (x : ℝ) :
    0  ≤  sourceDensity μ x := ENNReal.toReal_nonneg

theorem realSource_apply (μ : ProbabilityMeasure Segment) (E : Set ℝ)
    (hE : MeasurableSet E) :
    realSource μ E = (μ : Measure Segment) (Subtype.val ⁻¹' E) := by
  exact ProbabilityMeasure.map_apply' μ (f := (Subtype.val : Segment → ℝ))
    measurable_subtype_coe.aemeasurable hE

theorem realSource_ball (μ : ProbabilityMeasure Segment) (x r : ℝ) :
    realSource μ (ball x r) = (μ : Measure Segment) (sourceBall x r) := by
  rw [realSource_apply μ _ measurableSet_ball]
  congr 1
  ext t
  simp only [Set.mem_preimage, mem_ball, Real.dist_eq, sourceBall,
    Set.mem_setOf_eq, abs_sub_comm]

theorem sourceBall_le_closedBall (μ : ProbabilityMeasure Segment) (x r : ℝ) :
    (μ : Measure Segment) (sourceBall x r)  ≤  realSource μ (closedBall x r) := by
  rw [← realSource_ball]
  exact measure_mono ball_subset_closedBall

theorem ae_sourceDensity_limit (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ => (realSource μ).real (closedBall x r) / (2 * r))
        (𝓝[>] 0) (𝓝 (sourceDensity μ x)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (realSource μ) volume,
    Measure.rnDeriv_lt_top (realSource μ) volume] with x hx hfinite
  have ht := (ENNReal.continuousAt_toReal hfinite.ne).tendsto.comp hx
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [Function.comp_apply, ENNReal.toReal_div, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : 0  ≤  2 * r)]
  rfl

theorem sourceDensity_lower_at_minimum (μ : ProbabilityMeasure Segment)
    (x : Segment) (A : ℝ) (hA : potentialFloor μ = (A : EReal))
    (hxA : potential μ x = A)
    (hi : Integrable (fun t : Segment => logProfile ((x : ℝ) - (t : ℝ))) (μ : Measure Segment))
    (hd : ∀ᵐ t : Segment ∂(μ : Measure Segment), (x : ℝ) ≠ (t : ℝ))
    (hlim : Tendsto (fun r : ℝ => (realSource μ).real (closedBall (x : ℝ) r) / (2 * r))
      (𝓝[>] 0) (𝓝 (sourceDensity μ x))) :
    densityObstructionConstant / 2  ≤  sourceDensity μ x := by
  by_contra! hsmall
  have he := hlim.eventually (gt_mem_nhds hsmall)
  obtain ⟨R, hR, hRat⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp he
  obtain ⟨r, hr, hrR, hmass⟩ := minimum_has_large_source_ball μ x A hA hxA hi hd
    (R / 2) (half_pos hR)
  have hratio := hRat (show r ∈ Ioo (0 : ℝ) R from ⟨hr, by linarith⟩)
  have hupper : (realSource μ).real (closedBall (x : ℝ) r) < densityObstructionConstant * r := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp hratio
    nlinarith
  have hbound : ENNReal.ofReal (densityObstructionConstant * r)  ≤ 
      realSource μ (closedBall (x : ℝ) r) :=
    hmass.le.trans (sourceBall_le_closedBall μ x r)
  have hreal := ENNReal.toReal_mono (measure_ne_top (realSource μ) _) hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg densityObstructionConstant_pos.le hr.le)] at hreal
  exact (not_le_of_gt hupper) hreal

theorem ae_positive_density_on_minimum (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, x ∉ highPotentialRegion μ →
      densityObstructionConstant / 2  ≤  sourceDensity μ x ∧ 0 < sourceDensity μ x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (log_integrable_product μ).prod_right_ae, ae_source_off_diagonal μ,
    ae_extendedPotential_eq μ, ae_compl_high_is_minimum μ,
    ae_restrict_of_ae (ae_sourceDensity_limit μ)] with x hxseg hi hd heq hmin hlim
  intro hnot
  let x' : Segment := ⟨x, hxseg⟩
  have hfloor : potentialFloor μ = (potential μ x : EReal) :=
    (hmin hnot).symm.trans heq
  have hlow := sourceDensity_lower_at_minimum μ x' (potential μ x) hfloor rfl hi hd hlim
  exact ⟨hlow, (half_pos densityObstructionConstant_pos).trans_le hlow⟩

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem truncProfile_source_le_log_two (k : ℕ) (t z : Segment) :
    truncProfile k ((t : ℝ) - (z : ℝ))  ≤  Real.log 2 := by
  apply Real.log_le_log (lt_of_lt_of_le (cutoff_pos k) (le_max_left _ _))
  apply max_le
  · exact (cutoff_le_one k).trans (by norm_num)
  · apply abs_le.mpr
    constructor <;> linarith [t.property.1, t.property.2, z.property.1, z.property.2]

theorem truncPotential_atom_upper (μ : ProbabilityMeasure Segment) (t : Segment) (k : ℕ) :
    truncPotential μ k t  ≤ 
      (μ : Measure Segment).real {t} * Real.log (cutoff k) + Real.log 2 := by
  let f : Segment → ℝ := fun z => truncProfile k ((t : ℝ) - (z : ℝ))
  have hi : Integrable f (μ : Measure Segment) := integrable_trunc_section μ k t
  have hs : MeasurableSet ({t} : Set Segment) := measurableSet_singleton _
  have hatom : (∫ z in ({t} : Set Segment), f z ∂(μ : Measure Segment)) =
      (μ : Measure Segment).real {t} * Real.log (cutoff k) := by
    calc
      _ = ∫ _z in ({t} : Set Segment), Real.log (cutoff k) ∂(μ : Measure Segment) := by
        apply setIntegral_congr_fun hs
        intro z hz
        have he : z = t := Set.mem_singleton_iff.mp hz
        subst z
        simp only [f, sub_self, truncProfile, abs_zero, max_eq_left (cutoff_pos k).le]
      _ = _ := by simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have hrest : (∫ z in ({t} : Set Segment)ᶜ, f z ∂(μ : Measure Segment))  ≤  Real.log 2 := by
    calc
      _  ≤  ∫ _z in ({t} : Set Segment)ᶜ, Real.log 2 ∂(μ : Measure Segment) := by
        apply integral_mono_ae hi.restrict (integrable_const _)
        exact Filter.Eventually.of_forall (truncProfile_source_le_log_two k t)
      _ = (μ : Measure Segment).real ({t} : Set Segment)ᶜ * Real.log 2 := by
        simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      _  ≤  Real.log 2 := by
        apply mul_le_of_le_one_left (Real.log_nonneg (by norm_num))
        exact measureReal_le_one
  have hadd := integral_add_compl hs hi
  change (∫ z, f z ∂(μ : Measure Segment))  ≤  _
  rw [← hadd, hatom]
  linarith

theorem potentialFloor_bot_of_atom (μ : ProbabilityMeasure Segment) (t : Segment)
    (ht : 0 < (μ : Measure Segment) {t}) : potentialFloor μ = ⊥ := by
  have hα : 0 < (μ : Measure Segment).real {t} :=
    ENNReal.toReal_pos ht.ne' (measure_ne_top _ _)
  have hlevel (c : ℝ) : SourceLevel μ c := by
    let α := (μ : Measure Segment).real {t}
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp ((Real.log 2 - c + 1) / α))
    have hk' : Real.exp ((Real.log 2 - c + 1) / α) < (k + 1 : ℝ) := by
      exact hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    have hh := Real.log_lt_log (Real.exp_pos _) hk'
    rw [Real.log_exp] at hh
    have hmul := (div_lt_iff₀ hα).mp hh
    have hclip : truncPotential μ k t < c := by
      have hb := truncPotential_atom_upper μ t k
      rw [cutoff, Real.log_inv] at hb
      change truncPotential μ k t  ≤  α * -Real.log (k + 1 : ℝ) + Real.log 2 at hb
      nlinarith
    refine ⟨k, ht.trans_le (measure_mono ?_)⟩
    intro z hz
    have he : z = t := Set.mem_singleton_iff.mp hz
    change truncPotential μ k (z : ℝ) < c
    simpa only [he] using hclip
  apply le_antisymm _ bot_le
  by_contra! h
  obtain ⟨c, _, hc⟩ := EReal.exists_between_coe_real h
  exact (not_le_of_gt hc) (sInf_le ⟨c, hlevel c, rfl⟩)

theorem source_singleton_zero_of_floor_ne_bot (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (t : Segment) : (μ : Measure Segment) {t} = 0 := by
  by_contra hn
  exact hfloor (potentialFloor_bot_of_atom μ t (bot_lt_iff_ne_bot.mpr hn))

theorem source_nullSingletonClass (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) : NullSingletonClass (μ : Measure Segment) :=
  ⟨source_singleton_zero_of_floor_ne_bot μ hfloor⟩

theorem realSource_singleton_zero_of_floor_ne_bot (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x : ℝ) : realSource μ {x} = 0 := by
  rw [realSource_apply μ _ (measurableSet_singleton x)]
  by_cases hx : x ∈ Segment
  · let t : Segment := ⟨x, hx⟩
    have he : (Subtype.val ⁻¹' ({x} : Set ℝ)) = ({t} : Set Segment) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      rfl
    rw [he]
    exact source_singleton_zero_of_floor_ne_bot μ hfloor t
  · have he : (Subtype.val ⁻¹' ({x} : Set ℝ)) = (∅ : Set Segment) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hx (h ▸ z.property)
    simp only [he, measure_empty]

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def sourceInterval (a b : ℝ) : Set Segment :=
  Subtype.val ⁻¹' Ioo a b

noncomputable def intervalRamp (a b : ℝ) (k : ℕ) (t : Segment) : ℝ :=
  min 1 ((k+1 : ℝ) * max 0 (min ((t : ℝ)-a) (b-(t : ℝ))))

theorem measurableSet_sourceInterval (a b : ℝ) :
    MeasurableSet (sourceInterval a b) :=
  measurable_subtype_coe measurableSet_Ioo

theorem continuous_intervalRamp (a b : ℝ) (k : ℕ) :
    Continuous (intervalRamp a b k) := by
  unfold intervalRamp
  fun_prop

theorem intervalRamp_nonneg (a b : ℝ) (k : ℕ) (t : Segment) :
    0  ≤  intervalRamp a b k t := by
  unfold intervalRamp
  positivity

theorem intervalRamp_le_one (a b : ℝ) (k : ℕ) (t : Segment) :
    intervalRamp a b k t  ≤  1 := min_le_left _ _

theorem intervalRamp_eq_zero {a b : ℝ} (k : ℕ) {t : Segment}
    (ht : t ∉ sourceInterval a b) : intervalRamp a b k t = 0 := by
  have hd : min ((t : ℝ)-a) (b-(t : ℝ))  ≤  0 := by
    by_contra! hd
    exact ht ⟨by linarith [(lt_min_iff.mp hd).1], by linarith [(lt_min_iff.mp hd).2]⟩
  simp only [intervalRamp, max_eq_left hd, mul_zero, min_eq_right zero_le_one]

theorem intervalRamp_le_indicator (a b : ℝ) (k : ℕ) (t : Segment) :
    intervalRamp a b k t  ≤  (sourceInterval a b).indicator (fun _ => (1 : ℝ)) t := by
  by_cases ht : t ∈ sourceInterval a b
  · simpa only [Set.indicator_of_mem ht] using intervalRamp_le_one a b k t
  · simp only [Set.indicator_of_notMem ht, intervalRamp_eq_zero k ht, le_refl]

theorem intervalRamp_tendsto (a b : ℝ) (t : Segment) :
    Tendsto (fun k => intervalRamp a b k t) atTop
      (𝓝 ((sourceInterval a b).indicator (fun _ => (1 : ℝ)) t)) := by
  by_cases ht : t ∈ sourceInterval a b
  · let d : ℝ := min ((t : ℝ)-a) (b-(t : ℝ))
    have hd : 0 < d := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨K, hK⟩ := exists_nat_gt (1/d)
    have he : ∀ᶠ k in atTop, intervalRamp a b k t = 1 := by
      apply eventually_atTop.mpr
      refine ⟨K, ?_⟩
      intro k hk
      have hcast : (K : ℝ)  ≤  k := by exact_mod_cast hk
      have hprod : 1  ≤  (k+1 : ℝ)*d := by
        have hKd := (div_lt_iff₀ hd).mp hK
        nlinarith
      change min 1 ((k+1 : ℝ) * max 0 d) = 1
      rw [max_eq_right hd.le, min_eq_left hprod]
    simpa only [Set.indicator_of_mem ht] using
      (tendsto_const_nhds.congr' (he.mono fun _ hk => hk.symm) :
        Tendsto (fun k => intervalRamp a b k t) atTop (𝓝 1))
  · simpa only [Set.indicator_of_notMem ht, intervalRamp_eq_zero _ ht] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem intervalRamp_integrable (μ : ProbabilityMeasure Segment) (a b : ℝ) (k : ℕ) :
    Integrable (intervalRamp a b k) (μ : Measure Segment) :=
  (continuous_intervalRamp a b k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_intervalRamp_tendsto (μ : ProbabilityMeasure Segment) (a b : ℝ) :
    Tendsto (fun k => ∫ t, intervalRamp a b k t ∂(μ : Measure Segment)) atTop
      (𝓝 ((μ : Measure Segment).real (sourceInterval a b))) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := (μ : Measure Segment))
    (fun _ : Segment => (1 : ℝ))
    (fun k => (continuous_intervalRamp a b k).aestronglyMeasurable)
    (integrable_const 1)
    (fun k => Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalRamp_nonneg a b k t)]
      exact intervalRamp_le_one a b k t))
    (Filter.Eventually.of_forall (intervalRamp_tendsto a b))
  simpa only [integral_indicator (measurableSet_sourceInterval a b),
    setIntegral_const, smul_eq_mul, mul_one] using ht

noncomputable def rampGap (μ : ProbabilityMeasure Segment) (a b : ℝ) (k : ℕ) : ℝ :=
  (μ : Measure Segment).real (sourceInterval a b) - ∫ t, intervalRamp a b k t ∂(μ : Measure Segment)

theorem rampGap_nonneg (μ : ProbabilityMeasure Segment) (a b : ℝ) (k : ℕ) :
    0  ≤  rampGap μ a b k := by
  have hle := integral_mono (intervalRamp_integrable μ a b k)
    ((integrable_const (1 : ℝ)).indicator (measurableSet_sourceInterval a b))
    (intervalRamp_le_indicator a b k)
  simp only [integral_indicator (measurableSet_sourceInterval a b),
    setIntegral_const, smul_eq_mul, mul_one] at hle
  exact sub_nonneg.mpr hle

theorem rampGap_tendsto_zero (μ : ProbabilityMeasure Segment) (a b : ℝ) :
    Tendsto (rampGap μ a b) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => (μ : Measure Segment).real (sourceInterval a b))
      atTop (𝓝 ((μ : Measure Segment).real (sourceInterval a b))) := tendsto_const_nhds
  change Tendsto (fun k => rampGap μ a b k) atTop (𝓝 0)
  simpa only [rampGap, sub_self] using
    hc.sub (integral_intervalRamp_tendsto μ a b)

theorem sourceInterval_null_frontier (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) {a b : ℝ} (hab : a < b) :
    (μ : Measure Segment) (frontier (sourceInterval a b)) = 0 := by
  apply measure_mono_null (continuous_subtype_val.frontier_preimage_subset (Ioo a b))
  rw [← realSource_apply μ _ (isClosed_frontier.measurableSet)]
  have hsub : frontier (Ioo a b)  ⊆  ({a,b} : Set ℝ) := by
    intro x hx
    have hx' : x ∈ Icc a b ∧ x ∉ Ioo a b := by
      simpa only [frontier, closure_Ioo hab.ne, interior_Ioo, Set.mem_sdiff] using hx
    by_cases hxa : x = a
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hxa, true_or]
    · have hax : a < x := lt_of_le_of_ne hx'.1.1 (Ne.symm hxa)
      have hxb : x = b := le_antisymm hx'.1.2 (not_lt.mp (fun h => hx'.2 ⟨hax,h⟩))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hxb, or_true]
  apply measure_mono_null hsub
  rw [show ({a,b} : Set ℝ) = {a} ∪ {b} by ext x; simp [or_comm]]
  exact measure_union_null
    (realSource_singleton_zero_of_floor_ne_bot μ hfloor a)
    (realSource_singleton_zero_of_floor_ne_bot μ hfloor b)

theorem weak_sourceInterval_mass (μs : ℕ → ProbabilityMeasure Segment)
    (μ : ProbabilityMeasure Segment) (hμ : Tendsto μs atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) {a b : ℝ} (hab : a < b) :
    Tendsto (fun n => (μs n : Measure Segment).real (sourceInterval a b)) atTop
      (𝓝 ((μ : Measure Segment).real (sourceInterval a b))) := by
  exact (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure Segment) _)).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
      (sourceInterval_null_frontier μ hfloor hab))

theorem weak_rampGap (μs : ℕ → ProbabilityMeasure Segment)
    (μ : ProbabilityMeasure Segment) (hμ : Tendsto μs atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) {a b : ℝ} (hab : a < b) (k : ℕ) :
    Tendsto (fun n => rampGap (μs n) a b k) atTop (𝓝 (rampGap μ a b k)) := by
  let f : C(Segment, ℝ) := ⟨intervalRamp a b k, continuous_intervalRamp a b k⟩
  exact (weak_sourceInterval_mass μs μ hμ hfloor hab).sub
    (((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto μ).comp hμ)

private theorem continuous_section_integrable (μ : ProbabilityMeasure Segment)
    (K : Segment × Segment → ℝ) (hK : Continuous K) (x : Segment) :
    Integrable (fun t => K (x,t)) (μ : Measure Segment) :=
  (hK.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem restricted_kernel_ramp_error (μ : ProbabilityMeasure Segment)
    (K : Segment × Segment → ℝ) (hK : Continuous K) (M : ℝ)
    (hM : ∀ x t : Segment, |K (x,t)|  ≤  M) (a b : ℝ) (k : ℕ) (x : Segment) :
    |(∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)) -
      ∫ t, K (x,t)*intervalRamp a b k t ∂(μ : Measure Segment)|  ≤  M*rampGap μ a b k := by
  let E := sourceInterval a b
  let r := intervalRamp a b k
  let e : Segment → ℝ := fun t => E.indicator (fun _ => (1 : ℝ)) t - r t
  have he0 (t) : 0  ≤  e t := sub_nonneg.mpr (intervalRamp_le_indicator a b k t)
  have hi := continuous_section_integrable μ K hK x
  have hir : Continuous (fun t : Segment => K (x,t)*r t) :=
    (hK.comp (continuous_const.prodMk continuous_id)).mul (continuous_intervalRamp a b k)
  have hip : Integrable (fun t => K (x,t)*r t) (μ : Measure Segment) :=
    hir.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hie : Integrable e (μ : Measure Segment) :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_sourceInterval a b)).sub
      (intervalRamp_integrable μ a b k)
  have hidentity (t : Segment) :
      E.indicator (fun t => K (x,t)) t - K (x,t)*r t = K (x,t)*e t := by
    by_cases ht : t ∈ E
    · simp only [e, Set.indicator_of_mem ht]
      ring
    · simp only [e, Set.indicator_of_notMem ht]
      ring
  rw [← integral_indicator (measurableSet_sourceInterval a b),
    ← integral_sub (hi.indicator (measurableSet_sourceInterval a b)) hip]
  change |∫ t, (E.indicator (fun t => K (x,t)) t - K (x,t)*r t) ∂(μ : Measure Segment)|  ≤ 
    M*rampGap μ a b k
  simp_rw [hidentity]
  calc
    _  ≤  ∫ t, |K (x,t)*e t| ∂(μ : Measure Segment) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun t => K (x,t)*e t)
    _  ≤  ∫ t, M*e t ∂(μ : Measure Segment) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (hie.const_mul M)
      filter_upwards with t
      rw [abs_mul, abs_of_nonneg (he0 t)]
      exact mul_le_mul_of_nonneg_right (hM x t) (he0 t)
    _ = M*rampGap μ a b k := by
      rw [integral_const_mul]
      congr 1
      rw [integral_sub ((integrable_const (1 : ℝ)).indicator (measurableSet_sourceInterval a b))
        (intervalRamp_integrable μ a b k)]
      simp only [rampGap, integral_indicator (measurableSet_sourceInterval a b),
        setIntegral_const, smul_eq_mul, mul_one, r, E]

theorem weak_convergence_uniform_restricted_kernel
    (μs : ℕ → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs atTop (𝓝 μ)) (hfloor : potentialFloor μ ≠ ⊥)
    (K : Segment × Segment → ℝ) (hK : Continuous K) {a b : ℝ} (hab : a < b) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Segment,
      |(∫ t in sourceInterval a b, K (x,t) ∂(μs n : Measure Segment)) -
        ∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)| < ε := by
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Segment × Segment))).exists_bound_of_continuousOn hK.continuousOn
  let M := max 1 C
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM (x t : Segment) : |K (x,t)|  ≤  M := by
    have hb : |K (x,t)|  ≤  C := by
      simpa only [Real.norm_eq_abs] using hC (x,t) (Set.mem_univ _)
    exact hb.trans (le_max_right _ _)
  intro ε hε
  have hsmall := (rampGap_tendsto_zero μ a b).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε/(8*M)))
  obtain ⟨k,hk⟩ := hsmall.exists
  have hmargin : ε/(8*M) < ε/(4*M) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos hε hM0]
  have hnsmall := (weak_rampGap μs μ hμ hfloor hab k).eventually
    (gt_mem_nhds (hk.trans hmargin))
  let K' : Segment × Segment → ℝ := fun z => K z * intervalRamp a b k z.2
  have hK' : Continuous K' := hK.mul ((continuous_intervalRamp a b k).comp continuous_snd)
  have happrox := V3.weak_convergence_uniform_kernel μs μ hμ K' hK' (ε/4) (by positivity)
  filter_upwards [hnsmall,happrox] with n hn hnap
  intro x
  have hleft := restricted_kernel_ramp_error (μs n) K hK M hM a b k x
  have hright := restricted_kernel_ramp_error μ K hK M hM a b k x
  have hmleft : M*rampGap (μs n) a b k < ε/4 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4*M)).mp hn
    nlinarith
  have hmright : M*rampGap μ a b k < ε/8 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 8*M)).mp hk
    nlinarith
  have hc := hnap x
  have ht1 := abs_sub_le
    (∫ t in sourceInterval a b, K (x,t) ∂(μs n : Measure Segment))
    (∫ t, K' (x,t) ∂(μs n : Measure Segment))
    (∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment))
  have ht2 := abs_sub_le
    (∫ t, K' (x,t) ∂(μs n : Measure Segment))
    (∫ t, K' (x,t) ∂(μ : Measure Segment))
    (∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment))
  rw [abs_sub_comm (∫ t, K' (x,t) ∂(μ : Measure Segment))] at ht2
  change |(∫ t in sourceInterval a b, K (x,t) ∂(μs n : Measure Segment)) -
    ∫ t, K' (x,t) ∂(μs n : Measure Segment)|  ≤  M*rampGap (μs n) a b k at hleft
  change |(∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)) -
    ∫ t, K' (x,t) ∂(μ : Measure Segment)|  ≤  M*rampGap μ a b k at hright
  linarith

theorem weak_convergence_uniform_exterior_kernel
    (μs : ℕ → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs atTop (𝓝 μ)) (hfloor : potentialFloor μ ≠ ⊥)
    (K : Segment × Segment → ℝ) (hK : Continuous K) {a b : ℝ} (hab : a < b) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Segment,
      |(∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μs n : Measure Segment)) -
        ∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)| < ε := by
  intro ε hε
  filter_upwards [V3.weak_convergence_uniform_kernel μs μ hμ K hK (ε/2) (half_pos hε),
    weak_convergence_uniform_restricted_kernel μs μ hμ hfloor K hK hab (ε/2) (half_pos hε)] with n hn hi
  intro x
  have he₁ := integral_add_compl (measurableSet_sourceInterval a b)
    (continuous_section_integrable (μs n) K hK x)
  have he₂ := integral_add_compl (measurableSet_sourceInterval a b)
    (continuous_section_integrable μ K hK x)
  have hbound := abs_sub_le
    ((∫ t, K (x,t) ∂(μs n : Measure Segment)) - ∫ t, K (x,t) ∂(μ : Measure Segment))
    0
    ((∫ t in sourceInterval a b, K (x,t) ∂(μs n : Measure Segment)) -
      ∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment))
  have hid : (∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μs n : Measure Segment)) -
      ∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment) =
      ((∫ t, K (x,t) ∂(μs n : Measure Segment)) - ∫ t, K (x,t) ∂(μ : Measure Segment)) -
      ((∫ t in sourceInterval a b, K (x,t) ∂(μs n : Measure Segment)) -
        ∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)) := by linarith
  rw [hid]
  have hsum := add_lt_add (hn x) (hi x)
  simp only [sub_zero, zero_sub, abs_neg] at hbound
  linarith

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

theorem weak_kernel_filter {ι : Type*} {l : Filter ι}
    (μs : ι → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs l (𝓝 μ))
    (K : Segment × Segment → ℝ) (hK : Continuous K) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x : Segment,
      |(∫ t, K (x,t) ∂(μs i : Measure Segment)) -
        ∫ t, K (x,t) ∂(μ : Measure Segment)| < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hK) (ε/4) (by positivity)
  obtain ⟨A,_,hA,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set Segment)) hδ
  have hpoint (y : Segment) : ∀ᶠ i in l,
      |(∫ t, K (y,t) ∂(μs i : Measure Segment)) -
        ∫ t, K (y,t) ∂(μ : Measure Segment)| < ε/4 := by
    let Ky : C(Segment,ℝ) :=
      ⟨fun t => K (y,t),hK.comp (continuous_const.prodMk continuous_id)⟩
    have ht := ((ProbabilityMeasure.continuous_integral_continuousMap Ky).tendsto μ).comp hμ
    simpa only [Metric.mem_ball,Real.dist_eq,Ky,ContinuousMap.coe_mk,Function.comp_apply] using
      ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/4))
  have hfin : ∀ᶠ i in l, ∀ y ∈ hA.toFinset,
      |(∫ t, K (y,t) ∂(μs i : Measure Segment)) -
        ∫ t, K (y,t) ∂(μ : Measure Segment)| < ε/4 :=
    (eventually_all_finset hA.toFinset).mpr (fun y _ => hpoint y)
  filter_upwards [hfin] with i hi
  intro x
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ A, dist x y < δ := by
    simpa only [Set.mem_iUnion,Metric.mem_ball,exists_prop] using hcover (mem_univ x)
  have hk (t : Segment) : |K (x,t)-K (y,t)|  ≤  ε/4 := by
    have hd : dist (x,t) (y,t) < δ := by
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hxy
    simpa only [Real.dist_eq] using (hmod hd).le
  have hleft := V3.integral_kernel_difference_le K hK (μs i) x y (ε/4) hk
  have hright := V3.integral_kernel_difference_le K hK μ x y (ε/4) hk
  have hc := hi y (hA.mem_toFinset.mpr hy)
  have ht₁ := abs_sub_le (∫ t, K (x,t) ∂(μs i : Measure Segment))
    (∫ t, K (y,t) ∂(μs i : Measure Segment))
    (∫ t, K (x,t) ∂(μ : Measure Segment))
  have ht₂ := abs_sub_le (∫ t, K (y,t) ∂(μs i : Measure Segment))
    (∫ t, K (y,t) ∂(μ : Measure Segment))
    (∫ t, K (x,t) ∂(μ : Measure Segment))
  rw [abs_sub_comm (∫ t, K (y,t) ∂(μ : Measure Segment))] at ht₂
  linarith

theorem interval_mass_filter {ι : Type*} {l : Filter ι}
    (μs : ι → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs l (𝓝 μ)) (a b : ℝ)
    (hbd : (μ : Measure Segment) (frontier (sourceInterval a b)) = 0) :
    Tendsto (fun i => (μs i : Measure Segment).real (sourceInterval a b)) l
      (𝓝 ((μ : Measure Segment).real (sourceInterval a b))) :=
  (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure Segment) _)).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hbd)

theorem rampGap_filter {ι : Type*} {l : Filter ι}
    (μs : ι → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs l (𝓝 μ)) (a b : ℝ)
    (hbd : (μ : Measure Segment) (frontier (sourceInterval a b)) = 0) (k : ℕ) :
    Tendsto (fun i => rampGap (μs i) a b k) l (𝓝 (rampGap μ a b k)) := by
  let f : C(Segment,ℝ) := ⟨intervalRamp a b k,continuous_intervalRamp a b k⟩
  exact (interval_mass_filter μs μ hμ a b hbd).sub
    (((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto μ).comp hμ)

theorem weak_restricted_kernel_filter {ι : Type*} {l : Filter ι}
    (μs : ι → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs l (𝓝 μ)) (a b : ℝ)
    (hbd : (μ : Measure Segment) (frontier (sourceInterval a b)) = 0)
    (K : Segment × Segment → ℝ) (hK : Continuous K) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x : Segment,
      |(∫ t in sourceInterval a b, K (x,t) ∂(μs i : Measure Segment)) -
        ∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)| < ε := by
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set (Segment × Segment))).exists_bound_of_continuousOn hK.continuousOn
  let M := max 1 C
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM (x t : Segment) : |K (x,t)|  ≤  M := by
    have hn : |K (x,t)|  ≤  C := by
      simpa only [Real.norm_eq_abs] using hC (x,t) (mem_univ _)
    exact hn.trans (le_max_right _ _)
  intro ε hε
  obtain ⟨k,hk⟩ := ((rampGap_tendsto_zero μ a b).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε/(8*M)))).exists
  have hstep : ε/(8*M) < ε/(4*M) := by
    apply div_lt_div_of_pos_left hε (by positivity)
    nlinarith
  have hramp := (rampGap_filter μs μ hμ a b hbd k).eventually
    (gt_mem_nhds (hk.trans hstep))
  let K' : Segment × Segment → ℝ := fun z => K z*intervalRamp a b k z.2
  have hK' : Continuous K' := hK.mul ((continuous_intervalRamp a b k).comp continuous_snd)
  filter_upwards [hramp,weak_kernel_filter μs μ hμ K' hK' (ε/4) (by positivity)] with i hi hki
  intro x
  have hl := restricted_kernel_ramp_error (μs i) K hK M hM a b k x
  have hr := restricted_kernel_ramp_error μ K hK M hM a b k x
  have hl' : M*rampGap (μs i) a b k < ε/4 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*M)).mp hi
    nlinarith
  have hr' : M*rampGap μ a b k < ε/8 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 8*M)).mp hk
    nlinarith
  have ht₁ := abs_sub_le
    (∫ t in sourceInterval a b, K (x,t) ∂(μs i : Measure Segment))
    (∫ t, K' (x,t) ∂(μs i : Measure Segment))
    (∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment))
  have ht₂ := abs_sub_le
    (∫ t, K' (x,t) ∂(μs i : Measure Segment))
    (∫ t, K' (x,t) ∂(μ : Measure Segment))
    (∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment))
  rw [abs_sub_comm (∫ t, K' (x,t) ∂(μ : Measure Segment))] at ht₂
  have hkx := hki x
  change |(∫ t in sourceInterval a b, K (x,t) ∂(μs i : Measure Segment)) -
    ∫ t, K' (x,t) ∂(μs i : Measure Segment)|  ≤  M*rampGap (μs i) a b k at hl
  change |(∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)) -
    ∫ t, K' (x,t) ∂(μ : Measure Segment)|  ≤  M*rampGap μ a b k at hr
  linarith

theorem weak_exterior_kernel_filter {ι : Type*} {l : Filter ι}
    (μs : ι → ProbabilityMeasure Segment) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto μs l (𝓝 μ)) (a b : ℝ)
    (hbd : (μ : Measure Segment) (frontier (sourceInterval a b)) = 0)
    (K : Segment × Segment → ℝ) (hK : Continuous K) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x : Segment,
      |(∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μs i : Measure Segment)) -
        ∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)| < ε := by
  intro ε hε
  filter_upwards [weak_kernel_filter μs μ hμ K hK (ε/2) (half_pos hε),
    weak_restricted_kernel_filter μs μ hμ a b hbd K hK (ε/2) (half_pos hε)] with i hi hj
  intro x
  have hint (ν : ProbabilityMeasure Segment) : Integrable (fun t => K (x,t)) (ν : Measure Segment) :=
    (hK.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he₁ := integral_add_compl (measurableSet_sourceInterval a b) (hint (μs i))
  have he₂ := integral_add_compl (measurableSet_sourceInterval a b) (hint μ)
  have heq : (∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μs i : Measure Segment)) -
      ∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment) =
      ((∫ t, K (x,t) ∂(μs i : Measure Segment)) - ∫ t, K (x,t) ∂(μ : Measure Segment)) -
      ((∫ t in sourceInterval a b, K (x,t) ∂(μs i : Measure Segment)) -
        ∫ t in sourceInterval a b, K (x,t) ∂(μ : Measure Segment)) := by linarith
  rw [heq]
  exact (abs_sub _ _).trans_lt (by linarith [hi x,hj x])

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def insideNodes (Y : Finset ℝ) (a h : ℝ) : Finset ℝ :=
  Y.filter (fun t => t ∈ Ioo (a - h) (a + h))

noncomputable def outsideNodes (Y : Finset ℝ) (a h : ℝ) : Finset ℝ :=
  Y \ insideNodes Y a h

noncomputable def finiteField (Y : Finset ℝ) (a h u : ℝ) : ℝ :=
  -(∑ t ∈ outsideNodes Y a h, (Real.log (a + h*u - t) - Real.log (a-t))) /
    (insideNodes Y a h).card

noncomputable def finiteFieldFirst (Y : Finset ℝ) (a h u : ℝ) : ℝ :=
  -(∑ t ∈ outsideNodes Y a h, h / (a + h*u - t)) / (insideNodes Y a h).card

noncomputable def finiteFieldSecond (Y : Finset ℝ) (a h u : ℝ) : ℝ :=
  (∑ t ∈ outsideNodes Y a h, h^2 / (a + h*u - t)^2) / (insideNodes Y a h).card

@[simp] theorem finiteField_zero (Y : Finset ℝ) (a h : ℝ) : finiteField Y a h 0 = 0 := by
  simp [finiteField]

theorem inside_outside_card (Y : Finset ℝ) (a h : ℝ) :
    (insideNodes Y a h).card + (outsideNodes Y a h).card = Y.card := by
  have hsub : insideNodes Y a h  ⊆  Y := Finset.filter_subset _ _
  simpa only [outsideNodes, Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hsub

theorem outsideNodes_side {Y : Finset ℝ} {a h t : ℝ}
    (ht : t ∈ outsideNodes Y a h) : t  ≤  a-h ∨ a+h  ≤  t := by
  have htY := (Finset.mem_sdiff.mp ht).1
  have htI := (Finset.mem_sdiff.mp ht).2
  have hout : t ∉ Ioo (a-h) (a+h) := by
    intro hi
    exact htI (Finset.mem_filter.mpr ⟨htY, hi⟩)
  by_cases hleft : t  ≤  a-h
  · exact Or.inl hleft
  · exact Or.inr (le_of_not_gt (fun hr => hout ⟨lt_of_not_ge hleft, hr⟩))

theorem affine_mem_local {a h u : ℝ} (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) :
    a + h*u ∈ Ioo (a-h) (a+h) := by
  have h₁ := mul_lt_mul_of_pos_left hu.1 hh
  have h₂ := mul_lt_mul_of_pos_left hu.2 hh
  constructor <;> nlinarith

theorem outside_affine_ne_zero {Y : Finset ℝ} {a h u t : ℝ}
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) (ht : t ∈ outsideNodes Y a h) :
    a+h*u-t ≠ 0 := by
  have hx := affine_mem_local (a := a) hh hu
  rcases outsideNodes_side ht with hl | hr
  · exact (by linarith [hx.1] : 0 < a+h*u-t).ne'
  · exact (by linarith [hx.2] : a+h*u-t < 0).ne

theorem outside_ratio_pos {Y : Finset ℝ} {a h u t : ℝ}
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) (ht : t ∈ outsideNodes Y a h) :
    0 < (a+h*u-t) / (a-t) := by
  have hx := affine_mem_local (a := a) hh hu
  rcases outsideNodes_side ht with hl | hr
  · exact div_pos (by linarith [hx.1]) (by linarith)
  · exact div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith)

theorem hasDerivAt_finiteField (Y : Finset ℝ) (a h u : ℝ)
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt (finiteField Y a h) (finiteFieldFirst Y a h u) u := by
  have hd : HasDerivAt
      (fun v => ∑ t ∈ outsideNodes Y a h, (Real.log (a+h*v-t) - Real.log (a-t)))
      (∑ t ∈ outsideNodes Y a h, h/(a+h*u-t)) u := by
    apply HasDerivAt.fun_sum
    intro t ht
    simpa only [id_eq, mul_one] using
      (((((hasDerivAt_id u).const_mul h).const_add a).sub_const t).log
        (outside_affine_ne_zero hh hu ht)).sub_const (Real.log (a-t))
  exact hd.neg.div_const _

theorem hasDerivAt_finiteFieldFirst (Y : Finset ℝ) (a h u : ℝ)
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt (finiteFieldFirst Y a h) (finiteFieldSecond Y a h u) u := by
  have hd : HasDerivAt (fun v => ∑ t ∈ outsideNodes Y a h, h/(a+h*v-t))
      (∑ t ∈ outsideNodes Y a h, -(h^2/(a+h*u-t)^2)) u := by
    apply HasDerivAt.fun_sum
    intro t ht
    simpa only [Pi.div_def, id_eq, mul_one, zero_mul, zero_sub, pow_two, neg_div] using
      (hasDerivAt_const u h).div
        ((((hasDerivAt_id u).const_mul h).const_add a).sub_const t)
        (outside_affine_ne_zero hh hu ht)
  change HasDerivAt (fun v : ℝ => finiteFieldFirst Y a h v) (finiteFieldSecond Y a h u) u
  simpa only [finiteFieldFirst, finiteFieldSecond, Pi.neg_def,
    Finset.sum_neg_distrib, neg_neg] using
    hd.neg.div_const ((insideNodes Y a h).card : ℝ)

theorem finiteFieldSecond_nonneg (Y : Finset ℝ) (a h u : ℝ) :
    0  ≤  finiteFieldSecond Y a h u := by
  unfold finiteFieldSecond
  positivity

theorem convexOn_finiteField (Y : Finset ℝ) (a h : ℝ) (hh : 0 < h) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (finiteField Y a h) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro u hu v hv lam θ hlam hθ hsum
  have hs : lam * (∑ t ∈ outsideNodes Y a h, (Real.log (a+h*u-t) - Real.log (a-t))) +
      θ * (∑ t ∈ outsideNodes Y a h, (Real.log (a+h*v-t) - Real.log (a-t)))  ≤ 
      ∑ t ∈ outsideNodes Y a h, (Real.log (a+h*(lam*u+θ*v)-t) - Real.log (a-t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have hj := logProfile_gap_jensen (a-h) (a+h) (a+h*u) (a+h*v) t lam θ
      (affine_mem_local hh hu) (affine_mem_local hh hv) (outsideNodes_side ht) hlam hθ hsum
    have he : lam*(a+h*u)+θ*(a+h*v)-t = a+h*(lam*u+θ*v)-t := by
      calc
        _ = (lam+θ)*a+h*(lam*u+θ*v)-t := by ring
        _ = _ := by rw [hsum]; ring
    simp only [logProfile, Real.log_abs, he] at hj
    have hc : lam*Real.log (a-t) + θ*Real.log (a-t) = Real.log (a-t) := by
      rw [← add_mul, hsum, one_mul]
    nlinarith
  have hneg := mul_le_mul_of_nonneg_right (neg_le_neg hs)
    (inv_nonneg.mpr (Nat.cast_nonneg (insideNodes Y a h).card :
      (0 : ℝ)  ≤  (insideNodes Y a h).card))
  simp only [smul_eq_mul]
  unfold finiteField
  simp only [div_eq_mul_inv] at hneg ⊢
  convert hneg using 1 <;> ring

noncomputable def outsidePolynomial (Y : Finset ℝ) (a h : ℝ) : ℝ[X] :=
  nodePolynomial (outsideNodes Y a h)

theorem outsidePolynomial_eval_ne_zero (Y : Finset ℝ) (a h u : ℝ)
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) :
    (outsidePolynomial Y a h).eval (a+h*u) ≠ 0 := by
  rw [outsidePolynomial, nodePolynomial_eval]
  exact Finset.prod_ne_zero_iff.mpr (fun t ht => outside_affine_ne_zero hh hu ht)

theorem outsidePolynomial_origin_ne_zero (Y : Finset ℝ) (a h : ℝ) (hh : 0 < h) :
    (outsidePolynomial Y a h).eval a ≠ 0 := by
  simpa only [mul_zero, add_zero] using
    outsidePolynomial_eval_ne_zero Y a h 0 hh (by constructor <;> norm_num)

theorem outsidePolynomial_ratio_pos (Y : Finset ℝ) (a h u : ℝ)
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) :
    0 < (outsidePolynomial Y a h).eval (a+h*u) / (outsidePolynomial Y a h).eval a := by
  simp only [outsidePolynomial, nodePolynomial_eval]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_pos (fun t ht => outside_ratio_pos hh hu ht)

theorem exp_finiteField_eq_weight (Y : Finset ℝ) (a h u : ℝ)
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) (hs : 0 < (insideNodes Y a h).card) :
    Real.exp (-(insideNodes Y a h).card * finiteField Y a h u) =
      (outsidePolynomial Y a h).eval (a+h*u) / (outsidePolynomial Y a h).eval a := by
  have hlog : Real.log ((outsidePolynomial Y a h).eval (a+h*u) /
      (outsidePolynomial Y a h).eval a) =
      ∑ t ∈ outsideNodes Y a h, (Real.log (a+h*u-t) - Real.log (a-t)) := by
    rw [Real.log_div (outsidePolynomial_eval_ne_zero Y a h u hh hu)
      (outsidePolynomial_origin_ne_zero Y a h hh)]
    simp only [outsidePolynomial, nodePolynomial_eval]
    rw [Real.log_prod (fun t ht => outside_affine_ne_zero hh hu ht),
      Real.log_prod (fun t ht => by
        simpa only [mul_zero, add_zero] using
          outside_affine_ne_zero hh (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) ht),
      Finset.sum_sub_distrib]
  have hs' : ((insideNodes Y a h).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have he : -((insideNodes Y a h).card : ℝ) * finiteField Y a h u =
      ∑ t ∈ outsideNodes Y a h, (Real.log (a+h*u-t) - Real.log (a-t)) := by
    unfold finiteField
    field_simp
  rw [he, ← hlog, Real.exp_log (outsidePolynomial_ratio_pos Y a h u hh hu)]

noncomputable def localAffinePolynomial (a h : ℝ) : ℝ[X] :=
  C h⁻¹ * (Polynomial.X - C a)

noncomputable def liftLocalPolynomial (Y : Finset ℝ) (a h : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C ((outsidePolynomial Y a h).eval a)⁻¹ *
    (outsidePolynomial Y a h * P.comp (localAffinePolynomial a h))

theorem localAffinePolynomial_degree (a h : ℝ) :
    (localAffinePolynomial a h).natDegree  ≤  1 :=
  (natDegree_C_mul_le _ _).trans (by simp)

theorem liftLocalPolynomial_degree (Y : Finset ℝ) (a h : ℝ) (P : ℝ[X])
    (hP : P.natDegree < (insideNodes Y a h).card) :
    (liftLocalPolynomial Y a h P).natDegree < Y.card := by
  have hpcomp : (P.comp (localAffinePolynomial a h)).natDegree  ≤  P.natDegree := by
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (localAffinePolynomial_degree a h)).trans
      (by simp))
  have hw : (outsidePolynomial Y a h).natDegree = (outsideNodes Y a h).card :=
    nodePolynomial_natDegree _
  have hb := (natDegree_C_mul_le ((outsidePolynomial Y a h).eval a)⁻¹
    (outsidePolynomial Y a h * P.comp (localAffinePolynomial a h))).trans
      (natDegree_mul_le.trans (Nat.add_le_add_left hpcomp _))
  change (liftLocalPolynomial Y a h P).natDegree  ≤  _ at hb
  rw [hw] at hb
  have hc := inside_outside_card Y a h
  omega

theorem liftLocalPolynomial_eval (Y : Finset ℝ) (a h u : ℝ) (P : ℝ[X])
    (hh : 0 < h) (hu : u ∈ Ioo (-1) 1) (hs : 0 < (insideNodes Y a h).card) :
    (liftLocalPolynomial Y a h P).eval (a+h*u) =
      Real.exp (-(insideNodes Y a h).card * finiteField Y a h u) * P.eval u := by
  rw [exp_finiteField_eq_weight Y a h u hh hu hs]
  simp only [liftLocalPolynomial, eval_mul, eval_C, eval_comp,
    localAffinePolynomial, eval_sub, eval_X]
  have he : h⁻¹ * (a+h*u-a) = u := by field_simp; ring
  rw [he]
  ring

theorem liftLocalPolynomial_zero_outside (Y : Finset ℝ) (a h t : ℝ) (P : ℝ[X])
    (ht : t ∈ outsideNodes Y a h) : (liftLocalPolynomial Y a h P).eval t = 0 := by
  have hw : (outsidePolynomial Y a h).eval t = 0 := by
    rw [outsidePolynomial, nodePolynomial_eval]
    exact Finset.prod_eq_zero ht (sub_self t)
  simp only [liftLocalPolynomial, eval_mul, eval_C, hw, zero_mul, mul_zero]

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def removedIndices (X : NodeArray) (S : Finset Segment) (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => X.node n i ∈ S)

noncomputable def erasedAverage (X : NodeArray) (S : Finset Segment) (n : ℕ)
    (f : Segment → ℝ) : ℝ :=
  (∑ i : Fin (n+1), if X.node n i ∈ S then 0 else f (X.node n i)) / (n+1 : ℝ)

theorem removedIndices_card_le (X : NodeArray) (S : Finset Segment) (n : ℕ) :
    (removedIndices X S n).card  ≤  S.card := by
  calc
    _ = ((removedIndices X S n).image (X.node n)).card :=
      (Finset.card_image_of_injective _ (X.injective n)).symm
    _  ≤  S.card := Finset.card_le_card (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hi).2)

theorem erasedAverage_add_removed (X : NodeArray) (S : Finset Segment) (n : ℕ)
    (f : Segment → ℝ) :
    erasedAverage X S n f + (∑ i ∈ removedIndices X S n, f (X.node n i))/(n+1 : ℝ) =
      ∫ t, f t ∂V3.empiricalMeasure X n := by
  rw [V3.integral_empirical, erasedAverage, ← add_div]
  congr 1
  rw [removedIndices, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases his : X.node n i ∈ S <;> simp [his]

theorem erasedAverage_difference_le (X : NodeArray) (S : Finset Segment) (n : ℕ)
    (f : Segment → ℝ) (M : ℝ) (hM0 : 0  ≤  M) (hM : ∀ t, |f t|  ≤  M) :
    |erasedAverage X S n f - ∫ t, f t ∂V3.empiricalMeasure X n|  ≤ 
      (S.card : ℝ)*M/(n+1 : ℝ) := by
  have he := erasedAverage_add_removed X S n f
  have hd : erasedAverage X S n f - ∫ t, f t ∂V3.empiricalMeasure X n =
      -(∑ i ∈ removedIndices X S n, f (X.node n i))/(n+1 : ℝ) := by
    rw [neg_div]
    linarith
  rw [hd, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _  ≤  ∑ i ∈ removedIndices X S n, |f (X.node n i)| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ _i ∈ removedIndices X S n, M := Finset.sum_le_sum (fun i hi => hM _)
    _ = ((removedIndices X S n).card : ℝ)*M := by simp
    _  ≤  (S.card : ℝ)*M := mul_le_mul_of_nonneg_right
      (by exact_mod_cast removedIndices_card_le X S n) hM0

theorem erasedAverage_indicator_bounds (X : NodeArray) (S : Finset Segment) (n : ℕ)
    (E : Set Segment) :
    0  ≤  erasedAverage X S n (E.indicator (fun _ => (1 : ℝ))) ∧
    erasedAverage X S n (E.indicator (fun _ => (1 : ℝ)))  ≤  1 := by
  constructor
  · unfold erasedAverage
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro i hi
    simp only [Set.indicator]
    split_ifs <;> norm_num
  · have hs : (∑ i : Fin (n+1), if X.node n i ∈ S then (0 : ℝ)
        else E.indicator (fun _ => (1 : ℝ)) (X.node n i))  ≤  (n+1 : ℝ) := by
      calc
        _  ≤  ∑ _i : Fin (n+1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [Set.indicator]
          split_ifs <;> norm_num
        _ = _ := by simp
    exact (div_le_one (by positivity : (0 : ℝ) < n+1)).mpr hs

theorem erasedAverage_sum_real_nodes (X : NodeArray) (S : Finset Segment) (n : ℕ)
    (f : ℝ → ℝ) :
    erasedAverage X S n (fun t => f (t : ℝ)) =
      (∑ t ∈ unassignedNodes X S n, f t)/(n+1 : ℝ) := by
  rw [erasedAverage, unassignedNodes_eq_sdiff]
  congr 1
  have he : (∑ t ∈ rowNodes X n \ deletedReal S, f t) =
      ∑ t ∈ rowNodes X n, if t ∈ deletedReal S then 0 else f t := by

    simp only [Finset.sdiff_eq_filter]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hs : t ∈ deletedReal S <;> simp [hs]
  rw [he, rowNodes, Finset.sum_image (fun _ _ _ _ h => X.nodes_injective n h)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coe_mem_deletedReal]

theorem deletion_bound_tendsto_zero (rows : ℕ → ℕ) (hrows : Tendsto rows atTop atTop)
    (S : Finset Segment) (M : ℝ) :
    Tendsto (fun j => (S.card : ℝ)*M/(rows j+1 : ℝ)) atTop (𝓝 0) := by
  have hd := rows_size_tendsto_atTop rows hrows
  exact tendsto_const_nhds.div_atTop hd

theorem erased_interval_fraction_tendsto (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) {a b : ℝ} (hab : a < b) (S : Finset Segment) :
    Tendsto (fun j => erasedAverage X S (rows j)
      ((sourceInterval a b).indicator (fun _ => (1 : ℝ)))) atTop
      (𝓝 ((μ : Measure Segment).real (sourceInterval a b))) := by
  have hm := weak_sourceInterval_mass _ μ hμ hfloor hab
  have herr : Tendsto (fun j => erasedAverage X S (rows j)
      ((sourceInterval a b).indicator (fun _ => (1 : ℝ))) -
        ∫ t, (sourceInterval a b).indicator (fun _ => (1 : ℝ)) t
          ∂V3.empiricalMeasure X (rows j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (deletion_bound_tendsto_zero rows hrows S 1)
    filter_upwards with j
    simpa only [Real.norm_eq_abs] using erasedAverage_difference_le X S (rows j)
      ((sourceInterval a b).indicator (fun _ => (1 : ℝ))) 1 zero_le_one
      (fun t => by by_cases ht : t ∈ sourceInterval a b <;> simp [ht])
  have hm' : Tendsto (fun j => ∫ t, (sourceInterval a b).indicator (fun _ => (1 : ℝ)) t
      ∂V3.empiricalMeasure X (rows j)) atTop (𝓝 ((μ : Measure Segment).real (sourceInterval a b))) := by
    simpa only [integral_indicator (measurableSet_sourceInterval a b), setIntegral_const,
      smul_eq_mul, mul_one, V3.empiricalProbability, ProbabilityMeasure.coe_mk] using hm
  simpa only [sub_add_cancel, zero_add] using herr.add hm'

theorem erased_exterior_uniform (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (K : Segment × Segment → ℝ) (hK : Continuous K)
    {a b : ℝ} (hab : a < b) (S : Finset Segment) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ x : Segment,
      |erasedAverage X S (rows j) ((sourceInterval a b)ᶜ.indicator (fun t => K (x,t))) -
        ∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)| < ε := by
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Segment × Segment))).exists_bound_of_continuousOn hK.continuousOn
  let M := max 0 C
  have hM0 : 0  ≤  M := le_max_left _ _
  have hM (x t : Segment) : |K (x,t)|  ≤  M := by
    have hb : |K (x,t)|  ≤  C := by
      simpa only [Real.norm_eq_abs] using hC (x,t) (Set.mem_univ _)
    exact hb.trans (le_max_right _ _)
  intro ε hε
  have hd := (deletion_bound_tendsto_zero rows hrows S M).eventually
    (gt_mem_nhds (half_pos hε))
  have hw := weak_convergence_uniform_exterior_kernel
    (fun j => V3.empiricalProbability X (rows j)) μ hμ hfloor K hK hab (ε/2) (half_pos hε)
  filter_upwards [hd,hw] with j hj hwj
  intro x
  have he := erasedAverage_difference_le X S (rows j)
    ((sourceInterval a b)ᶜ.indicator (fun t => K (x,t))) M hM0 (fun t => by
      by_cases ht : t ∈ (sourceInterval a b)ᶜ
      · simpa only [Set.indicator_of_mem ht] using hM x t
      · simpa only [Set.indicator_of_notMem ht, abs_zero] using hM0)
  rw [integral_indicator (measurableSet_sourceInterval a b).compl] at he
  have htri := abs_sub_le
    (erasedAverage X S (rows j) ((sourceInterval a b)ᶜ.indicator (fun t => K (x,t))))
    (∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂V3.empiricalMeasure X (rows j))
    (∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment))
  have hwx := hwj x
  change |(∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂V3.empiricalMeasure X (rows j)) - _| < _ at hwx
  linarith

theorem quotient_stability (x y d e M : ℝ) (hd : 0 < d) (he : d/2  ≤  e)
    (hM : |y|  ≤  M) :
    |x/e-y/d|  ≤  (2/d)*|x-y|+(2*M/d^2)*|e-d| := by
  have he0 : 0 < e := (half_pos hd).trans_le he
  have hM0 : 0  ≤  M := (abs_nonneg _).trans hM
  have hid : x/e-y/d = (x-y)/e + y*(d-e)/(e*d) := by field_simp; ring
  rw [hid]
  calc
    _  ≤  |(x-y)/e| + |y*(d-e)/(e*d)| := abs_add_le _ _
    _ = |x-y|/e + |y| * |e-d|/(e*d) := by
      rw [abs_div, abs_of_pos he0, abs_div, abs_mul, abs_mul,
        abs_of_pos he0, abs_of_pos hd, abs_sub_comm d e]
    _  ≤  |x-y|/(d/2) + (M*|e-d|)/((d/2)*d) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hd) he
      · exact div_le_div₀ (mul_nonneg hM0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hM (abs_nonneg _))
          (mul_pos (half_pos hd) hd) (mul_le_mul_of_nonneg_right he hd.le)
    _ = _ := by field_simp <;> ring

theorem erased_normalized_exterior_uniform (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun j => V3.empiricalProbability X (rows j)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (K : Segment × Segment → ℝ) (hK : Continuous K)
    {a b : ℝ} (hab : a < b) (hmass : 0 < (μ : Measure Segment).real (sourceInterval a b))
    (S : Finset Segment) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ x : Segment,
      |erasedAverage X S (rows j) ((sourceInterval a b)ᶜ.indicator (fun t => K (x,t))) /
        erasedAverage X S (rows j) ((sourceInterval a b).indicator (fun _ => (1 : ℝ))) -
        (∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)) /
          (μ : Measure Segment).real (sourceInterval a b)| < ε := by
  let d := (μ : Measure Segment).real (sourceInterval a b)
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Segment × Segment))).exists_bound_of_continuousOn hK.continuousOn
  let M := max 0 C
  have hM0 : 0  ≤  M := le_max_left _ _
  have hM (x : Segment) : |∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)|  ≤  M := by
    have hb (t : Segment) : ‖K (x,t)‖  ≤  M := (hC (x,t) (Set.mem_univ _)).trans (le_max_right _ _)
    have hle := norm_integral_le_of_norm_le_const
      (μ := (μ : Measure Segment).restrict (sourceInterval a b)ᶜ)
      (Filter.Eventually.of_forall hb)
    have hm : (μ : Measure Segment).real ((sourceInterval a b)ᶜ)  ≤  1 := by
      have h := measureReal_mono (μ := (μ : Measure Segment))
        (subset_univ ((sourceInterval a b)ᶜ)) (measure_ne_top (μ : Measure Segment) Set.univ)
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using h
    have hle' : |∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)|  ≤ 
        M*(μ : Measure Segment).real ((sourceInterval a b)ᶜ) := by
      simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] using hle
    exact hle'.trans (by nlinarith)
  have hd := erased_interval_fraction_tendsto X rows hrows μ hμ hfloor hab S
  let A := 2/d+2*M/d^2+1
  have hA : 0 < A := by dsimp [A,d]; positivity
  intro ε hε
  have hden := hd.eventually (lt_mem_nhds (by simpa only [d] using half_lt_self hmass))
  have hdenerr := hd.eventually (Metric.ball_mem_nhds d (div_pos hε hA))
  have hnum := erased_exterior_uniform X rows hrows μ hμ hfloor K hK hab S
    (ε/A) (div_pos hε hA)
  filter_upwards [hden,hdenerr,hnum] with j hj hje hjn
  intro x
  have hdpos : 0 < d := hmass
  have hbound := quotient_stability
    (erasedAverage X S (rows j) ((sourceInterval a b)ᶜ.indicator (fun t => K (x,t))))
    (∫ t in (sourceInterval a b)ᶜ, K (x,t) ∂(μ : Measure Segment)) d
    (erasedAverage X S (rows j) ((sourceInterval a b).indicator (fun _ => (1 : ℝ)))) M
    hdpos hj.le (hM x)
  have he : |erasedAverage X S (rows j) ((sourceInterval a b).indicator (fun _ => (1 : ℝ)))-d| < ε/A := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hje
  have hn := hjn x
  have c1 : 0 < 2/d := div_pos (by norm_num) hdpos
  have c2 : 0  ≤  2*M/d^2 := by positivity
  have h1 := mul_lt_mul_of_pos_left hn c1
  have h2 := mul_le_mul_of_nonneg_left he.le c2
  have htotal : (2/d)*(ε/A)+(2*M/d^2)*(ε/A) < ε := by
    have hid : A*(ε/A)=ε := mul_div_cancel₀ ε hA.ne'
    have hterm : 0 < ε/A := div_pos hε hA
    dsimp only [A] at hid
    nlinarith
  exact hbound.trans_lt ((add_lt_add_of_lt_of_le h1 h2).trans htotal)

end Erdos1152.V4
end

section
namespace Erdos1152.V4

noncomputable def finiteFieldJet (j : Fin 3) (Y : Finset ℝ) (a h u : ℝ) : ℝ :=
  if j = 0 then finiteField Y a h u
  else if j = 1 then finiteFieldFirst Y a h u
  else finiteFieldSecond Y a h u

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def rawFieldJet (j : Fin 3) (a h u t : ℝ) : ℝ :=
  if j = 0 then -(Real.log (a+h*u-t)-Real.log (a-t))
  else if j = 1 then -h/(a+h*u-t)
  else h^2/(a+h*u-t)^2

noncomputable def limitFieldJet (μ : ProbabilityMeasure Segment) (j : Fin 3)
    (a h u : ℝ) : ℝ :=
  (∫ t in (sourceInterval (a-h) (a+h))ᶜ, rawFieldJet j a h u (t : ℝ)
    ∂(μ : Measure Segment)) / (μ : Measure Segment).real (sourceInterval (a-h) (a+h))

noncomputable def clippedFieldJet (j : Fin 3) (a h b : ℝ)
    (z : Segment × Segment) : ℝ :=
  let q := a+h*(b*(z.1 : ℝ))-(z.2 : ℝ)
  let d := h*(1-b)
  if j = 0 then -Real.log (max d |q|)+Real.log (max h |a-(z.2 : ℝ)|)
  else if j = 1 then -h*q/(max (d^2) (q^2))
  else h^2/(max (d^2) (q^2))

theorem continuous_clippedFieldJet (j : Fin 3) (a h b : ℝ)
    (hh : 0 < h) (hb : b < 1) : Continuous (clippedFieldJet j a h b) := by
  have hd : 0 < h*(1-b) := mul_pos hh (sub_pos.mpr hb)
  have hlog (z : Segment × Segment) :
      max (h*(1-b)) |a+h*(b*(z.1 : ℝ))-(z.2 : ℝ)| ≠ 0 :=
    (hd.trans_le (le_max_left _ _)).ne'
  have horigin (z : Segment × Segment) : max h |a-(z.2 : ℝ)| ≠ 0 :=
    (hh.trans_le (le_max_left _ _)).ne'
  have hden (z : Segment × Segment) :
      max ((h*(1-b))^2) ((a+h*(b*(z.1 : ℝ))-(z.2 : ℝ))^2) ≠ 0 :=
    ((sq_pos_of_pos hd).trans_le (le_max_left _ _)).ne'
  change Continuous (fun z => clippedFieldJet j a h b z)
  fin_cases j <;> simp only [clippedFieldJet] <;> simp
  all_goals fun_prop (disch := first | apply hlog | apply horigin | apply hden)

theorem exterior_distances (a h b : ℝ) (x t : Segment)
    (hh : 0 < h) (hb0 : 0  ≤  b) (hb : b < 1)
    (ht : t ∉ sourceInterval (a-h) (a+h)) :
    h  ≤  |a-(t : ℝ)| ∧ h*(1-b)  ≤  |a+h*(b*(x : ℝ))-(t : ℝ)| := by
  have hxu : -b  ≤  b*(x : ℝ) ∧ b*(x : ℝ)  ≤  b := by
    constructor
    · have hm := mul_le_mul_of_nonneg_left x.property.1 hb0
      nlinarith
    · have hm := mul_le_mul_of_nonneg_left x.property.2 hb0
      nlinarith
  have hside : (t : ℝ)  ≤  a-h ∨ a+h  ≤  (t : ℝ) := by
    by_cases hl : (t : ℝ)  ≤  a-h
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt (fun hr => ht ⟨lt_of_not_ge hl,hr⟩))
  rcases hside with hl | hr
  · constructor
    · exact (by linarith : h  ≤  a-(t : ℝ)).trans (le_abs_self _)
    · have hm := mul_le_mul_of_nonneg_left hxu.1 hh.le
      exact (by nlinarith : h*(1-b)  ≤  a+h*(b*(x : ℝ))-(t : ℝ)).trans (le_abs_self _)
  · constructor
    · exact (by linarith : h  ≤  -(a-(t : ℝ))).trans (neg_le_abs _)
    · have hm := mul_le_mul_of_nonneg_left hxu.2 hh.le
      exact (by nlinarith : h*(1-b)  ≤  -(a+h*(b*(x : ℝ))-(t : ℝ))).trans (neg_le_abs _)

theorem clippedFieldJet_eq_exterior (j : Fin 3) (a h b : ℝ) (x t : Segment)
    (hh : 0 < h) (hb0 : 0  ≤  b) (hb : b < 1)
    (ht : t ∉ sourceInterval (a-h) (a+h)) :
    clippedFieldJet j a h b (x,t) = rawFieldJet j a h (b*(x : ℝ)) (t : ℝ) := by
  obtain ⟨h0,h1⟩ := exterior_distances a h b x t hh hb0 hb ht
  have hd : 0 < h*(1-b) := mul_pos hh (sub_pos.mpr hb)
  have hsq : (h*(1-b))^2  ≤  (a+h*(b*(x : ℝ))-(t : ℝ))^2 := by
    nlinarith [sq_nonneg (|a+h*(b*(x : ℝ))-(t : ℝ)| - h*(1-b)), sq_abs (a+h*(b*(x : ℝ))-(t : ℝ))]
  have hq : a+h*(b*(x : ℝ))-(t : ℝ) ≠ 0 :=
    abs_pos.mp (hd.trans_le h1)
  fin_cases j
  · simp [clippedFieldJet, rawFieldJet, max_eq_right h0, max_eq_right h1,
      Real.log_abs] <;> ring
  · simp [clippedFieldJet, rawFieldJet, max_eq_right hsq]
    field_simp [hq] <;> ring
  · simp [clippedFieldJet, rawFieldJet, max_eq_right hsq]

theorem finiteFieldJet_sum (j : Fin 3) (Y : Finset ℝ) (a h u : ℝ) :
    finiteFieldJet j Y a h u =
      (∑ t ∈ outsideNodes Y a h, rawFieldJet j a h u t)/(insideNodes Y a h).card := by
  fin_cases j <;> simp [finiteFieldJet, rawFieldJet, finiteField, finiteFieldFirst,
    finiteFieldSecond, Finset.sum_neg_distrib, neg_div]

theorem outsideNodes_eq_filter (Y : Finset ℝ) (a h : ℝ) :
    outsideNodes Y a h = Y.filter (fun t => t ∉ Ioo (a-h) (a+h)) := by
  ext t
  simp [outsideNodes, insideNodes]
  tauto

theorem erased_interval_fraction_eq_card (X : NodeArray) (S : Finset Segment)
    (n : ℕ) (a h : ℝ) :
    erasedAverage X S n ((sourceInterval (a-h) (a+h)).indicator (fun _ => (1 : ℝ))) =
      ((insideNodes (unassignedNodes X S n) a h).card : ℝ)/(n+1 : ℝ) := by
  have he : (sourceInterval (a-h) (a+h)).indicator (fun _ => (1 : ℝ)) =
      fun t : Segment => if (t : ℝ) ∈ Ioo (a-h) (a+h) then 1 else 0 := by
    ext t
    simp only [sourceInterval, Set.indicator, Set.mem_preimage]
  rw [he, erasedAverage_sum_real_nodes X S n
    (fun t : ℝ => if t ∈ Ioo (a-h) (a+h) then 1 else 0)]
  congr 1
  simp [insideNodes, ← Finset.sum_filter]

theorem normalized_erased_clipped_eq_fieldJet (X : NodeArray) (S : Finset Segment)
    (n : ℕ) (j : Fin 3) (a h b : ℝ) (x : Segment)
    (hh : 0 < h) (hb0 : 0  ≤  b) (hb : b < 1) :
    erasedAverage X S n ((sourceInterval (a-h) (a+h))ᶜ.indicator
        (fun t => clippedFieldJet j a h b (x,t))) /
      erasedAverage X S n ((sourceInterval (a-h) (a+h)).indicator (fun _ => (1 : ℝ))) =
        finiteFieldJet j (unassignedNodes X S n) a h (b*(x : ℝ)) := by
  have he : (sourceInterval (a-h) (a+h))ᶜ.indicator
        (fun t => clippedFieldJet j a h b (x,t)) =
      fun t : Segment => if (t : ℝ) ∈ Ioo (a-h) (a+h) then 0
        else rawFieldJet j a h (b*(x : ℝ)) (t : ℝ) := by
    ext t
    by_cases ht : t ∈ sourceInterval (a-h) (a+h)
    · have ht' : (t : ℝ) ∈ Ioo (a-h) (a+h) := ht
      simp only [Set.indicator_of_notMem
        (show t ∉ (sourceInterval (a-h) (a+h))ᶜ from fun htc => htc ht),
        if_pos ht']
    · have ht' : (t : ℝ) ∉ Ioo (a-h) (a+h) := ht
      simp only [Set.indicator_of_mem (show t ∈ (sourceInterval (a-h) (a+h))ᶜ from ht),
        if_neg ht']
      exact clippedFieldJet_eq_exterior j a h b x t hh hb0 hb ht
  rw [he, erasedAverage_sum_real_nodes X S n
      (fun t : ℝ => if t ∈ Ioo (a-h) (a+h) then 0 else rawFieldJet j a h (b*(x : ℝ)) t),
    erased_interval_fraction_eq_card,
    finiteFieldJet_sum, outsideNodes_eq_filter, Finset.sum_filter]
  have hsum : (∑ t ∈ unassignedNodes X S n,
      if t ∈ Ioo (a-h) (a+h) then (0 : ℝ) else rawFieldJet j a h (b*(x : ℝ)) t) =
      ∑ t ∈ unassignedNodes X S n,
        if t ∉ Ioo (a-h) (a+h) then rawFieldJet j a h (b*(x : ℝ)) t else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hi : t ∈ Ioo (a-h) (a+h) <;> simp [hi]
  rw [hsum]
  by_cases hs : ((insideNodes (unassignedNodes X S n) a h).card : ℝ) = 0
  · simp only [hs, zero_div, div_zero]
  · field_simp

theorem clipped_limit_eq_fieldJet (μ : ProbabilityMeasure Segment) (j : Fin 3)
    (a h b : ℝ) (x : Segment) (hh : 0 < h) (hb0 : 0  ≤  b) (hb : b < 1) :
    (∫ t in (sourceInterval (a-h) (a+h))ᶜ, clippedFieldJet j a h b (x,t)
      ∂(μ : Measure Segment)) / (μ : Measure Segment).real (sourceInterval (a-h) (a+h)) =
      limitFieldJet μ j a h (b*(x : ℝ)) := by
  unfold limitFieldJet
  congr 1
  exact setIntegral_congr_fun (measurableSet_sourceInterval (a-h) (a+h)).compl
    (fun t ht => clippedFieldJet_eq_exterior j a h b x t hh hb0 hb ht)

theorem finiteFieldJet_tendsto_uniform (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun k => V3.empiricalProbability X (rows k)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (a h b : ℝ) (hh : 0 < h)
    (hb0 : 0 < b) (hb : b < 1)
    (hmass : 0 < (μ : Measure Segment).real (sourceInterval (a-h) (a+h))) :
    ∀ S : Finset Segment, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      ∀ j : Fin 3, ∀ u ∈ Icc (-b) b,
        |finiteFieldJet j (unassignedNodes X S (rows k)) a h u -
          limitFieldJet μ j a h u| < ε := by
  intro S ε hε
  have hj (j : Fin 3) : ∀ᶠ k in atTop, ∀ x : Segment,
      |finiteFieldJet j (unassignedNodes X S (rows k)) a h (b*(x : ℝ)) -
        limitFieldJet μ j a h (b*(x : ℝ))| < ε := by
    have he := erased_normalized_exterior_uniform X rows hrows μ hμ hfloor
      (clippedFieldJet j a h b) (continuous_clippedFieldJet j a h b hh hb)
      (by linarith : a-h < a+h) hmass S ε hε
    filter_upwards [he] with k hk
    intro x
    simpa only [normalized_erased_clipped_eq_fieldJet X S (rows k) j a h b x hh hb0.le hb,
      clipped_limit_eq_fieldJet μ j a h b x hh hb0.le hb] using hk x
  have hall := (eventually_all_finset (Finset.univ : Finset (Fin 3))).mpr (fun j _ => hj j)
  filter_upwards [hall] with k hk
  intro j u hu
  have hx : u/b ∈ Segment := by
    constructor
    · exact (le_div_iff₀ hb0).mpr (by nlinarith [hu.1])
    · exact (div_le_one hb0).mpr hu.2
  let x : Segment := ⟨u/b,hx⟩
  have hid : b*(x : ℝ)=u := by dsimp [x]; field_simp
  simpa only [hid] using hk j (Finset.mem_univ _) x

theorem insideNodes_fraction_tendsto (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun k => V3.empiricalProbability X (rows k)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (a h : ℝ) (hh : 0 < h) (S : Finset Segment) :
    Tendsto (fun k => ((insideNodes (unassignedNodes X S (rows k)) a h).card : ℝ) /
      (rows k+1 : ℝ)) atTop (𝓝 ((μ : Measure Segment).real (sourceInterval (a-h) (a+h)))) := by
  simpa only [erased_interval_fraction_eq_card] using
    erased_interval_fraction_tendsto X rows hrows μ hμ hfloor (by linarith : a-h < a+h) S

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def sourceCDF (μ : ProbabilityMeasure Segment) : ℝ → ℝ :=
  cdf (realSource μ)

theorem sourceCDF_mono (μ : ProbabilityMeasure Segment) : Monotone (sourceCDF μ) :=
  monotone_cdf (realSource μ)

theorem realSource_Ioc (μ : ProbabilityMeasure Segment) (a b : ℝ) (hab : a  ≤  b) :
    (realSource μ).real (Ioc a b) = sourceCDF μ b-sourceCDF μ a := by
  have he : realSource μ (Ioc a b) = ENNReal.ofReal (sourceCDF μ b-sourceCDF μ a) := by
    rw [← measure_cdf (realSource μ), StieltjesFunction.measure_Ioc]
    rfl
  change (realSource μ (Ioc a b)).toReal = _
  rw [he, ENNReal.toReal_ofReal (sub_nonneg.mpr (sourceCDF_mono μ hab))]

theorem realSource_Ioo (μ : ProbabilityMeasure Segment) (hfloor : potentialFloor μ ≠ ⊥)
    (a b : ℝ) (hab : a  ≤  b) :
    (realSource μ).real (Ioo a b) = sourceCDF μ b-sourceCDF μ a := by
  have he : (Ioo a b : Set ℝ) =ᵐ[realSource μ] Ioc a b := by
    filter_upwards [compl_mem_ae_iff.mpr (realSource_singleton_zero_of_floor_ne_bot μ hfloor b)] with x hx
    have hxb : x ≠ b := hx
    first | apply propext | skip
    exact ⟨fun h => Ioo_subset_Ioc_self h, fun h => ⟨h.1,lt_of_le_of_ne h.2 hxb⟩⟩
  have hm := measure_congr he
  change (realSource μ (Ioo a b)).toReal = _
  rw [hm]
  exact realSource_Ioc μ a b hab

theorem realSource_Icc (μ : ProbabilityMeasure Segment) (hfloor : potentialFloor μ ≠ ⊥)
    (a b : ℝ) (hab : a  ≤  b) :
    (realSource μ).real (Icc a b) = sourceCDF μ b-sourceCDF μ a := by
  have he : (Icc a b : Set ℝ) =ᵐ[realSource μ] Ioc a b := by
    filter_upwards [compl_mem_ae_iff.mpr (realSource_singleton_zero_of_floor_ne_bot μ hfloor a)] with x hx
    have hxa : x ≠ a := hx
    first | apply propext | skip
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hxa),h.2⟩,fun h => Ioc_subset_Icc_self h⟩
  have hm := measure_congr he
  change (realSource μ (Icc a b)).toReal = _
  rw [hm]
  exact realSource_Ioc μ a b hab

theorem sourceInterval_real_eq_CDF (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (a b : ℝ) (hab : a  ≤  b) :
    (μ : Measure Segment).real (sourceInterval a b) = sourceCDF μ b-sourceCDF μ a := by
  have he := realSource_apply μ (Ioo a b) measurableSet_Ioo
  simpa only [sourceInterval, Measure.real, ← he] using realSource_Ioo μ hfloor a b hab

set_option maxHeartbeats 1600000 in

theorem tangent_CDF_slope (μ : ProbabilityMeasure Segment) (x w v : ℝ)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (fun h : ℝ => (sourceCDF μ (x+h*v)-sourceCDF μ x)/h)
      (𝓝[>] 0) (𝓝 (w*v)) := by
  have ha : HasDerivAt (fun h : ℝ => x+h*v) v 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
  have hx' : HasDerivAt (sourceCDF μ) w (x+(0 : ℝ)*v) := by simpa using hx
  have hc := hx'.comp 0 ha
  have ht := hc.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ)  ⊆  ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht))
  simpa only [Function.comp_def, zero_add, zero_mul, mul_zero, add_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht

theorem tangent_interval_mass (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w α β : ℝ) (hαβ : α  ≤  β)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (fun h : ℝ => (μ : Measure Segment).real
      (sourceInterval (x+h*α) (x+h*β))/h) (𝓝[>] 0) (𝓝 (w*(β-α))) := by
  have ht := (tangent_CDF_slope μ x w β hx).sub (tangent_CDF_slope μ x w α hx)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (μ : Measure Segment).real (sourceInterval (x+h*α) (x+h*β))/h =
        (sourceCDF μ (x+h*β)-sourceCDF μ x)/h -
          (sourceCDF μ (x+h*α)-sourceCDF μ x)/h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    rw [sourceInterval_real_eq_CDF μ hfloor _ _ (by nlinarith [hαβ] : x+h*α  ≤  x+h*β)]
    ring
  convert ht.congr' (Filter.EventuallyEq.symm he) using 1
  ring

theorem CDF_derivative_eq_density (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ)
    (hx : HasDerivAt (sourceCDF μ) w x)
    (hd : Tendsto (fun r : ℝ => (realSource μ).real (closedBall x r)/(2*r))
      (𝓝[>] 0) (𝓝 (sourceDensity μ x))) : w = sourceDensity μ x := by
  have ht := (tangent_interval_mass μ hfloor x w (-1) 1 (by norm_num) hx).div_const 2
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (μ : Measure Segment).real (sourceInterval (x+r*(-1)) (x+r*1))/r/2 =
        (realSource μ).real (closedBall x r)/(2*r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [Real.closedBall_eq_Icc, realSource_Icc μ hfloor _ _ (by linarith),
      sourceInterval_real_eq_CDF μ hfloor _ _ (by nlinarith)]
    simp only [mul_neg_one, mul_one, ← sub_eq_add_neg]
    ring
  have ht' := ht.congr' he
  have hw : w*(1-(-1))/2 = w := by ring
  rw [hw] at ht'
  exact tendsto_nhds_unique ht' hd

theorem ae_positive_CDF_derivative_on_minimum (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, x ∉ highPotentialRegion μ →
      HasDerivAt (sourceCDF μ) (sourceDensity μ x) x ∧ 0 < sourceDensity μ x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_positive_density_on_minimum μ,
    ae_restrict_of_ae (sourceCDF_mono μ).ae_differentiableAt,
    ae_restrict_of_ae (ae_sourceDensity_limit μ)] with x hxseg hp hx hd
  intro hnot
  have hfloor : potentialFloor μ ≠ ⊥ := by
    intro hf
    exact hnot (by
      rw [highPotentialRegion_of_floor_bot μ hf]
      exact hxseg)
  have he := CDF_derivative_eq_density μ hfloor x (deriv (sourceCDF μ) x) hx.hasDerivAt hd
  exact ⟨he ▸ hx.hasDerivAt, (hp hnot).2⟩

theorem local_relative_interval_mass (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w α β : ℝ) (hw : 0 < w) (hαβ : α  ≤  β)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (fun h : ℝ => (μ : Measure Segment).real (sourceInterval (x+h*α) (x+h*β)) /
      (μ : Measure Segment).real (sourceInterval (x-h) (x+h)))
      (𝓝[>] 0) (𝓝 ((β-α)/2)) := by
  have hnum := tangent_interval_mass μ hfloor x w α β hαβ hx
  have hden := tangent_interval_mass μ hfloor x w (-1) 1 (by norm_num) hx
  have ht := hnum.div hden (by positivity : w*(1-(-1)) ≠ 0)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ((μ : Measure Segment).real (sourceInterval (x+h*α) (x+h*β))/h) /
        ((μ : Measure Segment).real (sourceInterval (x+h*(-1)) (x+h*1))/h) =
      (μ : Measure Segment).real (sourceInterval (x+h*α) (x+h*β)) /
        (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    simp only [mul_neg_one, mul_one, ← sub_eq_add_neg]
    by_cases hm : (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) = 0
    · simp only [hm, zero_div, div_zero]
    · field_simp [hh.ne']
  convert ht.congr' he using 1
  field_simp <;> ring

theorem eventually_local_mass_and_central_fraction (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) (ρ : ℕ) (hρ : 0 < ρ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) ∧
      (μ : Measure Segment).real (sourceInterval (x-h/4) (x+h/4)) /
        (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) < 1/4+1/(32*(ρ : ℝ)) := by
  have hpos := (tangent_interval_mass μ hfloor x w (-1) 1 (by norm_num) hx).eventually
    (lt_mem_nhds (by nlinarith : (0 : ℝ) < w*(1-(-1))))
  have hsmall := (local_relative_interval_mass μ hfloor x w (-1/4) (1/4) hw (by norm_num) hx).eventually
    (gt_mem_nhds (by
      have hρ' : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
      have hg : 0 < 1 / (32 * (ρ : ℝ)) := by positivity
      norm_num
      linarith : ((1/4 : ℝ)-(-1/4))/2 < 1/4+1/(32*(ρ : ℝ))))
  filter_upwards [self_mem_nhdsWithin,hpos,hsmall] with h hh hp hs
  change 0 < h at hh
  have hmass : 0 < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) := by
    have h := (div_pos_iff.mp hp)
    simp only [mul_neg_one, mul_one, ← sub_eq_add_neg] at h
    exact h.elim (fun h => h.1) (fun h => (not_lt_of_gt hh h.2).elim)
  refine ⟨hmass, ?_⟩
  simpa only [neg_div, mul_neg, mul_one_div, sub_eq_add_neg] using hs

theorem central_node_fraction_tendsto (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun k => V3.empiricalProbability X (rows k)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (x h : ℝ) (hh : 0 < h)
    (hmass : 0 < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)))
    (S : Finset Segment) :
    Tendsto (fun k => ((insideNodes (unassignedNodes X S (rows k)) x (h/4)).card : ℝ) /
      (insideNodes (unassignedNodes X S (rows k)) x h).card) atTop
      (𝓝 ((μ : Measure Segment).real (sourceInterval (x-h/4) (x+h/4)) /
        (μ : Measure Segment).real (sourceInterval (x-h) (x+h)))) := by
  have h1 := insideNodes_fraction_tendsto X rows hrows μ hμ hfloor x (h/4) (by positivity) S
  have h2 := insideNodes_fraction_tendsto X rows hrows μ hμ hfloor x h hh S
  have he (k : ℕ) :
      (((insideNodes (unassignedNodes X S (rows k)) x (h/4)).card : ℝ)/(rows k+1 : ℝ)) /
        (((insideNodes (unassignedNodes X S (rows k)) x h).card : ℝ)/(rows k+1 : ℝ)) =
      ((insideNodes (unassignedNodes X S (rows k)) x (h/4)).card : ℝ) /
        (insideNodes (unassignedNodes X S (rows k)) x h).card := by
    by_cases hzero : ((insideNodes (unassignedNodes X S (rows k)) x h).card : ℝ) = 0
    · simp only [hzero, zero_div, div_zero]
    · field_simp
  exact (h1.div h2 hmass.ne').congr' (Filter.Eventually.of_forall he)

theorem local_excess_fraction_tendsto (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ)/(n+1 : ℝ)) atTop (𝓝 0))
    (rows : ℕ → ℕ) (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun k => V3.empiricalProbability X (rows k)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (x h : ℝ) (hh : 0 < h)
    (hmass : 0 < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)))
    (S : Finset Segment) :
    Tendsto (fun k => ((r (rows k) : ℝ)+S.card) /
      (insideNodes (unassignedNodes X S (rows k)) x h).card) atTop (𝓝 0) := by
  have hnum := (hr.comp hrows).add (deletion_bound_tendsto_zero rows hrows S 1)
  have hden := insideNodes_fraction_tendsto X rows hrows μ hμ hfloor x h hh S
  have ht := hnum.div hden hmass.ne'
  have he (k : ℕ) :
      ((r (rows k) : ℝ)/(rows k+1 : ℝ)+(S.card : ℝ)*1/(rows k+1 : ℝ)) /
        (((insideNodes (unassignedNodes X S (rows k)) x h).card : ℝ)/(rows k+1 : ℝ)) =
      ((r (rows k) : ℝ)+S.card)/(insideNodes (unassignedNodes X S (rows k)) x h).card := by
    by_cases hzero : ((insideNodes (unassignedNodes X S (rows k)) x h).card : ℝ) = 0
    · simp only [hzero, zero_div, div_zero]
    · field_simp <;> ring
  simpa only [zero_add, zero_div] using ht.congr' (Filter.Eventually.of_forall he)

theorem ae_minimum_choose_count_scale (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ)/(n+1 : ℝ)) atTop (𝓝 0))
    (ρ : ℕ) (hρ : 0 < ρ) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1),
      x ∉ canonicalHighRegion X → ∀ ε > (0 : ℝ),
        ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧ -1 < x-h ∧ x+h < 1 ∧
          0 < (canonicalMeasure X : Measure Segment).real (sourceInterval (x-h) (x+h)) ∧
          ∀ S : Finset Segment,
            (∀ᶠ k in atTop,
              0 < (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card ∧
              ((insideNodes (unassignedNodes X S (canonicalRows X k)) x (h/4)).card : ℝ)  ≤ 
                (1/4+1/(16*(ρ : ℝ))) *
                  (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card) ∧
            Tendsto (fun k => ((r (canonicalRows X k) : ℝ)+S.card)/
              (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card)
                atTop (𝓝 0) := by
  let μ := canonicalMeasure X
  have hgood := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self :
    Ioo (-1 : ℝ) 1  ⊆  Icc (-1 : ℝ) 1) (ae_positive_CDF_derivative_on_minimum μ)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hgood] with x hx hgoodx
  intro hnot ε hε
  have hnot' : x ∉ highPotentialRegion μ := hnot
  obtain ⟨hder,hpos⟩ := hgoodx hnot'
  have hf : potentialFloor μ ≠ ⊥ := by
    intro hbot
    apply hnot'
    rw [highPotentialRegion_of_floor_bot μ hbot]
    exact ⟨hx.1.le,hx.2.le⟩
  have hm := eventually_local_mass_and_central_fraction μ hf x (sourceDensity μ x) hpos hder ρ hρ
  let η := min ε (min (x+1) (1-x))
  have hη : 0 < η := lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < η :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  have hpositive : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hmh,hηh⟩ := (Filter.Eventually.and hpositive
    (Filter.Eventually.and hm hsmall)).exists
  obtain ⟨hlocal,hcentral⟩ := hmh
  refine ⟨h,hh, hηh.le.trans (min_le_left _ _), ?_, ?_, hlocal, ?_⟩
  · have hhx := hηh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have hhx := hηh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  intro S
  have hmass := insideNodes_fraction_tendsto X (canonicalRows X) (canonicalRows_tendsto X)
    μ (canonicalMeasure_weak X) hf x h hh S
  have hcounts := central_node_fraction_tendsto X (canonicalRows X) (canonicalRows_tendsto X)
    μ (canonicalMeasure_weak X) hf x h hh hlocal S
  have hmargin : (μ : Measure Segment).real (sourceInterval (x-h/4) (x+h/4)) /
      (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) < 1/4+1/(16*(ρ : ℝ)) := by
    have hρ' : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
    have hgap : (1 : ℝ)/(32*ρ) < 1/(16*ρ) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith
    linarith
  refine ⟨?_, local_excess_fraction_tendsto X r hr (canonicalRows X) (canonicalRows_tendsto X)
    μ (canonicalMeasure_weak X) hf x h hh hlocal S⟩
  filter_upwards [hmass.eventually (lt_mem_nhds hlocal),
    hcounts.eventually (gt_mem_nhds hmargin)] with k hk hc
  have hsR : 0 < ((insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card : ℝ) :=
    (div_pos_iff.mp hk).elim (fun h => h.1) (fun h =>
      (not_lt_of_ge (by positivity : (0 : ℝ)  ≤  canonicalRows X k+1) h.2).elim)
  refine ⟨Nat.cast_pos.mp hsR, ?_⟩
  exact ((div_lt_iff₀ hsR).mp hc).le

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

noncomputable def tangentRealProbability (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    ProbabilityMeasure ℝ := by
  classical
  let I : Set ℝ := Ioo (x-h) (x+h)
  let m : ℝ≥0∞ := realSource μ I
  by_cases hm : m = 0
  · exact ⟨Measure.dirac 0, inferInstance⟩
  · let ν : ProbabilityMeasure ℝ :=
      ⟨m⁻¹ • (realSource μ).restrict I, by
        constructor
        simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hm (measure_ne_top _ _)⟩
    exact ν.map (fun t : ℝ => (t-x)/h)

noncomputable def uniformRealProbability : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1/2 : ℝ) • baseMeasure, by
    constructor
    norm_num [baseMeasure, Segment, Measure.smul_apply, Measure.restrict_apply,
      Real.volume_Icc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem tangentRealProbability_real_apply (μ : ProbabilityMeasure Segment) (x h : ℝ)
    (hm : 0 < (realSource μ).real (Ioo (x-h) (x+h)))
    (E : Set ℝ) (hE : MeasurableSet E) :
    (tangentRealProbability μ x h : Measure ℝ).real E =
      (realSource μ).real ((fun t : ℝ => (t-x)/h) ⁻¹' E ∩ Ioo (x-h) (x+h)) /
        (realSource μ).real (Ioo (x-h) (x+h)) := by
  have hm0 : realSource μ (Ioo (x-h) (x+h)) ≠ 0 := by
    intro he
    simp only [Measure.real, he, ENNReal.toReal_zero] at hm
    exact (lt_irrefl 0 hm)
  have hf : Measurable (fun t : ℝ => (t-x)/h) := by fun_prop
  change ((tangentRealProbability μ x h : Measure ℝ) E).toReal = _
  simp [tangentRealProbability, hm0, ProbabilityMeasure.map, ProbabilityMeasure.toMeasure,
    Measure.smul_apply, smul_eq_mul, Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  first | left | skip
  have hf' : Measurable (fun t : ℝ => (t - x) * h⁻¹) := by fun_prop
  rw [Measure.map_apply hf' hE]
  first
  | rw [Measure.restrict_apply (hf' hE)]
  | (rw [Measure.smul_apply, Measure.restrict_apply (hf' hE), smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, mul_comm])

private theorem affine_interval_inter (x h α β : ℝ) (hh : 0 < h) :
    ((fun t : ℝ => (t-x)/h) ⁻¹' Ioo α β) ∩ Ioo (x-h) (x+h) =
      Ioo (x+h*max (-1) α) (x+h*min 1 β) := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo,
    lt_div_iff₀ hh, div_lt_iff₀ hh]
  constructor
  · rintro ⟨⟨hα,hβ⟩,⟨hl,hr⟩⟩
    constructor
    · by_cases ha : -1  ≤  α
      · rw [max_eq_right ha]
        nlinarith
      · rw [max_eq_left (le_of_not_ge ha)]
        nlinarith
    · by_cases hb : β  ≤  1
      · rw [min_eq_right hb]
        nlinarith
      · rw [min_eq_left (le_of_not_ge hb)]
        nlinarith
  · rintro ⟨hl,hr⟩
    have hα := mul_le_mul_of_nonneg_left (le_max_right (-1 : ℝ) α) hh.le
    have hminus := mul_le_mul_of_nonneg_left (le_max_left (-1 : ℝ) α) hh.le
    have hβ := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) β) hh.le
    have hone := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) β) hh.le
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩

theorem uniformRealProbability_Ioo (α β : ℝ) :
    (uniformRealProbability : Measure ℝ).real (Ioo α β) =
      max (min 1 β-max (-1) α) 0 / 2 := by
  have he : (Ioo α β ∩ Segment : Set ℝ) =ᵐ[volume]
      Ioo (max (-1) α) (min 1 β) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht0 ht1
    have ht0' : t ≠ -1 := ht0
    have ht1' : t ≠ 1 := ht1
    first | apply propext | skip
    change ((α < t ∧ t < β) ∧ (-1  ≤  t ∧ t  ≤  1)) ↔
      (max (-1) α < t ∧ t < min 1 β)
    simp only [max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨hα,hβ⟩,⟨h0,h1⟩⟩
      exact ⟨⟨lt_of_le_of_ne h0 ht0'.symm,hα⟩,⟨lt_of_le_of_ne h1 ht1',hβ⟩⟩
    · rintro ⟨⟨h0,hα⟩,⟨h1,hβ⟩⟩
      exact ⟨⟨hα,hβ⟩,⟨h0.le,h1.le⟩⟩
  have hv := measure_congr he
  simp only [uniformRealProbability, ProbabilityMeasure.coe_mk, Measure.real,
    Measure.smul_apply, baseMeasure, Measure.restrict_apply measurableSet_Ioo,
    smul_eq_mul, ENNReal.toReal_mul]
  rw [hv, Real.volume_Ioo]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ)  ≤  1 / 2),
    ENNReal.toReal_ofReal']
  ring

theorem tangentRealProbability_Ioo_tendsto (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) (α β : ℝ) :
    Tendsto (fun h : ℝ => (tangentRealProbability μ x h : Measure ℝ).real (Ioo α β))
      (𝓝[>] 0) (𝓝 ((uniformRealProbability : Measure ℝ).real (Ioo α β))) := by
  let a := max (-1 : ℝ) α
  let b := min (1 : ℝ) β
  have hmass : ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 < (realSource μ).real (Ioo (x-h) (x+h)) := by
    have hh := (eventually_local_mass_and_central_fraction μ hfloor x w hw hx 1 (by norm_num)).mono
      (fun _ h => h.1)
    filter_upwards [hh] with h hpos
    simpa only [Measure.real, realSource_apply μ _ measurableSet_Ioo, sourceInterval] using hpos
  by_cases hab : a  ≤  b
  · have ht := local_relative_interval_mass μ hfloor x w a b hw hab hx
    have he : ∀ᶠ h : ℝ in 𝓝[>] 0,
        (μ : Measure Segment).real (sourceInterval (x+h*a) (x+h*b)) /
          (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) =
        (tangentRealProbability μ x h : Measure ℝ).real (Ioo α β) := by
      filter_upwards [self_mem_nhdsWithin,hmass] with h hh hm
      change 0 < h at hh
      rw [tangentRealProbability_real_apply μ x h hm _ measurableSet_Ioo,
        affine_interval_inter x h α β hh]
      simp only [a,b,Measure.real,realSource_apply μ _ measurableSet_Ioo,sourceInterval]
    rw [uniformRealProbability_Ioo, max_eq_left (sub_nonneg.mpr hab)]
    exact ht.congr' he
  · have hba : b  ≤  a := le_of_lt (lt_of_not_ge hab)
    have he : ∀ᶠ h : ℝ in 𝓝[>] 0,
        (tangentRealProbability μ x h : Measure ℝ).real (Ioo α β) = 0 := by
      filter_upwards [self_mem_nhdsWithin,hmass] with h hh hm
      change 0 < h at hh
      rw [tangentRealProbability_real_apply μ x h hm _ measurableSet_Ioo,
        affine_interval_inter x h α β hh]
      have horder : x+h*b  ≤  x+h*a := by nlinarith
      rw [Set.Ioo_eq_empty_of_le horder]
      simp
    have hlim : (uniformRealProbability : Measure ℝ).real (Ioo α β) = 0 := by
      rw [uniformRealProbability_Ioo, max_eq_right (sub_nonpos.mpr hba)]
      simp
    rw [hlim]
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he)

theorem tangentRealProbability_tendsto (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (tangentRealProbability μ x) (𝓝[>] 0) (𝓝 uniformRealProbability) := by
  let S : Set (Set ℝ) := {E | ∃ a b : ℝ, E = Ioo a b}
  have hpi : IsPiSystem S := by
    rintro E ⟨a,b,rfl⟩ F ⟨c,d,rfl⟩ _
    exact ⟨max a c,min b d,Set.Ioo_inter_Ioo⟩
  apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro E ⟨a,b,rfl⟩
    exact measurableSet_Ioo
  · intro U hU z hz
    obtain ⟨a,b,hzab,habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hz)
    exact ⟨Ioo a b,⟨a,b,rfl⟩,Ioo_mem_nhds hzab.1 hzab.2,habU⟩
  · rintro E ⟨a,b,rfl⟩
    apply NNReal.tendsto_coe.mp
    simpa using
      tangentRealProbability_Ioo_tendsto μ hfloor x w hw hx a b

noncomputable def clampSegment (t : ℝ) : Segment :=
  Set.projIcc (-1 : ℝ) 1 (by norm_num) t

theorem continuous_clampSegment : Continuous clampSegment := by
  unfold clampSegment
  exact continuous_projIcc

noncomputable def tangentProbability (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    ProbabilityMeasure Segment :=
  (tangentRealProbability μ x h).map clampSegment

noncomputable def uniformSegmentProbability : ProbabilityMeasure Segment :=
  uniformRealProbability.map clampSegment

theorem tangentProbability_tendsto (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (tangentProbability μ x) (𝓝[>] 0) (𝓝 uniformSegmentProbability) := by
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (tangentRealProbability μ x) uniformRealProbability
    (tangentRealProbability_tendsto μ hfloor x w hw hx) continuous_clampSegment

theorem tangent_potential_L1 (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (fun h : ℝ => ∫ u,
      |potential (tangentProbability μ x h) u-potential uniformSegmentProbability u| ∂baseMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  apply Filter.tendsto_of_seq_tendsto
  intro hs hhs
  exact weak_convergence_potential_L1 (fun n => tangentProbability μ x (hs n))
    uniformSegmentProbability ((tangentProbability_tendsto μ hfloor x w hw hx).comp hhs)

theorem ae_minimum_tangent_potential_L1 (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, x ∉ highPotentialRegion μ →
      Tendsto (fun h : ℝ => ∫ u,
        |potential (tangentProbability μ x h) u-potential uniformSegmentProbability u| ∂baseMeasure)
        (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_positive_CDF_derivative_on_minimum μ]
    with x hx hgood
  intro hnot
  obtain ⟨hder,hpos⟩ := hgood hnot
  have hf : potentialFloor μ ≠ ⊥ := by
    intro hbot
    apply hnot
    rw [highPotentialRegion_of_floor_bot μ hbot]
    exact hx
  exact tangent_potential_L1 μ hf x (sourceDensity μ x) hpos hder

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

theorem uniformSegment_val_singleton (a : ℝ) :
    (uniformSegmentProbability : Measure Segment) {t | (t : ℝ)=a} = 0 := by
  have hE : MeasurableSet {t : Segment | (t : ℝ)=a} :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  rw [uniformSegmentProbability,ProbabilityMeasure.map_apply' _
    continuous_clampSegment.measurable.aemeasurable hE]
  change (ENNReal.ofReal (1/2 : ℝ) • baseMeasure)
    (clampSegment ⁻¹' {t : Segment | (t : ℝ)=a}) = 0
  rw [Measure.smul_apply,baseMeasure,Measure.restrict_apply
    (continuous_clampSegment.measurable hE)]
  have hsub : (clampSegment ⁻¹' {t : Segment | (t : ℝ)=a}) ∩ Segment  ⊆  {a} := by
    intro t ht
    have hc : (clampSegment t : ℝ)=t := by
      simp only [clampSegment,Set.projIcc_of_mem _ ht.2,Subtype.coe_mk]
    have hv : (clampSegment t : ℝ)=a := ht.1
    exact hc.symm.trans hv
  rw [measure_mono_null hsub (measure_singleton a)]
  simp

theorem uniformSegment_interval_null_frontier (a b : ℝ) (hab : a < b) :
    (uniformSegmentProbability : Measure Segment) (frontier (sourceInterval a b)) = 0 := by
  have hsub : frontier (sourceInterval a b)  ⊆ 
      {t : Segment | (t : ℝ)=a} ∪ {t : Segment | (t : ℝ)=b} := by
    intro t ht
    have hf := continuous_subtype_val.frontier_preimage_subset (Ioo a b) ht
    have hf' : (t : ℝ) ∈ Icc a b ∧ (t : ℝ) ∉ Ioo a b := by
      simpa only [frontier,closure_Ioo hab.ne,interior_Ioo,mem_preimage,Set.mem_sdiff] using hf
    by_cases hta : (t : ℝ)=a
    · exact Or.inl hta
    · right
      exact le_antisymm hf'.1.2 (not_lt.mp (fun htlt =>
        hf'.2 ⟨lt_of_le_of_ne hf'.1.1 (Ne.symm hta),htlt⟩))
  exact measure_mono_null hsub (measure_union_null
    (uniformSegment_val_singleton a) (uniformSegment_val_singleton b))

noncomputable def localMass (μ : ProbabilityMeasure Segment) (x h : ℝ) : ℝ :=
  (μ : Measure Segment).real (sourceInterval (x-h) (x+h))

@[simp] theorem localMass_realSource (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    (realSource μ).real (Ioo (x-h) (x+h)) = localMass μ x h := by
  simp only [localMass, Measure.real, realSource_apply μ _ measurableSet_Ioo, sourceInterval]

theorem integral_realSource_restrict (μ : ProbabilityMeasure Segment)
    (a b : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ t in Ioo a b, f t ∂realSource μ) =
      ∫ t in sourceInterval a b, f (t : ℝ) ∂(μ : Measure Segment) := by
  rw [← integral_indicator measurableSet_Ioo]
  change (∫ t, (Ioo a b).indicator f t ∂(Measure.map Subtype.val (μ : Measure Segment))) = _
  rw [integral_map_of_stronglyMeasurable measurable_subtype_coe
    (hf.indicator measurableSet_Ioo).stronglyMeasurable]
  have he : (fun t : Segment => (Ioo a b).indicator f (t : ℝ)) =
      (sourceInterval a b).indicator (fun t : Segment => f (t : ℝ)) := by
    funext t
    by_cases ht : (t : ℝ) ∈ Ioo a b <;> simp [sourceInterval,ht]
  rw [he,integral_indicator (measurableSet_sourceInterval a b)]

theorem integral_tangentProbability (μ : ProbabilityMeasure Segment) (x h : ℝ)
    (hm : 0 < localMass μ x h) (f : Segment → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂(tangentProbability μ x h : Measure Segment)) =
      (∫ t in sourceInterval (x-h) (x+h),
        f (clampSegment (((t : ℝ)-x)/h)) ∂(μ : Measure Segment)) / localMass μ x h := by
  have hmR : 0 < (realSource μ).real (Ioo (x-h) (x+h)) := by simpa using hm
  have hm0 : realSource μ (Ioo (x-h) (x+h)) ≠ 0 := by
    intro he
    simp only [Measure.real,he,ENNReal.toReal_zero] at hmR
    exact (lt_irrefl 0 hmR)
  rw [tangentProbability,ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable continuous_clampSegment.measurable hf.stronglyMeasurable]
  have htangent : (tangentRealProbability μ x h : Measure ℝ) =
      Measure.map (fun t : ℝ => (t-x)/h)
        ((realSource μ (Ioo (x-h) (x+h)))⁻¹ •
          (realSource μ).restrict (Ioo (x-h) (x+h))) := by
    simp [tangentRealProbability, hm0, ProbabilityMeasure.map, ProbabilityMeasure.toMeasure]
  rw [htangent]
  rw [integral_map_of_stronglyMeasurable (f := fun t => f (clampSegment t))
    (by fun_prop) (by exact (hf.comp continuous_clampSegment.measurable).stronglyMeasurable),
    integral_smul_measure]
  simp only [ENNReal.toReal_inv,smul_eq_mul]
  rw [integral_realSource_restrict μ (x-h) (x+h)
    (fun t => f (clampSegment ((t-x)/h)))
    (by exact hf.comp (continuous_clampSegment.measurable.comp (by fun_prop)))]
  change ((realSource μ).real (Ioo (x-h) (x+h)))⁻¹ * _ = _
  rw [localMass_realSource]
  ring

theorem clamp_rescale_coe (x h : ℝ) (hh : 0 < h) (t : Segment)
    (ht : t ∈ sourceInterval (x-h) (x+h)) :
    (clampSegment (((t : ℝ)-x)/h) : ℝ) = ((t : ℝ)-x)/h := by
  have ht' : x-h < (t : ℝ) ∧ (t : ℝ) < x+h := ht
  have hr : ((t : ℝ)-x)/h ∈ Segment := by
    constructor
    · rw [le_div_iff₀ hh]; linarith [ht'.1]
    · rw [div_le_iff₀ hh]; linarith [ht'.2]
  simp only [clampSegment,Set.projIcc_of_mem _ hr,Subtype.coe_mk]

theorem ae_source_ne (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (z : ℝ) :
    ∀ᵐ t : Segment ∂(μ : Measure Segment), z ≠ (t : ℝ) := by
  have hn : (μ : Measure Segment) {t : Segment | z = (t : ℝ)} = 0 := by
    have he : {t : Segment | z = (t : ℝ)} = Subtype.val ⁻¹' ({z} : Set ℝ) := by
      ext t; simp [eq_comm]
    rw [he,← realSource_apply μ _ (measurableSet_singleton z)]
    exact realSource_singleton_zero_of_floor_ne_bot μ hfloor z
  simpa only [ae_iff, not_not] using hn

theorem logProfile_affine (x h u t : ℝ) (hh : 0 < h) (hne : x+h*u ≠ t) :
    logProfile (x+h*u-t) = Real.log h + logProfile (u-(t-x)/h) := by
  have hd : u-(t-x)/h ≠ 0 := by
    intro he
    have hu : u=(t-x)/h := sub_eq_zero.mp he
    have := (eq_div_iff hh.ne').mp hu
    apply hne; nlinarith
  have he : x+h*u-t = h*(u-(t-x)/h) := by field_simp [hh.ne']; ring
  rw [he,logProfile,abs_mul,Real.log_mul (abs_pos.mpr hh.ne').ne'
    (abs_pos.mpr hd).ne',abs_of_pos hh]
  rfl

theorem local_log_integral (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x h u : ℝ) (hh : 0 < h)
    (hm : 0 < localMass μ x h)
    (hi : Integrable (fun t : Segment => logProfile (x+h*u-(t : ℝ)))
      (μ : Measure Segment)) :
    (∫ t in sourceInterval (x-h) (x+h), logProfile (x+h*u-(t : ℝ))
      ∂(μ : Measure Segment)) =
      localMass μ x h * (Real.log h + potential (tangentProbability μ x h) u) := by
  let I := sourceInterval (x-h) (x+h)
  let f : Segment → ℝ := fun t => logProfile (u-(clampSegment (((t : ℝ)-x)/h) : ℝ))
  have he : f =ᵐ[(μ : Measure Segment).restrict I]
      (fun t => logProfile (x+h*u-(t : ℝ))-Real.log h) := by
    filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (x-h) (x+h)),
      ae_restrict_of_ae (ae_source_ne μ hfloor (x+h*u))] with t ht hne
    dsimp only [f]
    rw [clamp_rescale_coe x h hh t ht]
    have hl := logProfile_affine x h u t hh hne
    linarith
  have hf : Integrable f ((μ : Measure Segment).restrict I) :=
    ((hi.restrict (s := I)).sub (integrable_const _)).congr he.symm
  have hnorm := integral_tangentProbability μ x h hm
    (fun t : Segment => logProfile (u-(t : ℝ))) (by unfold logProfile; fun_prop)
  change potential (tangentProbability μ x h) u = (∫ t in I,f t ∂(μ : Measure Segment)) /
    localMass μ x h at hnorm
  rw [integral_congr_ae he,integral_sub (hi.restrict (s := I)) (integrable_const _)] at hnorm
  simp only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hnorm
  change potential (tangentProbability μ x h) u =
    ((∫ t in I,logProfile (x+h*u-(t : ℝ)) ∂(μ : Measure Segment))-
      localMass μ x h*Real.log h)/localMass μ x h at hnorm
  have hmneq := hm.ne'
  have heq := (eq_div_iff hmneq).mp hnorm
  dsimp only [I] at heq
  nlinarith

theorem inner_outer_potential_identity (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x h u : ℝ)
    (hh : 0 < h) (hu : |u| < 1) (hm : 0 < localMass μ x h)
    (hi0 : Integrable (fun t : Segment => logProfile (x-(t : ℝ))) (μ : Measure Segment))
    (hiu : Integrable (fun t : Segment => logProfile (x+h*u-(t : ℝ))) (μ : Measure Segment)) :
    potential μ (x+h*u)-potential μ x = localMass μ x h *
      (potential (tangentProbability μ x h) u -
        potential (tangentProbability μ x h) 0-limitFieldJet μ 0 x h u) := by
  let I := sourceInterval (x-h) (x+h)
  have hI : MeasurableSet I := measurableSet_sourceInterval _ _
  have h0 := local_log_integral μ hfloor x h 0 hh hm (by simpa using hi0)
  have hu' := local_log_integral μ hfloor x h u hh hm hiu
  have hs0 := integral_add_compl hI hi0
  have hsu := integral_add_compl hI hiu
  have hf : localMass μ x h*limitFieldJet μ 0 x h u =
      -(∫ t in Iᶜ,logProfile (x+h*u-(t : ℝ)) ∂(μ : Measure Segment))+
        ∫ t in Iᶜ,logProfile (x-(t : ℝ)) ∂(μ : Measure Segment) := by
    unfold limitFieldJet
    have hc (v : ℝ) : localMass μ x h * (v / localMass μ x h) = v := by
      field_simp [hm.ne']
    change localMass μ x h *
      ((∫ t in Iᶜ, rawFieldJet 0 x h u (t : ℝ) ∂(μ : Measure Segment)) /
        localMass μ x h) = _
    rw [hc]
    have hraw : (fun t : Segment => rawFieldJet 0 x h u (t : ℝ)) =
        (fun t : Segment => -(logProfile (x+h*u-(t : ℝ))-logProfile (x-(t : ℝ)))) := by
      funext t
      simp only [rawFieldJet,Fin.isValue,ite_true,logProfile,Real.log_abs]
    rw [hraw]
    change (∫ t in Iᶜ,-(logProfile (x+h*u-(t : ℝ))-logProfile (x-(t : ℝ)))
      ∂(μ : Measure Segment)) = _
    rw [integral_neg,integral_sub (hiu.restrict (s := Iᶜ)) (hi0.restrict (s := Iᶜ))]
    ring
  simp only [mul_zero,add_zero] at h0
  unfold potential
  change _ = localMass μ x h *
    ((∫ t,logProfile (u-(t : ℝ)) ∂(tangentProbability μ x h : Measure Segment))-
      (∫ t,logProfile (0-(t : ℝ)) ∂(tangentProbability μ x h : Measure Segment))-
      limitFieldJet μ 0 x h u)
  dsimp only [I] at hs0 hsu hf
  unfold potential at h0 hu'
  nlinarith

theorem ae_affine {P : ℝ → Prop} (hP : ∀ᵐ z ∂volume,P z)
    (x h : ℝ) (hh : h ≠ 0) : ∀ᵐ u ∂volume,P (x+h*u) := by
  have hadd := (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving
  have hmul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hh
  simpa only [smul_eq_mul,Function.comp_apply] using (hadd.comp hmul).ae hP

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem exterior_point_gap {a h u : ℝ} {t : Segment}
    (hh : 0 < h) (hu : |u| < 1) (ht : t ∉ sourceInterval (a-h) (a+h)) :
    h*(1-|u|)  ≤  |a+h*u-(t : ℝ)| := by
  have hside : (t : ℝ)  ≤  a-h ∨ a+h  ≤  (t : ℝ) := by
    by_cases hl : (t : ℝ)  ≤  a-h
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt (fun hr => ht ⟨lt_of_not_ge hl,hr⟩))
  rcases hside with hl | hr
  · have hm := mul_le_mul_of_nonneg_left (neg_le_abs u) hh.le
    exact (by nlinarith : h*(1-|u|)  ≤  a+h*u-(t : ℝ)).trans (le_abs_self _)
  · have hm := mul_le_mul_of_nonneg_left (le_abs_self u) hh.le
    exact (by nlinarith : h*(1-|u|)  ≤  -(a+h*u-(t : ℝ))).trans (neg_le_abs _)

theorem exterior_point_nonzero {a h u : ℝ} {t : Segment}
    (hh : 0 < h) (hu : |u| < 1) (ht : t ∉ sourceInterval (a-h) (a+h)) :
    a+h*u-(t : ℝ) ≠ 0 :=
  abs_pos.mp ((mul_pos hh (sub_pos.mpr hu)).trans_le (exterior_point_gap hh hu ht))

theorem rawFieldJet_hasDeriv_zero (a h u : ℝ) (t : Segment)
    (hh : 0 < h) (hu : |u| < 1) (ht : t ∉ sourceInterval (a-h) (a+h)) :
    HasDerivAt (fun v => rawFieldJet 0 a h v (t : ℝ))
      (rawFieldJet 1 a h u (t : ℝ)) u := by
  have hn := exterior_point_nonzero hh hu ht
  have hd := (((hasDerivAt_id u).const_mul h).const_add a).sub_const (t : ℝ)
  convert! ((hd.log hn).sub_const (Real.log (a-(t : ℝ)))).neg using 1 <;>
    simp [rawFieldJet, neg_div]

theorem rawFieldJet_hasDeriv_one (a h u : ℝ) (t : Segment)
    (hh : 0 < h) (hu : |u| < 1) (ht : t ∉ sourceInterval (a-h) (a+h)) :
    HasDerivAt (fun v => rawFieldJet 1 a h v (t : ℝ))
      (rawFieldJet 2 a h u (t : ℝ)) u := by
  have hn := exterior_point_nonzero hh hu ht
  convert! (hasDerivAt_const u (-h)).div
    ((((hasDerivAt_id u).const_mul h).const_add a).sub_const (t : ℝ)) hn using 1 <;>
    simp [rawFieldJet, pow_two]

theorem rawFieldJet_continuousAt (j : Fin 3) (a h u : ℝ) (t : Segment)
    (hh : 0 < h) (hu : |u| < 1) (ht : t ∉ sourceInterval (a-h) (a+h)) :
    ContinuousAt (fun v => rawFieldJet j a h v (t : ℝ)) u := by
  have hn := exterior_point_nonzero hh hu ht
  fin_cases j <;> simp [rawFieldJet]
  all_goals fun_prop (disch := first | exact hn | exact pow_ne_zero 2 hn)

theorem rawFieldJet_integrable_exterior (μ : ProbabilityMeasure Segment) (j : Fin 3)
    (a h u : ℝ) (hh : 0 < h) (hu : |u| < 1) :
    IntegrableOn (fun t : Segment => rawFieldJet j a h u (t : ℝ))
      (sourceInterval (a-h) (a+h))ᶜ (μ : Measure Segment) := by
  let b : ℝ := (1+|u|)/2
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hub : |u|  ≤  b := by dsimp [b]; linarith
  have hx : u/b ∈ Segment := by
    constructor
    · exact (le_div_iff₀ hb0).mpr (by nlinarith [neg_le_abs u])
    · exact (div_le_one hb0).mpr ((le_abs_self u).trans hub)
  let x : Segment := ⟨u/b,hx⟩
  have hbx : b*(x : ℝ)=u := by dsimp [x]; field_simp
  have hc : Continuous (fun t : Segment => clippedFieldJet j a h b (x,t)) :=
    (continuous_clippedFieldJet j a h b hh hb1).comp (continuous_const.prodMk continuous_id)
  have hi := (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (μ : Measure Segment))).integrableOn (s := (sourceInterval (a-h) (a+h))ᶜ)
  apply hi.congr
  filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (a-h) (a+h)).compl] with t ht
  simpa only [hbx] using clippedFieldJet_eq_exterior j a h b x t hh hb0.le hb1 ht

theorem rawFieldJet_local_uniform_bound (j : Fin 3) (a h b : ℝ)
    (hh : 0 < h) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ M : ℝ, 0  ≤  M ∧ ∀ u, |u|  ≤  b → ∀ t : Segment,
      t ∉ sourceInterval (a-h) (a+h) → |rawFieldJet j a h u (t : ℝ)|  ≤  M := by
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Segment × Segment))).exists_bound_of_continuousOn
    (continuous_clippedFieldJet j a h b hh hb1).continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro u hu t ht
  have hx : u/b ∈ Segment := by
    constructor
    · exact (le_div_iff₀ hb0).mpr (by nlinarith [neg_le_abs u])
    · exact (div_le_one hb0).mpr ((le_abs_self u).trans hu)
  let x : Segment := ⟨u/b,hx⟩
  have hbx : b*(x : ℝ)=u := by dsimp [x]; field_simp
  have he := clippedFieldJet_eq_exterior j a h b x t hh hb0.le hb1 ht
  rw [hbx] at he
  rw [← he]
  have hbound : |clippedFieldJet j a h b (x,t)|  ≤  C := by
    simpa only [Real.norm_eq_abs] using hC (x,t) (Set.mem_univ _)
  exact hbound.trans (le_max_right _ _)

theorem continuousAt_limitFieldJet (μ : ProbabilityMeasure Segment) (j : Fin 3)
    (a h u : ℝ) (hh : 0 < h) (hu : |u| < 1) :
    ContinuousAt (limitFieldJet μ j a h) u := by
  let b : ℝ := (1+|u|)/2
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hub : |u| < b := by dsimp [b]; linarith
  have hn : Ioo (-b) b ∈ 𝓝 u := Ioo_mem_nhds (by linarith [neg_le_abs u])
    ((le_abs_self u).trans_lt hub)
  obtain ⟨M,hM0,hM⟩ := rawFieldJet_local_uniform_bound j a h b hh hb0 hb1
  have hc : ContinuousAt (fun v => ∫ t in (sourceInterval (a-h) (a+h))ᶜ,
      rawFieldJet j a h v (t : ℝ) ∂(μ : Measure Segment)) u := by
    apply continuousAt_of_dominated
      (bound := fun _ : Segment => M)
    · filter_upwards with v
      apply Measurable.aestronglyMeasurable
      fin_cases j <;> simp [rawFieldJet] <;> fun_prop
    · filter_upwards [hn] with v hv
      filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (a-h) (a+h)).compl] with t ht
      simpa only [Real.norm_eq_abs] using hM v (abs_le.mpr ⟨hv.1.le,hv.2.le⟩) t ht
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (a-h) (a+h)).compl] with t ht
      exact rawFieldJet_continuousAt j a h u t hh hu ht
  exact hc.div_const _

private theorem hasDerivAt_integral_field_step (μ : ProbabilityMeasure Segment)
    (i j : Fin 3) (a h u : ℝ) (hh : 0 < h) (hu : |u| < 1)
    (hstep : ∀ v, |v| < 1 → ∀ t : Segment, t ∉ sourceInterval (a-h) (a+h) →
      HasDerivAt (fun z => rawFieldJet i a h z (t : ℝ)) (rawFieldJet j a h v (t : ℝ)) v) :
    HasDerivAt (limitFieldJet μ i a h) (limitFieldJet μ j a h u) u := by
  let b : ℝ := (1+|u|)/2
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hub : |u| < b := by dsimp [b]; linarith
  have hn : Ioo (-b) b ∈ 𝓝 u := Ioo_mem_nhds (by linarith [neg_le_abs u])
    ((le_abs_self u).trans_lt hub)
  obtain ⟨M,hM0,hM⟩ := rawFieldJet_local_uniform_bound j a h b hh hb0 hb1
  have hd : HasDerivAt
      (fun v => ∫ t in (sourceInterval (a-h) (a+h))ᶜ, rawFieldJet i a h v (t : ℝ) ∂(μ : Measure Segment))
      (∫ t in (sourceInterval (a-h) (a+h))ᶜ, rawFieldJet j a h u (t : ℝ) ∂(μ : Measure Segment)) u := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (μ : Measure Segment).restrict (sourceInterval (a-h) (a+h))ᶜ)
      (F := fun v (t : Segment) => rawFieldJet i a h v (t : ℝ))
      (F' := fun v (t : Segment) => rawFieldJet j a h v (t : ℝ))
      (bound := fun _ : Segment => M) hn ?_
      (rawFieldJet_integrable_exterior μ i a h u hh hu)
      (rawFieldJet_integrable_exterior μ j a h u hh hu).aestronglyMeasurable ?_
      (integrable_const _) ?_).2
    · filter_upwards [hn] with v hv
      exact (rawFieldJet_integrable_exterior μ i a h v hh
        ((abs_lt.mpr hv).trans hb1)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (a-h) (a+h)).compl] with t ht
      intro v hv
      simpa only [Real.norm_eq_abs] using hM v (abs_le.mpr ⟨hv.1.le,hv.2.le⟩) t ht
    · filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (a-h) (a+h)).compl] with t ht
      intro v hv
      exact hstep v ((abs_lt.mpr hv).trans hb1) t ht
  exact hd.div_const _

theorem hasDerivAt_limitField (μ : ProbabilityMeasure Segment) (a h u : ℝ)
    (hh : 0 < h) (hu : |u| < 1) :
    HasDerivAt (limitFieldJet μ 0 a h) (limitFieldJet μ 1 a h u) u :=
  hasDerivAt_integral_field_step μ 0 1 a h u hh hu
    (fun v hv t ht => rawFieldJet_hasDeriv_zero a h v t hh hv ht)

theorem hasDerivAt_limitFieldFirst (μ : ProbabilityMeasure Segment) (a h u : ℝ)
    (hh : 0 < h) (hu : |u| < 1) :
    HasDerivAt (limitFieldJet μ 1 a h) (limitFieldJet μ 2 a h u) u :=
  hasDerivAt_integral_field_step μ 1 2 a h u hh hu
    (fun v hv t ht => rawFieldJet_hasDeriv_one a h v t hh hv ht)

end Erdos1152.V4
end

section
open Real Set intervalIntegral

namespace Erdos1152

noncomputable def extrnalField (x : ℝ) : ℝ :=
  ((1 + x) * log (1 + x) + (1 - x) * log (1 - x)) / 2

@[simp] theorem extrnalField_zero : extrnalField 0 = 0 := by simp [extrnalField]

theorem extrnalField_derivative {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt extrnalField (artanh x) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have h1 := (Real.hasDerivAt_mul_log hp.ne').comp x ((hasDerivAt_id x).const_add 1)
  have h2 := (Real.hasDerivAt_mul_log hm.ne').comp x ((hasDerivAt_id x).const_sub 1)
  convert! (h1.add h2).div_const 2 using 1
  rw [Real.artanh_eq_half_log ⟨hx.1.le,hx.2.le⟩, Real.log_div hp.ne' hm.ne']
  ring

theorem artanh_derivative {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd := ((((hasDerivAt_id x).const_add 1).log hp.ne').sub
    (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2
  have hval : (1 / (1 + x) - -1 / (1 - x)) / 2 = 1 / (1 - x ^ 2) := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
    field_simp
    ring
  simp only [id_eq, Pi.sub_apply] at hd
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [Real.artanh_eq_half_log ⟨hy.1.le,hy.2.le⟩,
    Real.log_div (by linarith [hy.1]) (by linarith [hy.2])]
  ring

noncomputable def uniformPotential (x : ℝ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, log |x - u|) / 2

theorem uniformPotential_eq (x : ℝ) : uniformPotential x = extrnalField x - 1 := by
  simp only [uniformPotential, Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_left Real.log x, integral_log]
  have he : log (x - 1) = log (1 - x) := by rw [← log_neg_eq_log (x - 1)]; congr 1; ring
  rw [he]
  dsimp [extrnalField]
  rw [sub_neg_eq_add, add_comm x 1]
  ring

theorem sqrt_one_sub_div_sq {p q : ℝ} (hq : 0 < q) (hpq : p ^ 2  ≤  q ^ 2) :
    sqrt (1 - (p / q) ^ 2) = sqrt (q ^ 2 - p ^ 2) / q := by
  rw [show 1 - (p / q) ^ 2 = (q ^ 2 - p ^ 2) / q ^ 2 by field_simp,
    Real.sqrt_div (sub_nonneg.mpr hpq), Real.sqrt_sq hq.le]

end Erdos1152
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

noncomputable def affineSlope (μ : ProbabilityMeasure Segment) (x h : ℝ) : ℝ :=
  limitFieldJet μ 1 x h 0

noncomputable def affineRemainder (μ : ProbabilityMeasure Segment) (x h u : ℝ) : ℝ :=
  limitFieldJet μ 0 x h u-extrnalField u-affineSlope μ x h*u

@[simp] theorem limitField_zero (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    limitFieldJet μ 0 x h 0 = 0 := by
  simp [limitFieldJet,rawFieldJet]

@[simp] theorem affineRemainder_zero (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    affineRemainder μ x h 0=0 := by
  simp [affineRemainder]

theorem field_affine_error (μ : ProbabilityMeasure Segment) (x h b δ : ℝ)
    (hh : 0 < h) (hb0 : 0  ≤  b) (hb1 : b < 1) (hδ : 0  ≤  δ)
    (hsecond : ∀ u,|u|  ≤  b → |limitFieldJet μ 2 x h u-1/(1-u^2)|  ≤  δ) :
    (∀ u,|u|  ≤  b →
      |limitFieldJet μ 1 x h u-Real.artanh u-affineSlope μ x h|  ≤  δ*b) ∧
    (∀ u,|u|  ≤  b → |affineRemainder μ x h u|  ≤  δ*b^2) := by
  let I : Set ℝ := Icc (-b) b
  have hz : (0 : ℝ) ∈ I := ⟨by linarith, hb0⟩
  have hin (u : ℝ) (hu : u ∈ I) : |u| < 1 := (abs_le.mpr hu).trans_lt hb1
  let D : ℝ → ℝ := fun u => limitFieldJet μ 1 x h u-Real.artanh u
  have hD (u : ℝ) (hu : u ∈ I) :
      HasDerivAt D (limitFieldJet μ 2 x h u-1/(1-u^2)) u :=
    (hasDerivAt_limitFieldFirst μ x h u hh (hin u hu)).sub
      (artanh_derivative (abs_lt.mp (hin u hu)))
  have hfirst (u : ℝ) (hu : |u|  ≤  b) :
      |limitFieldJet μ 1 x h u-Real.artanh u-affineSlope μ x h|  ≤  δ*b := by
    have hM := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hD v hv).hasDerivWithinAt)
      (fun v hv => by simpa only [Real.norm_eq_abs] using hsecond v (abs_le.mpr hv)) hz (abs_le.mp hu)
    have hzero : D 0=affineSlope μ x h := by simp [D,affineSlope]
    rw [hzero] at hM
    simp only [Real.norm_eq_abs,sub_zero] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left hu hδ)
  refine ⟨hfirst,?_⟩
  intro u hu
  have hE (v : ℝ) (hv : v ∈ I) :
      HasDerivAt (affineRemainder μ x h)
        (limitFieldJet μ 1 x h v-Real.artanh v-affineSlope μ x h) v := by
    exact ((hasDerivAt_limitField μ x h v hh (hin v hv)).sub
      (extrnalField_derivative (abs_lt.mp (hin v hv)))).sub
      (hasDerivAt_const_mul (affineSlope μ x h))
  have hM := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hE v hv).hasDerivWithinAt)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hfirst v (abs_le.mpr hv)) hz (abs_le.mp hu)
  simp only [affineRemainder_zero,sub_zero,Real.norm_eq_abs] at hM
  have ht := mul_le_mul_of_nonneg_left hu (mul_nonneg hδ hb0)
  nlinarith

theorem slope_bound_two_samples (β u v eu ev du dv δ τ d : ℝ)
    (hd : 0 < d) (hsep : d  ≤  v-u) (hδ : 0  ≤  δ) (hτ : 0  ≤  τ)
    (heu : |eu|  ≤  δ) (hev : |ev|  ≤  δ) (hdu : |du|  ≤  τ) (hdv : |dv|  ≤  τ)
    (heq : β*(v-u)=dv-du-ev+eu) :
    |β|  ≤  (2*τ+2*δ)/d := by
  have hdiff : 0 < v-u := hd.trans_le hsep
  have hab : |β| * (v-u)  ≤  2*τ+2*δ := by
    have h1 := abs_add_le (dv-du-ev) eu
    have h2 := abs_sub (dv-du) ev
    have h3 := abs_sub dv du
    rw [← heq,abs_mul,abs_of_pos hdiff] at h1
    linarith
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left hsep (abs_nonneg β)).trans hab

theorem minimum_sample_slope_identity (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x h u v : ℝ)
    (hh : 0 < h) (hu : |u| < 1) (hv : |v| < 1) (hm : 0 < localMass μ x h)
    (hi0 : Integrable (fun t : Segment => logProfile (x-(t : ℝ))) (μ : Measure Segment))
    (hiu : Integrable (fun t : Segment => logProfile (x+h*u-(t : ℝ))) (μ : Measure Segment))
    (hiv : Integrable (fun t : Segment => logProfile (x+h*v-(t : ℝ))) (μ : Measure Segment))
    (hval : potential μ (x+h*u)=potential μ (x+h*v)) :
    affineSlope μ x h*(v-u) =
      (potential (tangentProbability μ x h) v-(extrnalField v-1))-
      (potential (tangentProbability μ x h) u-(extrnalField u-1))-
      affineRemainder μ x h v+affineRemainder μ x h u := by
  have hu' := inner_outer_potential_identity μ hfloor x h u hh hu hm hi0 hiu
  have hv' := inner_outer_potential_identity μ hfloor x h v hh hv hm hi0 hiv
  have he : potential (tangentProbability μ x h) v-potential (tangentProbability μ x h) u =
      limitFieldJet μ 0 x h v-limitFieldJet μ 0 x h u := by
    rw [hval] at hu'
    have hs : localMass μ x h *
        (potential (tangentProbability μ x h) v-potential (tangentProbability μ x h) u-
          (limitFieldJet μ 0 x h v-limitFieldJet μ 0 x h u))=0 := by nlinarith
    have := (mul_eq_zero.mp hs).resolve_left hm.ne'
    linarith
  unfold affineRemainder
  nlinarith

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem integral_uniformSegment (f : Segment → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂(uniformSegmentProbability : Measure Segment)) =
      (1/2 : ℝ) * ∫ t, f (clampSegment t) ∂baseMeasure := by
  rw [uniformSegmentProbability, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable continuous_clampSegment.measurable hf.stronglyMeasurable]
  change (∫ t, f (clampSegment t) ∂(ENNReal.ofReal (1/2 : ℝ) • baseMeasure)) = _
  rw [integral_smul_measure]
  norm_num [smul_eq_mul]

theorem potential_uniformSegment (u : ℝ) :
    potential uniformSegmentProbability u = extrnalField u-1 := by
  unfold potential
  rw [integral_uniformSegment (fun t : Segment => logProfile (u-(t : ℝ)))
    (by unfold logProfile; fun_prop)]
  have he : (∫ t, logProfile (u-(clampSegment t : ℝ)) ∂baseMeasure) =
      ∫ t, logProfile (u-t) ∂baseMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [clampSegment, Set.projIcc_of_mem _ ht, Subtype.coe_mk]
  rw [he]
  change (1/2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, Real.log |u-t|) = extrnalField u-1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ)  ≤  1)]
  calc
    _ = uniformPotential u := by unfold uniformPotential; ring
    _ = extrnalField u-1 := uniformPotential_eq u

theorem tangent_potential_L1_model (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) :
    Tendsto (fun h : ℝ => ∫ u,
      |potential (tangentProbability μ x h) u-(extrnalField u-1)| ∂baseMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [potential_uniformSegment] using tangent_potential_L1 μ hfloor x w hw hx

theorem ae_minimum_tangent_potential_L1_model (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, x ∉ highPotentialRegion μ →
      Tendsto (fun h : ℝ => ∫ u,
        |potential (tangentProbability μ x h) u-(extrnalField u-1)| ∂baseMeasure)
        (𝓝[>] 0) (𝓝 0) := by
  simpa only [potential_uniformSegment] using ae_minimum_tangent_potential_L1 μ

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical Pointwise

namespace Erdos1152.V5
open V4

noncomputable def regularMinimum (μ : ProbabilityMeasure Segment) : Set ℝ :=
  {z | z ∈ Segment ∧ potential μ z=(potentialFloor μ).toReal ∧
    Integrable (fun t : Segment => logProfile (z-(t : ℝ))) (μ : Measure Segment)}

noncomputable def tangentError (μ : ProbabilityMeasure Segment) (x h u : ℝ) : ℝ :=
  |potential (tangentProbability μ x h) u-(extrnalField u-1)|

theorem measurableSet_regularMinimum (μ : ProbabilityMeasure Segment) :
    MeasurableSet (regularMinimum μ) := by
  have hi : MeasurableSet {z : ℝ |
      Integrable (fun t : Segment => logProfile (z-(t : ℝ))) (μ : Measure Segment)} :=
    measurableSet_integrable (show StronglyMeasurable
      (fun z : ℝ × Segment => logProfile (z.1-(z.2 : ℝ))) from
      (by unfold logProfile; fun_prop : Measurable
        (fun z : ℝ × Segment => logProfile (z.1-(z.2 : ℝ)))).stronglyMeasurable)
  exact measurableSet_Icc.inter ((measurableSet_eq_fun (measurable_potential μ) measurable_const).inter hi)

theorem integrable_tangentError (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    Integrable (tangentError μ x h) baseMeasure := by
  change Integrable (fun u => |potential (tangentProbability μ x h) u-(extrnalField u-1)|) baseMeasure
  simpa only [Pi.sub_apply,potential_uniformSegment] using
    ((integrable_potential (tangentProbability μ x h)).sub
      (integrable_potential uniformSegmentProbability)).abs

theorem measurable_tangentError (μ : ProbabilityMeasure Segment) (x h : ℝ) :
    Measurable (tangentError μ x h) := by
  change Measurable (fun u => |potential (tangentProbability μ x h) u-(extrnalField u-1)|)
  simpa only [Function.comp_def,Pi.sub_apply,potential_uniformSegment] using
    continuous_abs.measurable.comp ((measurable_potential (tangentProbability μ x h)).sub
      (measurable_potential uniformSegmentProbability))

theorem ae_remaining_regularMinimum (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,x ∉ highPotentialRegion μ → x ∈ regularMinimum μ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (log_integrable_product μ).prod_right_ae,ae_extendedPotential_eq μ,
    ae_compl_high_is_minimum μ] with x hx hi he hm
  intro hnot
  have hfloor : potentialFloor μ=(potential μ x : EReal) := (hm hnot).symm.trans he
  refine ⟨hx,?_,hi⟩
  rw [hfloor]
  simp

theorem volume_affine_preimage (x h : ℝ) (hh : 0 < h) (E : Set ℝ) :
    volume ((fun u : ℝ => x+h*u) ⁻¹' E)=ENNReal.ofReal h⁻¹*volume E := by
  change volume ((fun u : ℝ => h • u) ⁻¹' ((fun v : ℝ => x+v) ⁻¹' E)) = _
  rw [Measure.addHaar_preimage_smul volume hh.ne',measure_preimage_add]
  simp only [Module.finrank_self,pow_one,abs_inv,abs_of_pos hh]

theorem volume_real_affine_preimage (x h : ℝ) (hh : 0 < h) (E : Set ℝ) :
    volume.real ((fun u : ℝ => x+h*u) ⁻¹' E)=h⁻¹*volume.real E := by
  have he := congrArg ENNReal.toReal (volume_affine_preimage x h hh E)
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr hh).le] using he

private theorem affine_image_pointwise (x h : ℝ) (J : Set ℝ) :
    (fun u : ℝ => x+h*u) '' J = {x}+h • J := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨x,by simp,h*u,⟨u,hu,rfl⟩,rfl⟩
  · rintro ⟨a,ha,b,⟨u,hu,rfl⟩,rfl⟩
    have ha' : a=x := Set.mem_singleton_iff.mp ha
    subst a
    exact ⟨u,hu,rfl⟩

theorem density_window_mass (M : Set ℝ) (x : ℝ)
    (hd : Tendsto (fun h => volume (M ∩ closedBall x h)/volume (closedBall x h))
      (𝓝[>] 0) (𝓝 1)) (a b : ℝ) (hab : a < b) :
    Tendsto (fun h : ℝ => volume.real
      (Ioo a b ∩ (fun u : ℝ => x+h*u) ⁻¹' M)) (𝓝[>] 0) (𝓝 (b-a)) := by
  let J : Set ℝ := Ioo a b
  have hJ : volume J ≠ 0 := by simp [J,Real.volume_Ioo,hab]
  have hJtop : volume J ≠ ∞ := by simp [J,Real.volume_Ioo]
  have hlen : 0 < volume.real J := by simp [J,Real.volume_real_Ioo,hab.le]; linarith
  have h := Measure.tendsto_addHaar_inter_smul_one_of_density_one volume M x hd J
    measurableSet_Ioo hJ hJtop
  have ht := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h
  simp only [Function.comp_def,ENNReal.toReal_div,ENNReal.toReal_one] at ht
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume.real (J ∩ (fun u : ℝ => x+h*u) ⁻¹' M)/volume.real J =
      volume.real (M ∩ ({x}+h • J))/volume.real ({x}+h • J) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    let f : ℝ → ℝ := fun u => x+h*u
    have hinj : Function.Injective f := by
      intro u v huv
      have hm : h*u=h*v := add_left_cancel huv
      exact mul_left_cancel₀ hh.ne' hm
    have hpreJ : f ⁻¹' (f '' J)=J := Set.preimage_image_eq J hinj
    have hpre : f ⁻¹' (M ∩ f '' J)=J ∩ f ⁻¹' M := by
      rw [Set.preimage_inter,hpreJ,Set.inter_comm]
    have hmeas := volume_real_affine_preimage x h hh (M ∩ f '' J)
    have hjmeas := volume_real_affine_preimage x h hh (f '' J)
    change volume.real (f ⁻¹' (M ∩ f '' J))=h⁻¹*volume.real (M ∩ f '' J) at hmeas
    change volume.real (f ⁻¹' (f '' J))=h⁻¹*volume.real (f '' J) at hjmeas
    rw [hpre] at hmeas
    rw [hpreJ] at hjmeas
    rw [hmeas,hjmeas,mul_div_mul_left _ _ (inv_ne_zero hh.ne')]
    simp only [f,affine_image_pointwise]
  have hc : Tendsto (fun h : ℝ => volume.real (J ∩ (fun u : ℝ => x+h*u) ⁻¹' M)/volume.real J)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := ht.congr' (he.mono fun _ hh => hh.symm)
  have hc' := hc.mul_const (volume.real J)
  simp only [div_mul_cancel₀ _ hlen.ne',one_mul] at hc'
  simpa [J,Real.volume_real_Ioo,hab.le] using hc'

private theorem exists_error_small (μ : ProbabilityMeasure Segment) (x h τ : ℝ)
    (hτ : 0 < τ) (E : Set ℝ) (hE : MeasurableSet E) (hES : E  ⊆  Segment)
    (hbudget : (∫ u,tangentError μ x h u ∂baseMeasure) < τ*volume.real E) :
    ∃ u ∈ E,tangentError μ x h u < τ := by
  by_contra! hn
  have hle : ∀ u : ℝ,E.indicator (fun _ => τ) u  ≤  tangentError μ x h u := by
    intro u
    by_cases hu : u ∈ E
    · rw [Set.indicator_of_mem hu]
      exact hn u hu
    · rw [Set.indicator_of_notMem hu]
      exact abs_nonneg _
  have hint := integral_mono_ae ((integrable_const τ).indicator hE)
    (integrable_tangentError μ x h) (Filter.Eventually.of_forall hle)
  rw [integral_indicator hE,integral_const] at hint
  have hreal : baseMeasure.real E=volume.real E := by
    rw [Measure.real,Measure.restrict_apply hE,Set.inter_eq_left.mpr hES]
    rfl
  simp only [measureReal_restrict_apply_univ,smul_eq_mul] at hint
  rw [hreal] at hint
  nlinarith

theorem minimum_samples (μ : ProbabilityMeasure Segment) (x : ℝ)
    (hd : Tendsto (fun h => volume (regularMinimum μ ∩ closedBall x h)/volume (closedBall x h))
      (𝓝[>] 0) (𝓝 1))
    (hL : Tendsto (fun h : ℝ => ∫ u,tangentError μ x h u ∂baseMeasure)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ τ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Ioo (-1/4 : ℝ) (-1/8), ∃ v ∈ Ioo (1/8 : ℝ) (1/4),
        x+h*u ∈ regularMinimum μ ∧ x+h*v ∈ regularMinimum μ ∧
        tangentError μ x h u < τ ∧ tangentError μ x h v < τ := by
  intro τ hτ
  have hl := density_window_mass (regularMinimum μ) x hd (-1/4) (-1/8) (by norm_num)
  have hr := density_window_mass (regularMinimum μ) x hd (1/8) (1/4) (by norm_num)
  have hle := hl.eventually (lt_mem_nhds (by norm_num : (1/16 : ℝ)< -1/8-(-1/4)))
  have hre := hr.eventually (lt_mem_nhds (by norm_num : (1/16 : ℝ)< 1/4-1/8))
  have he := hL.eventually (gt_mem_nhds (div_pos hτ (by norm_num : (0 : ℝ) < 16)))
  filter_upwards [hle,hre,he] with h hlh hrh heh
  let Eminus := Ioo (-1/4 : ℝ) (-1/8) ∩ (fun u : ℝ => x+h*u) ⁻¹' regularMinimum μ
  let Eplus := Ioo (1/8 : ℝ) (1/4) ∩ (fun u : ℝ => x+h*u) ⁻¹' regularMinimum μ
  change (1/16 : ℝ) < volume.real Eminus at hlh
  change (1/16 : ℝ) < volume.real Eplus at hrh
  have hm : MeasurableSet ((fun u : ℝ => x+h*u) ⁻¹' regularMinimum μ) :=
    (measurableSet_regularMinimum μ).preimage (by fun_prop)
  have hEL : Eminus  ⊆  Segment := by intro u hu; constructor <;> linarith [hu.1.1,hu.1.2]
  have hER : Eplus  ⊆  Segment := by intro u hu; constructor <;> linarith [hu.1.1,hu.1.2]
  obtain ⟨u,hu,heu⟩ := exists_error_small μ x h τ hτ Eminus (measurableSet_Ioo.inter hm) hEL
    (by change (∫u,tangentError μ x h u ∂baseMeasure)<τ*volume.real Eminus; nlinarith)
  obtain ⟨v,hv,hev⟩ := exists_error_small μ x h τ hτ Eplus (measurableSet_Ioo.inter hm) hER
    (by change (∫u,tangentError μ x h u ∂baseMeasure)<τ*volume.real Eplus; nlinarith)
  exact ⟨u,hu.1,v,hv.1,hu.2,hv.2,heu,hev⟩

theorem ae_minimum_samples (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,x ∉ highPotentialRegion μ →
      x ∈ regularMinimum μ ∧
      ∀ τ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∃ u ∈ Ioo (-1/4 : ℝ) (-1/8), ∃ v ∈ Ioo (1/8 : ℝ) (1/4),
          x+h*u ∈ regularMinimum μ ∧ x+h*v ∈ regularMinimum μ ∧
          tangentError μ x h u < τ ∧ tangentError μ x h v < τ := by
  filter_upwards [ae_remaining_regularMinimum μ,ae_minimum_tangent_potential_L1_model μ,
    ae_restrict_of_ae (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
      (measurableSet_regularMinimum μ))] with x hmin hL hd
  intro hnot
  have hx := hmin hnot
  have hd' : Tendsto (fun h => volume (regularMinimum μ ∩ closedBall x h)/volume (closedBall x h))
      (𝓝[>] 0) (𝓝 1) := by simpa only [Set.indicator_of_mem hx,Pi.one_apply] using hd
  exact ⟨hx,minimum_samples μ x hd' (hL hnot)⟩

end Erdos1152.V5
end

section
namespace Erdos1152.V5

noncomputable def modelJet (j : Fin 3) (u : ℝ) : ℝ :=
  if j=0 then extrnalField u else if j=1 then Real.artanh u else 1/(1-u^2)

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

noncomputable def annulusKernel (R b : ℝ) (z : Segment × Segment) : ℝ :=
  (max ((1-b)^2) ((R*(z.2 : ℝ)-b*(z.1 : ℝ))^2))⁻¹

noncomputable def annulusModel (R u : ℝ) : ℝ :=
  (1/(1-u)+1/(1+u)-1/(R-u)-1/(R+u))/2

theorem continuous_annulusKernel (R b : ℝ) (hb : b < 1) :
    Continuous (annulusKernel R b) := by
  unfold annulusKernel
  have hp : 0 < (1-b)^2 := sq_pos_of_pos (sub_pos.mpr hb)
  have hc : Continuous (fun z : Segment × Segment =>
      max ((1-b)^2) ((R*(z.2 : ℝ)-b*(z.1 : ℝ))^2)) := by fun_prop
  exact hc.inv₀ (fun z => (hp.trans_le (le_max_left _ _)).ne')

theorem annulusKernel_nonneg (R b : ℝ) (z : Segment × Segment) :
    0  ≤  annulusKernel R b z := by unfold annulusKernel; positivity

theorem annulusKernel_le (R b : ℝ) (hb : b < 1) (z : Segment × Segment) :
    annulusKernel R b z  ≤  ((1-b)^2)⁻¹ := by
  apply inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hb)) (le_max_left _ _)

theorem annulus_gap (R b : ℝ) (hR : 0 < R) (hb0 : 0  ≤  b) (hb1 : b < 1)
    (z t : Segment) (ht : t ∉ sourceInterval (-(1/R)) (1/R)) :
    1-b  ≤  |R*(t : ℝ)-b*(z : ℝ)| := by
  have htv : (t : ℝ)  ≤  -(1/R) ∨ 1/R  ≤  (t : ℝ) := by
    by_cases h : (t : ℝ)  ≤  -(1/R)
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt (fun hh => ht ⟨lt_of_not_ge h,hh⟩))
  have hRne := hR.ne'
  have hone : R*(1/R)=1 := by field_simp
  have hzu : -b  ≤  b*(z : ℝ) ∧ b*(z : ℝ)  ≤  b := by
    constructor <;> nlinarith [z.property.1,z.property.2]
  rcases htv with ht | ht
  · have hm := mul_le_mul_of_nonneg_left ht hR.le
    have hneg : R * (-(1/R)) = -1 := by rw [mul_neg,hone]
    rw [hneg] at hm
    exact (by linarith : 1-b  ≤  -(R*(t : ℝ)-b*(z : ℝ))).trans (neg_le_abs _)
  · have hm := mul_le_mul_of_nonneg_left ht hR.le
    rw [hone] at hm
    exact (by linarith : 1-b  ≤  R*(t : ℝ)-b*(z : ℝ)).trans (le_abs_self _)

theorem annulusKernel_eq (R b : ℝ) (hR : 0 < R) (hb0 : 0  ≤  b) (hb1 : b < 1)
    (z t : Segment) (ht : t ∉ sourceInterval (-(1/R)) (1/R)) :
    annulusKernel R b (z,t) = 1/(R*(t : ℝ)-b*(z : ℝ))^2 := by
  have hg := annulus_gap R b hR hb0 hb1 z t ht
  have hs : (1-b)^2  ≤  (R*(t : ℝ)-b*(z : ℝ))^2 := by
    nlinarith [sq_abs (R*(t : ℝ)-b*(z : ℝ)),sq_nonneg (|R*(t : ℝ)-b*(z : ℝ)|-(1-b))]
  simp only [annulusKernel,max_eq_right hs,one_div]

theorem integral_uniform_exterior_real (f : ℝ → ℝ) (hf : Measurable f) (a b : ℝ) :
    (∫ t in (sourceInterval a b)ᶜ,f (t : ℝ) ∂(uniformSegmentProbability : Measure Segment)) =
      (1/2 : ℝ)*∫ v in Segment \ Ioo a b,f v := by
  rw [← integral_indicator (measurableSet_sourceInterval a b).compl,
    integral_uniformSegment (((sourceInterval a b)ᶜ).indicator (fun t : Segment => f (t : ℝ)))
      (by exact ((hf.comp measurable_subtype_coe).indicator
        (measurableSet_sourceInterval a b).compl))]
  have he : (fun v => ((sourceInterval a b)ᶜ).indicator
      (fun t : Segment => f (t : ℝ)) (clampSegment v)) =ᵐ[baseMeasure]
      ((Ioo a b)ᶜ).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hc : (clampSegment v : ℝ)=v := by
      simp only [clampSegment,Set.projIcc_of_mem _ hv,Subtype.coe_mk]
    by_cases hvab : v ∈ Ioo a b <;> simp [sourceInterval,hc,hvab]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioo.compl]
  congr 1
  change (∫ v,f v ∂((volume.restrict Segment).restrict (Ioo a b)ᶜ)) = _
  rw [Measure.restrict_restrict measurableSet_Ioo.compl, Set.inter_comm]
  rfl

set_option maxHeartbeats 1600000 in

theorem reciprocal_square_integral (R u a b : ℝ) (hR : R ≠ 0) (hab : a  ≤  b)
    (hn : ∀ v ∈ Icc a b,R*v-u ≠ 0) :
    (∫ v in Icc a b,(1 : ℝ)/(R*v-u)^2) =
      -(1/R)/(R*b-u) + (1/R)/(R*a-u) := by
  have hd (v : ℝ) (hv : v ∈ Icc a b) :
      HasDerivAt (fun t : ℝ => -(1/R)/(R*t-u)) (1/(R*v-u)^2) v := by
    have h := (hasDerivAt_const v (-(1/R))).div
      (((hasDerivAt_id v).const_mul R).sub_const u) (hn v hv)
    convert h using 1 <;> (try rfl) <;>
      (try simp only [id_eq, mul_one, zero_mul, zero_sub]) <;>
      field_simp [hR, hn v hv]
  have hc : ContinuousOn (fun v : ℝ => (1 : ℝ)/(R*v-u)^2) (Icc a b) := by
    refine ContinuousOn.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun v : ℝ => (R*v-u)^2)
      continuousOn_const (by fun_prop) ?_
    intro v hv
    exact pow_ne_zero 2 (hn v hv)
  have hi : IntervalIntegrable (fun v : ℝ => (1 : ℝ)/(R*v-u)^2) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => hd v (by simpa only [uIcc_of_le hab] using hv)) hi
  simpa only [neg_div,sub_neg_eq_add] using hFTC

set_option maxHeartbeats 1600000 in

theorem uniform_annulus_integral (R u : ℝ) (hR : 2  ≤  R) (hu : |u| < 1) :
    (∫ t in (sourceInterval (-(1/R)) (1/R))ᶜ,
      1/(R*(t : ℝ)-u)^2 ∂(uniformSegmentProbability : Measure Segment)) =
      annulusModel R u/R := by
  have hR0 : 0 < R := by linarith
  have hRne := hR0.ne'
  have hr : 0 < 1/R := one_div_pos.mpr hR0
  have hr1 : 1/R  ≤  1 := (div_le_one hR0).mpr (by linarith)
  have hul : -1 < u := (abs_lt.mp hu).1
  have hur : u < 1 := (abs_lt.mp hu).2
  let f : ℝ → ℝ := fun v => 1/(R*v-u)^2
  have hnL : ∀ v ∈ Icc (-1 : ℝ) (-(1/R)),R*v-u ≠ 0 := by
    intro v hv
    have hm := mul_le_mul_of_nonneg_left hv.2 hR0.le
    have he : R * (-(1/R)) = -1 := by field_simp
    rw [he] at hm
    linarith
  have hnR : ∀ v ∈ Icc (1/R) (1 : ℝ),R*v-u ≠ 0 := by
    intro v hv
    have hm := mul_le_mul_of_nonneg_left hv.1 hR0.le
    have he : R*(1/R)=1 := by field_simp
    rw [he] at hm
    linarith
  have hiL : IntegrableOn f (Icc (-1 : ℝ) (-(1/R))) volume := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop)
      (fun v hv => pow_ne_zero 2 (hnL v hv))).integrableOn_compact isCompact_Icc
  have hiR : IntegrableOn f (Icc (1/R) (1 : ℝ)) volume := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop)
      (fun v hv => pow_ne_zero 2 (hnR v hv))).integrableOn_compact isCompact_Icc
  have hset : Segment \ Ioo (-(1/R)) (1/R) =
      Icc (-1 : ℝ) (-(1/R)) ∪ Icc (1/R) (1 : ℝ) := by
    ext v
    simp only [Segment,Set.mem_sdiff,Set.mem_Icc,Set.mem_Ioo,Set.mem_union]
    constructor
    · rintro ⟨⟨hl,hr⟩,hn⟩
      by_cases hv : v  ≤  -(1/R)
      · exact Or.inl ⟨hl,hv⟩
      · exact Or.inr ⟨le_of_not_gt (fun hv' => hn ⟨lt_of_not_ge hv,hv'⟩),hr⟩
    · rintro (hv|hv)
      · refine ⟨⟨hv.1,by linarith [hv.2]⟩,?_⟩
        intro hi
        linarith [hv.2,hi.1]
      · refine ⟨⟨by linarith [hv.1],hv.2⟩,?_⟩
        intro hi
        linarith [hv.1,hi.2]
  have hdis : Disjoint (Icc (-1 : ℝ) (-(1/R))) (Icc (1/R) (1 : ℝ)) := by
    apply Set.disjoint_left.mpr
    intro v hvL hvR
    linarith [hvL.2,hvR.1]
  rw [integral_uniform_exterior_real (fun v : ℝ => 1/(R*v-u)^2) (by fun_prop),hset,
    setIntegral_union hdis measurableSet_Icc hiL hiR]
  rw [reciprocal_square_integral R u (-1) (-(1/R)) hRne (by linarith) hnL,
    reciprocal_square_integral R u (1/R) 1 hRne hr1 hnR]
  unfold annulusModel
  have h1 : 1-u ≠ 0 := by linarith
  have h2 : 1+u ≠ 0 := by linarith
  have h3 : R-u ≠ 0 := by linarith
  have h4 : R+u ≠ 0 := by linarith
  have h5 : -1-u ≠ 0 := by linarith
  have h6 : -R-u ≠ 0 := by linarith
  have he : R * (-(1/R)) = -1 := by field_simp
  rw [he]
  simp only [mul_neg, mul_one]
  field_simp [hRne, h1, h2, h3, h4, h5, h6]
  ring

theorem uniform_annulusKernel (R b : ℝ) (hR : 2  ≤  R)
    (hb0 : 0  ≤  b) (hb1 : b < 1) (z : Segment) :
    (∫ t in (sourceInterval (-(1/R)) (1/R))ᶜ,annulusKernel R b (z,t)
      ∂(uniformSegmentProbability : Measure Segment)) = annulusModel R (b*(z : ℝ))/R := by
  have hu : |b*(z : ℝ)| < 1 := by
    rw [abs_mul,abs_of_nonneg hb0]
    have hz : |(z : ℝ)|  ≤  1 := abs_le.mpr z.property
    exact (mul_le_mul_of_nonneg_left hz hb0).trans_lt (by simpa using hb1)
  rw [← uniform_annulus_integral R (b*(z : ℝ)) hR hu]
  apply setIntegral_congr_fun (measurableSet_sourceInterval _ _).compl
  intro t ht
  exact annulusKernel_eq R b (by linarith) hb0 hb1 z t ht

theorem annulusModel_error (R u : ℝ) (hR : 2  ≤  R) (hu : |u| < 1) :
    |annulusModel R u - 1/(1-u^2)|  ≤  2/R := by
  have hl := (abs_lt.mp hu).1
  have hr := (abs_lt.mp hu).2
  have hR0 : 0 < R := by linarith
  have hu2 : u^2 < 1 := by nlinarith [sq_nonneg u]
  have hd : 0 < R^2-u^2 := by nlinarith
  have he : annulusModel R u-1/(1-u^2) = -R/(R^2-u^2) := by
    unfold annulusModel
    have h₁ : 1-u ≠ 0 := by linarith
    have h₂ : 1+u ≠ 0 := by linarith
    have h₃ : R-u ≠ 0 := by linarith
    have h₄ : R+u ≠ 0 := by linarith
    have h₅ : 1-u^2 ≠ 0 := by linarith
    field_simp
    ring
  rw [he,abs_div,abs_neg,abs_of_pos hR0,abs_of_pos hd]
  apply (div_le_div_iff₀ hd hR0).mpr
  nlinarith

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V4

theorem global_sourceBall_growth_of_density_limit (μ : ProbabilityMeasure Segment)
    (x w : ℝ) (hw : 0  ≤  w)
    (hd : Tendsto (fun r : ℝ => (realSource μ).real (closedBall x r)/(2*r))
      (𝓝[>] 0) (𝓝 w)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0,
      (μ : Measure Segment) (sourceBall x r)  ≤  ENNReal.ofReal (C*r) := by
  have hs := hd.eventually (gt_mem_nhds (by linarith : w < w+1))
  obtain ⟨R,hR,hsmall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hs
  let C := max (2*(w+1)) (1/R)
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < 2*(w+1)) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro r hr
  by_cases hrR : r < R
  · have hratio := hsmall (show r ∈ Ioo (0 : ℝ) R from ⟨hr,hrR⟩)
    have hm : (realSource μ).real (closedBall x r)  ≤  C*r := by
      have hval := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp hratio
      have hmul := mul_le_mul_of_nonneg_right (le_max_left (2*(w+1)) (1/R)) hr.le
      dsimp only [C]
      nlinarith
    calc
      _  ≤  realSource μ (closedBall x r) := sourceBall_le_closedBall μ x r
      _ = ENNReal.ofReal ((realSource μ).real (closedBall x r)) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _  ≤  ENNReal.ofReal (C*r) := ENNReal.ofReal_le_ofReal hm
  · have hRr : R  ≤  r := le_of_not_gt hrR
    have hone : (1 : ℝ)  ≤  C*r := by
      have hrdiv : 1  ≤  r/R := (le_div_iff₀ hR).mpr (by simpa using hRr)
      have hm := mul_le_mul_of_nonneg_right (le_max_right (2*(w+1)) (1/R)) hr.le
      have hrdiv' : (1 : ℝ)  ≤  (1/R)*r := by
        simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hrdiv
      exact hrdiv'.trans hm
    calc
      _  ≤  1 := by
        simpa using (measure_mono (Set.subset_univ (sourceBall x r)) :
          (μ : Measure Segment) (sourceBall x r)  ≤  (μ : Measure Segment) Set.univ)
      _  ≤  ENNReal.ofReal (C*r) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hone

theorem ae_global_sourceBall_growth (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∃ C : ℝ, 0 < C ∧ ∀ r > 0,
      (μ : Measure Segment) (sourceBall x r)  ≤  ENNReal.ofReal (C*r) := by
  filter_upwards [ae_sourceDensity_limit μ] with x hx
  exact global_sourceBall_growth_of_density_limit μ x (sourceDensity μ x)
    (sourceDensity_nonneg μ x) hx

noncomputable def remoteSecondIntegral (μ : ProbabilityMeasure Segment) (x h R u : ℝ) : ℝ :=
  ∫ t in (sourceBall x (R*h))ᶜ, h^2/(x+h*u-(t : ℝ))^2 ∂(μ : Measure Segment)

private theorem remoteSecond_pointwise (x h R u : ℝ) (hh : 0 < h) (hR : 2  ≤  R)
    (hu : |u|  ≤  1) (t : Segment) (ht : t ∉ sourceBall x (R*h)) :
    h^2/(x+h*u-(t : ℝ))^2  ≤  (8*h/R)*poissonSlope x (R*h) t := by
  let d := |x-(t : ℝ)|
  let q := x+h*u-(t : ℝ)
  have hR0 : 0 < R := by linarith
  have hd : R*h  ≤  d := le_of_not_gt ht
  have hd0 : 0 < d := lt_of_lt_of_le (mul_pos hR0 hh) hd
  have hhu : |h*u|  ≤  h := by
    rw [abs_mul,abs_of_pos hh]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hh.le
  have htri : d  ≤  |q|+h := by
    have he : x-(t : ℝ) = q-h*u := by dsimp [q]; ring
    dsimp only [d]
    rw [he]
    exact (abs_sub _ _).trans (add_le_add_right hhu _)
  have hqpos : 0 < |q| := by nlinarith
  have hq0 : 0 < q^2 := sq_pos_of_ne_zero (abs_pos.mp hqpos)
  have hq : d^2  ≤  4*q^2 := by
    have hdq : d  ≤  2*|q| := by nlinarith
    have hs := mul_le_mul hdq hdq (le_of_lt hd0) (by positivity)
    nlinarith [sq_abs q]
  have hRh : (R*h)^2  ≤  d^2 := by
    exact (sq_le_sq₀ (by positivity) hd0.le).mpr hd
  calc
    h^2/q^2  ≤  4*h^2/d^2 := by
      apply (div_le_div_iff₀ hq0 (by positivity)).mpr
      have hm := mul_le_mul_of_nonneg_left hq (sq_nonneg h)
      nlinarith
    _  ≤  8*h^2/(d^2+(R*h)^2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hm := mul_le_mul_of_nonneg_left hRh (show 0  ≤  4*h^2 by positivity)
      nlinarith
    _ = (8*h/R)*poissonSlope x (R*h) t := by
      unfold poissonSlope
      dsimp only [d]
      rw [sq_abs]
      field_simp

theorem remoteSecondIntegral_le (μ : ProbabilityMeasure Segment) (x h R u C : ℝ)
    (hh : 0 < h) (hR : 2  ≤  R) (hu : |u|  ≤  1) (hC : 0  ≤  C)
    (hg : ∀ r > 0, (μ : Measure Segment) (sourceBall x r)  ≤  ENNReal.ofReal (C*r)) :
    remoteSecondIntegral μ x h R u  ≤  64*C*h/R := by
  let lam_ : Measure Segment := (μ : Measure Segment).restrict (sourceBall x (R*h))ᶜ
  have hR0 : 0 < R := by linarith
  have hy : 0 < R*h := mul_pos hR0 hh
  have hpois := integrable_poissonSlope lam_ x (R*h) hy
  have hbound : ∀ᵐ (t : Segment) ∂lam_, |h^2/(x+h*u-(t : ℝ))^2|  ≤ 
      (8*h/R)*poissonSlope x (R*h) t := by
    filter_upwards [ae_restrict_mem (measurable_sourceBall x (R*h)).compl] with t ht
    rw [abs_of_nonneg (by positivity : 0  ≤  h^2/(x+h*u-(t : ℝ))^2)]
    exact remoteSecond_pointwise x h R u hh hR hu t ht
  have hi : Integrable (fun t : Segment => h^2/(x+h*u-(t : ℝ))^2) lam_ :=
    (hpois.const_mul (8*h/R)).mono'
      (show AEStronglyMeasurable (fun t : Segment => h^2/(x+h*u-(t : ℝ))^2) lam_ from
        (show Measurable (fun t : Segment => h^2/(x+h*u-(t : ℝ))^2) by fun_prop).aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hbound)
  have hlow := integral_mono_ae hi (hpois.const_mul (8*h/R))
    (hbound.mono (fun t ht => (le_abs_self _).trans ht))
  have hlam : ∀ r > 0, lam_ (sourceBall x r)  ≤  ENNReal.ofReal (C*r) := by
    intro r hr
    change ((μ : Measure Segment).restrict (sourceBall x (R*h))ᶜ) (sourceBall x r)  ≤  _
    rw [Measure.restrict_apply (measurable_sourceBall x r)]
    exact (measure_mono Set.inter_subset_left).trans (hg r hr)
  have hp := poissonSlope_integral_le_of_ball_growth lam_ x (R*h) C hy hC hlam
  unfold remoteSecondIntegral
  change (∫ t, h^2/(x+h*u-(t : ℝ))^2 ∂lam_)  ≤  _
  calc
    _  ≤  ∫ t, (8*h/R)*poissonSlope x (R*h) t ∂lam_ := hlow
    _ = (8*h/R)*(∫ t, poissonSlope x (R*h) t ∂lam_) := integral_const_mul _ _
    _  ≤  (8*h/R)*(8*C) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 64*C*h/R := by ring

theorem ae_minimum_remote_second_tail (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure, x ∉ highPotentialRegion μ →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        0 < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) ∧
        ∀ R : ℝ, 2  ≤  R → ∀ u : ℝ, |u|  ≤  1 →
          remoteSecondIntegral μ x h R u /
            (μ : Measure Segment).real (sourceInterval (x-h) (x+h))  ≤  K/R := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_positive_CDF_derivative_on_minimum μ,ae_restrict_of_ae (ae_global_sourceBall_growth μ)]
      with x hx hgood hball
  intro hnot
  obtain ⟨hder,hw⟩ := hgood hnot
  obtain ⟨C,hC,hgrowth⟩ := hball
  let w := sourceDensity μ x
  have hw' : 0 < w := hw
  have hf : potentialFloor μ ≠ ⊥ := by
    intro hbot
    apply hnot
    rw [highPotentialRegion_of_floor_bot μ hbot]
    exact hx
  have hmass := tangent_interval_mass μ hf x w (-1) 1 (by norm_num) hder
  have hlarge := hmass.eventually (lt_mem_nhds (by dsimp only [w]; nlinarith : w < w*(1-(-1))))
  refine ⟨64*C/w,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hlarge] with h hh hm
  have hh0 : 0 < h := hh
  simp only [mul_neg_one,mul_one,← sub_eq_add_neg] at hm
  have hml : w*h < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) :=
    (lt_div_iff₀ hh).mp hm
  have hm0 : 0 < (μ : Measure Segment).real (sourceInterval (x-h) (x+h)) :=
    (mul_pos hw' hh).trans hml
  refine ⟨hm0,?_⟩
  intro R hR u hu
  have hR0 : 0 < R := by linarith
  have htail := remoteSecondIntegral_le μ x h R u C hh hR hu hC.le hgrowth
  calc
    _  ≤  (64*C*h/R)/(μ : Measure Segment).real (sourceInterval (x-h) (x+h)) :=
      div_le_div_of_nonneg_right htail hm0.le
    _  ≤  (64*C*h/R)/(w*h) := div_le_div_of_nonneg_left (by positivity) (by positivity) hml.le
    _ = (64*C/w)/R := by field_simp [hh0.ne']

end Erdos1152.V4
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

noncomputable def annulusIntegral (μ : ProbabilityMeasure Segment) (x h R u : ℝ) : ℝ :=
  ∫ t in sourceInterval (x-R*h) (x+R*h) \ sourceInterval (x-h) (x+h),
    h^2/(x+h*u-(t : ℝ))^2 ∂(μ : Measure Segment)

theorem sourceBall_eq_interval (x h : ℝ) :
    sourceBall x h = sourceInterval (x-h) (x+h) := by
  ext t
  simp only [sourceBall,sourceInterval,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_Ioo,abs_lt]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem radius_mul_tendsto (R : ℝ) (hR : 0 < R) :
    Tendsto (fun h : ℝ => R*h) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [mul_zero] using (show Continuous (fun h : ℝ => R*h) from by fun_prop).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ)  ≤  𝓝 0 from inf_le_left)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_pos hR hh

theorem rescale_inner_iff (x h R t : ℝ) (hh : 0 < h) (hR : 0 < R) :
    (t-x)/(R*h) ∈ Ioo (-(1/R)) (1/R) ↔ t ∈ Ioo (x-h) (x+h) := by
  have hrh : 0 < R*h := mul_pos hR hh
  have he₁ : (-(1/R))*(R*h) = -h := by field_simp [hR.ne']
  have he₂ : (1/R)*(R*h) = h := by field_simp [hR.ne']
  simp only [Set.mem_Ioo,lt_div_iff₀ hrh,div_lt_iff₀ hrh,he₁,he₂]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem annulusIntegral_tangent (μ : ProbabilityMeasure Segment) (x h R b : ℝ)
    (hh : 0 < h) (hR : 2  ≤  R) (hb0 : 0  ≤  b) (hb1 : b < 1)
    (hmR : 0 < localMass μ x (R*h)) (z : Segment) :
    annulusIntegral μ x h R (b*(z : ℝ)) = localMass μ x (R*h) *
      (∫ t in (sourceInterval (-(1/R)) (1/R))ᶜ,annulusKernel R b (z,t)
        ∂(tangentProbability μ x (R*h) : Measure Segment)) := by
  let I := sourceInterval (x-h) (x+h)
  let J := sourceInterval (x-R*h) (x+R*h)
  let A := (sourceInterval (-(1/R)) (1/R))ᶜ
  let f : Segment → ℝ := A.indicator (fun t => annulusKernel R b (z,t))
  have hf : Measurable f :=
    ((continuous_annulusKernel R b hb1).comp (continuous_const.prodMk continuous_id)).measurable.indicator
      (measurableSet_sourceInterval _ _).compl
  have hR0 : 0 < R := by linarith
  have hu : |b*(z : ℝ)| < 1 := by
    rw [abs_mul,abs_of_nonneg hb0]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr z.property) hb0).trans_lt (by simpa using hb1)
  have he : (fun t : Segment => f (clampSegment (((t : ℝ)-x)/(R*h)))) =ᵐ[(μ : Measure Segment).restrict J]
      Iᶜ.indicator (fun t : Segment => h^2/(x+h*(b*(z : ℝ))-(t : ℝ))^2) := by
    filter_upwards [ae_restrict_mem (measurableSet_sourceInterval (x-R*h) (x+R*h))] with t ht
    let v := clampSegment (((t : ℝ)-x)/(R*h))
    have hc : (v : ℝ)=((t : ℝ)-x)/(R*h) := clamp_rescale_coe x (R*h) (mul_pos hR0 hh) t ht
    have hv : v ∈ sourceInterval (-(1/R)) (1/R) ↔ t ∈ I := by
      change (v : ℝ) ∈ Ioo (-(1/R)) (1/R) ↔ (t : ℝ) ∈ Ioo (x-h) (x+h)
      rw [hc]
      exact rescale_inner_iff x h R t hh hR0
    by_cases htI : t ∈ I
    · have hvA : v ∉ A := fun hvnot => hvnot (hv.mpr htI)
      simp only [f,v,Set.indicator_of_notMem hvA,Set.indicator_of_notMem
        (show t ∉ Iᶜ from fun htNot => htNot htI)]
    · have hvA : v ∈ A := fun hv' => htI (hv.mp hv')
      change f v = _
      rw [Set.indicator_of_mem (show t ∈ Iᶜ from htI)]
      dsimp only [f]
      rw [Set.indicator_of_mem hvA,annulusKernel_eq R b hR0 hb0 hb1 z v hvA,hc]
      have hn := exterior_point_nonzero hh hu htI
      have heq : R*(((t : ℝ)-x)/(R*h))-b*(z : ℝ) =
          -(x+h*(b*(z : ℝ))-(t : ℝ))/h := by field_simp [hR0.ne', hh.ne']; ring
      rw [heq,div_pow,neg_sq]
      field_simp [hh.ne', hn]
  have hn := integral_tangentProbability μ x (R*h) hmR f hf
  have hfIntegral : (∫ t, f t ∂(tangentProbability μ x (R*h) : Measure Segment)) =
      ∫ t in A, annulusKernel R b (z,t)
        ∂(tangentProbability μ x (R*h) : Measure Segment) := by
    dsimp only [f]
    exact integral_indicator (measurableSet_sourceInterval _ _).compl
  rw [hfIntegral,integral_congr_ae he,
    integral_indicator (measurableSet_sourceInterval (x-h) (x+h)).compl,
    Measure.restrict_restrict (measurableSet_sourceInterval (x-h) (x+h)).compl] at hn
  have hset : Iᶜ ∩ J = J \ I := by ext t; simp [and_comm]
  rw [hset] at hn
  have hn' := (eq_div_iff hmR.ne').mp hn
  dsimp only [annulusIntegral,J,I,A] at hn' ⊢
  nlinarith

theorem second_jet_partition (μ : ProbabilityMeasure Segment) (x h R u : ℝ)
    (hh : 0 < h) (hR : 2  ≤  R) (hu : |u| < 1) :
    limitFieldJet μ 2 x h u =
      (annulusIntegral μ x h R u + remoteSecondIntegral μ x h R u)/localMass μ x h := by
  let I := sourceInterval (x-h) (x+h)
  let J := sourceInterval (x-R*h) (x+R*h)
  have hsub : I  ⊆  J := by
    intro t ht
    constructor <;> nlinarith [ht.1,ht.2]
  have hset : Iᶜ = (J \ I) ∪ Jᶜ := by
    ext t
    simp only [Set.mem_compl_iff,Set.mem_union,Set.mem_sdiff]
    constructor
    · intro ht
      by_cases htJ : t ∈ J
      · exact Or.inl ⟨htJ,ht⟩
      · exact Or.inr htJ
    · rintro (ht|ht)
      · exact ht.2
      · exact fun htI => ht (hsub htI)
  have hdis : Disjoint (J \ I) Jᶜ := Set.disjoint_left.mpr (fun _ ht hj => hj ht.1)
  have hi : IntegrableOn (fun t : Segment => h^2/(x+h*u-(t : ℝ))^2) Iᶜ (μ : Measure Segment) := by
    simpa [rawFieldJet,I] using
      rawFieldJet_integrable_exterior μ 2 x h u hh hu
  unfold limitFieldJet
  simp only [rawFieldJet,Fin.isValue,reduceCtorEq,ite_false]
  change (∫ t in Iᶜ,h^2/(x+h*u-(t : ℝ))^2 ∂(μ : Measure Segment))/localMass μ x h = _
  rw [hset,setIntegral_union hdis (measurableSet_sourceInterval _ _).compl
    (hi.mono_set (fun _ ht => ht.2)) (hi.mono_set (fun _ ht hi => ht (hsub hi)))]
  simp only [annulusIntegral,remoteSecondIntegral,sourceBall_eq_interval,J,I]

private theorem exterior_kernel_bound (ν : ProbabilityMeasure Segment) (R b : ℝ)
    (hb : b < 1) (z : Segment) :
    |∫ t in (sourceInterval (-(1/R)) (1/R))ᶜ,annulusKernel R b (z,t) ∂(ν : Measure Segment)|
       ≤  ((1-b)^2)⁻¹ := by
  let A := (sourceInterval (-(1/R)) (1/R))ᶜ
  let C := ((1-b)^2)⁻¹
  have hC : 0  ≤  C := by dsimp [C]; positivity
  have hc : Continuous (fun t : Segment => annulusKernel R b (z,t)) :=
    (continuous_annulusKernel R b hb).comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (fun t => annulusKernel R b (z,t)) A (ν : Measure Segment) :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict (s := A)
  rw [abs_of_nonneg (integral_nonneg (fun t => annulusKernel_nonneg R b (z,t)))]
  calc
    _  ≤  ∫ _t in A,C ∂(ν : Measure Segment) :=
      integral_mono_ae hi (integrable_const _) (Filter.Eventually.of_forall (fun t => annulusKernel_le R b hb (z,t)))
    _ = (ν : Measure Segment).real A * C := by simp [integral_const,smul_eq_mul]
    _  ≤  C := mul_le_of_le_one_left hC (by
      have h := ENNReal.toReal_mono (measure_ne_top (ν : Measure Segment) univ)
        (measure_mono (Set.subset_univ A))
      simpa only [measure_univ,ENNReal.toReal_one,Measure.real] using h)

theorem annulus_limit (μ : ProbabilityMeasure Segment) (hfloor : potentialFloor μ ≠ ⊥)
    (x w R b : ℝ) (hw : 0 < w) (hx : HasDerivAt (sourceCDF μ) w x)
    (hR : 2  ≤  R) (hb0 : 0 < b) (hb1 : b < 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u, |u|  ≤  b →
      |annulusIntegral μ x h R u/localMass μ x h-annulusModel R u| < ε := by
  have hR0 : 0 < R := by linarith
  have hτ := (tangentProbability_tendsto μ hfloor x w hw hx).comp (radius_mul_tendsto R hR0)
  have hratio : Tendsto (fun h => localMass μ x (R*h)/localMass μ x h) (𝓝[>] 0) (𝓝 R) := by
    have h := local_relative_interval_mass μ hfloor x w (-R) R hw (by linarith) hx
    have hlim : (R-(-R))/2 = R := by ring
    rw [hlim] at h
    have he (r : ℝ) : sourceInterval (x-R*r) (x+R*r) =
        sourceInterval (x+r*(-R)) (x+r*R) := by
      congr 1 <;> ring
    simpa only [localMass,he] using h
  have hm : ∀ᶠ h : ℝ in 𝓝[>] 0,0 < localMass μ x h :=
    (eventually_local_mass_and_central_fraction μ hfloor x w hw hx 1 (by norm_num)).mono
      (fun h hh => hh.1)
  have hmR := (radius_mul_tendsto R hR0).eventually hm
  let C := ((1-b)^2)⁻¹
  have hC : 0 < C := inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hb1))
  intro ε hε
  let η := ε/(2*(R+C+2))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηeq : 2*(R+C+2)*η=ε := by dsimp [η]; field_simp
  have hr := hratio.eventually (Metric.ball_mem_nhds R (lt_min hη zero_lt_one))
  have hk := weak_exterior_kernel_filter (fun h => tangentProbability μ x (R*h))
    uniformSegmentProbability hτ (-(1/R)) (1/R)
    (uniformSegment_interval_null_frontier _ _ (by
      have hr : 0 < 1/R := one_div_pos.mpr hR0
      linarith))
    (annulusKernel R b) (continuous_annulusKernel R b hb1) η hη
  filter_upwards [self_mem_nhdsWithin,hm,hmR,hr,hk] with h hh hmh hmRh hrh hkh
  intro u hu
  have huz : u/b ∈ Segment := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos hb0]
    exact (div_le_one hb0).mpr hu
  let z : Segment := ⟨u/b,huz⟩
  have hzu : b*(z : ℝ)=u := by dsimp [z]; field_simp [hb0.ne']
  let a := localMass μ x (R*h)/localMass μ x h
  let J := ∫ t in (sourceInterval (-(1/R)) (1/R))ᶜ,
    annulusKernel R b (z,t) ∂(uniformSegmentProbability : Measure Segment)
  let Jh := ∫ t in (sourceInterval (-(1/R)) (1/R))ᶜ,
    annulusKernel R b (z,t) ∂(tangentProbability μ x (R*h) : Measure Segment)
  have hrhd : |a-R| < min η 1 := by
    have h0 := hrh
    first | rw [Metric.mem_ball, Real.dist_eq] at h0 | rw [Real.dist_eq] at h0
    exact h0
  have haη : |a-R| < η := hrhd.trans_le (min_le_left _ _)
  have ha1 : |a-R| < 1 := hrhd.trans_le (min_le_right _ _)
  have ha : |a|  ≤  R+1 := by
    have := abs_sub_le a R 0
    simp only [sub_zero,abs_of_pos hR0] at this
    linarith
  have hJ : |J|  ≤  C := exterior_kernel_bound uniformSegmentProbability R b hb1 z
  have hJh : |Jh-J| < η := hkh z
  have he : annulusIntegral μ x h R u/localMass μ x h-annulusModel R u =
      a*(Jh-J)+(a-R)*J := by
    have hn := annulusIntegral_tangent μ x h R b hh hR hb0.le hb1 hmRh z
    rw [hzu] at hn
    have hnJ := uniform_annulusKernel R b hR hb0.le hb1 z
    rw [hzu] at hnJ
    have hRJ : R*J=annulusModel R u := by dsimp [J]; rw [hnJ]; field_simp [hR0.ne']
    dsimp only [a,Jh]
    rw [hn,← hRJ]
    ring
  rw [he]
  calc
    _  ≤  |a| * |Jh-J|+|a-R| * |J| := by simpa only [abs_mul] using abs_add_le (a*(Jh-J)) ((a-R)*J)
    _  ≤  (R+1)*|Jh-J|+|a-R| * C := add_le_add
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hJ (abs_nonneg _))
    _ < (R+1)*η+η*C := add_lt_add
      (mul_lt_mul_of_pos_left hJh (by positivity)) (mul_lt_mul_of_pos_right haη hC)
    _ < ε := by nlinarith

theorem second_limit_of_annulus_tail (μ : ProbabilityMeasure Segment)
    (hfloor : potentialFloor μ ≠ ⊥) (x w K : ℝ) (hw : 0 < w)
    (hx : HasDerivAt (sourceCDF μ) w x) (hK : 0 < K)
    (htail : ∀ᶠ h : ℝ in 𝓝[>] 0,0 < localMass μ x h ∧
      ∀ R,2  ≤  R → ∀ u,|u|  ≤  1 → remoteSecondIntegral μ x h R u/localMass μ x h  ≤  K/R)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u, |u|  ≤  b →
      |limitFieldJet μ 2 x h u-1/(1-u^2)| < ε := by
  intro ε hε
  let R := 2+4*(K+2)/ε
  have hR : 2  ≤  R := by
    dsimp only [R]
    exact le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := by linarith
  have hsmall : (K+2)/R < ε/4 := by
    rw [div_lt_iff₀ hR0]
    dsimp [R]
    field_simp
    nlinarith
  filter_upwards [self_mem_nhdsWithin,htail,
    annulus_limit μ hfloor x w R b hw hx hR hb0 hb1 (ε/2) (half_pos hε)] with h hh ht hn
  intro u hu
  have hu1 : |u| < 1 := hu.trans_lt hb1
  have hpart := second_jet_partition μ x h R u hh hR hu1
  have hremote := ht.2 R hR u hu1.le
  have hnonneg : 0  ≤  remoteSecondIntegral μ x h R u/localMass μ x h := by
    unfold remoteSecondIntegral
    exact div_nonneg (integral_nonneg (fun _ => by positivity)) ht.1.le
  have hmodel := annulusModel_error R u hR hu1
  have hn' := hn u hu
  rw [hpart,add_div]
  have he : annulusIntegral μ x h R u/localMass μ x h+
      remoteSecondIntegral μ x h R u/localMass μ x h-1/(1-u^2) =
      (annulusIntegral μ x h R u/localMass μ x h-annulusModel R u)+
      (remoteSecondIntegral μ x h R u/localMass μ x h)+
      (annulusModel R u-1/(1-u^2)) := by ring
  rw [he]
  have htri := (abs_add_le
    ((annulusIntegral μ x h R u/localMass μ x h-annulusModel R u)+
      remoteSecondIntegral μ x h R u/localMass μ x h)
    (annulusModel R u-1/(1-u^2))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_of_nonneg hnonneg] at htri
  have hsum : K/R+2/R=(K+2)/R := by ring
  linarith

theorem ae_minimum_second_small_scale (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,x ∉ highPotentialRegion μ →
      ∀ b,0 < b → b < 1 → ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∀ u,|u|  ≤  b → |limitFieldJet μ 2 x h u-1/(1-u^2)| < ε := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_positive_CDF_derivative_on_minimum μ,ae_minimum_remote_second_tail μ]
    with x hx hder htail
  intro hnot b hb0 hb1
  have hfloor : potentialFloor μ ≠ ⊥ := by
    intro hbot
    exact hnot (by rw [highPotentialRegion_of_floor_bot μ hbot]; exact hx)
  obtain ⟨hd,hw⟩ := hder hnot
  obtain ⟨K,hK,hKtail⟩ := htail hnot
  exact second_limit_of_annulus_tail μ hfloor x (sourceDensity μ x) K hw hd hK hKtail b hb0 hb1

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

theorem ae_minimum_small_scale_field (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,x ∉ highPotentialRegion μ →
      ∀ b,0 < b → b < 1 → ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 < localMass μ x h ∧
        ∀ j : Fin 3,∀ u,|u|  ≤  b → |limitFieldJet μ j x h u-modelJet j u| < ε := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_minimum_samples μ,
    ae_minimum_second_small_scale μ,ae_positive_CDF_derivative_on_minimum μ]
    with x hxseg hsample hsecond hder
  intro hnot b hb0 hb1 ε hε
  have hfloor : potentialFloor μ ≠ ⊥ := by
    intro hbot
    exact hnot (by rw [highPotentialRegion_of_floor_bot μ hbot]; exact hxseg)
  obtain ⟨hxM,hsample'⟩ := hsample hnot
  obtain ⟨hd,hw⟩ := hder hnot
  have hmass : ∀ᶠ h : ℝ in 𝓝[>] 0,0 < localMass μ x h :=
    (eventually_local_mass_and_central_fraction μ hfloor x (sourceDensity μ x)
      hw hd 1 (by norm_num)).mono (fun _ hh => hh.1)
  let B := max b (1/2 : ℝ)
  have hB0 : 0 < B := hb0.trans_le (le_max_left _ _)
  have hB1 : B < 1 := max_lt hb1 (by norm_num)
  have hbB : b  ≤  B := le_max_left _ _
  have hhalf : (1/2 : ℝ)  ≤  B := le_max_right _ _
  have hBsq : B^2  ≤  1 := by nlinarith
  let δ := ε/64
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδε : 64*δ=ε := by dsimp [δ]; ring
  filter_upwards [self_mem_nhdsWithin,hmass,
    hsecond hnot B hB0 hB1 δ hδ,hsample' δ hδ]
    with h hh hm hs hsam
  obtain ⟨u,hu,v,hv,huM,hvM,huL,hvL⟩ := hsam
  have hub : |u|  ≤  B := by apply abs_le.mpr; constructor <;> linarith [hu.1,hu.2]
  have hvb : |v|  ≤  B := by apply abs_le.mpr; constructor <;> linarith [hv.1,hv.2]
  have hu1 : |u| < 1 := hub.trans_lt hB1
  have hv1 : |v| < 1 := hvb.trans_lt hB1
  have haff := field_affine_error μ x h B δ hh hB0.le hB1 hδ.le
    (fun z hz => (hs z hz).le)
  have heu : |affineRemainder μ x h u|  ≤  δ :=
    (haff.2 u hub).trans (by nlinarith)
  have hev : |affineRemainder μ x h v|  ≤  δ :=
    (haff.2 v hvb).trans (by nlinarith)
  have heq := minimum_sample_slope_identity μ hfloor x h u v hh hu1 hv1 hm hxM.2.2
    huM.2.2 hvM.2.2 (huM.2.1.trans hvM.2.1.symm)
  have hβ := slope_bound_two_samples (affineSlope μ x h) u v
    (affineRemainder μ x h u) (affineRemainder μ x h v)
    (potential (tangentProbability μ x h) u-(extrnalField u-1))
    (potential (tangentProbability μ x h) v-(extrnalField v-1)) δ δ (1/4)
    (by norm_num) (by linarith [hu.2,hv.1]) hδ.le hδ.le heu hev huL.le hvL.le heq
  have hβ' : |affineSlope μ x h|  ≤  16*δ := by linarith
  refine ⟨hm,?_⟩
  intro j z hz
  have hzB : |z|  ≤  B := hz.trans hbB
  have hz1 : |z|  ≤  1 := hzB.trans hB1.le
  fin_cases j
  · change |limitFieldJet μ 0 x h z-extrnalField z| < ε
    have he : limitFieldJet μ 0 x h z-extrnalField z =
        affineRemainder μ x h z+affineSlope μ x h*z := by unfold affineRemainder; ring
    rw [he]
    have htri := abs_add_le (affineRemainder μ x h z) (affineSlope μ x h*z)
    rw [abs_mul] at htri
    have hez : |affineRemainder μ x h z|  ≤  δ :=
      (haff.2 z hzB).trans (by nlinarith)
    have hbz : |affineSlope μ x h| * |z|  ≤  16*δ := by
      exact (mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)).trans (by simpa using hβ')
    linarith
  · change |limitFieldJet μ 1 x h z-Real.artanh z| < ε
    have htri := abs_add_le
      (limitFieldJet μ 1 x h z-Real.artanh z-affineSlope μ x h) (affineSlope μ x h)
    have hez := haff.1 z hzB
    have he : limitFieldJet μ 1 x h z-Real.artanh z-affineSlope μ x h+affineSlope μ x h =
        limitFieldJet μ 1 x h z-Real.artanh z := by ring
    rw [he] at htri
    nlinarith
  · change |limitFieldJet μ 2 x h z-1/(1-z^2)| < ε
    exact (hs z hzB).trans (by linarith)

theorem ae_minimum_C2_model (μ : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂baseMeasure,x ∉ highPotentialRegion μ →
      ∀ b,0 < b → b < 1 → ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 < localMass μ x h ∧ ∀ u,|u|  ≤  b →
          |limitFieldJet μ 0 x h u-extrnalField u| < ε ∧
          |limitFieldJet μ 1 x h u-Real.artanh u| < ε ∧
          |limitFieldJet μ 2 x h u-1/(1-u^2)| < ε := by
  filter_upwards [ae_minimum_small_scale_field μ] with x hx
  intro hn b hb0 hb1 ε hε
  filter_upwards [hx hn b hb0 hb1 ε hε] with h hh
  exact ⟨hh.1,fun u hu => ⟨hh.2 0 u hu,hh.2 1 u hu,hh.2 2 u hu⟩⟩

end Erdos1152.V5
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Erdos1152.V5
open V4

theorem inside_card_tendsto_atTop (X : NodeArray) (rows : ℕ → ℕ)
    (hrows : Tendsto rows atTop atTop) (μ : ProbabilityMeasure Segment)
    (hμ : Tendsto (fun k => V3.empiricalProbability X (rows k)) atTop (𝓝 μ))
    (hfloor : potentialFloor μ ≠ ⊥) (x h : ℝ) (hh : 0 < h)
    (hm : 0 < localMass μ x h) (S : Finset Segment) :
    Tendsto (fun k => (insideNodes (unassignedNodes X S (rows k)) x h).card) atTop atTop := by
  have hf := insideNodes_fraction_tendsto X rows hrows μ hμ hfloor x h hh S
  apply Filter.tendsto_atTop.mpr
  intro L
  obtain ⟨N,hN⟩ := exists_nat_gt ((L : ℝ)/(localMass μ x h/2))
  have hhalf : 0 < localMass μ x h/2 := half_pos hm
  have hL : (L : ℝ) < (localMass μ x h/2)*N := by
    have := (div_lt_iff₀ hhalf).mp hN
    nlinarith
  have he := hf.eventually (lt_mem_nhds (half_lt_self hm))
  filter_upwards [he,hrows.eventually (eventually_ge_atTop N)] with k hk hNk
  have hn : (N : ℝ)  ≤  (rows k : ℝ) := by exact_mod_cast hNk
  have hr := (lt_div_iff₀ (by positivity : 0 < (rows k+1 : ℝ))).mp hk
  have hcard : (L : ℝ) < (insideNodes (unassignedNodes X S (rows k)) x h).card := by
    change (localMass μ x h/2)*(rows k+1 : ℝ)<_ at hr
    nlinarith
  exact le_of_lt (by exact_mod_cast hcard)

theorem ae_minimum_choose_field_scale (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ)/(n+1 : ℝ)) atTop (𝓝 0))
    (ρ : ℕ) (hρ : 0 < ρ) (b δ : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hδ : 0 < δ) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1),x ∉ canonicalHighRegion X →
      ∀ ε > (0 : ℝ),∃ h : ℝ,0 < h ∧ h  ≤  ε ∧ -1 < x-h ∧ x+h < 1 ∧
        0 < localMass (canonicalMeasure X) x h ∧
        ∀ S : Finset Segment,
          (∀ᶠ k in atTop,
            0 < (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card ∧
            ((insideNodes (unassignedNodes X S (canonicalRows X k)) x (h/4)).card : ℝ)  ≤ 
              (1/4+1/(16*(ρ : ℝ)))*(insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card ∧
            ∀ j : Fin 3,∀ u ∈ Icc (-b) b,
              |finiteFieldJet j (unassignedNodes X S (canonicalRows X k)) x h u-modelJet j u| < δ) ∧
          Tendsto (fun k => (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card)
            atTop atTop ∧
          Tendsto (fun k => ((r (canonicalRows X k) : ℝ)+S.card)/
            (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card) atTop (𝓝 0) := by
  let μ := canonicalMeasure X
  have hfield := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self :
    Ioo (-1 : ℝ) 1  ⊆  Segment) (ae_minimum_small_scale_field μ)
  have hder := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self :
    Ioo (-1 : ℝ) 1  ⊆  Segment) (ae_positive_CDF_derivative_on_minimum μ)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hfield,hder] with x hx hfx hdx
  intro hnot ε hε
  have hnot' : x ∉ highPotentialRegion μ := hnot
  have hf : potentialFloor μ ≠ ⊥ := by
    intro hbot
    exact hnot' (by rw [highPotentialRegion_of_floor_bot μ hbot]; exact ⟨hx.1.le,hx.2.le⟩)
  obtain ⟨hd,hw⟩ := hdx hnot'
  have hcm := eventually_local_mass_and_central_fraction μ hf x (sourceDensity μ x) hw hd ρ hρ
  have hmod := hfx hnot' b hb0 hb1 (δ/2) (half_pos hδ)
  let η := min ε (min (x+1) (1-x))
  have hη : 0 < η := lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0,h < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  have hpositive : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hsmallh,hcmh,hmodh⟩ :=
    (hpositive.and (hsmall.and (hcm.and hmod))).exists
  have hm : 0 < localMass μ x h := hmodh.1
  refine ⟨h,hh,hsmallh.le.trans (min_le_left _ _),?_,?_,hm,?_⟩
  · have ht := hsmallh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have ht := hsmallh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  intro S
  have hgrowth := inside_card_tendsto_atTop X (canonicalRows X) (canonicalRows_tendsto X)
    μ (canonicalMeasure_weak X) hf x h hh hm S
  have hcount := central_node_fraction_tendsto X (canonicalRows X) (canonicalRows_tendsto X)
    μ (canonicalMeasure_weak X) hf x h hh hm S
  have hjet := finiteFieldJet_tendsto_uniform X (canonicalRows X) (canonicalRows_tendsto X)
    μ (canonicalMeasure_weak X) hf x h b hh hb0 hb1 hm S (δ/2) (half_pos hδ)
  have hmargin : (μ : Measure Segment).real (sourceInterval (x-h/4) (x+h/4))/
      localMass μ x h < 1/4+1/(16*(ρ : ℝ)) := by
    have hρ' : (0 : ℝ)<ρ := Nat.cast_pos.mpr hρ
    have hgap : (1 : ℝ)/(32*ρ) < 1/(16*ρ) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith
    dsimp only [localMass]
    linarith [hcmh.2]
  refine ⟨?_,hgrowth,local_excess_fraction_tendsto X r hr (canonicalRows X)
    (canonicalRows_tendsto X) μ (canonicalMeasure_weak X) hf x h hh hm S⟩
  filter_upwards [hgrowth.eventually (eventually_ge_atTop 1),
    hcount.eventually (gt_mem_nhds hmargin),hjet] with k hsk hck hjk
  have hs : 0 < (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card := by omega
  have hsR : (0 : ℝ) < (insideNodes (unassignedNodes X S (canonicalRows X k)) x h).card :=
    Nat.cast_pos.mpr hs
  refine ⟨hs,((div_lt_iff₀ hsR).mp hck).le,?_⟩
  intro j u hu
  have he := hmodh.2 j u (abs_le.mpr hu)
  have hj := hjk j u hu
  exact (abs_sub_le
    (finiteFieldJet j (unassignedNodes X S (canonicalRows X k)) x h u)
    (limitFieldJet μ j x h u) (modelJet j u)).trans_lt (by linarith)

end Erdos1152.V5
end

section
noncomputable section
open Real Set
namespace Erdos1152.V5
open V4

def microCoordinate (s : ℕ) (x h y z : ℝ) : ℝ := (s:ℝ)*((z-x)/h-y)/2

def countingNodes (Y : Finset ℝ) (x h y : ℝ) (ρ : ℕ) : Finset ℝ :=
  let s := (insideNodes Y x h).card
  (insideNodes Y x h).filter (fun z => microCoordinate s x h y z∈Ico (-(ρ:ℝ)) ρ)

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial MeasureTheory Finset
namespace Erdos1152.V5
open V4

def numberOfBoxes (s ρ : ℕ) : ℕ := s/(8*ρ)-1

def boxLeft (s ρ i : ℕ) : ℝ := -(s:ℝ)/8+2*(ρ:ℝ)*((i:ℝ)+1)
def boxCenter (s ρ i : ℕ) : ℝ := boxLeft s ρ i+ρ
def normalizedCenter (s ρ i : ℕ) : ℝ := 2*boxCenter s ρ i/(s:ℝ)

def goodBoxes (Y : Finset ℝ) (x h : ℝ) (ρ : ℕ) : Finset ℕ :=
  let s := (insideNodes Y x h).card
  (range (numberOfBoxes s ρ)).filter
    (fun i => (countingNodes Y x h (normalizedCenter s ρ i) ρ).card ≤ 2*ρ+1)

theorem box_geometry (s ρ i : ℕ) (hs : 0 < s) (hρ : 0<ρ)
    (hi : i < numberOfBoxes s ρ) :
    -(s:ℝ)/8 < boxLeft s ρ i ∧ boxLeft s ρ i+2*ρ ≤ (s:ℝ)/8 ∧
    |normalizedCenter s ρ i| ≤ 1/4 := by
  have hq : i+2 ≤ s/(8*ρ) := by unfold numberOfBoxes at hi; omega
  have hmul := (Nat.mul_le_mul_right (8*ρ) hq).trans (Nat.div_mul_le_self s (8*ρ))
  have hmulR : ((i:ℝ)+2)*(8*(ρ:ℝ)) ≤ s := by exact_mod_cast hmul
  have hρR : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hlo : -(s:ℝ)/8 < boxLeft s ρ i := by
    unfold boxLeft
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ)  ≤  i)]
  have hhi : boxLeft s ρ i+2*ρ ≤ (s:ℝ)/8 := by unfold boxLeft; nlinarith
  refine ⟨hlo,hhi,?_⟩
  apply abs_le.mpr
  unfold normalizedCenter boxCenter
  constructor
  · rw [le_div_iff₀ hsR]; linarith
  · rw [div_le_iff₀ hsR]; linarith

theorem box_micro_membership (s ρ i : ℕ) (x h z : ℝ) (hs : 0 < s) :
    microCoordinate s x h (normalizedCenter s ρ i) z∈Ico (-(ρ:ℝ)) ρ ↔
      (s:ℝ)*(z-x)/h/2∈Ico (boxLeft s ρ i) (boxLeft s ρ i+2*ρ) := by
  have hsR : (s:ℝ)≠0 := by exact_mod_cast hs.ne'
  have he : microCoordinate s x h (normalizedCenter s ρ i) z=
      (s:ℝ)*(z-x)/h/2-boxCenter s ρ i := by
    unfold microCoordinate normalizedCenter
    field_simp
  rw [he]
  unfold boxCenter
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem countingNodes_central_subset (Y : Finset ℝ) (x h : ℝ) (ρ i : ℕ)
    (hh : 0 < h) (hs : 0 < (insideNodes Y x h).card) (hρ : 0<ρ)
    (hi : i < numberOfBoxes (insideNodes Y x h).card ρ) :
    countingNodes Y x h (normalizedCenter (insideNodes Y x h).card ρ i) ρ  ⊆ 
      insideNodes Y x (h/4) := by
  intro z hz
  have hzY := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
  have hzbox := (box_micro_membership (insideNodes Y x h).card ρ i x h z hs).mp
    (Finset.mem_filter.mp hz).2
  have hg := box_geometry (insideNodes Y x h).card ρ i hs hρ hi
  have hsR : 0 < ((insideNodes Y x h).card:ℝ) := by exact_mod_cast hs
  have hzlo : -((insideNodes Y x h).card:ℝ)/8<
      ((insideNodes Y x h).card:ℝ)*(z-x)/h/2 := hg.1.trans_le hzbox.1
  have hzhi := hzbox.2.trans_le hg.2.1
  have hp : 0 < ((insideNodes Y x h).card:ℝ)/h := div_pos hsR hh
  refine Finset.mem_filter.mpr ⟨hzY,?_⟩
  constructor
  · have hx : -(h/4) < z-x := by
      have hclear := (lt_div_iff₀ hh).mp (show -((insideNodes Y x h).card:ℝ)/4<
        ((insideNodes Y x h).card:ℝ)*(z-x)/h by linarith)
      nlinarith
    linarith
  · have hx : z-x < h/4 := by
      have hclear := (div_lt_iff₀ hh).mp (show ((insideNodes Y x h).card:ℝ)*(z-x)/h<
        ((insideNodes Y x h).card:ℝ)/4 by linarith)
      nlinarith
    linarith

theorem countingNodes_disjoint (Y : Finset ℝ) (x h : ℝ) (ρ : ℕ)
    (hs : 0 < (insideNodes Y x h).card) (hρ : 0<ρ) (i j : ℕ) (hij : i≠j) :
    Disjoint (countingNodes Y x h (normalizedCenter (insideNodes Y x h).card ρ i) ρ)
      (countingNodes Y x h (normalizedCenter (insideNodes Y x h).card ρ j) ρ) := by
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  have hi := (box_micro_membership (insideNodes Y x h).card ρ i x h z hs).mp (mem_filter.mp hzi).2
  have hj := (box_micro_membership (insideNodes Y x h).card ρ j x h z hs).mp (mem_filter.mp hzj).2
  have hρR : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hijR : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_iff.mpr hij)
    have he : boxLeft (insideNodes Y x h).card ρ i+2*ρ ≤ boxLeft (insideNodes Y x h).card ρ j := by
      unfold boxLeft; nlinarith
    linarith [hi.2,hj.1]
  · have hjiR : (j:ℝ)+1  ≤  i := by exact_mod_cast (Nat.succ_le_iff.mpr hji)
    have he : boxLeft (insideNodes Y x h).card ρ j+2*ρ ≤ boxLeft (insideNodes Y x h).card ρ i := by
      unfold boxLeft; nlinarith
    linarith [hj.2,hi.1]

theorem goodBoxes_card_lower (Y : Finset ℝ) (x h : ℝ) (ρ : ℕ)
    (hh : 0 < h) (hs : 0 < (insideNodes Y x h).card) (hρ : 0<ρ)
    (hcentral : ((insideNodes Y x (h/4)).card:ℝ) ≤ 
      (1/4+1/(16*(ρ:ℝ)))*(insideNodes Y x h).card) :
    3*((insideNodes Y x h).card:ℝ)/(32*ρ*(ρ+1))-2 ≤ (goodBoxes Y x h ρ).card := by
  let s := (insideNodes Y x h).card
  let I := range (numberOfBoxes s ρ)
  let bad := I.filter (fun i => 2*ρ+1 < (countingNodes Y x h (normalizedCenter s ρ i) ρ).card)
  let C := fun i => countingNodes Y x h (normalizedCenter s ρ i) ρ
  have hdisj : (bad:Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj hij
    exact countingNodes_disjoint Y x h ρ hs hρ i j hij
  have hsub : bad.biUnion C ⊆ insideNodes Y x (h/4) := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
    exact countingNodes_central_subset Y x h ρ i hh hs hρ
      (mem_range.mp (mem_filter.mp hi).1) hzi
  have hsum : (∑i∈bad,(C i).card) ≤ (insideNodes Y x (h/4)).card := by
    rw [←Finset.card_biUnion hdisj]
    exact card_le_card hsub
  have hbad : (2*ρ+2)*bad.card ≤ (insideNodes Y x (h/4)).card := by
    have hc := Finset.sum_le_sum (s:=bad) (fun i hi =>
      show 2*ρ+2 ≤ (C i).card from Nat.succ_le_iff.mpr (mem_filter.mp hi).2)
    simp only [sum_const,nsmul_eq_mul] at hc
    calc
      _  ≤  ∑ i ∈ bad, (C i).card := by simpa [Nat.mul_comm] using hc
      _  ≤  _ := hsum
  have hpartition : (goodBoxes Y x h ρ).card+bad.card=numberOfBoxes s ρ := by
    have he : I.filter (fun i => ¬ (C i).card ≤ 2*ρ+1)=bad := by ext i; simp [bad,C]
    simpa [goodBoxes,s,I,he] using card_filter_add_card_filter_not (s:=I) (p:=fun i => (C i).card ≤ 2*ρ+1)
  have hj : (s:ℝ)/(8*ρ)-2 ≤ numberOfBoxes s ρ := by
    have hρN : 0 < 8*ρ := by omega
    have hdiv : s < (s/(8*ρ)+1)*(8*ρ) := by
      simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ s hρN
    have hcast : (s:ℝ) < ((s/(8*ρ):ℕ):ℝ)*(8*ρ)+8*ρ := by
      have hcast' : (s:ℝ) < (((s/(8*ρ):ℕ):ℝ)+1)*(8*(ρ:ℝ)) := by
        exact_mod_cast hdiv
      nlinarith
    have hq : s/(8*ρ) ≤ numberOfBoxes s ρ+1 := by dsimp [numberOfBoxes]; omega
    have hqR : ((s/(8*ρ):ℕ):ℝ) ≤ (numberOfBoxes s ρ:ℝ)+1 := by exact_mod_cast hq
    have hρR : 0 < (ρ:ℝ) := by exact_mod_cast hρ
    have he : (s:ℝ)/(8*ρ) ≤ (numberOfBoxes s ρ:ℝ)+2 := by
      rw [div_le_iff₀ (by positivity : 0 < 8*(ρ:ℝ))]
      nlinarith
    linarith
  have hbadR : (2*(ρ:ℝ)+2)*bad.card ≤ (insideNodes Y x (h/4)).card := by exact_mod_cast hbad
  have hpartitionR : ((goodBoxes Y x h ρ).card:ℝ)+bad.card=numberOfBoxes s ρ := by exact_mod_cast hpartition
  have hρR : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have he : (s:ℝ)/(8*ρ)-(1/4+1/(16*(ρ:ℝ)))*s/(2*ρ+2)=
      3*(s:ℝ)/(32*ρ*(ρ+1)) := by field_simp; ring
  rw [←he]
  have hbadbound := (le_div_iff₀' (by positivity : 0 < 2*(ρ:ℝ)+2)).mpr
    (hbadR.trans hcentral)
  linarith

theorem exists_large_residue_class (G : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    ∃j < q,((G.card:ℝ)/(q:ℝ)) ≤ (G.filter (fun i => i %q=j)).card := by
  have hcard : (range q).card • ((G.card:ℝ)/(q:ℝ)) ≤ (G.card:ℝ) := by
    simp only [card_range,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q:ℝ)≠0)]
  obtain ⟨j,hj,hjcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=G) (t:=range q) (f:=fun i => i %q) (b:=(G.card:ℝ)/(q:ℝ))
    (fun i hi => mem_range.mpr (Nat.mod_lt i hq))
    (nonempty_range_iff.mpr hq.ne') hcard
  exact ⟨j,mem_range.mp hj,hjcard⟩

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Finset
namespace Erdos1152.V5

private theorem div_lt_of_lt_of_same_mod (u v q : ℕ) (huv : u < v) (hmod : u %q=v %q) :
    u/q < v/q := by
  have hle : u / q  ≤  v / q := Nat.div_le_div_right huv.le
  by_contra hnot
  have he : u/q=v/q := Nat.le_antisymm hle (le_of_not_gt hnot)
  have hu := Nat.mod_add_div u q
  have hv := Nat.mod_add_div v q
  rw [hmod,he] at hu
  omega

private theorem same_mod_gap (u v q : ℕ) (hq : 0 < q) (huv : u≠v) (hmod : u %q=v %q) :
    (q:ℝ) ≤ |(u:ℝ)-(v:ℝ)| := by
  have hu : ((u %q:ℕ):ℝ)+(q:ℝ)*(u/q:ℕ)=u := by exact_mod_cast Nat.mod_add_div u q
  have hv : ((v %q:ℕ):ℝ)+(q:ℝ)*(v/q:ℕ)=v := by exact_mod_cast Nat.mod_add_div v q
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  rcases lt_or_gt_of_ne huv with huv | hvu
  · have hd := div_lt_of_lt_of_same_mod u v q huv hmod
    have hdR : ((u/q:ℕ):ℝ)+1 ≤ (v/q:ℕ) := by exact_mod_cast Nat.succ_le_iff.mpr hd
    have huvR : (u:ℝ) < v := by exact_mod_cast huv
    rw [abs_of_neg (by linarith),hmod] at *
    nlinarith
  · have hd := div_lt_of_lt_of_same_mod v u q hvu hmod.symm
    have hdR : ((v/q:ℕ):ℝ)+1 ≤ (u/q:ℕ) := by exact_mod_cast Nat.succ_le_iff.mpr hd
    have huvR : (v:ℝ) < u := by exact_mod_cast hvu
    rw [abs_of_pos (by linarith),hmod] at *
    nlinarith

theorem selected_centers (s ρ q K : ℕ) (hρ : 0<ρ) (hq : 0 < q)
    (e : Fin K→ℕ) (he : StrictMono e) (hmod : ∀i j,e i %q=e j %q) :
    StrictMono (fun i => boxCenter s ρ (e i)) ∧
      ∀i j,(2*(ρ:ℝ)*q)*|(i.val:ℝ)-(j.val:ℝ)| ≤ 
        |boxCenter s ρ (e i)-boxCenter s ρ (e j)| := by
  have hρR : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have hmono : StrictMono (fun i => boxCenter s ρ (e i)) := by
    intro i j hij
    have heR : (e i:ℝ) < e j := by exact_mod_cast he hij
    dsimp [boxCenter,boxLeft]
    nlinarith
  refine ⟨hmono,?_⟩
  cases K with
  | zero => intro i; exact Fin.elim0 i
  | succ K =>
    apply separated_mono_gap _ (2*(ρ:ℝ)*q) hmono
    intro i j hij
    have hg := same_mod_gap (e i) (e j) q hq (he.injective.ne hij) (hmod i j)
    have hid : boxCenter s ρ (e i)-boxCenter s ρ (e j)=2*(ρ:ℝ)*((e i:ℝ)-(e j:ℝ)) := by
      dsimp [boxCenter,boxLeft]; ring
    rw [hid,abs_mul,abs_of_pos (by positivity : 0 < 2*(ρ:ℝ))]
    exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem exists_packet_stride (ρ : ℕ) (hρ : 0<ρ) (T D : ℝ) (hT : 0 < T) (hD : 0 < D) :
    ∃q:ℕ,0 < q ∧ 4*T ≤ 2*(ρ:ℝ)*q ∧ 4*(ρ:ℝ) ≤ 2*(ρ:ℝ)*q ∧
      32*D/(2*(ρ:ℝ)*q)^3 ≤ 1/4 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (max (4*T) (128*D+1)))
  have hq2 : (2:ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hqT : 4*T < (q:ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq
  have hqD : 128*D+1 < (q:ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq
  have hρR : (1:ℝ) ≤ ρ := by exact_mod_cast hρ
  have hL : 1 ≤ 2*(ρ:ℝ)*q := by nlinarith
  have hLcube : 2*(ρ:ℝ)*q ≤ (2*(ρ:ℝ)*q)^3 := by nlinarith [sq_nonneg (2*(ρ:ℝ)*q-1)]
  refine ⟨q,by exact_mod_cast (show (0:ℝ) < q by linarith),by nlinarith,by nlinarith,?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (2*(ρ:ℝ)*q)^3)]
  nlinarith

end Erdos1152.V5
end
end

section
noncomputable section
open Real Finset
namespace Erdos1152.V5

private theorem cube_sum_bound (N : ℕ) :
    (∑n∈range N,(1:ℝ)/((n:ℝ)+1)^3) ≤ 2-2/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have hpoint : (1:ℝ)/((N:ℝ)+1)^3 ≤ 2/(((N:ℝ)+1)*((N:ℝ)+2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N:ℝ),
        pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 3]
    have he : (2-2/((N:ℝ)+1))+2/(((N:ℝ)+1)*((N:ℝ)+2))=
        2-2/(((N+1:ℕ):ℝ)+1) := by push_cast; field_simp; ring
    exact (add_le_add ih hpoint).trans_eq he

private theorem integer_distance_cube_sum (K i : ℕ) (hi : i < K) :
    (∑j∈range K,if j=i then (0:ℝ) else 1/|(j:ℝ)-(i:ℝ)|^3) ≤ 4 := by
  have hK : K=(i+1)+(K-i-1) := by omega
  rw [hK,sum_range_add,sum_range_succ]
  simp only [ite_true, add_zero]
  have hleft : (∑j∈range i,if j=i then (0:ℝ) else 1/|(j:ℝ)-(i:ℝ)|^3)=
      ∑j∈range i,(1:ℝ)/((j:ℝ)+1)^3 := by
    rw [←sum_range_reflect (fun j:ℕ => (1:ℝ)/((j:ℝ)+1)^3) i]
    apply sum_congr rfl
    intro j hj
    have hji := mem_range.mp hj
    have hjiR : (j:ℝ) < i := by exact_mod_cast hji
    have hsub : ((i-1-j:ℕ):ℝ)+1=(i:ℝ)-(j:ℝ) := by
      rw [Nat.cast_sub (by omega : j  ≤  i-1), Nat.cast_sub (by omega : 1  ≤  i)]
      push_cast
      ring
    rw [if_neg (by omega),abs_of_neg (by linarith),hsub]
    ring
  have hright : (∑j∈range (K-i-1),if i+1+j=i then (0:ℝ) else 1/|((i+1+j:ℕ):ℝ)-(i:ℝ)|^3)=
      ∑j∈range (K-i-1),(1:ℝ)/((j:ℝ)+1)^3 := by
    apply sum_congr rfl
    intro j hj
    rw [if_neg (by omega)]
    push_cast
    have he : (i:ℝ)+1+j-i=(j:ℝ)+1 := by ring
    rw [he,abs_of_pos (by positivity)]
  rw [hleft,hright]
  have hl := cube_sum_bound i
  have hr := cube_sum_bound (K-i-1)
  linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (i:ℝ)+1),
    div_nonneg (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ ((K-i-1:ℕ):ℝ)+1)]

theorem fin_distance_cube_sum (K : ℕ) (i : Fin K) :
    (∑j∈(univ:Finset (Fin K)).erase i,(1:ℝ)/|(j.val:ℝ)-(i.val:ℝ)|^3) ≤ 4 := by
  have he : (∑j∈(univ:Finset (Fin K)).erase i,(1:ℝ)/|(j.val:ℝ)-(i.val:ℝ)|^3)=
      ∑j:Fin K,if j.val=i.val then (0:ℝ) else 1/|(j.val:ℝ)-(i.val:ℝ)|^3 := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, add_zero]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (fun he => (mem_erase.mp hj).1 (Fin.ext he))]
  rw [he, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if j = i.val then (0:ℝ) else 1 / |(j:ℝ)-(i.val:ℝ)|^3) K]
  exact integer_distance_cube_sum K i.val i.isLt

theorem fin_index_distance_ge_one {K : ℕ} {i j : Fin K} (hij : i≠j) :
    (1:ℝ) ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
  have hn : i.val≠j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · have hr : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    rw [abs_of_neg (by linarith)]
    linarith
  · have hr : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    rw [abs_of_pos (by linarith)]
    linarith

theorem cubic_cross_sum {K : ℕ} (c : Fin K→ℝ) (f : Fin K→ℝ→ℝ)
    (L T D : ℝ) (hL : 0 < L) (hT : 0 < T) (hD : 0 ≤ D) (hLT : 4*T ≤ L)
    (hsep : ∀i j,L*|(i.val:ℝ)-(j.val:ℝ)| ≤ |c i-c j|)
    (i : Fin K) (z : ℝ)
    (htail : ∀j,2*T ≤ |z-c j|→|f j z| ≤ D/|z-c j|^3) (hnear : ∀j,|z-c i| ≤ |z-c j|) :
    (∑j∈(univ:Finset (Fin K)).erase i,|f j z|) ≤ 32*D/L^3 := by
  have hpoint (j : Fin K) (hji : j≠i) :
      |f j z| ≤ (8*D/L^3)*(1/|(j.val:ℝ)-(i.val:ℝ)|^3) := by
    have hidx := fin_index_distance_ge_one hji
    have htri : |c j-c i| ≤ 2*|z-c j| := by
      have hh := abs_sub_le (c j) z (c i)
      rw [abs_sub_comm (c j) z] at hh
      linarith [hnear j]
    have hdist : L*|(j.val:ℝ)-(i.val:ℝ)|/2 ≤ |z-c j| := by linarith [hsep j i]
    have hfar : 2*T ≤ |z-c j| := by nlinarith
    have hpos : 0 < L*|(j.val:ℝ)-(i.val:ℝ)|/2 := by positivity
    have hcub := pow_le_pow_left₀ hpos.le hdist 3
    apply (htail j hfar).trans
    calc
      D/|z-c j|^3 ≤ D/(L*|(j.val:ℝ)-(i.val:ℝ)|/2)^3 :=
        div_le_div_of_nonneg_left hD (pow_pos hpos 3) hcub
      _=(8*D/L^3)*(1/|(j.val:ℝ)-(i.val:ℝ)|^3) := by field_simp; ring
  have hsum := sum_le_sum (s:=(univ:Finset (Fin K)).erase i)
    (fun j hj => hpoint j (mem_erase.mp hj).1)
  rw [←mul_sum] at hsum
  have hh := mul_le_mul_of_nonneg_left (fin_distance_cube_sum K i) (by positivity : 0 ≤ 8*D/L^3)
  exact hsum.trans (hh.trans_eq (by ring))

theorem own_center_nearest {K : ℕ} (c : Fin K→ℝ) (L ρ : ℝ) (hρ : 0 ≤ ρ) (hL : 2*ρ ≤ L)
    (hsep : ∀i j,L*|(i.val:ℝ)-(j.val:ℝ)| ≤ |c i-c j|)
    (i : Fin K) (z : ℝ) (hz : |z-c i| ≤ ρ) : ∀j,|z-c i| ≤ |z-c j| := by
  intro j
  by_cases hji : j=i
  · simpa [hji]
  · have hidx := fin_index_distance_ge_one hji
    have htri : |c j-c i| ≤ |z-c j|+|z-c i| := by
      simpa [abs_sub_comm (c j) z] using abs_sub_le (c j) z (c i)
    have hLs : L ≤ L*|(j.val:ℝ)-(i.val:ℝ)| := by nlinarith
    linarith [hsep j i]

theorem exists_nearest_center {K : ℕ} (hK : 0 < K) (c : Fin K→ℝ) (z : ℝ) :
    ∃i:Fin K,∀j,|z-c i| ≤ |z-c j| := by
  letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (univ:Finset (Fin K)) (fun i => |z-c i|) univ_nonempty
  exact ⟨i,fun j => hmin j (mem_univ j)⟩

end Erdos1152.V5
end
end

section
open Polynomial Finset
open Set (Ioo)

namespace Erdos1152

theorem retained_positions (K : ℕ) (S : Finset ℕ) (hS : S  ⊆  range K) :
    2 * S.card  ≤  K + 1 + (S.filter fun i => i + 1 ∈ S).card := by
  let T := S.image Nat.succ
  have hT : T.card = S.card := card_image_of_injective _ Nat.succ_injective
  have hu : S ∪ T  ⊆  range (K + 1) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · have := mem_range.mp (hS hi)
      simp only [mem_range]
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have := mem_range.mp (hS hj)
      simp only [mem_range]
      omega
  have hi : S ∩ T = (S.filter fun i => i + 1 ∈ S).image Nat.succ := by
    ext i
    simp only [mem_inter, T, mem_image, mem_filter]
    constructor
    · rintro ⟨hi, j, hj, rfl⟩
      exact ⟨j, ⟨hj, hi⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
      exact ⟨hj', j, hj, rfl⟩
  have hc := card_union_add_card_inter S T
  have hb := card_le_card hu
  rw [hi, card_image_of_injective _ Nat.succ_injective, hT] at hc
  simp only [card_range] at hb
  omega

theorem exists_root_between (q : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : q.eval a * q.eval b < 0) :
    ∃ z ∈ Ioo a b, q.eval z = 0 := by
  rcases mul_neg_iff.mp h with h | h
  · exact intermediate_value_Ioo' hab.le q.continuous.continuousOn ⟨h.2, h.1⟩
  · exact intermediate_value_Ioo hab.le q.continuous.continuousOn h

theorem sign_changes_le_degree (q : ℝ[X]) (x : ℕ → ℝ)
    (K : ℕ) (hx : StrictMonoOn x (Set.Iio K)) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i + 1 < K)
    (hs : ∀ i ∈ S, q.eval (x i) * q.eval (x (i + 1)) < 0) :
    S.card  ≤  q.natDegree := by
  classical
  by_cases hnonempty : S.Nonempty
  · have hq : q ≠ 0 := by
      obtain ⟨i, hi⟩ := hnonempty
      intro hq
      simpa [hq] using hs i hi
    have hmem (i : S) : i.val < K := by have := hS i.val i.property; omega
    choose z hz hzq using fun i : S =>
      exists_root_between q
        (hx (hmem i) (hS i.val i.property) (Nat.lt_succ_self i.val))
        (hs i.val i.property)
    have hz_inj : Function.Injective z := by
      intro i j hij
      apply Subtype.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := (hz i).2.trans_le
          (hx.monotoneOn (hS i.val i.property) (hmem j) (Nat.succ_le_of_lt h))
        have := this.trans (hz j).1
        exact (lt_irrefl _ (hij ▸ this))
      · have := (hz j).2.trans_le
          (hx.monotoneOn (hS j.val j.property) (hmem i) (Nat.succ_le_of_lt h))
        have := this.trans (hz i).1
        exact (lt_irrefl _ (hij ▸ this))
    have hroot : ∀ i : S, z i ∈ q.roots := by
      intro i
      exact (mem_roots hq).2 (hzq i)
    have hc : Fintype.card S  ≤  q.roots.toFinset.card := by
      simpa using Fintype.card_le_of_injective
        (fun i => (⟨z i, by simpa using hroot i⟩ : q.roots.toFinset))
        (fun i j h => hz_inj (congrArg Subtype.val h))
    simpa using hc.trans (q.roots.toFinset_card_le.trans q.card_roots')
  · simp [not_nonempty_iff_eq_empty.mp hnonempty]

theorem alternating_sample_bound (q : ℝ[X]) (x : ℕ → ℝ)
    (K : ℕ) (hx : StrictMonoOn x (Set.Iio K))
    (S : Finset ℕ) (hS : S  ⊆  range K)
    (hs : ∀ i ∈ S, 0 < (-1 : ℝ) ^ i * q.eval (x i)) :
    2 * S.card  ≤  K + q.natDegree + 1 := by
  have hr := retained_positions K S hS
  have hc := sign_changes_le_degree q x K hx (S.filter fun i => i + 1 ∈ S)
    (fun i hi => mem_range.mp (hS (mem_filter.mp hi).2)) (by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    have h := mul_pos (hs i hi) (hs (i + 1) hi')
    have he : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1) = -1 := by
      rw [pow_succ]
      have : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm i 2, pow_mul]; simp
      nlinarith
    have : ((-1 : ℝ) ^ i * q.eval (x i)) *
        ((-1 : ℝ) ^ (i + 1) * q.eval (x (i + 1))) =
        -(q.eval (x i) * q.eval (x (i + 1))) := by
      calc
        _ = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1)) *
          (q.eval (x i) * q.eval (x (i + 1))) := by ring
        _ = _ := by rw [he]; ring
    linarith)
  omega

end Erdos1152
end

section
open Polynomial Finset
open Set (Ioo)
open Classical

namespace Erdos1152

private theorem correction_sign {a b q H σ : ℝ} (ha : a ≠ 0)
    (hb : H < |b|) (hp : |b + a * q|  ≤  H)
    (hσ : σ ^ 2 = 1) (hsgn : 0 < σ * (b / a)) : σ * q < 0 := by
  have hab := abs_le.mp hp
  have hprod : b * (a * q) < 0 := by
    rcases le_or_gt 0 b with h | h
    · rw [abs_of_nonneg h] at hb
      have hb0 : 0 < b := by have := abs_nonneg (b + a * q); linarith
      exact mul_neg_of_pos_of_neg hb0 (by linarith)
    · rw [abs_of_neg h] at hb
      exact mul_neg_of_neg_of_pos h (by linarith)
  have he : (σ * (b / a)) * (σ * q) * a ^ 2 = b * (a * q) := by
    field_simp
    rw [hσ]
    ring
  have : (σ * (b / a)) * a ^ 2 > 0 := mul_pos hsgn (sq_pos_of_ne_zero ha)
  nlinarith

theorem alternating_interval_bound (Y : Finset ℝ) (b p q : ℝ[X])
    (K d : ℕ) (a c : ℕ → ℝ) (H : ℝ)
    (hac : ∀ i < K, a i < c i)
    (horder : ∀ i < K, ∀ j < K, i < j → c i  ≤  a j)
    (hnode : ∀ i < K, ∀ x ∈ Ioo (a i) (c i), (nodePolynomial Y).eval x ≠ 0)
    (hb : ∀ i < K, ∀ x ∈ Ioo (a i) (c i), H < |b.eval x|)
    (hs : ∀ i < K, ∀ x ∈ Ioo (a i) (c i),
      0 < (-1 : ℝ) ^ i * (b.eval x / (nodePolynomial Y).eval x))
    (hp : p = b + nodePolynomial Y * q) (hq : q.natDegree  ≤  d) :
    K  ≤  2 * ((range K).filter fun i =>
      ∀ x ∈ Ioo (a i) (c i), H < |p.eval x|).card + d + 1 := by
  classical
  let L := (range K).filter fun i => ∃ x ∈ Ioo (a i) (c i), |p.eval x|  ≤  H
  have hsample (i : ℕ) : ∃ x : ℝ, i < K →
      x ∈ Ioo (a i) (c i) ∧ (i ∈ L → |p.eval x|  ≤  H) := by
    by_cases hi : i < K
    · by_cases hl : i ∈ L
      · obtain ⟨x, hx, hpx⟩ := (mem_filter.mp hl).2
        exact ⟨x, fun _ => ⟨hx, fun _ => hpx⟩⟩
      · exact ⟨(a i + c i) / 2, fun _ =>
          ⟨by constructor <;> linarith [hac i hi], fun h => (hl h).elim⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using hsample
  have hxmono : StrictMonoOn x (Set.Iio K) := by
    intro i hi j hj hij
    exact ((hx i hi).1.2.trans_le (horder i hi j hj hij)).trans (hx j hj).1.1
  have hc := alternating_sample_bound (-q) x K hxmono L (filter_subset _ _) (by
    intro i hi
    have hiK := mem_range.mp (mem_filter.mp hi).1
    have hsign := correction_sign (hnode i hiK _ (hx i hiK).1)
      (hb i hiK _ (hx i hiK).1) (by
        simpa [hp] using (hx i hiK).2 hi)
      (show ((-1 : ℝ) ^ i) ^ 2 = 1 by
        rw [← pow_mul, mul_comm i 2, pow_mul]; simp)
      (hs i hiK _ (hx i hiK).1)
    simpa using neg_pos.mpr hsign)
  have hcard := card_filter_add_card_filter_not (s := range K)
    (fun i => ∃ x ∈ Ioo (a i) (c i), |p.eval x|  ≤  H)
  simp only [not_exists, not_and, not_le, card_range] at hcard
  simp only [natDegree_neg] at hc
  change L.card + _ = K at hcard
  omega

end Erdos1152
end

section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal Classical

namespace Erdos1152.V3

private def intervalUnion (a b : ℕ → ℝ) (S : Finset ℕ) : Set ℝ :=
  ⋃ i ∈ S, Ioo (a i) (b i)

private theorem intervalUnion_measurable (a b : ℕ → ℝ) (S : Finset ℕ) :
    MeasurableSet (intervalUnion a b S) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

private theorem intervalUnion_insert (a b : ℕ → ℝ) (i : ℕ) (S : Finset ℕ) :
    intervalUnion a b (insert i S) = Ioo (a i) (b i) ∪ intervalUnion a b S := by
  ext x
  simp only [intervalUnion, Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
  aesop

private theorem volume_intervalUnion (a b : ℕ → ℝ) (S : Finset ℕ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) :
    volume (intervalUnion a b S) = ∑ i ∈ S, volume (Ioo (a i) (b i)) := by
  revert hd
  induction S using Finset.induction_on with
  | empty => simp [intervalUnion]
  | @insert i S hi ih =>
    intro hd
    have hds : ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
        Disjoint (Ioo (a j) (b j)) (Ioo (a k) (b k)) :=
      fun j hj k hk hjk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk
    have hdu : Disjoint (Ioo (a i) (b i)) (intervalUnion a b S) := by
      apply Set.disjoint_left.mpr
      intro x hx hxU
      obtain ⟨j, hj, hxj⟩ : ∃ j ∈ S, x ∈ Ioo (a j) (b j) := by
        simpa only [intervalUnion, Set.mem_iUnion, exists_prop] using hxU
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      exact Set.disjoint_left.mp
        (hd i (mem_insert_self i S) j (mem_insert_of_mem hj) hij) hx hxj
    rw [intervalUnion_insert, measure_union hdu (intervalUnion_measurable a b S),
      ih hds, Finset.sum_insert hi]

private theorem volumeReal_intervalUnion (a b : ℕ → ℝ) (S : Finset ℕ)
    (hab : ∀ i ∈ S, a i < b i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) :
    volume.real (intervalUnion a b S) = ∑ i ∈ S, (b i - a i) := by
  change (volume (intervalUnion a b S)).toReal = _
  rw [volume_intervalUnion a b S hd,
    ENNReal.toReal_sum (fun i _ => by simp)]
  apply Finset.sum_congr rfl
  intro i hi
  exact Real.volume_real_Ioo_of_le (hab i hi).le

theorem alternating_high_measure
    (Y : Finset ℝ) (F p q : ℝ[X]) (K d : ℕ)
    (a b : ℕ → ℝ) (α β H ℓ : ℝ) (hℓ : 0  ≤  ℓ)
    (hab : ∀ i < K, a i < b i)
    (horder : ∀ i < K, ∀ j < K, i < j → b i  ≤  a j)
    (hinside : ∀ i < K, Ioo (a i) (b i)  ⊆  Ioo α β)
    (hlength : ∀ i < K, ℓ  ≤  b i - a i)
    (hnode : ∀ i < K, ∀ x ∈ Ioo (a i) (b i), (nodePolynomial Y).eval x ≠ 0)
    (hpeak : ∀ i < K, ∀ x ∈ Ioo (a i) (b i), H < |F.eval x|)
    (hsign : ∀ i < K, ∀ x ∈ Ioo (a i) (b i),
      0 < (-1 : ℝ) ^ i * (F.eval x / (nodePolynomial Y).eval x))
    (hfactor : p = F + nodePolynomial Y * q) (hq : q.natDegree  ≤  d) :
    (K : ℝ) * ℓ  ≤ 
      2 * volume.real ({x | H < |p.eval x|} ∩ Ioo α β) + ((d : ℝ) + 1) * ℓ := by
  classical
  let G := (range K).filter fun i => ∀ x ∈ Ioo (a i) (b i), H < |p.eval x|
  have hG (i : ℕ) (hi : i ∈ G) : i < K := mem_range.mp (mem_filter.mp hi).1
  have hd : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
      Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h := horder i (hG i hi) j (hG j hj) hij
      linarith [hxi.2, hxj.1]
    · have h := horder j (hG j hj) i (hG i hi) hji
      linarith [hxj.2, hxi.1]
  have hu : intervalUnion a b G  ⊆  {x | H < |p.eval x|} ∩ Ioo α β := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ G, x ∈ Ioo (a i) (b i) := by
      simpa only [intervalUnion, Set.mem_iUnion, exists_prop] using hx
    exact ⟨(mem_filter.mp hi).2 x hxi, hinside i (hG i hi) hxi⟩
  have hm := measureReal_mono (μ := volume) hu
    (measure_ne_top_of_subset inter_subset_right (by simp))
  rw [volumeReal_intervalUnion a b G (fun i hi => hab i (hG i hi)) hd] at hm
  have hlengthSum : (G.card : ℝ) * ℓ  ≤  ∑ i ∈ G, (b i - a i) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := G) (fun i hi => hlength i (hG i hi)))
  have hc := alternating_interval_bound Y F p q K d a b H
    hab horder hnode hpeak hsign hfactor hq
  change K  ≤  2 * G.card + d + 1 at hc
  have hcr : (K : ℝ)  ≤  2 * (G.card : ℝ) + (d : ℝ) + 1 := by exact_mod_cast hc
  have hcr' := mul_le_mul_of_nonneg_right hcr hℓ
  nlinarith

theorem low_measure_of_alternating_polynomial
    (Y : Finset ℝ) (F : ℝ[X]) (K d : ℕ)
    (a b : ℕ → ℝ) (α β H ℓ c : ℝ) (hαβ : α < β) (hℓ : 0  ≤  ℓ)
    (hFdegree : F.natDegree  ≤  Y.card + d)
    (hab : ∀ i < K, a i < b i)
    (horder : ∀ i < K, ∀ j < K, i < j → b i  ≤  a j)
    (hinside : ∀ i < K, Ioo (a i) (b i)  ⊆  Ioo α β)
    (hlength : ∀ i < K, ℓ  ≤  b i - a i)
    (hnode : ∀ i < K, ∀ x ∈ Ioo (a i) (b i), (nodePolynomial Y).eval x ≠ 0)
    (hpeak : ∀ i < K, ∀ x ∈ Ioo (a i) (b i), H < |F.eval x|)
    (hsign : ∀ i < K, ∀ x ∈ Ioo (a i) (b i),
      0 < (-1 : ℝ) ^ i * (F.eval x / (nodePolynomial Y).eval x))
    (hbudget : 2 * c * (β - α)  ≤  ((K : ℝ) - d - 1) * ℓ) :
    ∀ p : ℝ[X], p.natDegree  ≤  Y.card + d →
      (∀ y ∈ Y, p.eval y = F.eval y) →
      volume.real ({x | |p.eval x|  ≤  H} ∩ Ioo α β)  ≤ 
        (1 - c) * volume.real (Ioo α β) := by
  intro p hp hvalues
  obtain ⟨q, hfactor, hq⟩ := interpolation_correction Y F p d hFdegree hp hvalues
  have hh := alternating_high_measure Y F p q K d a b α β H ℓ hℓ
    hab horder hinside hlength hnode hpeak hsign hfactor hq
  have hlow : MeasurableSet {x | |p.eval x|  ≤  H} :=
    (isClosed_le p.continuous.abs continuous_const).measurableSet
  have hpartition := measureReal_inter_add_sdiff (μ := volume)
    (s := Ioo α β) hlow (by simp)
  have hdiff : Ioo α β \ {x | |p.eval x|  ≤  H} =
      {x | H < |p.eval x|} ∩ Ioo α β := by
    ext x
    simp only [mem_sdiff, mem_ofPred_eq, not_le, mem_inter_iff, and_comm]
  rw [hdiff, inter_comm] at hpartition
  rw [Real.volume_real_Ioo_of_le hαβ.le] at hpartition ⊢
  nlinarith

end Erdos1152.V3
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial MeasureTheory Finset
namespace Erdos1152.V5

private theorem same_sign_on_interval (q : ℝ[X]) (a b u v : ℝ)
    (hu : u∈Ioo a b) (hv : v∈Ioo a b)
    (hn : ∀z∈Ioo a b,q.eval z≠0) : 0 < q.eval u*q.eval v := by
  by_contra h
  have hle : q.eval u*q.eval v ≤ 0 := le_of_not_gt h
  have hne : q.eval u*q.eval v≠0 := mul_ne_zero (hn u hu) (hn v hv)
  have hneg : q.eval u*q.eval v < 0 := lt_of_le_of_ne hle hne
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨z,hz,hqz⟩ := exists_root_between q huv hneg
    exact hn z ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩ hqz
  · nlinarith [sq_nonneg (q.eval u)]
  · obtain ⟨z,hz,hqz⟩ := exists_root_between q hvu (by simpa [mul_comm] using hneg)
    exact hn z ⟨hv.1.trans hz.1,hz.2.trans hu.2⟩ hqz

def intervalOrientation (q : ℝ[X]) (a b : ℝ) : ℝ :=
  if 0 < q.eval ((a+b)/2) then 1 else -1

theorem intervalOrientation_abs (q : ℝ[X]) (a b : ℝ) : |intervalOrientation q a b|=1 := by
  unfold intervalOrientation
  split_ifs <;> norm_num

theorem intervalOrientation_pos (q : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hn : ∀z∈Ioo a b,q.eval z≠0) :
    ∀z∈Ioo a b,0 < intervalOrientation q a b*q.eval z := by
  intro z hz
  have hmid : (a+b)/2∈Ioo a b := by constructor <;> linarith
  have hs := same_sign_on_interval q a b ((a+b)/2) z hmid hz hn
  unfold intervalOrientation
  split_ifs with hp
  · simp only [one_mul]
    exact pos_of_mul_pos_right hs hp.le
  · have hm : q.eval ((a+b)/2) < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hn _ hmid)
    simp only [neg_one_mul,neg_pos]
    exact neg_of_mul_pos_right hs hm.le

theorem assemble_packet_family
    (Y : Finset ℝ) (x h : ℝ) (s K : ℕ) (hh : 0 < h) (hs : 0 < s) (hK : 0 < K)
    (H ρ ℓ T D L : ℝ) (hH : 0 ≤ H) (hρ : 0<ρ) (hℓ : 0<ℓ) (hT : 0 < T)
    (hD : 0 ≤ D) (hL : 0 < L) (hLT : 4*T ≤ L) (hLρ : 4*ρ ≤ L)
    (hcross : 32*D/L^3 ≤ 1/4) (hsize : 8*ρ ≤ (s:ℝ))
    (c : Fin K→ℝ) (P : Fin K→ℝ[X]) (a b : Fin K→ℝ)
    (hc : ∀i,|2*c i/(s:ℝ)| ≤ 1/4)
    (hcmono : StrictMono c)
    (hsep : ∀i j,L*|(i.val:ℝ)-(j.val:ℝ)| ≤ |c i-c j|)
    (hdeg : ∀i,(P i).natDegree < Y.card)
    (hnode : ∀i,∀z∈Y,|(P i).eval z| ≤ 3/2)
    (hab : ∀i,a i < b i)
    (hlen : ∀i,b i-a i=ℓ)
    (hbox : ∀i,Icc (a i) (b i) ⊆ Icc (-ρ) ρ)
    (hpeak : ∀i,∀ξ∈Icc (a i) (b i),8*(H+1)-1 ≤ (P i).eval (x+2*h*(c i+ξ)/(s:ℝ)))
    (htail : ∀i,∀z∈Ioo (x-h) (x+h),2*T ≤ |(s:ℝ)*(z-x)/(2*h)-c i|→
      |(P i).eval z| ≤ D/|(s:ℝ)*(z-x)/(2*h)-c i|^3)
    (hzero : ∀i,∀z∈Y,z∉Ioo (x-h) (x+h)→(P i).eval z=0) :
    ∃F:ℝ[X],∃α β:Fin K→ℝ,
      F.natDegree < Y.card ∧ (∀z∈Y,|F.eval z| ≤ 1) ∧
      (∀i,α i<β i) ∧
      (∀i j,i < j→β i ≤ α j) ∧
      (∀i,Ioo (α i) (β i) ⊆ Ioo (x-h) (x+h)) ∧
      (∀i,β i-α i=2*h*ℓ/(s:ℝ)) ∧
      (∀i,∀z∈Ioo (α i) (β i),(nodePolynomial Y).eval z≠0) ∧
      (∀i,∀z∈Ioo (α i) (β i),H < |F.eval z|) ∧
      (∀i,∀z∈Ioo (α i) (β i),0 < (-1:ℝ)^i.val*(F.eval z/(nodePolynomial Y).eval z)) := by
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  let α := fun i => x+2*h*(c i+a i)/(s:ℝ)
  let β := fun i => x+2*h*(c i+b i)/(s:ℝ)
  let Z := fun z:ℝ => (s:ℝ)*(z-x)/(2*h)
  have hzinv (z : ℝ) : x+2*h*Z z/(s:ℝ)=z := by dsimp [Z]; field_simp; ring
  have hαβ (i : Fin K) : α i<β i := by dsimp [α,β]; gcongr; exact hab i
  have hcoord (i : Fin K) (z : ℝ) (hz : z∈Ioo (α i) (β i)) : Z z-c i∈Ioo (a i) (b i) := by
    have hz0 := (lt_div_iff₀ hsR).mp (show z-x < 2*h*(c i+b i)/(s:ℝ) by dsimp [β] at hz; linarith [hz.2])
    have hz1 := (div_lt_iff₀ hsR).mp (show 2*h*(c i+a i)/(s:ℝ) < z-x by dsimp [α] at hz; linarith [hz.1])
    dsimp [Z]
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity : 0 < 2*h)]; nlinarith
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity : 0 < 2*h)]; nlinarith
  have hinside (i : Fin K) : Ioo (α i) (β i) ⊆ Ioo (x-h) (x+h) := by
    intro z hz
    have hξ := hcoord i z hz
    have hbnd := hbox i (Ioo_subset_Icc_self hξ)
    have hc' := abs_le.mp (hc i)
    have hcL := (le_div_iff₀ hsR).mp hc'.1
    have hcU := (div_le_iff₀ hsR).mp hc'.2
    have hzR : -(s:ℝ)/2 < Z z ∧ Z z < (s:ℝ)/2 := by constructor <;> linarith [hbnd.1,hbnd.2]
    dsimp [Z] at hzR
    have h0 := (lt_div_iff₀ (by positivity : 0 < 2*h)).mp hzR.1
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2*h)).mp hzR.2
    constructor <;> nlinarith
  have hordered (i j : Fin K) (hij : i < j) : β i ≤ α j := by
    have hidx := fin_index_distance_ge_one (ne_of_lt hij)
    have hdist := hsep i j
    rw [abs_of_neg (sub_neg.mpr (hcmono hij))] at hdist
    have ha := hbox j ⟨le_rfl,(hab j).le⟩
    have hb := hbox i ⟨(hab i).le,le_rfl⟩
    have hg : c i+b i ≤ c j+a j := by nlinarith [ha.1, hb.2]
    dsimp [α,β]
    gcongr
  have hlength (i : Fin K) : β i-α i=2*h*ℓ/(s:ℝ) := by
    dsimp [α,β]
    rw [show x+2*h*(c i+b i)/(s:ℝ)-(x+2*h*(c i+a i)/(s:ℝ))=
      2*h*(b i-a i)/(s:ℝ) by ring,hlen i]
  have hown (i : Fin K) (z : ℝ) (hz : z∈Ioo (α i) (β i)) :
      8*(H+1)-1 ≤ (P i).eval z := by
    have he := hpeak i (Z z-c i) (Ioo_subset_Icc_self (hcoord i z hz))
    have heq : x+2*h*(c i+(Z z-c i))/(s:ℝ)=z := by simpa using hzinv z
    rwa [heq] at he
  have hnroot (i : Fin K) (z : ℝ) (hz : z∈Ioo (α i) (β i)) :
      (nodePolynomial Y).eval z≠0 := by
    have hzY : z∉Y := by
      intro hy
      have hb := (abs_le.mp (hnode i z hy)).2
      have hp := hown i z hz
      linarith
    rw [nodePolynomial_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun t ht hzt => hzY (sub_eq_zero.mp hzt ▸ ht))
  let σ := fun i => intervalOrientation (nodePolynomial Y) (α i) (β i)
  let ε := fun i => (-1:ℝ)^i.val*σ i
  let F : ℝ[X] := Polynomial.C (1/2:ℝ)*∑i:Fin K,Polynomial.C (ε i)*P i
  have hσabs (i : Fin K) : |σ i|=1 := intervalOrientation_abs _ _ _
  have hεabs (i : Fin K) : |ε i|=1 := by dsimp [ε]; simp [abs_mul,abs_pow,hσabs]
  have hεsq (i : Fin K) : (ε i)^2=1 := by nlinarith [sq_abs (ε i),hεabs i]
  have hFeval (z : ℝ) : F.eval z=(1/2:ℝ)*∑i:Fin K,ε i*(P i).eval z := by
    simp [F,Polynomial.eval_finsetSum]
  let f := fun i z => (P i).eval (x+2*h*z/(s:ℝ))
  have hcrossz (i : Fin K) (z : ℝ) (hz : z∈Ioo (x-h) (x+h))
      (hnear : ∀j,|Z z-c i| ≤ |Z z-c j|) :
      (∑j∈(univ:Finset (Fin K)).erase i,|(P j).eval z|) ≤ 1/4 := by
    have hh := cubic_cross_sum c f L T D hL hT hD hLT hsep i (Z z)
      (fun j hj => by simpa [f,hzinv] using htail j z hz hj) hnear
    simpa [f,hzinv] using hh.trans hcross
  have hnodesum (z : ℝ) (hz : z∈Y) : (∑i:Fin K,|(P i).eval z|) ≤ 2 := by
    by_cases hzI : z∈Ioo (x-h) (x+h)
    · obtain ⟨i,hi⟩ := exists_nearest_center hK c (Z z)
      rw [←sum_erase_add _ _ (mem_univ i)]
      linarith [hcrossz i z hzI hi,hnode i z hz]
    · simp [hzero _ z hz hzI]
  have hdominant (i : Fin K) (z : ℝ) (hz : z∈Ioo (α i) (β i)) : H<ε i*F.eval z := by
    have hξ : |Z z-c i| ≤ ρ := abs_le.mpr (hbox i (Ioo_subset_Icc_self (hcoord i z hz)))
    have hnear := own_center_nearest c L ρ hρ.le (by linarith) hsep i (Z z) hξ
    have hcros := hcrossz i z (hinside i hz) hnear
    have hothers : |∑j∈(univ:Finset (Fin K)).erase i,ε i*ε j*(P j).eval z| ≤ 1/4 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa [abs_mul,hεabs] using hcros
    rw [hFeval,←sum_erase_add _ _ (mem_univ i)]
    have he : ε i*((1/2:ℝ)*((∑j∈(univ:Finset (Fin K)).erase i,ε j*(P j).eval z)+ε i*(P i).eval z))=
        (1/2:ℝ)*((P i).eval z+∑j∈(univ:Finset (Fin K)).erase i,ε i*ε j*(P j).eval z) := by
      have hsum : (∑j∈(univ:Finset (Fin K)).erase i,ε i*ε j*(P j).eval z)=
          ε i*(∑j∈(univ:Finset (Fin K)).erase i,ε j*(P j).eval z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hsum]
      calc
        _ = (1/2:ℝ)*((ε i)^2*(P i).eval z+
            ε i*(∑j∈(univ:Finset (Fin K)).erase i,ε j*(P j).eval z)) := by ring
        _ = _ := by rw [hεsq i,one_mul]
    rw [he]
    have heLow := (abs_le.mp hothers).1
    linarith [hown i z hz]
  refine ⟨F,α,β,?_,?_,hαβ,hordered,hinside,hlength,hnroot,?_,?_⟩
  · have hY : 0 < Y.card := lt_of_le_of_lt (Nat.zero_le _) (hdeg ⟨0,hK⟩)
    apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    apply lt_of_le_of_lt (b := Y.card-1) ?_ (Nat.sub_lt hY (by decide : 0 < 1))
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Nat.le_pred_of_lt (hdeg i))
  · intro z hz
    rw [hFeval,abs_mul]
    norm_num
    have hb := Finset.abs_sum_le_sum_abs (fun i:Fin K => ε i*(P i).eval z) univ
    simp only [abs_mul,hεabs,one_mul] at hb
    linarith [hnodesum z hz]
  · intro i z hz
    have hd := hdominant i z hz
    have hbound : ε i*F.eval z ≤ |F.eval z| := by
      calc
        _ ≤ |ε i*F.eval z| := le_abs_self _
        _=|F.eval z| := by rw [abs_mul,hεabs,one_mul]
    exact hd.trans_le hbound
  · intro i z hz
    have hden := intervalOrientation_pos (nodePolynomial Y) (α i) (β i) (hαβ i) (hnroot i) z hz
    have hnum : 0<ε i*F.eval z := lt_of_le_of_lt hH (hdominant i z hz)
    have hsσ : (σ i)^2=1 := by nlinarith [sq_abs (σ i),hσabs i]
    have he : (-1:ℝ)^i.val*(F.eval z/(nodePolynomial Y).eval z)=
        (ε i*F.eval z)/(σ i*(nodePolynomial Y).eval z) := by
      dsimp [ε]
      field_simp [(hnroot i z hz),show σ i≠0 by intro h; simp [h] at hsσ]
    rw [he]
    exact div_pos hnum hden

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Set Filter Real
namespace Erdos1152.V5

theorem tangent_of_monotone_derivative (I : Set ℝ) (hI : Convex ℝ I)
    (F F₁ : ℝ→ℝ) (hF : ∀x∈I,HasDerivAt F (F₁ x) x)
    (hm : MonotoneOn F₁ I) {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    F x+F₁ x*(y-x) ≤ F y := by
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · have hsub : Icc x y ⊆ I := hI.ordConnected.out hx hy
    obtain ⟨z,hz,hzF⟩ := exists_hasDerivAt_eq_slope F F₁ hxy
      (fun z hz => (hF z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hF z (hsub ⟨hz.1.le,hz.2.le⟩))
    have hmono := hm hx (hsub ⟨hz.1.le,hz.2.le⟩) hz.1.le
    rw [hzF] at hmono
    have hh := (le_div_iff₀ (sub_pos.mpr hxy)).mp hmono
    linarith
  · simp
  · have hsub : Icc y x ⊆ I := hI.ordConnected.out hy hx
    obtain ⟨z,hz,hzF⟩ := exists_hasDerivAt_eq_slope F F₁ hyx
      (fun z hz => (hF z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hF z (hsub ⟨hz.1.le,hz.2.le⟩))
    have hmono := hm (hsub ⟨hz.1.le,hz.2.le⟩) hx hz.2.le
    rw [hzF] at hmono
    have hh := (div_le_iff₀ (sub_pos.mpr hyx)).mp hmono
    nlinarith

theorem convex_tangent_line (I : Set ℝ) (F : ℝ→ℝ) (hc : ConvexOn ℝ I F)
    (x y d : ℝ) (hx : x∈I) (hy : y∈I) (hd : HasDerivAt F d x) :
    F x+d*(y-x) ≤ F y := by
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · have h := hc.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr hxy)).mp h
    linarith
  · simp
  · have h := hc.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hyx)).mp h
    nlinarith

theorem tangent_of_second_nonneg (I : Set ℝ) (hI : Convex ℝ I)
    (F F₁ F₂ : ℝ→ℝ) (hF : ∀x∈I,HasDerivAt F (F₁ x) x)
    (hF₁ : ∀x∈I,HasDerivAt F₁ (F₂ x) x) (hF₂ : ∀x∈I,0 ≤ F₂ x)
    {x y : ℝ} (hx : x∈I) (hy : y∈I) : F x+F₁ x*(y-x) ≤ F y := by
  apply tangent_of_monotone_derivative I hI F F₁ hF _ hx hy
  exact monotoneOn_of_hasDerivWithinAt_nonneg hI
    (fun x hx => (hF₁ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hF₁ x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hF₂ x (interior_subset hx))

theorem quadratic_remainder_bound (I : Set ℝ) (hI : Convex ℝ I)
    (F F₁ F₂ : ℝ→ℝ) (hF : ∀x∈I,HasDerivAt F (F₁ x) x)
    (hF₁ : ∀x∈I,HasDerivAt F₁ (F₂ x) x)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀x∈I,|F₂ x| ≤ C)
    {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    |F y-F x-F₁ x*(y-x)| ≤ C*(y-x)^2 := by
  let J := uIcc x y
  have hJI : J ⊆ I := hI.ordConnected.uIcc_subset hx hy
  have hd (z : ℝ) (hz : z∈J) : |F₁ z-F₁ x| ≤ C*|y-x| := by
    have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hF₁ w (hJI hw)).hasDerivWithinAt)
      (fun w hw => by simpa [Real.norm_eq_abs] using hbound w (hJI hw))
      (left_mem_uIcc) hz
    simp only [Real.norm_eq_abs] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hC
    rcases le_total x y with hxy | hyx
    · have hz' : x ≤ z ∧ z ≤ y := by simpa only [J,uIcc_of_le hxy,mem_Icc] using hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz'.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact sub_le_sub_right hz'.2 x
    · have hz' : y ≤ z ∧ z ≤ x := by simpa only [J,uIcc_of_ge hyx,mem_Icc] using hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz'.2),abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith
  let E : ℝ → ℝ := fun z => F z-F x-F₁ x*(z-x)
  have hE (z : ℝ) (hz : z∈J) : HasDerivAt E (F₁ z-F₁ x) z := by
    convert! ((hF z (hJI hz)).sub_const (F x)).sub
      (((hasDerivAt_id z).sub_const x).const_mul (F₁ x)) using 1
    ring
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hE z hz).hasDerivWithinAt)
    (fun z hz => by simpa [Real.norm_eq_abs] using hd z hz) left_mem_uIcc right_mem_uIcc
  calc
    |F y-F x-F₁ x*(y-x)| ≤ (C*|y-x|)*|y-x| := by
      simpa only [E,sub_self,mul_zero,sub_zero,Real.norm_eq_abs] using h
    _=C*(y-x)^2 := by rw [mul_assoc,←pow_two,sq_abs]

theorem model_strong_support (y u : ℝ) (hy : |y| < 1) (hu : |u| < 1) :
    (u-y)^2/2 ≤ extrnalField u-extrnalField y-Real.artanh y*(u-y) := by
  let F : ℝ → ℝ := fun x => extrnalField x-x^2/2
  let F₁ : ℝ → ℝ := fun x => Real.artanh x-x
  let F₂ : ℝ → ℝ := fun x => 1/(1-x^2)-1
  have hd (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) : HasDerivAt F (F₁ x) x := by
    convert! (extrnalField_derivative hx).sub
      (((hasDerivAt_id x).pow 2).div_const 2) using 1
    dsimp only [F₁, id_eq]
    ring
  have hd1 (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) : HasDerivAt F₁ (F₂ x) x :=
    (artanh_derivative hx).sub (hasDerivAt_id x)
  have hd2 (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) : 0 ≤ F₂ x := by
    have hpos : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    dsimp [F₂]
    rw [sub_nonneg,le_div_iff₀ hpos]
    nlinarith [sq_nonneg x]
  have hs := tangent_of_second_nonneg (Ioo (-1:ℝ) 1) (convex_Ioo _ _) F F₁ F₂
    hd hd1 hd2 (abs_lt.mp hy) (abs_lt.mp hu)
  dsimp [F,F₁] at hs
  nlinarith

theorem artanh_central_bound (y : ℝ) (hy : |y| ≤ 1/4) : |Real.artanh y| ≤ 1/3 := by
  have h := (convex_Icc (-(1/4:ℝ)) (1/4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (artanh_derivative (show x∈Ioo (-1:ℝ) 1 by
      constructor <;> linarith [hx.1,hx.2])).hasDerivWithinAt)
    (C := (16/15:ℝ))
    (fun x hx => show ‖1/(1-x^2)‖ ≤ 16/15 by
      have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
      rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ hp]
      nlinarith [hx.1,hx.2]) (by norm_num : (0:ℝ)∈Icc (-(1/4:ℝ)) (1/4)) (abs_le.mp hy)
  simp only [Real.artanh_zero,sub_zero,Real.norm_eq_abs] at h
  nlinarith

@[simp] theorem extrnalField_neg (x : ℝ) : extrnalField (-x)=extrnalField x := by
  unfold extrnalField
  ring_nf

theorem model_endpoint_remainder (b u : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (hu : b ≤ u) (hu1 : u < 1) :
    extrnalField u-extrnalField b-Real.artanh b*(u-b) ≤ Real.log (2/(1+b)) := by
  have hmono : MonotoneOn Real.artanh (Ioo (-1:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun x hx => (artanh_derivative hx).continuousAt.continuousWithinAt)
      (fun x hx => (artanh_derivative (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' := interior_subset hx
    have hp : 0 < 1-x^2 := by nlinarith [hx'.1,hx'.2]
    positivity
  let R := fun x => extrnalField x-extrnalField b-Real.artanh b*(x-b)
  have hRc : Continuous R := by
    have hQ : Continuous extrnalField := by
      unfold extrnalField
      fun_prop
    exact (hQ.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))
  have hRm : MonotoneOn R (Icc b 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b 1) hRc.continuousOn
      (f' := fun x => Real.artanh x-Real.artanh b)
    · intro x hx
      have hx' : x∈Ioo b 1 := by simpa [interior_Icc] using hx
      convert!
        (((extrnalField_derivative ⟨by linarith [hx'.1],hx'.2⟩).sub_const (extrnalField b)).sub
          (((hasDerivAt_id x).sub_const b).const_mul (Real.artanh b))).hasDerivWithinAt
            (s := interior (Icc b 1)) using 1
      ring
    · intro x hx
      have hx' : x∈Ioo b 1 := by simpa [interior_Icc] using hx
      exact sub_nonneg.mpr (hmono ⟨by linarith,hb1⟩ ⟨by linarith [hx'.1],hx'.2⟩ hx'.1.le)
  have hs := hRm ⟨hu,hu1.le⟩ ⟨hb1.le,le_rfl⟩ hu1.le
  have he : R 1=Real.log (2/(1+b)) := by
    unfold R extrnalField
    rw [Real.artanh_eq_half_log ⟨by linarith,hb1.le⟩,
      Real.log_div (by positivity : 1+b≠0) (by positivity : 1-b≠0),
      Real.log_div (by norm_num : (2:ℝ)≠0) (by positivity : 1+b≠0)]
    norm_num
    ring
  rw [he] at hs
  exact hs

end Erdos1152.V5
end
end

section
open Real Polynomial
namespace Erdos1152

theorem binomial_tilt_le_exp (k : ℕ) (t : ℝ) (ht : 0  ≤  1 + t) :
    (1 + t) ^ k  ≤  Real.exp ((k : ℝ) * t) := by
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ ht
  simpa [add_comm] using Real.add_one_le_exp t

theorem log_one_add_error_bound (t : ℝ) (ht : |t|  ≤  1 / 2) :
    0  ≤  t - Real.log (1 + t) ∧ t - Real.log (1 + t)  ≤  2 * t ^ 2 := by
  have ht' := abs_le.mp ht
  have hx : 0 < 1 + t := by linarith
  have hu : Real.log (1 + t)  ≤  t := by
    simpa using Real.log_le_sub_one_of_pos hx
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hl
  have hlow : 1 - (1 + t)⁻¹  ≤  Real.log (1 + t) := by linarith
  have he : t - (1 - (1 + t)⁻¹) = t ^ 2 / (1 + t) := by
    field_simp [hx.ne']
    ring
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  calc
    t - Real.log (1 + t)  ≤  t - (1 - (1 + t)⁻¹) := by linarith
    _ = t ^ 2 / (1 + t) := he
    _  ≤  2 * t ^ 2 := by
      apply (div_le_iff₀ hx).mpr
      have hp := mul_nonneg (sq_nonneg t) (show 0  ≤  1 + 2 * t by linarith)
      nlinarith [hp]

theorem log_binomial_tilt_error (k : ℕ) (t : ℝ) (ht : |t|  ≤  1 / 2) :
    0  ≤  (k : ℝ) * t - Real.log ((1 + t) ^ k) ∧
      (k : ℝ) * t - Real.log ((1 + t) ^ k)  ≤  2 * k * t ^ 2 := by
  rw [Real.log_pow]
  have h := log_one_add_error_bound t ht
  have h0 := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ)  ≤  k) h.1
  have h1 := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg k : (0 : ℝ)  ≤  k)
  constructor <;> nlinarith

theorem weighted_tilt_envelope (F : ℝ → ℝ) (s y u a c α : ℝ) (k : ℕ)
    (hs : 0  ≤  s) (hbase : 0  ≤  1 + α * (u - y))
    (hmatch : (k : ℝ) * α = s * a)
    (hsupport : F y + a * (u - y) + c * (u - y) ^ 2  ≤  F u) :
    Real.exp (-s * (F u - F y)) * (1 + α * (u - y)) ^ k  ≤ 
      Real.exp (-s * c * (u - y) ^ 2) := by
  calc
    _  ≤  Real.exp (-s * (F u - F y)) * Real.exp ((k : ℝ) * (α * (u - y))) :=
      mul_le_mul_of_nonneg_left (binomial_tilt_le_exp k (α * (u - y)) hbase)
        (Real.exp_pos _).le
    _ = Real.exp (-s * (F u - F y) + (k : ℝ) * (α * (u - y))) :=
      (Real.exp_add _ _).symm
    _  ≤  _ := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hsupport hs
      rw [show (k : ℝ) * (α * (u - y)) = (s * a) * (u - y) by
        rw [← mul_assoc, hmatch]]
      nlinarith [hm]

noncomputable def tiltPolynomial (y α : ℝ) (k : ℕ) : ℝ[X] :=
  (C (1 - α * y) + C α * Polynomial.X) ^ k

@[simp] theorem tiltPolynomial_eval (y α u : ℝ) (k : ℕ) :
    (tiltPolynomial y α k).eval u = (1 + α * (u - y)) ^ k := by
  simp only [tiltPolynomial, eval_pow, eval_add, eval_C, eval_mul, eval_X]
  congr 1
  ring

theorem tiltPolynomial_degree (y α : ℝ) (k : ℕ) :
    (tiltPolynomial y α k).natDegree  ≤  k := by
  have hlin : (C (1 - α * y) + C α * (Polynomial.X : ℝ[X])).natDegree  ≤  1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp only [natDegree_C]; omega
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  calc
    _  ≤  (C (1 - α * y) + C α * (Polynomial.X : ℝ[X])).natDegree * k :=
      by simpa only [tiltPolynomial, Nat.mul_comm] using
        (natDegree_pow_le (p := C (1 - α * y) + C α * (Polynomial.X : ℝ[X])) (n := k))
    _  ≤  1 * k := Nat.mul_le_mul_right k hlin
    _ = k := one_mul k

theorem tilted_packet_degree_budget (s m k j : ℕ)
    (hm : m  ≤  s) (hk : 2 * k  ≤  s - m) (hj : 4 * j  ≤  s - m) :
    m + k + j  ≤  s := by omega

end Erdos1152
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial
namespace Erdos1152.V5

def residualField (F : ℝ→ℝ) (s m : ℕ) (u : ℝ) : ℝ :=
  F u-(m:ℝ)/(s:ℝ)*extrnalField u

def matchedSlope (F₁ : ℝ→ℝ) (s m k : ℕ) (y : ℝ) : ℝ :=
  (s:ℝ)*(F₁ y-(m:ℝ)/(s:ℝ)*Real.artanh y)/(k:ℝ)

def matchedEnvelope (F F₁ : ℝ→ℝ) (s m k : ℕ) (y u : ℝ) : ℝ :=
  Real.exp (-(s:ℝ)*(residualField F s m u-residualField F s m y))*
    (1+matchedSlope F₁ s m k y*(u-y))^k

theorem matchedSlope_bound (F₁ : ℝ→ℝ) (s m k : ℕ) (κ δ y : ℝ)
    (hs : 0 < s) (hκ : 0<κ) (hslack : κ*(s:ℝ) ≤ (s:ℝ)-(m:ℝ))
    (hk : (9/20:ℝ)*((s:ℝ)-(m:ℝ)) ≤ k) (hδ : 0 ≤ δ) (hδκ : δ ≤ κ/512)
    (hy : |y| ≤ 1/4) (hfirst : |F₁ y-Real.artanh y| ≤ δ) :
    |matchedSlope F₁ s m k y| ≤ 3/4 := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hD : 0 < (s:ℝ)-(m:ℝ) := lt_of_lt_of_le (mul_pos hκ hs') hslack
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hmatch : (s:ℝ)*(F₁ y-(m:ℝ)/(s:ℝ)*Real.artanh y)=
      (s:ℝ)*(F₁ y-Real.artanh y)+((s:ℝ)-(m:ℝ))*Real.artanh y := by
    field_simp; ring
  have hab := abs_add_le ((s:ℝ)*(F₁ y-Real.artanh y))
    (((s:ℝ)-(m:ℝ))*Real.artanh y)
  have hq := artanh_central_bound y hy
  have hsδ : (s:ℝ)*δ ≤ ((s:ℝ)-(m:ℝ))/512 := by
    have hh := mul_le_mul_of_nonneg_left hδκ hs'.le
    nlinarith
  rw [matchedSlope,abs_div,abs_of_pos hk',hmatch]
  apply (div_le_iff₀ hk').mpr
  rw [abs_mul,abs_mul,abs_of_pos hs',abs_of_pos hD] at hab
  have hf := mul_le_mul_of_nonneg_left hfirst hs'.le
  have hq' := mul_le_mul_of_nonneg_left hq hD.le
  nlinarith

theorem matched_base_pos (α y u : ℝ) (hα : |α| ≤ 3/4) (hy : |y| ≤ 1/4)
    (hu : |u| ≤ 1) : 1/16 ≤ 1+α*(u-y) := by
  have hd : |u-y| ≤ 5/4 := (abs_sub _ _).trans (by linarith)
  have hp : |α*(u-y)| ≤ 15/16 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hα hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4)]
  linarith [(abs_le.mp hp).1]

private theorem right_residual_support
    (F F₁ : ℝ→ℝ) (hc : ConvexOn ℝ (Ioo (-1:ℝ) 1) F)
    (hF : ∀u,|u| < 1→HasDerivAt F (F₁ u) u)
    (t κ b δ y u : ℝ) (ht : t ≤ 1-κ) (hκ : 0<κ)
    (hb0 : 3/4 ≤ b) (hb1 : b < 1) (hδ : 0 ≤ δ) (hδκ : δ ≤ κ/512)
    (hend : Real.log (2/(1+b)) ≤ κ/64) (hy : |y| ≤ 1/4)
    (hu : b ≤ u) (hu1 : u < 1)
    (hclose : ∀v,|v| ≤ b→|F v-extrnalField v| ≤ δ ∧ |F₁ v-Real.artanh v| ≤ δ) :
    κ/16 ≤ (F u-t*extrnalField u)-(F y-t*extrnalField y)-
      (F₁ y-t*Real.artanh y)*(u-y) := by
  have hb : 0 < b := by linarith
  have hy1 : |y| < 1 := hy.trans_lt (by norm_num)
  have hyb : |y| ≤ b := by linarith
  have hbb : |b| ≤ b := by rw [abs_of_pos hb]
  have hs := convex_tangent_line (Ioo (-1:ℝ) 1) F hc b u (F₁ b) (by constructor <;> linarith)
    ⟨by linarith,hu1⟩ (hF b (by rw [abs_of_pos hb]; exact hb1))
  have hQ := model_strong_support y u hy1 (abs_lt.mpr ⟨by linarith,hu1⟩)
  have hRb := model_endpoint_remainder b u hb hb1 hu hu1
  have hbF := abs_le.mp (hclose b hbb).1
  have hbD := abs_le.mp (hclose b hbb).2
  have hyF := abs_le.mp (hclose y hyb).1
  have hyD := abs_le.mp (hclose y hyb).2
  have hdiff : 1/2 ≤ u-y := by have := (abs_le.mp hy).2; linarith
  have hdiffU : u-y ≤ 5/4 := by have := (abs_le.mp hy).1; linarith
  have hub : 0 ≤ u-b := sub_nonneg.mpr hu
  have hubU : u-b ≤ 1/4 := by linarith
  let DQ := extrnalField u-extrnalField y-Real.artanh y*(u-y)
  have hDQ : 1/8 ≤ DQ := by dsimp [DQ]; nlinarith
  have he : (1-t)*DQ-
      (extrnalField u-extrnalField b-Real.artanh b*(u-b))-4*δ  ≤ 
      (F u-t*extrnalField u)-(F y-t*extrnalField y)-
        (F₁ y-t*Real.artanh y)*(u-y) := by
    have h1 := mul_le_mul_of_nonneg_right hbD.1 hub
    have h2 := mul_le_mul_of_nonneg_right hyD.2 (by linarith : 0 ≤ u-y)
    have h3 := mul_le_mul_of_nonneg_left hubU hδ
    have h4 := mul_le_mul_of_nonneg_left hdiffU hδ
    dsimp [DQ]
    nlinarith
  have hprod : κ/8 ≤ (1-t)*DQ := by
    have htt : κ ≤ 1-t := by linarith
    nlinarith [mul_le_mul htt hDQ (by norm_num : (0:ℝ) ≤ 1/8) (by linarith : 0 ≤ 1-t)]
  nlinarith

theorem matchedEnvelope_global
    (F F₁ F₂ : ℝ→ℝ)
    (hF : ∀u,|u| < 1→HasDerivAt F (F₁ u) u)
    (hF₁ : ∀u,|u| < 1→HasDerivAt F₁ (F₂ u) u)
    (hc : ConvexOn ℝ (Ioo (-1:ℝ) 1) F)
    (s m k : ℕ) (κ b δ y : ℝ)
    (hs : 0 < s) (hκ : 0<κ) (hm : m ≤ s)
    (hslack : κ*(s:ℝ) ≤ (s:ℝ)-(m:ℝ))
    (hk : (9/20:ℝ)*((s:ℝ)-(m:ℝ)) ≤ k)
    (hb0 : 3/4 ≤ b) (hb1 : b < 1) (hδ : 0 ≤ δ) (hδκ : δ ≤ κ/512)
    (hend : Real.log (2/(1+b)) ≤ κ/64) (hy : |y| ≤ 1/4)
    (hclose : ∀u,|u| ≤ b→|F u-extrnalField u| ≤ δ ∧
      |F₁ u-Real.artanh u| ≤ δ ∧ |F₂ u-1/(1-u^2)| ≤ δ) :
    ∀u,|u| < 1→0 < matchedEnvelope F F₁ s m k y u ∧
      matchedEnvelope F F₁ s m k y u ≤ 1 ∧
      (b < |u| → matchedEnvelope F F₁ s m k y u ≤ Real.exp (-κ*s/16)) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hD : 0 < (s:ℝ)-(m:ℝ) := lt_of_lt_of_le (mul_pos hκ hs') hslack
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hα := matchedSlope_bound F₁ s m k κ δ y hs hκ hslack hk hδ hδκ hy
    (hclose y (by linarith)).2.1
  let t := (m:ℝ)/(s:ℝ)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ 1-κ := by
    dsimp [t]
    rw [div_le_iff₀ hs']
    nlinarith
  let R := residualField F s m
  let R₁ := fun u => F₁ u-t*Real.artanh u
  let R₂ := fun u => F₂ u-t/(1-u^2)
  have hdR (u : ℝ) (hu : |u| < 1) : HasDerivAt R (R₁ u) u :=
    (hF u hu).sub ((extrnalField_derivative (abs_lt.mp hu)).const_mul t)
  have hdR₁ (u : ℝ) (hu : |u| < 1) : HasDerivAt R₁ (R₂ u) u := by
    convert! (hF₁ u hu).sub ((artanh_derivative (abs_lt.mp hu)).const_mul t) using 1
    dsimp only [R₂]
    ring
  have hRn (u : ℝ) (hu : |u| ≤ b) : 0 ≤ R₂ u := by
    have hu1 : |u| < 1 := hu.trans_lt hb1
    have hp : 0 < 1-u^2 := by nlinarith [(abs_lt.mp hu1).1,(abs_lt.mp hu1).2]
    have hunit : 1 ≤ 1/(1-u^2) := by rw [le_div_iff₀ hp]; nlinarith [sq_nonneg u]
    have he := (abs_le.mp (hclose u hu).2.2).1
    have htt : κ ≤ 1-t := by linarith
    dsimp [R₂]
    have hprod := mul_le_mul htt hunit (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 1-t)
    have hprod' : κ  ≤  1 / (1 - u ^ 2) - t / (1 - u ^ 2) := by
      simpa only [mul_one,mul_one_div,sub_div] using hprod
    linarith
  have hsupport (u : ℝ) (hu : |u| < 1) :
      0 ≤ R u-R y-R₁ y*(u-y) ∧ (b < |u| → κ/16 ≤ R u-R y-R₁ y*(u-y)) := by
    by_cases hub : |u| ≤ b
    · have hh := tangent_of_second_nonneg (Icc (-b) b) (convex_Icc _ _) R R₁ R₂
        (fun v hv => hdR v ((abs_le.mpr hv).trans_lt hb1))
        (fun v hv => hdR₁ v ((abs_le.mpr hv).trans_lt hb1))
        (fun v hv => hRn v (abs_le.mpr hv))
        (abs_le.mp (show |y| ≤ b by linarith)) (abs_le.mp hub)
      exact ⟨by linarith,by intro hbad; linarith⟩
    · have hbig : b < |u| := lt_of_not_ge hub
      have hh : κ/16 ≤ R u-R y-R₁ y*(u-y) := by
        rcases (abs_lt.mp hu) with ⟨huL,huU⟩
        by_cases hup : 0 ≤ u
        · have hbu : b ≤ u := by
            rw [abs_of_nonneg hup] at hbig
            exact hbig.le
          exact right_residual_support F F₁ hc hF t κ b δ y u ht hκ hb0 hb1 hδ hδκ
            hend hy hbu huU (fun v hv => ⟨(hclose v hv).1,(hclose v hv).2.1⟩)
        · let Fr := fun v => F (-v)
          let F₁r := fun v => -F₁ (-v)
          have hcr : ConvexOn ℝ (Ioo (-1:ℝ) 1) Fr := by
            refine ⟨convex_Ioo _ _,?_⟩
            intro v hv w hw a d ha hd had
            have he := hc.2 (show -v∈Ioo (-1:ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
              (show -w∈Ioo (-1:ℝ) 1 by constructor <;> linarith [hw.1,hw.2]) ha hd had
            simpa [Fr,smul_eq_mul,neg_add,neg_mul,mul_neg,add_comm] using he
          have hFr (v : ℝ) (hv : |v| < 1) : HasDerivAt Fr (F₁r v) v := by
            convert! (hF (-v) (by simpa only [abs_neg] using hv)).comp v
              (hasDerivAt_neg v) using 1
            dsimp only [F₁r]
            ring
          have hartanhNeg (v : ℝ) (hv : |v| < 1) : Real.artanh (-v) = -Real.artanh v := by
            have he : Real.tanh (-Real.artanh v) = -v := by
              rw [Real.tanh_neg, Real.tanh_artanh (abs_lt.mp hv)]
            calc
              Real.artanh (-v) = Real.artanh (Real.tanh (-Real.artanh v)) :=
                congrArg Real.artanh he.symm
              _ = -Real.artanh v := Real.artanh_tanh _
          have hcloseR : ∀v,|v| ≤ b→|Fr v-extrnalField v| ≤ δ ∧ |F₁r v-Real.artanh v| ≤ δ := by
            intro v hv
            have h := hclose (-v) (by simpa only [abs_neg] using hv)
            refine ⟨?_, ?_⟩
            · simpa only [Fr,extrnalField_neg] using h.1
            · change |-F₁ (-v) - Real.artanh v|  ≤  δ
              have he : -F₁ (-v) - Real.artanh v = -(F₁ (-v) - Real.artanh (-v)) := by
                rw [hartanhNeg v (hv.trans_lt hb1)]
                ring
              rw [he,abs_neg]
              exact h.2.1
          have he := right_residual_support Fr F₁r hcr hFr t κ b δ (-y) (-u)
            ht hκ hb0 hb1 hδ hδκ hend (by simpa only [abs_neg] using hy)
            (by rw [abs_of_neg (lt_of_not_ge hup)] at hbig; linarith) (by linarith) hcloseR
          simp only [Fr,F₁r,neg_neg,extrnalField_neg,
            hartanhNeg y (hy.trans_lt (by norm_num))] at he
          dsimp only [R,R₁,residualField]
          convert he using 1 <;> ring
      exact ⟨(by positivity : 0 ≤ κ/16).trans hh,fun _ => hh⟩
  intro u hu
  have hbase := matched_base_pos (matchedSlope F₁ s m k y) y u hα hy hu.le
  have hmatch : (k:ℝ)*matchedSlope F₁ s m k y=(s:ℝ)*R₁ y := by
    unfold matchedSlope R₁ t
    field_simp
  have henv : matchedEnvelope F F₁ s m k y u ≤ 
      Real.exp (-(s:ℝ)*(R u-R y-R₁ y*(u-y))) := by
    unfold matchedEnvelope
    apply (mul_le_mul_of_nonneg_left
      (binomial_tilt_le_exp k (matchedSlope F₁ s m k y*(u-y)) (by linarith))
      (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    congr 1
    rw [←mul_assoc,hmatch]
    ring
  refine ⟨mul_pos (Real.exp_pos _) (pow_pos (by linarith) k),?_,?_⟩
  · apply henv.trans
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs'.le) (hsupport u hu).1
  · intro hbig
    apply henv.trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left ((hsupport u hu).2 hbig) hs'.le
    nlinarith

theorem matchedEnvelope_micro_bound
    (F F₁ F₂ : ℝ→ℝ) (s m k : ℕ) (b y u C : ℝ)
    (hs : 0 < s) (hk : 0 < k) (hks : k ≤ s) (hC : 0 ≤ C)
    (hy : |y| ≤ b) (hu : |u| ≤ b)
    (hF : ∀v,|v| ≤ b→HasDerivAt F (F₁ v) v)
    (hF₁ : ∀v,|v| ≤ b→HasDerivAt F₁ (F₂ v) v)
    (hb : b < 1)
    (hR₂ : ∀v,|v| ≤ b→|F₂ v-(m:ℝ)/(s:ℝ)/(1-v^2)| ≤ C)
    (hα : |matchedSlope F₁ s m k y| ≤ 3/4)
    (hsmall : |matchedSlope F₁ s m k y*(u-y)| ≤ 1/2)
    (hE : matchedEnvelope F F₁ s m k y u ≤ 1) :
    |matchedEnvelope F F₁ s m k y u-1| ≤ (s:ℝ)*(C+2)*(u-y)^2 := by
  let t := (m:ℝ)/(s:ℝ)
  let R := residualField F s m
  let R₁ := fun v => F₁ v-t*Real.artanh v
  let R₂ := fun v => F₂ v-t/(1-v^2)
  let α := matchedSlope F₁ s m k y
  have hd (v : ℝ) (hv : v∈Icc (-b) b) : HasDerivAt R (R₁ v) v :=
    (hF v (abs_le.mpr hv)).sub ((extrnalField_derivative (abs_lt.mp
      ((abs_le.mpr hv).trans_lt hb))).const_mul t)
  have hd1 (v : ℝ) (hv : v∈Icc (-b) b) : HasDerivAt R₁ (R₂ v) v := by
    convert! (hF₁ v (abs_le.mpr hv)).sub ((artanh_derivative (abs_lt.mp
      ((abs_le.mpr hv).trans_lt hb))).const_mul t) using 1
    dsimp only [R₂]
    ring
  have hrem := quadratic_remainder_bound (Icc (-b) b) (convex_Icc _ _) R R₁ R₂ hd hd1 C hC
    (fun v hv => hR₂ v (abs_le.mpr hv)) (abs_le.mp hy) (abs_le.mp hu)
  have hlog := log_one_add_error_bound (α*(u-y)) hsmall
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hmatch : (k:ℝ)*α=(s:ℝ)*R₁ y := by dsimp [α,matchedSlope,R₁,t]; field_simp
  have hbase : 0 < 1+α*(u-y) := by have hh := (abs_le.mp hsmall).1; linarith
  have hpos : 0 < matchedEnvelope F F₁ s m k y u :=
    mul_pos (Real.exp_pos _) (pow_pos hbase k)
  have hidentity : Real.log (matchedEnvelope F F₁ s m k y u)=
      -(s:ℝ)*(R u-R y-R₁ y*(u-y))-
        (k:ℝ)*(α*(u-y)-Real.log (1+α*(u-y))) := by
    rw [matchedEnvelope,Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hbase.ne'),
      Real.log_exp,Real.log_pow]
    have hmatch_delta := congrArg (fun z:ℝ => z*(u-y)) hmatch
    dsimp [R]
    nlinarith [hmatch_delta]
  have hlogabs : |Real.log (matchedEnvelope F F₁ s m k y u)| ≤ (s:ℝ)*(C+2)*(u-y)^2 := by
    rw [hidentity]
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_neg,Nat.abs_cast,abs_of_nonneg hlog.1]
    have h0 := mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg s)
    have h1 := mul_le_mul_of_nonneg_left hlog.2 (Nat.cast_nonneg k)
    have hα1 : |α|  ≤  1 := hα.trans (by norm_num)
    have hα2 : α^2 ≤ 1 := (sq_le_one_iff_abs_le_one α).mpr hα1
    have hkR : (k:ℝ) ≤ s := by exact_mod_cast hks
    have hsquare : (α*(u-y))^2 ≤ (u-y)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hα2 (sq_nonneg (u-y))]
    have hweighted := mul_le_mul_of_nonneg_left hsquare
      (by positivity : 0 ≤ 2*(k:ℝ))
    have hdegree := mul_le_mul_of_nonneg_right hkR (sq_nonneg (u-y))
    nlinarith [sq_nonneg (u-y)]
  have hlow := Real.add_one_le_exp (Real.log (matchedEnvelope F F₁ s m k y u))
  rw [Real.exp_log hpos] at hlow
  have hnonpos := Real.log_nonpos hpos.le hE
  rw [abs_of_nonpos (sub_nonpos.mpr hE),abs_of_nonpos hnonpos] at *
  linarith

end Erdos1152.V5
end
end

section
open Real Set
namespace Erdos1152

private theorem logGamma_add_one (x : ℝ) (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
  rw [Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

theorem logGamma_increment_bounds (x t : ℝ) (hx : 0 < x) (ht : t ∈ Icc 0 1) :
    t * Real.log x  ≤  Real.log (Real.Gamma (x + 1 + t)) -
        Real.log (Real.Gamma (x + 1)) ∧
      Real.log (Real.Gamma (x + 1 + t)) - Real.log (Real.Gamma (x + 1))  ≤ 
        t * Real.log (x + 1) := by
  constructor
  · by_cases ht0 : t = 0
    · subst t
      simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hs := Real.convexOn_log_Gamma.slope_mono_adjacent
        (show x ∈ Ioi (0 : ℝ) from hx)
        (show x + 1 + t ∈ Ioi (0 : ℝ) from by change 0 < x + 1 + t; linarith)
        (show x < x + 1 by linarith) (show x + 1 < x + 1 + t by linarith)
      simp only [Function.comp_apply] at hs
      rw [show x + 1 - x = 1 by ring,
        show x + 1 + t - (x + 1) = t by ring, div_one] at hs
      have hd : Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) =
          Real.log x := by linarith [logGamma_add_one x hx]
      rw [hd] at hs
      simpa only [mul_comm] using (le_div_iff₀ htpos).mp hs
  · have hc := Real.convexOn_log_Gamma.2
      (show x + 1 ∈ Ioi (0 : ℝ) from by change 0 < x + 1; linarith)
      (show x + 1 + 1 ∈ Ioi (0 : ℝ) from by change 0 < x + 1 + 1; linarith)
      (show 0  ≤  1 - t by linarith [ht.2]) ht.1
      (show (1 - t) + t = 1 by ring)
    simp only [Function.comp_apply, smul_eq_mul] at hc
    rw [show (1 - t) * (x + 1) + t * (x + 1 + 1) = x + 1 + t by ring] at hc
    have hd := logGamma_add_one (x + 1) (by linarith)
    rw [hd] at hc
    nlinarith

theorem logGamma_increment_error (x t : ℝ) (hx : 0 < x) (ht : t ∈ Icc 0 1) :
    0  ≤  Real.log (Real.Gamma (x + 1 + t)) - Real.log (Real.Gamma (x + 1)) -
        t * Real.log x ∧
      Real.log (Real.Gamma (x + 1 + t)) - Real.log (Real.Gamma (x + 1)) -
        t * Real.log x  ≤  1 / x := by
  have h := logGamma_increment_bounds x t hx ht
  have hratio : Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
    rw [← Real.log_div (by linarith : x + 1 ≠ 0) hx.ne']
    congr 1
    field_simp [hx.ne']
  have hlog : Real.log (1 + 1 / x)  ≤  1 / x := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
  refine ⟨by linarith [h.1], ?_⟩
  calc
    _  ≤  t * (Real.log (x + 1) - Real.log x) := by nlinarith [h.2]
    _ = t * Real.log (1 + 1 / x) := by rw [hratio]
    _  ≤  t * (1 / x) := mul_le_mul_of_nonneg_left hlog ht.1
    _  ≤  1 * (1 / x) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
    _ = _ := one_mul _

end Erdos1152
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter
namespace Erdos1152.V5

def stirlingRemainder (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x+1))-(x+1/2)*Real.log x+x-Real.log (2*Real.pi)/2

def gammaAmplitude (a : ℝ) : ℝ :=
  Real.Gamma (a+1/2)*Real.exp (a-a*Real.log a)/Real.sqrt (2*Real.pi)

def meshAmplitude (m : ℕ) (u : ℝ) : ℝ :=
  gammaAmplitude ((m:ℝ)*(1+u)/2)*gammaAmplitude ((m:ℝ)*(1-u)/2)

private theorem log_lower (x : ℝ) (hx : 0 < x) : 1-1/x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  simpa [one_div] using (neg_le_neg h)

private theorem stirlingRemainder_nat (n : ℕ) (hn : 0 < n) :
    stirlingRemainder n=Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [stirlingRemainder,Real.Gamma_nat_eq_factorial,
    Stirling.log_stirlingSeq_formula,Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hn'.ne',
    Real.log_div hn'.ne' (Real.exp_ne_zero 1),Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero]
  ring

private theorem stirlingRemainder_nat_tendsto :
    Tendsto (fun n:ℕ => stirlingRemainder n) atTop (𝓝 0) := by
  have hs := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi≠0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hh := hs.sub_const (Real.log (Real.sqrt Real.pi))
  simp only [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (stirlingRemainder_nat n (by omega)).symm

theorem stirlingRemainder_fraction (n t : ℝ) (hn : 1 ≤ n) (ht : t∈Icc 0 1) :
    |stirlingRemainder (n+t)-stirlingRemainder n| ≤ 2/n := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0  ≤  t := ht.1
  have he := Erdos1152.logGamma_increment_error n t hn0 ht
  have hlogU : Real.log (1+t/n) ≤ t/n := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1+t/n by positivity)
  have hlogL : t/(n+t) ≤ Real.log (1+t/n) := by
    have hl := log_lower (1+t/n) (by positivity)
    convert hl using 1
    field_simp
    ring
  have hidentity : stirlingRemainder (n+t)-stirlingRemainder n=
      (Real.log (Real.Gamma (n+1+t))-Real.log (Real.Gamma (n+1))-t*Real.log n)+
        t-(n+t+1/2)*Real.log (1+t/n) := by
    have hlog : Real.log (n+t)=Real.log n+Real.log (1+t/n) := by
      rw [←Real.log_mul hn0.ne' (by positivity)]
      congr 1
      field_simp
    unfold stirlingRemainder
    rw [hlog, show n + t + 1 = n + 1 + t by ring]
    ring
  rw [hidentity,abs_le]
  have hnt : 0 < n+t := by linarith [ht.1]
  have hc : 0 < n+t+1/2 := by linarith
  have hU := mul_le_mul_of_nonneg_left hlogU hc.le
  have hL := mul_le_mul_of_nonneg_left hlogL hc.le
  have hUeq : (n+t+1/2)*(t/n)=t+(t^2+t/2)/n := by field_simp; ring
  have hLeq : (n+t+1/2)*(t/(n+t))=t+t/(2*(n+t)) := by field_simp
  rw [hUeq] at hU
  rw [hLeq] at hL
  have hpoly : t^2+t/2 ≤ 2 := by nlinarith [ht.1,ht.2]
  have hsmall := div_le_div_of_nonneg_right hpoly hn0.le
  have hnonneg : 0 ≤ t/(2*(n+t)) := by positivity
  have hinvle : 1/n ≤ 2/n := div_le_div_of_nonneg_right (by norm_num) hn0.le
  constructor <;> nlinarith [he.1,he.2]

theorem stirlingRemainder_tendsto : Tendsto stirlingRemainder atTop (𝓝 0) := by
  have hf : Tendsto (fun x:ℝ => (⌊x⌋₊:ℕ)) atTop atTop := tendsto_nat_floor_atTop
  have hnat := stirlingRemainder_nat_tendsto.comp hf
  have hinv : Tendsto (fun x:ℝ => 2/(⌊x⌋₊:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 2).comp hf
  have herr : Tendsto (fun x:ℝ => stirlingRemainder x-stirlingRemainder (⌊x⌋₊:ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x:ℝ => 2/(⌊x⌋₊:ℝ))
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
        (by simpa only [Nat.cast_one] using (show (1 : ℝ)  ≤  x by linarith))
      have hfloor : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
      have hlt : x < (⌊x⌋₊:ℝ)+1 := Nat.lt_floor_add_one x
      simpa only [Real.norm_eq_abs,add_sub_cancel] using
        stirlingRemainder_fraction (⌊x⌋₊:ℝ) (x-⌊x⌋₊) (by exact_mod_cast hn)
          ⟨by linarith,by linarith⟩
    · exact hinv
  simpa using herr.add hnat

theorem gammaAmplitude_pos (a : ℝ) (ha : 0 ≤ a) : 0 < gammaAmplitude a := by
  unfold gammaAmplitude
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.exp_pos _))
    (Real.sqrt_pos.mpr (by positivity))

private theorem scaled_log_tendsto :
    Tendsto (fun a:ℝ => a*Real.log (1-1/(2*a))) atTop (𝓝 (-1/2)) := by
  have ht0 : Tendsto (fun a:ℝ => -1/(2*a)) atTop (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => (-1 / 2 : ℝ) * a⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (-1 / 2 : ℝ))
    convert hi using 1
    ext a
    ring
  have ht : Tendsto (fun a:ℝ => -1/(2*a)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht0,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ha.ne')
  have hs := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero.comp ht
  have hh := hs.const_mul (-1/2)
  simp only [inv_one, mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  simp only [Function.comp_apply,Real.log_one,sub_zero,smul_eq_mul]
  rw [show (1 : ℝ) + -1 / (2 * a) = 1 - 1 / (2 * a) by ring]
  field_simp [ha.ne']

theorem gammaAmplitude_tendsto_one : Tendsto gammaAmplitude atTop (𝓝 1) := by
  have hshift : Tendsto (fun a:ℝ => a-(1/2:ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [eventually_ge_atTop (R+(1/2:ℝ))] with a ha
    linarith
  have hD := stirlingRemainder_tendsto.comp hshift
  have hlogS : Tendsto (fun a => Real.log (gammaAmplitude a)) atTop (𝓝 0) := by
    have hh := (hD.add scaled_log_tendsto).add_const (1/2:ℝ)
    rw [show (0 : ℝ) + -1 / 2 + 1 / 2 = 0 by ring] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    have ha0 : 0 < a := by linarith
    have ham : 0 < a-1/2 := by linarith
    have hg := Real.Gamma_pos_of_pos (show 0 < a+1/2 by linarith)
    rw [gammaAmplitude,Real.log_div (by positivity) (by positivity),
      Real.log_mul hg.ne' (Real.exp_ne_zero _),Real.log_exp,
      Real.log_sqrt (by positivity)]
    have hratio : Real.log (1-1/(2*a))=Real.log (a-1/2)-Real.log a := by
      rw [←Real.log_div ham.ne' ha0.ne']
      congr 1
      field_simp
    simp only [Function.comp_apply]
    rw [hratio,stirlingRemainder]
    rw [show a - 1 / 2 + 1 = a + 1 / 2 by ring]
    ring
  have hs := Real.continuous_exp.continuousAt.tendsto.comp hlogS
  simp only [Real.exp_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  exact Real.exp_log (gammaAmplitude_pos a ha)

theorem gammaAmplitude_continuousOn : ContinuousOn gammaAmplitude (Ici 0) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.mul
  · intro a ha
    have ha0 : 0  ≤  a := ha
    exact (Real.differentiableAt_Gamma (s := a + 1 / 2)
      (fun n => by linarith [(Nat.cast_nonneg n : (0 : ℝ)  ≤  n)])).continuousAt.comp
      (f := fun x : ℝ => x + 1 / 2) (x := a)
      ((continuousAt_id.add_const (1/2:ℝ))) |>.continuousWithinAt
  · apply Continuous.continuousOn
    apply Real.continuous_exp.comp
    exact continuous_id.sub Real.continuous_mul_log

theorem gammaAmplitude_global_bounds : ∃c C:ℝ,0 < c ∧ 0 < C ∧
    ∀a,0 ≤ a→c ≤ gammaAmplitude a ∧ gammaAmplitude a ≤ C := by
  have hev := gammaAmplitude_tendsto_one.eventually
    (Ioo_mem_nhds (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2))
  obtain ⟨A,hA⟩ := eventually_atTop.mp hev
  let R := max 1 A
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc := gammaAmplitude_continuousOn.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0)
  obtain ⟨a,ha,ham⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR) hc
  obtain ⟨b,hb,hbM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR) hc
  refine ⟨min (gammaAmplitude a) (1/2),max (gammaAmplitude b) 2,
    lt_min (gammaAmplitude_pos a ha.1) (by norm_num),by positivity,?_⟩
  intro x hx
  by_cases hxR : x ≤ R
  · exact ⟨(min_le_left _ _).trans (ham ⟨hx,hxR⟩),
      (hbM ⟨hx,hxR⟩).trans (le_max_left _ _)⟩
  · have hAx : A ≤ x := (le_max_right 1 A).trans (le_of_not_ge hxR)
    have hh := hA x hAx
    exact ⟨(min_le_right _ _).trans hh.1.le,hh.2.le.trans (le_max_right _ _)⟩

theorem meshAmplitude_global_bounds : ∃c C:ℝ,0 < c ∧ 0 < C ∧
    ∀m:ℕ,∀u∈Icc (-1:ℝ) 1,c ≤ meshAmplitude m u ∧ meshAmplitude m u ≤ C := by
  obtain ⟨c,C,hc,hC,hbounds⟩ := gammaAmplitude_global_bounds
  refine ⟨c^2,C^2,by positivity,by positivity,?_⟩
  intro m u hu
  have huL : 0  ≤  1 + u := by linarith [hu.1]
  have huR : 0  ≤  1 - u := by linarith [hu.2]
  have ha : 0 ≤ (m:ℝ)*(1+u)/2 := by positivity
  have hb : 0 ≤ (m:ℝ)*(1-u)/2 := by positivity
  obtain ⟨hl0,hu0⟩ := hbounds _ ha
  obtain ⟨hl1,hu1⟩ := hbounds _ hb
  constructor
  · simpa [meshAmplitude,pow_two] using
      (mul_le_mul hl0 hl1 hc.le (gammaAmplitude_pos _ ha).le)
  · simpa [meshAmplitude,pow_two] using
      (mul_le_mul hu0 hu1 (gammaAmplitude_pos _ hb).le hC.le)

theorem meshAmplitude_uniform_one (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠm:ℕ in atTop,∀u,|u| ≤ b→|meshAmplitude m u-1|<ε := by
  let η := min (1/2:ℝ) (ε/4)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp gammaAmplitude_tendsto_one) η hη)
  have hm : Tendsto (fun m:ℕ => (m:ℝ)*(1-b)/2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)).atTop_div_const (by norm_num)
  filter_upwards [hm.eventually_ge_atTop A] with m hmA
  intro u hu
  have hh0 : A ≤ (m:ℝ)*(1+u)/2 := by
    have hu' := (abs_le.mp hu).1
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ)  ≤  m)]
  have hh1 : A ≤ (m:ℝ)*(1-u)/2 := by
    have hu' := (abs_le.mp hu).2
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ)  ≤  m)]
  have h0 := hA _ hh0
  have h1 := hA _ hh1
  simp only [Real.dist_eq] at h0 h1
  have huL : 0  ≤  1 + u := by linarith [(abs_le.mp hu).1]
  have huR : 0  ≤  1 - u := by linarith [(abs_le.mp hu).2]
  have hpos0 := gammaAmplitude_pos ((m:ℝ)*(1+u)/2) (by positivity)
  have hpos1 := gammaAmplitude_pos ((m:ℝ)*(1-u)/2) (by positivity)
  have hηhalf : η ≤ 1/2 := min_le_left _ _
  have hηε : η ≤ ε/4 := min_le_right _ _
  have hab := abs_sub_le
    (gammaAmplitude ((m:ℝ)*(1+u)/2)*gammaAmplitude ((m:ℝ)*(1-u)/2))
    (gammaAmplitude ((m:ℝ)*(1+u)/2)) 1
  rw [←mul_sub_one,abs_mul,abs_of_pos hpos0] at hab
  have hg0 := (abs_lt.mp h0).2
  dsimp [meshAmplitude]
  nlinarith [mul_lt_mul_of_pos_left h1 hpos0]

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex Set Filter
namespace Erdos1152.V5

def cardinalSinc (x : ℝ) : ℝ := Real.sinc (Real.pi*x)
def samplePoint (t θ : ℝ) (j : ℤ) : ℝ := ((j:ℝ)+θ)/t
def samplingSine (t θ : ℝ) (z : ℂ) : ℂ :=
  Complex.sin (Real.pi*((t:ℂ)*z-θ))
def contourRadius (t : ℝ) (N : ℕ) : ℝ := ((N:ℝ)+1/2)/t

def sineContourConstant : ℝ :=
  min (1/(2*Real.exp Real.pi)) ((1-Real.exp (-Real.pi/2))/2)

theorem sineContourConstant_pos : 0 < sineContourConstant := by
  apply lt_min
  · positivity
  · have h : Real.exp (-Real.pi/2) < 1 := by
      rw [←Real.exp_zero,Real.exp_lt_exp]
      linarith [Real.pi_pos]
    linarith

private theorem norm_sin_square (z : ℂ) :
    ‖Complex.sin z‖^2=Real.sin z.re^2+Real.sinh z.im^2 := by
  have hre : (Complex.sin z).re=Real.sin z.re*Real.cosh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have him : (Complex.sin z).im=Real.cos z.re*Real.sinh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,hre,him]
  calc
    _ = Real.sin z.re^2 * Real.cosh z.im^2 +
        Real.cos z.re^2 * Real.sinh z.im^2 := by ring
    _ = Real.sin z.re^2 + (Real.sin z.re^2 + Real.cos z.re^2) *
        Real.sinh z.im^2 := by rw [Real.cosh_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

private theorem real_sine_le_complex_sine (z : ℂ) :
    |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have h := norm_sin_square z
  nlinarith [sq_nonneg (Real.sinh z.im),sq_abs (Real.sin z.re),norm_nonneg (Complex.sin z)]

private theorem hyperbolic_sine_le_complex_sine (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have h := norm_sin_square z
  have he : Real.sinh |z.im|^2=Real.sinh z.im^2 := by
    rcases le_total 0 z.im with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Real.sinh_neg]; ring
  have hn : 0 ≤ Real.sinh |z.im| := Real.sinh_nonneg_iff.mpr (abs_nonneg _)
  nlinarith [sq_nonneg (Real.sin z.re),norm_nonneg (Complex.sin z)]

theorem sine_lower_on_half_integer_circle (N : ℕ) (hN : 1 ≤ N) (w : ℂ)
    (hw : ‖w‖=(N:ℝ)+1/2) :
    sineContourConstant*Real.exp (Real.pi*|w.im|) ≤ ‖Complex.sin (Real.pi*w)‖ := by
  have hp := Real.pi_pos
  have hNreal : (1:ℝ) ≤ N := by exact_mod_cast hN
  by_cases hv : 1/4 ≤ |w.im|
  · have hsmall : Real.exp (-2*(Real.pi*|w.im|)) ≤ Real.exp (-Real.pi/2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hrewrite : Real.sinh (Real.pi*|w.im|)=
        Real.exp (Real.pi*|w.im|)*(1-Real.exp (-2*(Real.pi*|w.im|)))/2 := by
      rw [Real.sinh_eq]
      rw [mul_sub,mul_one,←Real.exp_add]
      congr 2 <;> ring
    have h := hyperbolic_sine_le_complex_sine (Real.pi*w)
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
      abs_mul,abs_of_pos hp] at h
    rw [hrewrite] at h
    apply le_trans _ h
    have hc := min_le_right (1/(2*Real.exp Real.pi)) ((1-Real.exp (-Real.pi/2))/2)
    have hcoeff : sineContourConstant ≤ 
        (1-Real.exp (-2*(Real.pi*|w.im|)))/2 := by
      dsimp [sineContourConstant]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hcoeff
      (Real.exp_pos (Real.pi*|w.im|)).le]
  · have hv' : |w.im| ≤ 1/4 := (lt_of_not_ge hv).le
    have hreal : abs (|w.re|-((N:ℝ)+1/2)) ≤ 1/8 := by
      have hle : |w.re| ≤ (N:ℝ)+1/2 := (Complex.abs_re_le_norm w).trans_eq hw
      have heq : w.re^2+w.im^2=((N:ℝ)+1/2)^2 := by
        rw [←hw,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
      have him2 : w.im^2 ≤ (1/4:ℝ)^2 := by
        rw [← sq_abs w.im]
        exact pow_le_pow_left₀ (abs_nonneg _) hv' 2
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      nlinarith [sq_abs w.re,abs_nonneg w.re]
    have hsinhalf : |Real.sin (Real.pi*((N:ℝ)+1/2))|=1 := by
      rw [mul_add, show Real.pi * (1 / 2) = Real.pi / 2 by ring]
      simp [mul_comm Real.pi (N:ℝ),Real.sin_add,Real.cos_nat_mul_pi]
    have hnear := Real.abs_sin_sub_sin_le (Real.pi*|w.re|)
      (Real.pi*((N:ℝ)+1/2))
    have hgap : |Real.pi*|w.re|-Real.pi*((N:ℝ)+1/2)| ≤ 1/2 := by
      rw [←mul_sub,abs_mul,abs_of_pos hp]
      nlinarith [Real.pi_le_four]
    have hsin : 1/2 ≤ |Real.sin (Real.pi*w.re)| := by
      have htri := abs_sub_abs_le_abs_sub (Real.sin (Real.pi*((N:ℝ)+1/2)))
        (Real.sin (Real.pi*|w.re|))
      have he : |Real.sin (Real.pi*|w.re|)|=|Real.sin (Real.pi*w.re)| := by
        rcases le_total 0 w.re with hr|hr
        · rw [abs_of_nonneg hr]
        · rw [abs_of_nonpos hr,mul_neg,Real.sin_neg,abs_neg]
      rw [hsinhalf,he] at htri
      rw [abs_sub_comm] at htri
      linarith [hnear.trans hgap]
    have hcomp := real_sine_le_complex_sine (Real.pi*w)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hcomp
    apply le_trans _ (hsin.trans hcomp)
    have hexp : Real.exp (Real.pi*|w.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hc := min_le_left (1/(2*Real.exp Real.pi)) ((1-Real.exp (-Real.pi/2))/2)
    have hbound := mul_le_mul_of_nonneg_right hc
      (le_of_lt (Real.exp_pos (Real.pi*|w.im|)))
    apply hbound.trans
    calc
      _  ≤  (1 / (2 * Real.exp Real.pi)) * Real.exp Real.pi :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / 2 := by field_simp

theorem samplingSine_lower_on_contour (t θ : ℝ) (ht : 0 < t)
    (N : ℕ) (hN : 1 ≤ N) {z : ℂ}
    (hz : z∈Metric.sphere ((θ/t:ℝ):ℂ) (contourRadius t N)) :
    sineContourConstant*Real.exp (Real.pi*t*|z.im|) ≤ ‖samplingSine t θ z‖ := by
  have hw : ‖(t:ℂ)*z-θ‖=(N:ℝ)+1/2 := by
    have he : (t:ℂ)*z-θ=(t:ℂ)*(z-((θ/t:ℝ):ℂ)) := by
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast; field_simp [ht']
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
      (mem_sphere_iff_norm.mp hz)]
    dsimp [contourRadius]
    field_simp [ht.ne']
  have h := sine_lower_on_half_integer_circle N hN ((t:ℂ)*z-θ) hw
  simpa [samplingSine,abs_mul,abs_of_pos ht,mul_assoc] using h

@[simp] theorem samplingSine_at_grid (t θ : ℝ) (ht : t≠0) (j : ℤ) :
    samplingSine t θ (samplePoint t θ j)=0 := by
  have he : (t:ℂ)*(samplePoint t θ j:ℂ)-θ=(j:ℂ) := by
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    dsimp [samplePoint]; push_cast; field_simp [ht'] <;> ring
  rw [samplingSine,he]
  simpa [mul_comm] using Complex.sin_int_mul_pi j

theorem complex_cos_int_mul_pi (j : ℤ) :
    Complex.cos ((j:ℂ)*Real.pi)=(-1:ℂ)^j := by
  simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one] using
    congrArg Complex.ofReal (Real.cos_int_mul_pi j)

theorem samplingSine_derivative (t θ : ℝ) (ht : t≠0) (j : ℤ) :
    deriv (samplingSine t θ) (samplePoint t θ j)=
      (Real.pi*t:ℝ)*(-1:ℂ)^j := by
  have hd (z : ℂ) : HasDerivAt (samplingSine t θ)
      ((Real.pi*t:ℝ)*Complex.cos (Real.pi*((t:ℂ)*z-θ))) z := by
    change HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi:ℂ) * ((t:ℂ) * w - (θ:ℂ)))) _ z
    simpa [samplingSine, Function.comp_def, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using
      (Complex.hasDerivAt_sin _).comp z
        ((((hasDerivAt_id z).const_mul (t:ℂ)).sub_const (θ:ℂ)).const_mul (Real.pi:ℂ))
  rw [(hd _).deriv]
  have he : (t:ℂ)*(samplePoint t θ j:ℂ)-θ=(j:ℂ) := by
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    dsimp [samplePoint]; push_cast; field_simp [ht'] <;> ring
  rw [he]
  simp [mul_comm (Real.pi:ℂ) (j:ℂ),complex_cos_int_mul_pi]

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex Set Filter
namespace Erdos1152.V5

def symmetricIndices (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) N
def latticeWeight (j : ℤ) : ℝ := 1/(1+|(j:ℝ)|)^4

theorem symmetricIndices_tendsto : Tendsto symmetricIndices atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  apply (Filter.eventually_all_finset s).mpr
  intro j hj
  filter_upwards [eventually_ge_atTop j.natAbs] with N hN
  have hp : j  ≤  (j.natAbs : ℤ) := Int.le_natAbs
  have hm : -j  ≤  (j.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -j))
  simpa [symmetricIndices,Finset.mem_Icc] using
    (show -(N:ℤ) ≤ j ∧ j ≤ N by omega)

theorem latticeWeight_nonneg (j : ℤ) : 0 ≤ latticeWeight j := by
  unfold latticeWeight; positivity

theorem latticeWeight_summable : Summable latticeWeight := by
  apply (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (4:ℕ))).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with j hj
  have hn : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  rw [Real.norm_eq_abs,abs_of_nonneg (latticeWeight_nonneg j),latticeWeight]
  rw [←(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs (j:ℝ)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ hn.le (by linarith) 4)

theorem lattice_distance_comparison (t θ : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ : |θ| ≤ 1/2) (j : ℤ) :
    1+|(j:ℝ)| ≤ 2*(1+|samplePoint t θ j|) := by
  have hsum : (j:ℝ)+θ=t*samplePoint t θ j := by
    dsimp [samplePoint]; field_simp
  have htriangle := abs_sub ((j:ℝ)+θ) θ
  rw [add_sub_cancel_right,hsum,abs_mul,abs_of_pos ht] at htriangle
  have hmul := mul_le_mul_of_nonneg_right ht1 (abs_nonneg (samplePoint t θ j))
  nlinarith [abs_nonneg (samplePoint t θ j)]

theorem sample_moment_bound (g : ℂ→ℂ) (C σ t θ : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (d : ℕ) (hd : d ≤ 2) (j : ℤ) :
    ‖((samplePoint t θ j:ℂ)^d)*g (samplePoint t θ j)‖ ≤ 16*C*latticeWeight j := by
  let v := samplePoint t θ j
  have hv : ‖(v:ℂ)‖=|v| := by simp
  have hb : ‖g v‖ ≤ C/(1+|v|)^6 := by
    simpa using hg (v:ℂ)
  have hpow : |v|^d ≤ (1+|v|)^2 := by
    interval_cases d
    · simp only [pow_zero]
      nlinarith [abs_nonneg v, sq_nonneg (|v|)]
    · simp only [pow_one]
      nlinarith [abs_nonneg v, sq_nonneg (|v|)]
    · exact pow_le_pow_left₀ (abs_nonneg v) (by linarith) 2
  have hdist := lattice_distance_comparison t θ ht ht1 hθ j
  have hdist4 := pow_le_pow_left₀ (by positivity) hdist 4
  rw [mul_pow] at hdist4
  norm_num at hdist4
  rw [norm_mul,norm_pow,hv]
  calc
    |v|^d*‖g v‖ ≤ (1+|v|)^2*(C/(1+|v|)^6) :=
      mul_le_mul hpow hb (norm_nonneg _) (by positivity)
    _=C/(1+|v|)^4 := by field_simp
    _ ≤ 16*C*latticeWeight j := by
      unfold latticeWeight
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hdist4 hC]

theorem sample_moment_summable (g : ℂ→ℂ) (C σ t θ : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (d : ℕ) (hd : d ≤ 2) :
    Summable (fun j:ℤ => (samplePoint t θ j:ℂ)^d*g (samplePoint t θ j)) :=
  (latticeWeight_summable.mul_left (16*C)).of_norm_bounded
    (sample_moment_bound g C σ t θ hC ht ht1 hθ hg d hd)

theorem sign_norm (j : ℤ) : ‖(-1:ℂ)^j‖=1 := by simp

theorem sign_mul_self (j : ℤ) : (-1:ℂ)^j*(-1:ℂ)^j=1 := by
  rw [← mul_zpow]
  norm_num

theorem inverse_sign (j : ℤ) : ((-1:ℂ)^j)⁻¹=(-1:ℂ)^j :=
  inv_eq_of_mul_eq_one_left (sign_mul_self j)

theorem signed_moment_summable (g : ℂ→ℂ) (C σ t θ : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (d : ℕ) (hd : d ≤ 2) :
    Summable (fun j:ℤ => (-1:ℂ)^j*(samplePoint t θ j:ℂ)^d*g (samplePoint t θ j)) := by
  apply (latticeWeight_summable.mul_left (16*C)).of_norm_bounded
  intro j
  simpa [mul_assoc,norm_mul,sign_norm] using
    sample_moment_bound g C σ t θ hC ht ht1 hθ hg d hd j

def samplingTail (N : ℕ) : ℝ :=
  (∑'j:ℤ,latticeWeight j)-∑j∈symmetricIndices N,latticeWeight j

theorem samplingTail_nonneg (N : ℕ) : 0 ≤ samplingTail N := by
  exact sub_nonneg.mpr (Summable.sum_le_tsum (symmetricIndices N)
    (fun j hj => latticeWeight_nonneg j) latticeWeight_summable)

theorem samplingTail_tendsto : Tendsto samplingTail atTop (𝓝 0) := by
  have h := latticeWeight_summable.hasSum.comp symmetricIndices_tendsto
  have hc : Tendsto (fun _ : ℕ => ∑'j:ℤ,latticeWeight j) atTop
      (𝓝 (∑'j:ℤ,latticeWeight j)) := tendsto_const_nhds
  change Tendsto (fun N => (∑'j:ℤ,latticeWeight j) -
    ∑j∈symmetricIndices N,latticeWeight j) atTop (𝓝 0)
  simpa using hc.sub h

theorem norm_tsum_sub_symmetric_le {f : ℤ→ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀j,‖f j‖ ≤ D*latticeWeight j) (N : ℕ) :
    ‖(∑'j,f j)-∑j∈symmetricIndices N,f j‖ ≤ D*samplingTail N := by
  have hs : Summable f := (latticeWeight_summable.mul_left D).of_norm_bounded hf
  have hw := (latticeWeight_summable.mul_left D)
  have hn : Summable (fun j : ℤ => ‖f j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hf hw
  rw [←hs.sum_add_tsum_compl (s := symmetricIndices N),add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (hn.subtype _)).trans
  calc
    (∑'j:{j:ℤ // j∉symmetricIndices N},‖f j‖)
         ≤ ∑'j:{j:ℤ // j∉symmetricIndices N},D*latticeWeight j :=
      Summable.tsum_le_tsum (fun j => hf j) (hn.subtype _) (hw.subtype _)
    _=D*samplingTail N := by
      rw [tsum_mul_left]
      unfold samplingTail
      have he := latticeWeight_summable.sum_add_tsum_compl (s := symmetricIndices N)
      congr 1
      change (∑'j : ↥((↑(symmetricIndices N) : Set ℤ)ᶜ), latticeWeight j) = _
      linarith

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex MeasureTheory Set Filter
namespace Erdos1152.V5

def sampleNodes (t θ : ℝ) (N : ℕ) : Finset ℂ :=
  (symmetricIndices N).image (fun j => (samplePoint t θ j:ℂ))

theorem samplePoint_injective (t θ : ℝ) (ht : t≠0) :
    Function.Injective (fun j:ℤ => (samplePoint t θ j:ℂ)) := by
  intro j k h
  have hr : samplePoint t θ j=samplePoint t θ k := Complex.ofReal_injective h
  dsimp [samplePoint] at hr
  exact_mod_cast (add_right_cancel ((div_left_inj' ht).mp hr))

theorem sampleNodes_inside (t θ : ℝ) (ht : 0 < t) (N : ℕ) :
    ∀a∈sampleNodes t θ N,a∈Metric.ball ((θ/t:ℝ):ℂ) (contourRadius t N) := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  have hj' : |(j:ℝ)| ≤ N := by
    have hh := Finset.mem_Icc.mp hj
    exact abs_le.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  rw [Metric.mem_ball,dist_eq_norm]
  have he : (samplePoint t θ j:ℂ)-((θ/t:ℝ):ℂ)=((j:ℝ)/t:ℝ) := by
    dsimp [samplePoint]; push_cast; field_simp; ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos ht]
  exact (div_lt_div_iff_of_pos_right ht).mpr (by linarith)

theorem samplingSine_zero_iff (t θ : ℝ) (ht : t≠0) (z : ℂ) :
    samplingSine t θ z=0 ↔ ∃j:ℤ,z=(samplePoint t θ j:ℂ) := by
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := Complex.sin_eq_zero_iff.mp hz
    refine ⟨j,?_⟩
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    have ht' : (t:ℂ)≠0 := by exact_mod_cast ht
    dsimp [samplePoint]
    push_cast
    field_simp [ht']
    apply mul_left_cancel₀ hπ
    linear_combination hj
  · rintro ⟨j,rfl⟩
    exact samplingSine_at_grid t θ ht j

theorem samplingSine_all_zeros_in_disk (t θ : ℝ) (ht : 0 < t) (N : ℕ) :
    ∀z∈Metric.closedBall ((θ/t:ℝ):ℂ) (contourRadius t N),
      samplingSine t θ z=0→z∈sampleNodes t θ N := by
  intro z hz hzero
  obtain ⟨j,rfl⟩ := (samplingSine_zero_iff t θ ht.ne' z).mp hzero
  apply Finset.mem_image.mpr
  refine ⟨j,?_,rfl⟩
  have hdist := Metric.mem_closedBall.mp hz
  have he : dist (samplePoint t θ j:ℂ) ((θ/t:ℝ):ℂ)=|(j:ℝ)|/t := by
    rw [dist_eq_norm]
    have hh : (samplePoint t θ j:ℂ)-((θ/t:ℝ):ℂ)=((j:ℝ)/t:ℝ) := by
      dsimp [samplePoint]; push_cast; field_simp; ring
    rw [hh]; simp [abs_div,abs_of_pos ht]
  rw [he] at hdist
  have hj : |(j:ℝ)| ≤ (N:ℝ)+1/2 :=
    (div_le_div_iff_of_pos_right ht).mp hdist
  have hj' := abs_le.mp hj
  have hupper : j ≤ N := by
    have hi : j < (N:ℤ)+1 := by
      exact_mod_cast (show (j:ℝ) < (N:ℝ)+1 by linarith)
    omega
  have hlower : -(N:ℤ) ≤ j := by
    have : -(N:ℝ)-1 < (j:ℝ) := by linarith
    have hi : -(N:ℤ)-1 < j := by exact_mod_cast this
    omega
  exact Finset.mem_Icc.mpr ⟨hlower,hupper⟩

theorem sampleNodes_simple (t θ : ℝ) (ht : 0 < t) (N : ℕ) :
    ∀a∈sampleNodes t θ N,deriv (samplingSine t θ) a≠0 := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  rw [samplingSine_derivative t θ ht.ne' j]
  apply mul_ne_zero
  · exact_mod_cast mul_ne_zero Real.pi_ne_zero ht.ne'
  · exact zpow_ne_zero _ (by norm_num)

theorem sampling_contour_geometry (t θ : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ : |θ| ≤ 1/2) (N : ℕ) {z : ℂ}
    (hz : z∈Metric.sphere ((θ/t:ℝ):ℂ) (contourRadius t N)) :
    (N:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ ((N:ℝ)+1)/t := by
  have ha : ‖((θ/t:ℝ):ℂ)‖ ≤ 1/(2*t) := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos ht]
    exact (div_le_div_of_nonneg_right hθ ht.le).trans_eq (by ring)
  have he : ‖z-((θ/t:ℝ):ℂ)‖=((N:ℝ)+1/2)/t := mem_sphere_iff_norm.mp hz
  have htN : (N:ℝ)*t ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg N) ht1
  constructor
  · have hn := norm_sub_le z ((θ/t:ℝ):ℂ)
    rw [he] at hn
    have h := (div_le_iff₀ ht).mp hn
    have h2 := mul_le_mul_of_nonneg_right ha ht.le
    have hcancel : (1/(2*t))*t=1/2 := by field_simp
    rw [hcancel] at h2
    nlinarith
  · have hn := norm_add_le (z-((θ/t:ℝ):ℂ)) ((θ/t:ℝ):ℂ)
    rw [sub_add_cancel,he] at hn
    apply hn.trans
    calc
      _ ≤ ((N:ℝ)+1/2)/t+1/(2*t) := add_le_add_right ha _
      _=((N:ℝ)+1)/t := by field_simp; ring

theorem moment_integrand_contour_bound
    (g : ℂ→ℂ) (C σ t θ : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ : |θ| ≤ 1/2) (hσ : σ ≤ Real.pi*t)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (d : ℕ) (hd : d ≤ 1) (N : ℕ) (hN : 1 ≤ N) {z : ℂ}
    (hz : z∈Metric.sphere ((θ/t:ℝ):ℂ) (contourRadius t N)) :
    ‖z^d*g z/samplingSine t θ z‖ ≤ 
      ((N:ℝ)+1)/t*(C/sineContourConstant)/((N:ℝ)+1)^6 := by
  have hc := sineContourConstant_pos
  have hlow := samplingSine_lower_on_contour t θ ht N hN hz
  have hgeo := sampling_contour_geometry t θ ht ht1 hθ N hz
  have hpos : 0 < sineContourConstant*Real.exp (Real.pi*t*|z.im|) := by positivity
  have he : Real.exp (σ*|z.im|) ≤ Real.exp (Real.pi*t*|z.im|) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
  have hb : ‖g z/samplingSine t θ z‖ ≤ 
      (C/sineContourConstant)/((N:ℝ)+1)^6 := by
    rw [norm_div]
    calc
      _ ≤ (C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)/
          (sineContourConstant*Real.exp (Real.pi*t*|z.im|)) :=
        div_le_div₀ (by positivity) (hg z) hpos hlow
      _ ≤ (C*Real.exp (Real.pi*t*|z.im|)/((N:ℝ)+1)^6)/
          (sineContourConstant*Real.exp (Real.pi*t*|z.im|)) := by
        apply div_le_div_of_nonneg_right _ hpos.le
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he hC)
          (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith [hgeo.1]) 6
      _=(C/sineContourConstant)/((N:ℝ)+1)^6 := by
        field_simp
  have hpow : ‖z‖^d ≤ ((N:ℝ)+1)/t := by
    interval_cases d
    · norm_num
      rw [le_div_iff₀ ht]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    · simpa using hgeo.2
  calc
    ‖z^d*g z/samplingSine t θ z‖ = ‖z‖^d * ‖g z/samplingSine t θ z‖ := by
      rw [mul_div_assoc, norm_mul, norm_pow]
    _  ≤  (((N:ℝ)+1)/t)*((C/sineContourConstant)/((N:ℝ)+1)^6) :=
      mul_le_mul hpow hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem vanishing_contour_bound (C t : ℝ) :
    Tendsto (fun N:ℕ => (2*Real.pi*C/(sineContourConstant*t^2))*
      (1/((N:ℝ)+1))^4) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 4 ≠ 0), mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4 |>.const_mul
      (2*Real.pi*C/(sineContourConstant*t^2))

theorem moment_contour_tendsto_zero
    (g : ℂ→ℂ) (C σ t θ : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ : |θ| ≤ 1/2) (hσ : σ ≤ Real.pi*t)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (d : ℕ) (hd : d ≤ 1) :
    Tendsto (fun N => ∮z in C(((θ/t:ℝ):ℂ),contourRadius t N),
      z^d*g z/samplingSine t θ z) atTop (𝓝 0) := by
  have hc := sineContourConstant_pos
  apply squeeze_zero_norm' (a := fun N:ℕ =>
    (2*Real.pi*C/(sineContourConstant*t^2))*(1/((N:ℝ)+1))^4)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have h := circleIntegral.norm_integral_le_of_norm_le_const
      (f := fun z : ℂ => z^d*g z/samplingSine t θ z)
      (c := ((θ/t:ℝ):ℂ)) (R := contourRadius t N)
      (by dsimp [contourRadius]; positivity)
      (fun z hz => moment_integrand_contour_bound g C σ t θ hC ht ht1 hθ hσ hg d hd N hN hz)
    apply h.trans
    have hr : contourRadius t N ≤ ((N:ℝ)+1)/t := by
      dsimp [contourRadius]; gcongr <;> norm_num
    calc
      _ ≤ 2*Real.pi*(((N:ℝ)+1)/t)*
          (((N:ℝ)+1)/t*(C/sineContourConstant)/((N:ℝ)+1)^6) := by gcongr <;> positivity
      _=(2*Real.pi*C/(sineContourConstant*t^2))*(1/((N:ℝ)+1))^4 := by
        field_simp
  · exact vanishing_contour_bound C t

theorem cauchy_contour_tendsto_zero
    (g : ℂ→ℂ) (C σ t θ : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ : |θ| ≤ 1/2) (hσ : σ ≤ Real.pi*t)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6) (ξ : ℂ) :
    Tendsto (fun N => ∮z in C(((θ/t:ℝ):ℂ),contourRadius t N),
      (g z/samplingSine t θ z)/(z-ξ)) atTop (𝓝 0) := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (‖ξ‖+1)
  have hc := sineContourConstant_pos
  apply squeeze_zero_norm' (a := fun N:ℕ =>
    (2*Real.pi*C/(sineContourConstant*t^2))*(1/((N:ℝ)+1))^4)
  · filter_upwards [eventually_ge_atTop (max 1 N₀)] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hrad : 0 < contourRadius t N := by dsimp [contourRadius]; positivity
    have hp (z : ℂ) (hz : z∈Metric.sphere ((θ/t:ℝ):ℂ) (contourRadius t N)) :
        ‖(g z/samplingSine t θ z)/(z-ξ)‖ ≤ 
          ((N:ℝ)+1)/t*(C/sineContourConstant)/((N:ℝ)+1)^6 := by
      have hgeo := sampling_contour_geometry t θ ht ht1 hθ N hz
      have hnn : (N₀:ℝ) ≤ N := by exact_mod_cast (le_max_right 1 N₀).trans hN
      have hdist : 1 ≤ ‖z-ξ‖ := by
        have hh := norm_sub_norm_le z ξ
        nlinarith
      rw [norm_div]
      apply (div_le_self (norm_nonneg _) hdist).trans
      simpa using moment_integrand_contour_bound g C σ t θ hC ht ht1 hθ hσ hg 0
        (by norm_num) N hN1 hz
    have hi := circleIntegral.norm_integral_le_of_norm_le_const
      (f := fun z : ℂ => (g z/samplingSine t θ z)/(z-ξ))
      (c := ((θ/t:ℝ):ℂ)) (R := contourRadius t N) hrad.le hp
    apply hi.trans
    have hr : contourRadius t N ≤ ((N:ℝ)+1)/t := by
      dsimp [contourRadius]; gcongr <;> norm_num
    calc
      _ ≤ 2*Real.pi*(((N:ℝ)+1)/t)*
        (((N:ℝ)+1)/t*(C/sineContourConstant)/((N:ℝ)+1)^6) := by gcongr <;> positivity
      _=(2*Real.pi*C/(sineContourConstant*t^2))*(1/((N:ℝ)+1))^4 := by
        field_simp
  · exact vanishing_contour_bound C t

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex MeasureTheory Set Filter
namespace Erdos1152.V5

def poleRemainder (f h : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) : ℂ :=
  if z ∈ s then
    deriv (fun w => f w / dslope h z w) z -
      ∑ a ∈ s.erase z, (f a / deriv h a) / (z-a)
  else f z / h z - ∑ a ∈ s, (f a / deriv h a) / (z-a)

private theorem differentiableAt_dslope_of_entire (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (a z : ℂ) : DifferentiableAt ℂ (dslope f a) z := by
  exact (differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (c := a) (by simp)).mpr
      hf.differentiableOn)) z

private theorem local_quotient_sub_pole {f h : ℂ → ℂ} {a z : ℂ}
    (ha : h a=0) (hda : deriv h a≠0) (hz : z≠a) (hhz : dslope h a z≠0) :
    f z/h z-(f a/deriv h a)/(z-a)=
      dslope (fun w => f w/dslope h a w) a z := by
  have hfact : h z=(z-a)*dslope h a z := by
    simpa [smul_eq_mul,ha] using (sub_smul_dslope h a z).symm
  rw [dslope_of_ne (fun w => f w/dslope h a w) hz]
  simp only [slope,dslope_same,smul_eq_mul,vsub_eq_sub]
  rw [hfact]
  field_simp [sub_ne_zero.mpr hz,hda,hhz]
  <;> ring

theorem differentiableAt_poleRemainder_at_node
    (f h : ℂ → ℂ) (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (s : Finset ℂ) {a : ℂ} (ha : a∈s) (hzero : h a=0)
    (hsimple : deriv h a≠0) : DifferentiableAt ℂ (poleRemainder f h s) a := by
  classical
  let q : ℂ → ℂ := fun z => f z/dslope h a z
  have hds := differentiableAt_dslope_of_entire h hh a a
  have hq : DifferentiableAt ℂ q a :=
    (hf a).div hds (by simpa using hsimple)
  have hqnear : ∀ᶠz in 𝓝 a, DifferentiableAt ℂ q z := by
    filter_upwards [hds.continuousAt.eventually_ne (by simpa using hsimple)] with z hz
    exact (hf z).div (differentiableAt_dslope_of_entire h hh a z) hz
  have hdsq : DifferentiableAt ℂ (dslope q a) a := by
    obtain ⟨U,hUs,hU,haU⟩ := mem_nhds_iff.mp hqnear
    exact ((Complex.differentiableOn_dslope (hU.mem_nhds haU)).mpr
      (fun z hz => (hUs hz).differentiableWithinAt)).differentiableAt (hU.mem_nhds haU)
  have havoid : ∀ᶠz in 𝓝 a, ∀b∈s.erase a,z≠b := by
    apply (Filter.eventually_all_finset _).mpr
    intro b hb
    exact eventually_ne_nhds (Finset.mem_erase.mp hb).1.symm
  have hdn : ∀ᶠz in 𝓝 a, dslope h a z≠0 :=
    hds.continuousAt.eventually_ne (by simpa using hsimple)
  have heq : poleRemainder f h s =ᶠ[𝓝 a]
      fun z => dslope q a z-∑b∈s.erase a,(f b/deriv h b)/(z-b) := by
    filter_upwards [havoid,hdn] with z hz hdz
    by_cases hza : z=a
    · subst z
      simp [poleRemainder,ha,q,dslope_same]
    · have hzs : z∉s := by
        intro hmem
        exact hz z (Finset.mem_erase.mpr ⟨hza,hmem⟩) rfl
      rw [poleRemainder,if_neg hzs,←Finset.add_sum_erase s
        (fun b => (f b/deriv h b)/(z-b)) ha]
      rw [←sub_sub]
      congr 1
      exact local_quotient_sub_pole hzero hsimple hza hdz
  apply DifferentiableAt.congr_of_eventuallyEq _ heq
  apply hdsq.sub
  apply DifferentiableAt.fun_sum
  intro b hb
  exact (differentiableAt_const (f b/deriv h b)).div
    ((hasDerivAt_id a).sub_const b).differentiableAt
    (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)

private theorem differentiableAt_poleRemainder_off_nodes
    (f h : ℂ → ℂ) (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (s : Finset ℂ) {z : ℂ} (hz : z∉s) (hhz : h z≠0) :
    DifferentiableAt ℂ (poleRemainder f h s) z := by
  classical
  have havoid : ∀ᶠw in 𝓝 z,w∉s := s.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  have heq : poleRemainder f h s =ᶠ[𝓝 z]
      fun w => f w/h w-∑a∈s,(f a/deriv h a)/(w-a) := by
    filter_upwards [havoid] with w hw
    simp [poleRemainder,hw]
  apply DifferentiableAt.congr_of_eventuallyEq _ heq
  refine ((hf z).div (hh z) hhz).sub ?_
  apply DifferentiableAt.fun_sum
  intro a ha
  exact (differentiableAt_const (f a/deriv h a)).div
    ((hasDerivAt_id z).sub_const a).differentiableAt
    (sub_ne_zero.mpr (fun h => hz (h.symm ▸ ha)))

set_option maxHeartbeats 1600000 in

theorem circleIntegral_finite_simple_poles
    (f h : ℂ → ℂ) (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (s : Finset ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hin : ∀a∈s,a∈Metric.ball c R)
    (hzero : ∀a∈s,h a=0) (hsimple : ∀a∈s,deriv h a≠0)
    (hall : ∀z∈Metric.closedBall c R,h z=0→z∈s) :
    ∮z in C(c,R), f z/h z = (2*Real.pi*Complex.I)*∑a∈s,f a/deriv h a := by
  classical
  have hd : ∀z∈Metric.closedBall c R,
      DifferentiableAt ℂ (poleRemainder f h s) z := by
    intro z hz
    by_cases hzs : z∈s
    · exact differentiableAt_poleRemainder_at_node f h hf hh s hzs
        (hzero z hzs) (hsimple z hzs)
    · exact differentiableAt_poleRemainder_off_nodes f h hf hh s hzs
        (fun hh0 => hzs (hall z hz hh0))
  have hrem : ∮z in C(c,R),poleRemainder f h s z=0 := by
    apply DiffContOnCl.circleIntegral_eq_zero hR.le
    refine ⟨fun z hz => (hd z (Metric.ball_subset_closedBall hz)).differentiableWithinAt,?_⟩
    rw [closure_ball c hR.ne']
    exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have haway (z : ℂ) (hz : z∈Metric.sphere c R) : z∉s := by
    intro hzs
    exact Metric.sphere_disjoint_ball.ne_of_mem hz (hin z hzs) rfl
  have hnonzero (z : ℂ) (hz : z∈Metric.sphere c R) : h z≠0 :=
    fun hz0 => haway z hz (hall z (Metric.sphere_subset_closedBall hz) hz0)
  have hfi : CircleIntegrable (fun z => f z/h z) c R :=
    ContinuousOn.circleIntegrable hR.le
      (hf.continuous.continuousOn.div hh.continuous.continuousOn hnonzero)
  have hpi (a : ℂ) (ha : a∈s) :
      CircleIntegrable (fun z => (f a/deriv h a)/(z-a)) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hz (hin a ha)))
  have hp := CircleIntegrable.fun_sum s (fun a ha => hpi a ha)
  have hex : ∮z in C(c,R),poleRemainder f h s z =
      (∮z in C(c,R),f z/h z)-∑a∈s,∮z in C(c,R),(f a/deriv h a)/(z-a) := by
    rw [circleIntegral.integral_congr hR.le (fun z hz =>
      show poleRemainder f h s z=f z/h z-∑a∈s,(f a/deriv h a)/(z-a) by
        simp [poleRemainder,haway z hz]),
      circleIntegral.integral_sub hfi hp,circleIntegral.integral_fun_sum]
    exact fun a ha => hpi a ha
  rw [hex] at hrem
  apply sub_eq_zero.mp at hrem
  rw [hrem]
  have hterm : ∀a∈s,(∮z in C(c,R),(f a/deriv h a)/(z-a)) =
      (f a/deriv h a)*(2*Real.pi*Complex.I) := by
    intro a ha
    simp_rw [div_eq_mul_inv,circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (hin a ha)]
  rw [Finset.sum_congr rfl hterm,←Finset.sum_mul,mul_comm]

theorem cauchy_finite_simple_poles
    (f h : ℂ → ℂ) (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (s : Finset ℂ) (c ξ : ℂ) (R : ℝ) (hR : 0 < R)
    (hξ : ξ∈Metric.ball c R) (hξh : h ξ≠0)
    (hin : ∀a∈s,a∈Metric.ball c R)
    (hzero : ∀a∈s,h a=0) (hsimple : ∀a∈s,deriv h a≠0)
    (hall : ∀z∈Metric.closedBall c R,h z=0→z∈s) :
    (2*Real.pi*Complex.I)⁻¹*(∮z in C(c,R),(f z/h z)/(z-ξ)) =
      f ξ/h ξ-∑a∈s,(f a/deriv h a)/(ξ-a) := by
  classical
  let H : ℂ→ℂ := fun z => h z*(z-ξ)
  have hξs : ξ∉s := fun hhx => hξh (hzero ξ hhx)
  have hH (a : ℂ) : deriv H a=deriv h a*(a-ξ)+h a := by
    simpa only [H, mul_one, Pi.mul_def, id_eq] using
      ((hh a).hasDerivAt.mul ((hasDerivAt_id a).sub_const ξ)).deriv
  have hin' : ∀a∈insert ξ s,a∈Metric.ball c R := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hξ
    · exact hin a ha
  have hzero' : ∀a∈insert ξ s,H a=0 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp [H]
    · simp [H,hzero a ha]
  have hsimple' : ∀a∈insert ξ s,deriv H a≠0 := by
    intro a ha
    rw [hH]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simpa using hξh
    · rw [hzero a ha,add_zero]
      exact mul_ne_zero (hsimple a ha) (sub_ne_zero.mpr (fun haξ => hξs (haξ ▸ ha)))
  have hall' : ∀z∈Metric.closedBall c R,H z=0→z∈insert ξ s := by
    intro z hz hhz
    rcases mul_eq_zero.mp hhz with hhz|hhz
    · exact Finset.mem_insert_of_mem (hall z hz hhz)
    · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp hhz))
  have heq := circleIntegral_finite_simple_poles f H hf
    (hh.mul (differentiable_id.sub_const ξ)) (insert ξ s) c R hR
    hin' hzero' hsimple' hall'
  have h2π : (2*Real.pi*Complex.I:ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [Finset.sum_insert hξs,hH] at heq
  simp only [sub_self,mul_zero,zero_add] at heq
  have hterms : ∑a∈s,f a/deriv H a = -∑a∈s,(f a/deriv h a)/(ξ-a) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hH,hzero a ha,add_zero,←neg_sub ξ a]
    simp only [mul_neg,div_neg,div_div]
  rw [hterms] at heq
  have hfun : (fun z => (f z/h z)/(z-ξ))=(fun z => f z/H z) := by
    ext z
    simp only [H,div_div]
  rw [hfun,heq,←mul_assoc,inv_mul_cancel₀ h2π,one_mul]
  exact (sub_eq_add_neg _ _).symm

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open MeasureTheory Set Filter
namespace Erdos1152.V5

def entireSinc (z : ℂ) : ℂ := if z=0 then 1 else Complex.sin z/z

theorem entireSinc_eq_dslope : entireSinc=dslope Complex.sin 0 := by
  ext z
  by_cases hz : z=0
  · simp [entireSinc,hz,dslope_same]
  · simp [entireSinc,hz,dslope_of_ne Complex.sin hz,slope,div_eq_mul_inv,mul_comm]

theorem differentiable_entireSinc : Differentiable ℂ entireSinc := by
  rw [entireSinc_eq_dslope]
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (c := 0) (by simp)).mpr
      Complex.differentiable_sin.differentiableOn)

@[simp] theorem entireSinc_zero : entireSinc 0=1 := by simp [entireSinc]

@[simp] theorem entireSinc_real (x : ℝ) : entireSinc (x:ℂ)=(Real.sinc x:ℂ) := by
  by_cases hx : x=0
  · simp [hx]
  · simp [entireSinc,Real.sinc,hx,Complex.ofReal_eq_zero,Complex.ofReal_sin]

theorem norm_complex_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp]
  have h1 : (-(z*Complex.I)).re ≤ |z.im| := by simp; exact le_abs_self _
  have h2 : (z*Complex.I).re ≤ |z.im| := by simp; exact neg_le_abs _
  linarith [Real.exp_le_exp.mpr h1,Real.exp_le_exp.mpr h2]

theorem norm_complex_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos,norm_div]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp]
  have h1 : (-(z*Complex.I)).re ≤ |z.im| := by simp; exact le_abs_self _
  have h2 : (z*Complex.I).re ≤ |z.im| := by simp; exact neg_le_abs _
  linarith [Real.exp_le_exp.mpr h1,Real.exp_le_exp.mpr h2]

theorem entireSinc_integral (z : ℂ) :
    entireSinc z=∫t:ℝ in (0:ℝ)..1,Complex.cos (z*t) := by
  by_cases hz : z=0
  · simp [hz]
  have hd (t : ℝ) : HasDerivAt (fun s:ℝ => Complex.sin (z*s)/z)
      (Complex.cos (z*t)) t := by
    apply HasDerivAt.comp_ofReal (e := fun s:ℂ => Complex.sin (z*s)/z)
    simpa only [Function.comp_def, id_eq, mul_one, mul_div_cancel_right₀ _ hz] using
      ((Complex.hasDerivAt_sin (z*t)).comp (t:ℂ)
        ((hasDerivAt_id (t:ℂ)).const_mul z)).div_const z
  have hi : IntervalIntegrable (fun t:ℝ => Complex.cos (z*t)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t) hi]
  simp [entireSinc,hz]

theorem norm_entireSinc_le_exp (z : ℂ) : ‖entireSinc z‖ ≤ Real.exp |z.im| := by
  rw [entireSinc_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => Complex.cos (z*t))
    (a := (0:ℝ)) (b := 1) (C := Real.exp |z.im|) (fun t ht => ?_)
  · simpa using h
  · apply (norm_complex_cos_le (z*t)).trans
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
      abs_mul,Real.norm_eq_abs]
    have ht' : 0 ≤ t ∧ t ≤ 1 := by
      have htt : 0 < t ∧ t ≤ 1 := by
        simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
      exact ⟨htt.1.le,htt.2⟩
    rw [abs_of_nonneg ht'.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht'.2

theorem norm_entireSinc_decay (z : ℂ) :
    ‖entireSinc z‖ ≤ 2*Real.exp |z.im|/(1+‖z‖) := by
  by_cases hz : ‖z‖ ≤ 1
  · apply (norm_entireSinc_le_exp z).trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos |z.im|]
  · have hn : 0<‖z‖ := by linarith [norm_nonneg z]
    have hzne : z≠0 := norm_pos_iff.mp hn
    rw [entireSinc,if_neg hzne,norm_div]
    apply (div_le_div_of_nonneg_right (norm_complex_sin_le z) hn.le).trans
    rw [div_le_div_iff₀ hn (by positivity)]
    nlinarith [Real.exp_pos |z.im|]

theorem sinc_power_nonneg (γ x : ℝ) : 0 ≤ Real.sinc (γ*x)^4 := by positivity

theorem sinc_power_le_one (γ x : ℝ) : Real.sinc (γ*x)^4 ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (γ*x)) 4
  simpa only [show (4:ℕ)=2*2 from rfl,pow_mul,sq_abs,one_pow] using h

theorem exists_sinc_fourth_near_one : ∃η > 0,∀x:ℝ,|x| ≤ η→1/2 ≤ Real.sinc x^4 := by
  have hc := (Real.continuous_sinc.pow 4).continuousAt (x := 0)
  obtain ⟨η,hη,hηc⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  refine ⟨η/2,by positivity,?_⟩
  intro x hx
  have hh := hηc (show dist x 0<η by simpa [Real.dist_eq] using hx.trans_lt (half_lt_self hη))
  simp only [Pi.pow_apply,Real.sinc_zero,one_pow,Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).1]

theorem sinc_fourth_tail {γ d : ℝ} (hγ : 0<γ) (hd : d≠0) :
    Real.sinc (γ*d)^4 ≤ (1/(γ*|d|))^4 := by
  have hgd : γ*d≠0 := mul_ne_zero hγ.ne' hd
  have h : |Real.sinc (γ*d)| ≤ 1/(γ*|d|) := by
    rw [Real.sinc_of_ne_zero hgd,abs_div,abs_mul,abs_of_pos hγ]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 4
  simpa only [show (4:ℕ)=2*2 from rfl,pow_mul,sq_abs,one_pow] using hh

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex MeasureTheory Set Filter
namespace Erdos1152.V5

private theorem grid_residue_sum (f : ℂ→ℂ) (t θ : ℝ) (ht : 0 < t) (N : ℕ) :
    ∑a∈sampleNodes t θ N,f a/deriv (samplingSine t θ) a =
      (Real.pi*t:ℝ)⁻¹*∑j∈symmetricIndices N,(-1:ℂ)^j*f (samplePoint t θ j) := by
  rw [sampleNodes,Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [samplingSine_derivative t θ ht.ne' j,div_eq_mul_inv,mul_inv_rev,inverse_sign]
    push_cast
    ring
  · intro j hj k hk h
    exact samplePoint_injective t θ ht.ne' h

private theorem moment_residue_formula
    (g : ℂ→ℂ) (hd : Differentiable ℂ g) (t θ : ℝ) (ht : 0 < t)
    (d N : ℕ) :
    (∮z in C(((θ/t:ℝ):ℂ),contourRadius t N),z^d*g z/samplingSine t θ z) =
      ((2*Real.pi*Complex.I)*(Real.pi*t:ℝ)⁻¹)*
        ∑j∈symmetricIndices N,(-1:ℂ)^j*(samplePoint t θ j:ℂ)^d*g (samplePoint t θ j) := by
  rw [circleIntegral_finite_simple_poles (fun z => z^d*g z) (samplingSine t θ)
    ((differentiable_id.pow d).mul hd) (by fun_prop [samplingSine])
    (sampleNodes t θ N) ((θ/t:ℝ):ℂ) (contourRadius t N)
    (by dsimp [contourRadius]; positivity) (sampleNodes_inside t θ ht N)
    (by intro a ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        exact samplingSine_at_grid t θ ht.ne' j)
    (sampleNodes_simple t θ ht N) (samplingSine_all_zeros_in_disk t θ ht N),
    grid_residue_sum (fun z => z^d*g z) t θ ht N,mul_assoc]
  simp only [mul_assoc]

theorem hasSum_alternating_moment
    (g : ℂ→ℂ) (hgd : Differentiable ℂ g) (C σ t θ : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hσ : σ < Real.pi*t)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (d : ℕ) (hd : d ≤ 1) :
    HasSum (fun j:ℤ => (-1:ℂ)^j*(samplePoint t θ j:ℂ)^d*g (samplePoint t θ j)) 0 := by
  let c : ℂ := (2*Real.pi*Complex.I)*(Real.pi*t:ℝ)⁻¹
  have hc : c≠0 := by
    dsimp [c]
    apply mul_ne_zero
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
    · exact_mod_cast inv_ne_zero (mul_ne_zero Real.pi_ne_zero ht.ne')
  have hlim := (moment_contour_tendsto_zero g C σ t θ hC ht ht1 hθ hσ.le hg d hd).div_const c
  have hpartial : Tendsto (fun N => ∑j∈symmetricIndices N,
      (-1:ℂ)^j*(samplePoint t θ j:ℂ)^d*g (samplePoint t θ j)) atTop (𝓝 0) := by
    convert hlim using 1
    · ext N
      rw [moment_residue_formula g hgd t θ ht d N]
      change _ = c * _ / c
      rw [mul_div_cancel_left₀ _ hc]
    · simp
  have hs := signed_moment_summable g C σ t θ hC ht ht1 hθ hg d (hd.trans (by norm_num))
  have heq := tendsto_nhds_unique (hs.hasSum.comp symmetricIndices_tendsto) hpartial
  simpa [heq] using hs.hasSum

private theorem sinc_ratio_at_grid (t θ ξ : ℝ) (ht : 0 < t) (j : ℤ)
    (hξ : ξ≠samplePoint t θ j) :
    samplingSine t θ ξ /
      (deriv (samplingSine t θ) (samplePoint t θ j)*(ξ-samplePoint t θ j)) =
      (cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ) := by
  have hv : t*samplePoint t θ j=(j:ℝ)+θ := by dsimp [samplePoint]; field_simp
  have hu : Real.pi*(t*(ξ-samplePoint t θ j))≠0 :=
    mul_ne_zero Real.pi_ne_zero (mul_ne_zero ht.ne' (sub_ne_zero.mpr hξ))
  have he : (Real.pi:ℂ)*((t:ℂ)*(ξ:ℂ)-θ)=
      Real.pi*(t*(ξ-samplePoint t θ j):ℝ)+(j:ℂ)*Real.pi := by
    push_cast
    have hv' : (t:ℂ)*(samplePoint t θ j:ℂ)=(j:ℂ)+θ := by exact_mod_cast hv
    linear_combination Real.pi*hv'
  rw [samplingSine,he,Complex.sin_add,samplingSine_derivative t θ ht.ne' j]
  simp only [Complex.sin_int_mul_pi,zero_mul,add_zero]
  rw [complex_cos_int_mul_pi]
  rw [cardinalSinc,Real.sinc_of_ne_zero hu]
  push_cast
  have ht' : (Real.pi*t:ℂ)≠0 := by exact_mod_cast mul_ne_zero Real.pi_ne_zero ht.ne'
  have hv' : (ξ:ℂ)-(samplePoint t θ j:ℂ)≠0 := by
    exact_mod_cast sub_ne_zero.mpr hξ
  field_simp [ht',hv',zpow_ne_zero j (by norm_num : (-1:ℂ)≠0)]
  ring

private theorem sinc_at_lattice (t θ : ℝ) (ht : 0 < t) (k j : ℤ) :
    cardinalSinc (t*(samplePoint t θ k-samplePoint t θ j))=if j=k then 1 else 0 := by
  have he : t*(samplePoint t θ k-samplePoint t θ j)=((k-j:ℤ):ℝ) := by
    dsimp [samplePoint]; push_cast; field_simp; ring
  rw [he]
  by_cases hj : j=k
  · simp [hj,cardinalSinc]
  · have hn : (k-j:ℤ)≠0 := sub_ne_zero.mpr (Ne.symm hj)
    have hp : Real.pi*((k-j:ℤ):ℝ)≠0 :=
      mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)
    rw [if_neg hj, cardinalSinc, Real.sinc_of_ne_zero hp]
    rw [mul_comm Real.pi, Real.sin_int_mul_pi, zero_div]

private theorem shannon_partial_error
    (g : ℂ→ℂ) (hgd : Differentiable ℂ g) (t θ ξ : ℝ) (ht : 0 < t)
    (hξ : samplingSine t θ ξ≠0) (N : ℕ)
    (hξN : (ξ:ℂ)∈Metric.ball ((θ/t:ℝ):ℂ) (contourRadius t N)) :
    g ξ-∑j∈symmetricIndices N,
      g (samplePoint t θ j)*(cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ) =
      samplingSine t θ ξ*(2*Real.pi*Complex.I)⁻¹*
        (∮z in C(((θ/t:ℝ):ℂ),contourRadius t N),(g z/samplingSine t θ z)/(z-ξ)) := by
  have heq := cauchy_finite_simple_poles g (samplingSine t θ) hgd
    (by fun_prop [samplingSine]) (sampleNodes t θ N) ((θ/t:ℝ):ℂ) ξ
    (contourRadius t N) (by dsimp [contourRadius]; positivity) hξN hξ
    (sampleNodes_inside t θ ht N)
    (by intro a ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        exact samplingSine_at_grid t θ ht.ne' j)
    (sampleNodes_simple t θ ht N) (samplingSine_all_zeros_in_disk t θ ht N)
  have hterm : ∀j∈symmetricIndices N,
      samplingSine t θ ξ*((g (samplePoint t θ j)/
        deriv (samplingSine t θ) (samplePoint t θ j))/(ξ-samplePoint t θ j)) =
      g (samplePoint t θ j)*(cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ) := by
    intro j hj
    have hξj : ξ≠samplePoint t θ j := fun he =>
      hξ (he.symm ▸ samplingSine_at_grid t θ ht.ne' j)
    rw [←sinc_ratio_at_grid t θ ξ ht j hξj]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have heq' := congrArg (fun z:ℂ => samplingSine t θ ξ*z) heq
  rw [mul_sub,mul_div_cancel₀ _ hξ,Finset.mul_sum] at heq'
  rw [sampleNodes,Finset.sum_image] at heq'
  · rw [Finset.sum_congr rfl hterm] at heq'
    simpa [mul_assoc] using heq'.symm
  · intro j hj k hk he
    exact samplePoint_injective t θ ht.ne' he

theorem hasSum_shannon
    (g : ℂ→ℂ) (hgd : Differentiable ℂ g) (C σ t θ : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hσ : σ < Real.pi*t)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6) (ξ : ℝ) :
    HasSum (fun j:ℤ => g (samplePoint t θ j)*
      (cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ)) (g ξ) := by
  classical
  by_cases hξ : samplingSine t θ ξ=0
  · obtain ⟨k,hk⟩ := (samplingSine_zero_iff t θ ht.ne' ξ).mp hξ
    have hk' : ξ=samplePoint t θ k := Complex.ofReal_injective hk
    subst ξ
    convert (hasSum_ite_eq k (g (samplePoint t θ k))) using 1
    ext j
    rw [sinc_at_lattice t θ ht]
    by_cases hj : j = k <;> simp [hj]
  · have hs : Summable (fun j:ℤ => g (samplePoint t θ j)*
        (cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ)) := by
      apply (latticeWeight_summable.mul_left (16*C)).of_norm_bounded
      intro j
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (norm_nonneg _)
        (Real.abs_sinc_le_one _)).trans
      simpa using sample_moment_bound g C σ t θ hC ht ht1 hθ hg 0 (by norm_num) j
    have hc := (cauchy_contour_tendsto_zero g C σ t θ hC ht ht1 hθ hσ.le hg ξ).const_mul
      (samplingSine t θ ξ*(2*Real.pi*Complex.I)⁻¹)
    have hinside : ∀ᶠN in atTop,
        (ξ:ℂ)∈Metric.ball ((θ/t:ℝ):ℂ) (contourRadius t N) := by
      have hr : Tendsto (contourRadius t) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (1/2 : ℝ)
          tendsto_natCast_atTop_atTop).atTop_div_const ht
      filter_upwards [hr.eventually_gt_atTop (dist (ξ:ℂ) ((θ/t:ℝ):ℂ))] with N hN
      exact Metric.mem_ball.mpr hN
    simp only [mul_zero] at hc
    have herr : Tendsto (fun N => g ξ-∑j∈symmetricIndices N,g (samplePoint t θ j)*
        (cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ)) atTop (𝓝 0) := by
      apply hc.congr'
      filter_upwards [hinside] with N hN
      simpa using (shannon_partial_error g hgd t θ ξ ht hξ N hN).symm
    have hconst : Tendsto (fun _ : ℕ => g ξ) atTop (𝓝 (g ξ)) := tendsto_const_nhds
    have hsumlim := hconst.sub herr
    simp only [sub_sub_cancel,mul_zero,sub_zero] at hsumlim
    have he := tendsto_nhds_unique (hs.hasSum.comp symmetricIndices_tendsto) hsumlim
    simpa [he] using hs.hasSum

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex MeasureTheory Set Filter
namespace Erdos1152.V5

def realSign (j : ℤ) : ℝ := (-1:ℝ)^j
def realSamples (g : ℂ→ℂ) (t θ : ℝ) (j : ℤ) : ℝ := (g (samplePoint t θ j)).re

def sampleMoment (g : ℂ→ℂ) (t θ : ℝ) (N d : ℕ) : ℝ :=
  ∑j∈symmetricIndices N,realSign j*(samplePoint t θ j)^d*realSamples g t θ j

def correctionLeft (g : ℂ→ℂ) (t θ : ℝ) (N : ℕ) : ℝ :=
  (samplePoint t θ 1*sampleMoment g t θ N 0-sampleMoment g t θ N 1)/
    (samplePoint t θ 0-samplePoint t θ 1)
def correctionRight (g : ℂ→ℂ) (t θ : ℝ) (N : ℕ) : ℝ :=
  (sampleMoment g t θ N 1-samplePoint t θ 0*sampleMoment g t θ N 0)/
    (samplePoint t θ 0-samplePoint t θ 1)
def correctedSample (g : ℂ→ℂ) (t θ : ℝ) (N : ℕ) (j : ℤ) : ℝ :=
  realSamples g t θ j + if j=0 then correctionLeft g t θ N
    else if j=1 then -correctionRight g t θ N else 0

def finiteSincSum (t θ : ℝ) (N : ℕ) (c : ℤ→ℝ) (ξ : ℝ) : ℝ :=
  ∑j∈symmetricIndices N,c j*cardinalSinc (t*(ξ-samplePoint t θ j))

private theorem grid_gap (t θ : ℝ) (ht : t≠0) :
    samplePoint t θ 0-samplePoint t θ 1=-1/t := by
  dsimp [samplePoint]; norm_num; field_simp; ring

private theorem correction_indicator_split (j : ℤ) (a b : ℝ) :
    (if j=0 then a else if j=1 then -b else 0) =
      (if j=0 then a else 0)+(if j=1 then -b else 0) := by
  by_cases hj : j=0
  · subst j
    norm_num
  · simp only [if_neg hj,zero_add]

theorem corrected_moments (g : ℂ→ℂ) (t θ : ℝ) (ht : t≠0)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑j∈symmetricIndices N,realSign j*correctedSample g t θ N j)=0 ∧
    (∑j∈symmetricIndices N,realSign j*samplePoint t θ j*correctedSample g t θ N j)=0 := by
  have ha : samplePoint t θ 0-samplePoint t θ 1≠0 := by
    rw [grid_gap t θ ht]; exact div_ne_zero (by norm_num) ht
  have h0 : (0:ℤ)∈symmetricIndices N := by simp [symmetricIndices]
  have h1 : (1:ℤ)∈symmetricIndices N := by simp [symmetricIndices]; omega
  have hm0 : correctionLeft g t θ N+correctionRight g t θ N =
      -sampleMoment g t θ N 0 := by
    unfold correctionLeft correctionRight
    field_simp [ha]
    ring
  have hm1 : samplePoint t θ 0*correctionLeft g t θ N+
      samplePoint t θ 1*correctionRight g t θ N =-sampleMoment g t θ N 1 := by
    unfold correctionLeft correctionRight
    field_simp [ha]
    ring
  constructor
  · simp only [correctedSample,mul_add,Finset.sum_add_distrib,ite_add_ite]
    have hh : (∑j∈symmetricIndices N,realSign j*
        (if j=0 then correctionLeft g t θ N else if j=1 then -correctionRight g t θ N else 0))=
        correctionLeft g t θ N+correctionRight g t θ N := by
      simp only [correction_indicator_split,mul_add,Finset.sum_add_distrib]
      simp [mul_ite,h0,h1,realSign]
    rw [hh, hm0]
    simp only [sampleMoment, pow_zero, mul_one, add_neg_cancel]
  · simp only [correctedSample,mul_add,Finset.sum_add_distrib]
    have hh : (∑j∈symmetricIndices N,realSign j*samplePoint t θ j*
        (if j=0 then correctionLeft g t θ N else if j=1 then -correctionRight g t θ N else 0))=
        samplePoint t θ 0*correctionLeft g t θ N+
          samplePoint t θ 1*correctionRight g t θ N := by
      simp only [correction_indicator_split,mul_add,Finset.sum_add_distrib]
      simp [mul_ite,h0,h1,realSign]
    rw [hh, hm1]
    simp only [sampleMoment, pow_one, add_neg_cancel]

private theorem partial_moment_bound
    (g : ℂ→ℂ) (hgd : Differentiable ℂ g) (C σ t θ : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hσ : σ < Real.pi*t)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (N d : ℕ) (hd : d ≤ 1) :
    |sampleMoment g t θ N d| ≤ 16*C*samplingTail N := by
  have hm := hasSum_alternating_moment g hgd C σ t θ hC ht ht1 hθ hσ hg d hd
  have hb := norm_tsum_sub_symmetric_le (D := 16*C) (by positivity)
    (fun j => show ‖(-1:ℂ)^j*(samplePoint t θ j:ℂ)^d*g (samplePoint t θ j)‖ ≤ _ by
      simpa [norm_mul,mul_assoc] using
        sample_moment_bound g C σ t θ hC ht ht1 hθ hg d (by omega) j) N
  rw [hm.tsum_eq,zero_sub,norm_neg] at hb
  apply le_trans _ hb
  have he : sampleMoment g t θ N d =
      (∑j∈symmetricIndices N,(-1:ℂ)^j*(samplePoint t θ j:ℂ)^d*g (samplePoint t θ j)).re := by
    unfold sampleMoment
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjc : (-1:ℂ)^j = (realSign j : ℂ) := by simp [realSign]
    rw [hjc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [realSamples, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [he]
  exact Complex.abs_re_le_norm _

def correctionBudget (C t₀ : ℝ) : ℝ := 64*C*(1+2/t₀)

theorem correction_bound
    (g : ℂ→ℂ) (hgd : Differentiable ℂ g) (C σ t₀ t θ : ℝ)
    (hC : 0 ≤ C) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (ht1 : t ≤ 1) (hθ : |θ| ≤ 1/2)
    (hσ : σ < Real.pi*t₀)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6) (N : ℕ) :
    |correctionLeft g t θ N|+|correctionRight g t θ N| ≤ 
      correctionBudget C t₀*samplingTail N := by
  have htpos := ht₀.trans_le ht
  have htype : σ < Real.pi*t := hσ.trans_le (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
  have hM0 := partial_moment_bound g hgd C σ t θ hC htpos ht1 hθ htype hg N 0 (by norm_num)
  have hM1 := partial_moment_bound g hgd C σ t θ hC htpos ht1 hθ htype hg N 1 (by norm_num)
  have ha : |samplePoint t θ 0| ≤ 2/t₀ := by
    simp only [samplePoint,Int.cast_zero,zero_add,abs_div,abs_of_pos htpos]
    apply (div_le_div₀ (by norm_num) (by linarith) ht₀ ht)
  have hb : |samplePoint t θ 1| ≤ 2/t₀ := by
    have hn : |(1:ℝ)+θ| ≤ 2 := (abs_add_le _ _).trans (by norm_num; linarith)
    simp only [samplePoint,Int.cast_one,abs_div,abs_of_pos htpos]
    exact div_le_div₀ (by norm_num) hn ht₀ ht
  have hgap : 1 ≤ |samplePoint t θ 0-samplePoint t θ 1| := by
    rw [grid_gap t θ htpos.ne',abs_div,abs_neg,abs_one,abs_of_pos htpos]
    exact (le_div_iff₀ htpos).mpr (by simpa using ht1)
  have hl : |correctionLeft g t θ N| ≤ 
      (2/t₀+1)*(16*C*samplingTail N) := by
    rw [correctionLeft,abs_div]
    apply (div_le_self (abs_nonneg _) hgap).trans
    apply (abs_sub _ _).trans
    rw [abs_mul]
    nlinarith [mul_le_mul hb hM0 (abs_nonneg _) (by positivity)]
  have hr : |correctionRight g t θ N| ≤ 
      (2/t₀+1)*(16*C*samplingTail N) := by
    rw [correctionRight,abs_div]
    apply (div_le_self (abs_nonneg _) hgap).trans
    apply (abs_sub _ _).trans
    rw [abs_mul]
    nlinarith [mul_le_mul ha hM0 (abs_nonneg _) (by positivity)]
  unfold correctionBudget
  nlinarith [mul_nonneg (mul_nonneg hC
    (show 0  ≤  1+2/t₀ by positivity)) (samplingTail_nonneg N)]

theorem corrected_sampling_approximation
    (g : ℂ→ℂ) (hgd : Differentiable ℂ g) (hreal : ∀x:ℝ,(g x).im=0)
    (C σ t₀ t θ : ℝ) (hC : 0 ≤ C) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (ht1 : t ≤ 1)
    (hθ : |θ| ≤ 1/2) (hσ : σ < Real.pi*t₀)
    (hg : ∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)
    (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ) :
    |finiteSincSum t θ N (correctedSample g t θ N) ξ-(g ξ).re| ≤ 
      (16*C+correctionBudget C t₀)*samplingTail N := by
  have htpos := ht₀.trans_le ht
  have htype : σ < Real.pi*t := hσ.trans_le (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
  have hs := hasSum_shannon g hgd C σ t θ hC htpos ht1 hθ htype hg ξ
  have hb := norm_tsum_sub_symmetric_le (D := 16*C) (by positivity)
    (fun j => show ‖g (samplePoint t θ j)*(cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ)‖ ≤ _ by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sinc_le_one _)).trans
      simpa using sample_moment_bound g C σ t θ hC htpos ht1 hθ hg 0 (by norm_num) j) N
  rw [hs.tsum_eq] at hb
  have hbase : |finiteSincSum t θ N (realSamples g t θ) ξ-(g ξ).re| ≤ 16*C*samplingTail N := by
    have hh := Complex.abs_re_le_norm
      (g ξ-∑j∈symmetricIndices N,g (samplePoint t θ j)*(cardinalSinc (t*(ξ-samplePoint t θ j)):ℂ))
    simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] at hh
    rw [abs_sub_comm] at hh
    exact hh.trans hb
  have h0 : (0:ℤ)∈symmetricIndices N := by simp [symmetricIndices]
  have h1 : (1:ℤ)∈symmetricIndices N := by simp [symmetricIndices]; omega
  have he : finiteSincSum t θ N (correctedSample g t θ N) ξ-
      finiteSincSum t θ N (realSamples g t θ) ξ =
      correctionLeft g t θ N*cardinalSinc (t*(ξ-samplePoint t θ 0))-
      correctionRight g t θ N*cardinalSinc (t*(ξ-samplePoint t θ 1)) := by
    simp only [finiteSincSum,correctedSample,correction_indicator_split, add_mul,Finset.sum_add_distrib]
    simp [ite_mul,h0,h1] <;> ring
  have hdiff : |finiteSincSum t θ N (correctedSample g t θ N) ξ-
      finiteSincSum t θ N (realSamples g t θ) ξ| ≤ correctionBudget C t₀*samplingTail N := by
    rw [he]
    apply (abs_sub _ _).trans
    simp only [abs_mul]
    apply le_trans _ (correction_bound g hgd C σ t₀ t θ hC ht₀ ht ht1 hθ hσ hg N)
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _))
  have htri := abs_sub_le
    (finiteSincSum t θ N (correctedSample g t θ N) ξ)
    (finiteSincSum t θ N (realSamples g t θ) ξ) (g ξ).re
  nlinarith

theorem finite_sinc_cubic_tail (t θ : ℝ) (ht : 0 < t) (N : ℕ) (c : ℤ→ℝ)
    (hm0 : (∑j∈symmetricIndices N,realSign j*c j)=0)
    (hm1 : (∑j∈symmetricIndices N,realSign j*samplePoint t θ j*c j)=0)
    (T : ℝ) (hT : 0 < T) (hv : ∀j∈symmetricIndices N,|samplePoint t θ j| ≤ T)
    (ξ : ℝ) (hξ : 2*T ≤ |ξ|) :
    |finiteSincSum t θ N c ξ| ≤ 
      (2/(Real.pi*t))*(∑j∈symmetricIndices N,|c j| *(samplePoint t θ j)^2)/|ξ|^3 := by
  have hξabs : 0 < |ξ| := lt_of_lt_of_le (by positivity : 0 < 2*T) hξ
  have hξ0 : ξ≠0 := abs_pos.mp hξabs
  have hsep (j : ℤ) (hj : j∈symmetricIndices N) :
      |ξ|/2 ≤ |ξ-samplePoint t θ j| := by
    have hh := abs_sub_abs_le_abs_sub ξ (samplePoint t θ j)
    linarith [hv j hj]
  have hden (j : ℤ) (hj : j∈symmetricIndices N) : ξ-samplePoint t θ j≠0 := by
    apply abs_pos.mp
    exact lt_of_lt_of_le (by positivity) (hsep j hj)
  have hfrac (v : ℝ) (hv : ξ-v≠0) :
      1/(ξ-v)=1/ξ+v/ξ^2+v^2/(ξ^2*(ξ-v)) := by
    field_simp [hξ0,hv]; ring
  have hsinc (j : ℤ) (hj : j∈symmetricIndices N) :
      cardinalSinc (t*(ξ-samplePoint t θ j))=
        Real.sin (Real.pi*(t*ξ-θ))/(Real.pi*t)*realSign j/(ξ-samplePoint t θ j) := by
    have hgrid : t*samplePoint t θ j=(j:ℝ)+θ := by dsimp [samplePoint]; field_simp
    rw [cardinalSinc,Real.sinc_of_ne_zero
      (mul_ne_zero Real.pi_ne_zero (mul_ne_zero ht.ne' (hden j hj)))]
    have he : Real.pi*(t*(ξ-samplePoint t θ j))=Real.pi*(t*ξ-θ)-(j:ℝ)*Real.pi := by
      linear_combination -Real.pi*hgrid
    have hs : Real.sin (Real.pi*(t*(ξ-samplePoint t θ j))) =
        Real.sin (Real.pi*(t*ξ-θ))*realSign j := by
      rw [he, Real.sin_sub]
      simp only [Real.sin_int_mul_pi, mul_zero, sub_zero, Real.cos_int_mul_pi, realSign]
    rw [hs]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let A := Real.sin (Real.pi*(t*ξ-θ))/(Real.pi*t)
  have hsum0 : (∑j∈symmetricIndices N,realSign j*c j/ξ)=0 := by
    rw [←Finset.sum_div,hm0,zero_div]
  have hsum1 : (∑j∈symmetricIndices N,
      realSign j*c j*samplePoint t θ j/ξ^2)=0 := by
    rw [←Finset.sum_div]
    have hh : (∑j∈symmetricIndices N,realSign j*c j*samplePoint t θ j)=0 := by
      convert hm1 using 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hh,zero_div]
  have heq : finiteSincSum t θ N c ξ=
      Real.sin (Real.pi*(t*ξ-θ))/(Real.pi*t*ξ^2)*
        ∑j∈symmetricIndices N,realSign j*c j*(samplePoint t θ j)^2/(ξ-samplePoint t θ j) := by
    calc
      _=A*∑j∈symmetricIndices N,realSign j*c j/(ξ-samplePoint t θ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hsinc j hj]
        dsimp [A]
        ring
      _=A*((∑j∈symmetricIndices N,realSign j*c j/ξ)+
          (∑j∈symmetricIndices N,realSign j*c j*samplePoint t θ j/ξ^2)+
          (∑j∈symmetricIndices N,realSign j*c j*(samplePoint t θ j)^2/
            (ξ^2*(ξ-samplePoint t θ j)))) := by
        congr 1
        rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hh := congrArg (fun a:ℝ => realSign j*c j*a)
          (hfrac (samplePoint t θ j) (hden j hj))
        convert hh using 1 <;> ring
      _=A*(1/ξ^2)*(∑j∈symmetricIndices N,
          realSign j*c j*(samplePoint t θ j)^2/(ξ-samplePoint t θ j)) := by
        rw [hsum0,hsum1,zero_add,zero_add]
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _=_ := by dsimp [A]; ring
  rw [heq,abs_mul,abs_div]
  have hb : |∑j∈symmetricIndices N,realSign j*c j*(samplePoint t θ j)^2/(ξ-samplePoint t θ j)| ≤ 
      (2/|ξ|)*∑j∈symmetricIndices N,|c j| *(samplePoint t θ j)^2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [abs_div,abs_mul,realSign,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,abs_sq]
    have hh := div_le_div_of_nonneg_left
      (mul_nonneg (abs_nonneg (c j)) (sq_nonneg (samplePoint t θ j)))
      (by positivity) (hsep j hj)
    convert hh using 1 <;> field_simp <;> ring
  have hs := Real.abs_sin_le_one (Real.pi*(t*ξ-θ))
  simp only [abs_mul,abs_of_pos ht,abs_of_pos Real.pi_pos,abs_sq]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right hs (by positivity)) hb
    (abs_nonneg _) (by positivity))
  apply le_of_eq
  rw [←sq_abs ξ]
  field_simp [Real.pi_ne_zero,ht.ne',hξabs.ne']
  <;> ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial
namespace Erdos1152.V5

def meshNode (m j : ℕ) : ℝ := -1+(2*(j:ℝ)+1)/(m:ℝ)
def meshPolynomial (m : ℕ) : ℝ[X] :=
  ∏j∈Finset.range m,(Polynomial.X-Polynomial.C (meshNode m j))
def meshBasis (m j : ℕ) : ℝ[X] := Lagrange.basis (Finset.range m) (meshNode m) j

theorem meshNode_injective (m : ℕ) (hm : 0 < m) : Function.Injective (meshNode m) := by
  intro j k he
  have hm' : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold meshNode at he
  have hh := (div_left_inj' hm').mp (add_left_cancel he)
  have heq : (j:ℝ)=(k:ℝ) := by linarith
  exact_mod_cast heq

theorem meshNode_mem (m j : ℕ) (hm : 0 < m) (hj : j < m) : |meshNode m j| < 1 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj
  rw [meshNode,abs_lt]
  constructor
  · have hpos : 0 < (2*(j:ℝ)+1)/(m:ℝ) := by positivity
    linarith
  · have hh : (2*(j:ℝ)+1)/(m:ℝ) < 2 := by
      rw [div_lt_iff₀ hm']; linarith
    linarith

private theorem gamma_shift_product (a : ℝ) (n : ℕ)
    (ha : ∀j∈Finset.range n,a+(j:ℝ)≠0) :
    Real.Gamma (a+n)=Real.Gamma a*∏j∈Finset.range n,(a+(j:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : a+(n:ℝ)≠0 := ha n (by simp)
    have hi := ih (fun j hj => ha j (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj; omega)))
    rw [Nat.cast_succ,←add_assoc,Real.Gamma_add_one hn,hi,Finset.prod_range_succ]
    ring

private theorem mesh_scaled_product (m : ℕ) (hm : 0 < m) (u : ℝ) :
    (meshPolynomial m).eval u=(2/(m:ℝ))^m*(-1:ℝ)^m*
      ∏j∈Finset.range m,(1/2-(m:ℝ)*(1+u)/2+(j:ℝ)) := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [meshPolynomial,Polynomial.eval_prod]
  have he : ∀j∈Finset.range m,u-meshNode m j=
      -(2/(m:ℝ))*(1/2-(m:ℝ)*(1+u)/2+(j:ℝ)) := by
    intro j hj
    unfold meshNode
    field_simp [hm']
    ring
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_range]
  rw [neg_pow]
  ring

private theorem mesh_gamma_formula (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) :
    (meshPolynomial m).eval u=(2/(m:ℝ))^m*(-1:ℝ)^m*
      Real.Gamma ((m:ℝ)*(1+u)/2+1/2)*Real.Gamma ((m:ℝ)*(1-u)/2+1/2)*
        Real.cos (Real.pi*(m:ℝ)*(1+u)/2)/Real.pi := by
  classical
  let z := (m:ℝ)*(1+u)/2
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hup : 0 ≤ 1+u := by linarith [hu.1]
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hzm : z ≤ m := by
    dsimp [z]
    have hup2 : 1+u ≤ 2 := by linarith [hu.2]
    calc
      (m:ℝ)*(1+u)/2  ≤  (m:ℝ)*2/2 := by gcongr
      _ = (m:ℝ) := by ring
  by_cases hroot : ∃j∈Finset.range m,u=meshNode m j
  · obtain ⟨j,hj,rfl⟩ := hroot
    have hz : (m:ℝ)*(1+meshNode m j)/2=(j:ℝ)+1/2 := by
      unfold meshNode; field_simp [hm'.ne']; ring
    have hp : (meshPolynomial m).eval (meshNode m j)=0 := by
      rw [meshPolynomial,Polynomial.eval_prod]
      apply Finset.prod_eq_zero hj
      simp
    rw [hp]
    have hcos : Real.cos (Real.pi*(m:ℝ)*(1+meshNode m j)/2)=0 := by
      rw [show Real.pi*(m:ℝ)*(1+meshNode m j)/2=Real.pi*((j:ℝ)+1/2) by
        calc
          _ = Real.pi*((m:ℝ)*(1+meshNode m j)/2) := by ring
          _ = _ := congrArg (fun x : ℝ => Real.pi*x) hz]
      rw [show Real.pi*((j:ℝ)+1/2)=(j:ℝ)*Real.pi+Real.pi/2 by ring]
      simp [Real.cos_add,Real.sin_nat_mul_pi]
    simp [hcos]
  · have ha : ∀j:ℕ,1/2-z≠-(j:ℝ) := by
      intro j hj
      have hjm : j < m := by exact_mod_cast (show (j:ℝ) < m by linarith)
      apply hroot
      refine ⟨j,Finset.mem_range.mpr hjm,?_⟩
      unfold meshNode
      dsimp [z] at hj
      have hnum : 2*(j:ℝ)+1=(u+1)*(m:ℝ) := by nlinarith
      rw [hnum,mul_div_cancel_right₀ _ hm'.ne']
      ring
    have hga : Real.Gamma (1/2-z)≠0 := Real.Gamma_ne_zero ha
    have hgb : Real.Gamma (z+1/2)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1/2-z)
    rw [show 1-(1/2-z)=z+1/2 by ring] at hrefl
    have hsin : Real.sin (Real.pi*(1/2-z))=Real.cos (Real.pi*z) := by
      rw [show Real.pi*(1/2-z)=Real.pi/2-Real.pi*z by ring]
      simp [Real.sin_sub]
    rw [hsin] at hrefl
    have hcos : Real.cos (Real.pi*z)≠0 := by
      intro he
      rw [he,div_zero] at hrefl
      exact mul_ne_zero hga hgb hrefl
    have hprod := gamma_shift_product (1/2-z) m (by
      intro j hj he
      exact ha j (by linarith))
    rw [mesh_scaled_product m hm u]
    have he : (∏j∈Finset.range m,(1/2-z+(j:ℝ)))=
        Real.Gamma (z+1/2)*Real.Gamma ((m:ℝ)-z+1/2)*Real.cos (Real.pi*z)/Real.pi := by
      have harg : 1/2-z+(m:ℝ)=(m:ℝ)-z+1/2 := by ring
      rw [harg] at hprod
      have hh := (eq_div_iff hcos).mp hrefl
      apply mul_left_cancel₀ hga
      calc
        _ = Real.Gamma ((m:ℝ)-z+1/2) := hprod.symm
        _ = Real.Gamma ((m:ℝ)-z+1/2)*(Real.pi/Real.pi) := by
          rw [div_self Real.pi_ne_zero, mul_one]
        _ = Real.Gamma ((m:ℝ)-z+1/2)*
            ((Real.Gamma (1/2-z)*Real.Gamma (z+1/2)*Real.cos (Real.pi*z))/Real.pi) := by
          rw [hh]
        _ = _ := by ring
    rw [he]
    have hzB : (m:ℝ)-z+1/2=(m:ℝ)*(1-u)/2+1/2 := by dsimp [z]; ring
    rw [hzB]
    dsimp [z]
    ring

private theorem mul_log_scaled (c x : ℝ) (hc : 0 < c) :
    (c*x)*Real.log (c*x)=c*x*Real.log c+c*x*Real.log x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [Real.log_mul hc.ne' hx]; ring

theorem meshPolynomial_exact (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) :
    (meshPolynomial m).eval u=
      2*(-1:ℝ)^m*Real.exp ((m:ℝ)*(extrnalField u-1))*meshAmplitude m u*
        Real.cos (Real.pi*(m:ℝ)*(1+u)/2) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let a := (m:ℝ)*(1+u)/2
  let b := (m:ℝ)*(1-u)/2
  have hup : 0 ≤ 1+u := by linarith [hu.1]
  have hum : 0 ≤ 1-u := by linarith [hu.2]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : a+b=m := by dsimp [a,b]; ring
  have hlogs : a*Real.log a+b*Real.log b=
      (m:ℝ)*Real.log ((m:ℝ)/2)+(m:ℝ)*extrnalField u := by
    have h0 := mul_log_scaled ((m:ℝ)/2) (1+u) (by positivity)
    have h1 := mul_log_scaled ((m:ℝ)/2) (1-u) (by positivity)
    dsimp [a,b]
    rw [show (m:ℝ)*(1+u)/2=((m:ℝ)/2)*(1+u) by ring,
      show (m:ℝ)*(1-u)/2=((m:ℝ)/2)*(1-u) by ring,h0,h1]
    unfold extrnalField
    ring
  have he : Real.exp ((m:ℝ)*(extrnalField u-1))*
      Real.exp (a-a*Real.log a)*Real.exp (b-b*Real.log b)=(2/(m:ℝ))^m := by
    rw [←Real.exp_add,←Real.exp_add]
    have harg : (m:ℝ)*(extrnalField u-1)+(a-a*Real.log a)+(b-b*Real.log b)=
        -(m:ℝ)*Real.log ((m:ℝ)/2) := by linarith [hlogs,hsum]
    rw [harg,neg_mul,Real.exp_neg,Real.exp_nat_mul,
      Real.exp_log (show 0 < (m:ℝ)/2 by positivity),←inv_pow]
    congr 1
    field_simp [hm'.ne']
  rw [mesh_gamma_formula m hm u hu]
  unfold meshAmplitude gammaAmplitude
  change _=2*(-1:ℝ)^m*Real.exp ((m:ℝ)*(extrnalField u-1))*
    ((Real.Gamma (a+1/2)*Real.exp (a-a*Real.log a)/Real.sqrt (2*Real.pi))*
     (Real.Gamma (b+1/2)*Real.exp (b-b*Real.log b)/Real.sqrt (2*Real.pi)))*_
  have hsqrt : Real.sqrt (2*Real.pi)^2=2*Real.pi := Real.sq_sqrt (by positivity)
  have hsqrt_mul : Real.sqrt (2*Real.pi)*Real.sqrt (2*Real.pi)=2*Real.pi := by
    simpa only [pow_two] using hsqrt
  rw [div_mul_div_comm, hsqrt_mul, ←he]
  dsimp only [a,b]
  field_simp [Real.pi_ne_zero]

theorem basis_derivative_identity (s : Finset ℕ) (v : ℕ→ℝ)
    (hv : Set.InjOn v s) (j : ℕ) (hj : j∈s) (u : ℝ) :
    (u-v j)*(∏i∈s,(Polynomial.X-Polynomial.C (v i))).derivative.eval (v j)*
      (Lagrange.basis s v j).eval u =
      (∏i∈s,(Polynomial.X-Polynomial.C (v i))).eval u := by
  have hfactor : (∏i∈s,(Polynomial.X-Polynomial.C (v i)))=
      (Polynomial.X-Polynomial.C (v j))*∏i∈s.erase j,(Polynomial.X-Polynomial.C (v i)) := by
    rw [←Finset.mul_prod_erase s (fun i => Polynomial.X-Polynomial.C (v i)) hj]
  have hd : (∏i∈s,(Polynomial.X-Polynomial.C (v i))).derivative.eval (v j)=
      ∏i∈s.erase j,(v j-v i) := by
    rw [hfactor,Polynomial.derivative_mul]
    simp [Polynomial.eval_prod]
  have hn : ∏i∈s.erase j,(v j-v i)≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hi).1
      (hv (Finset.mem_erase.mp hi).2 hj he.symm))
  rw [hd,hfactor,Polynomial.eval_mul,Lagrange.basis]
  simp only [Lagrange.basisDivisor,Polynomial.eval_prod,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X]
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  field_simp [hn]

private theorem meshAmplitude_differentiable (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : |u| < 1) :
    DifferentiableAt ℝ (meshAmplitude m) u := by
  have hup : 0 < 1+u := by linarith [(abs_lt.mp hu).1]
  have hum : 0 < 1-u := by linarith [(abs_lt.mp hu).2]
  have h0 : 0 < (m:ℝ)*(1+u)/2 := by
    positivity
  have h1 : 0 < (m:ℝ)*(1-u)/2 := by
    positivity
  unfold meshAmplitude gammaAmplitude
  fun_prop (disch := first | positivity | intro n; linarith [(Nat.cast_nonneg n : (0 : ℝ)  ≤  n)])

theorem meshPolynomial_derivative_at_node (m j : ℕ) (hm : 0 < m) (hj : j < m) :
    (meshPolynomial m).derivative.eval (meshNode m j)=
      -((-1:ℝ)^m*(-1:ℝ)^j)*(Real.pi*m)*
        Real.exp ((m:ℝ)*(extrnalField (meshNode m j)-1))*meshAmplitude m (meshNode m j) := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  let τ := meshNode m j
  have hτ := meshNode_mem m j hm hj
  have heq : (fun u => (meshPolynomial m).eval u) =ᶠ[𝓝 τ]
      fun u => 2*(-1:ℝ)^m*Real.exp ((m:ℝ)*(extrnalField u-1))*meshAmplitude m u*
        Real.cos (Real.pi*(m:ℝ)*(1+u)/2) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hτ).1 (abs_lt.mp hτ).2] with u hu
    exact meshPolynomial_exact m hm u ⟨hu.1.le,hu.2.le⟩
  have hphase : Real.pi*(m:ℝ)*(1+τ)/2=(j:ℝ)*Real.pi+Real.pi/2 := by
    dsimp [τ,meshNode]; field_simp [hm']; ring
  have hcos : Real.cos (Real.pi*(m:ℝ)*(1+τ)/2)=0 := by rw [hphase]; simp [Real.cos_add]
  have hsin : Real.sin (Real.pi*(m:ℝ)*(1+τ)/2)=(-1:ℝ)^j := by
    rw [hphase]
    simp [Real.sin_add,Real.cos_nat_mul_pi]
  have hfirst : DifferentiableAt ℝ
      (fun u => 2*(-1:ℝ)^m*Real.exp ((m:ℝ)*(extrnalField u-1))*meshAmplitude m u) τ := by
    exact (((differentiableAt_const (2*(-1:ℝ)^m)).mul
      (((extrnalField_derivative (abs_lt.mp hτ)).sub_const 1).const_mul (m:ℝ)).differentiableAt.exp).mul
        (meshAmplitude_differentiable m hm τ hτ))
  have hlast : HasDerivAt (fun u:ℝ => Real.cos (Real.pi*(m:ℝ)*(1+u)/2))
      (-Real.sin (Real.pi*(m:ℝ)*(1+τ)/2)*(Real.pi*m/2)) τ := by
    convert! (Real.hasDerivAt_cos _).comp τ
      (((hasDerivAt_id τ).const_add 1).const_mul (Real.pi*m) |>.div_const 2) using 1
    dsimp only [id_eq]
    ring
  have hd := hfirst.hasDerivAt.mul hlast
  have hdeq := (hd.congr_of_eventuallyEq heq).deriv
  rw [Polynomial.deriv] at hdeq
  rw [hcos,hsin] at hdeq
  simpa [τ] using (hdeq.trans (by ring))

theorem meshKernel_exact (m j : ℕ) (hm : 0 < m) (hj : j < m)
    (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) :
    Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*(meshBasis m j).eval u=
      cardinalSinc ((m:ℝ)*(u-meshNode m j)/2)*meshAmplitude m u/meshAmplitude m (meshNode m j) := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  have hτ := meshNode_mem m j hm hj
  have hτp : 0 < 1+meshNode m j := by linarith [(abs_lt.mp hτ).1]
  have hτm : 0 < 1-meshNode m j := by linarith [(abs_lt.mp hτ).2]
  have hA : 0 < meshAmplitude m (meshNode m j) := by
    unfold meshAmplitude
    exact mul_pos (gammaAmplitude_pos _ (by positivity))
      (gammaAmplitude_pos _ (by positivity))
  by_cases heq : u=meshNode m j
  · subst u
    simp [meshBasis,Lagrange.eval_basis_self (meshNode_injective m hm).injOn
      (Finset.mem_range.mpr hj),cardinalSinc,hA.ne']
  · have hp := basis_derivative_identity (Finset.range m) (meshNode m)
      (meshNode_injective m hm).injOn j (Finset.mem_range.mpr hj) u
    change (u-meshNode m j)*(meshPolynomial m).derivative.eval (meshNode m j)*
      (meshBasis m j).eval u=(meshPolynomial m).eval u at hp
    rw [meshPolynomial_derivative_at_node m j hm hj,meshPolynomial_exact m hm u hu] at hp
    have hphase : Real.pi*(m:ℝ)*(1+u)/2=
        Real.pi*((m:ℝ)*(u-meshNode m j)/2)+((j:ℝ)*Real.pi+Real.pi/2) := by
      unfold meshNode; field_simp [hm']; ring
    have hcos : Real.cos (Real.pi*(m:ℝ)*(1+u)/2)=
        -(-1:ℝ)^j*Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2)) := by
      rw [hphase,Real.cos_add]
      simp [Real.cos_add,Real.sin_add,Real.cos_nat_mul_pi]
      ring
    rw [hcos] at hp
    have hξ : Real.pi*((m:ℝ)*(u-meshNode m j)/2)≠0 := by
      exact mul_ne_zero Real.pi_ne_zero (div_ne_zero
        (mul_ne_zero (by exact_mod_cast hm.ne') (sub_ne_zero.mpr heq)) (by norm_num))
    rw [cardinalSinc,Real.sinc_of_ne_zero hξ]
    have hexp : Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*
      Real.exp ((m:ℝ)*(extrnalField u-1))=
      Real.exp ((m:ℝ)*(extrnalField (meshNode m j)-1)) := by
      rw [←Real.exp_add]; congr 1; ring
    let D := (u-meshNode m j)*(Real.pi*(m:ℝ))*meshAmplitude m (meshNode m j)
    have hD : D≠0 := mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr heq) (mul_ne_zero Real.pi_ne_zero hm')) hA.ne'
    have hsign : -((-1:ℝ)^m*(-1:ℝ)^j)≠0 := neg_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero m (by norm_num)) (pow_ne_zero j (by norm_num)))
    have hp' : D*Real.exp ((m:ℝ)*(extrnalField (meshNode m j)-1))*(meshBasis m j).eval u=
        2*Real.exp ((m:ℝ)*(extrnalField u-1))*meshAmplitude m u*
          Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2)) := by
      apply mul_left_cancel₀ hsign
      calc
        _ = (u-meshNode m j)*
            (-((-1:ℝ)^m*(-1:ℝ)^j)*(Real.pi*m)*
              Real.exp ((m:ℝ)*(extrnalField (meshNode m j)-1))*meshAmplitude m (meshNode m j))*
            (meshBasis m j).eval u := by dsimp [D]; ring
        _ = 2*(-1:ℝ)^m*Real.exp ((m:ℝ)*(extrnalField u-1))*meshAmplitude m u*
            (-(-1:ℝ)^j*Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2))) := hp
        _ = _ := by ring
    have hmain : D*(Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*
        (meshBasis m j).eval u)=
        2*meshAmplitude m u*Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2)) := by
      apply mul_left_cancel₀ (Real.exp_ne_zero ((m:ℝ)*(extrnalField (meshNode m j)-1)))
      calc
        _ = Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*
            (D*Real.exp ((m:ℝ)*(extrnalField (meshNode m j)-1))*(meshBasis m j).eval u) := by ring
        _ = Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*
            (2*Real.exp ((m:ℝ)*(extrnalField u-1))*meshAmplitude m u*
              Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2))) := by rw [hp']
        _ = (Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*
            Real.exp ((m:ℝ)*(extrnalField u-1)))*
            (2*meshAmplitude m u*Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2))) := by ring
        _ = _ := by rw [hexp]
    calc
      _ = (2*meshAmplitude m u*Real.sin (Real.pi*((m:ℝ)*(u-meshNode m j)/2)))/D :=
        (eq_div_iff hD).mpr (by rw [mul_comm]; exact hmain)
      _ = _ := by
        dsimp [D]
        field_simp [hm',hA.ne',Real.pi_ne_zero,sub_ne_zero.mpr heq]

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial
namespace Erdos1152.V5

def packetMesh (κ : ℝ) (s : ℕ) : ℕ := ⌊(1-κ)*(s:ℝ)⌋₊
def packetTilt (κ : ℝ) (s : ℕ) : ℕ := (s-packetMesh κ s)/2
def packetInterior (κ : ℝ) : ℝ := 1-κ/256
def packetFieldTolerance (κ : ℝ) : ℝ := κ/1024

theorem packet_field_constants (κ : ℝ) (hκ : 0<κ) (hκ1 : κ ≤ 1/4) :
    3/4 ≤ packetInterior κ ∧ packetInterior κ < 1 ∧
    0 < packetFieldTolerance κ ∧ packetFieldTolerance κ ≤ κ/512 ∧
    packetFieldTolerance κ ≤ 1 ∧
    Real.log (2/(1+packetInterior κ)) ≤ κ/64 := by
  have hb : 0 < 1+packetInterior κ := by dsimp [packetInterior]; linarith
  refine ⟨by dsimp [packetInterior]; linarith,by dsimp [packetInterior]; linarith,
    by dsimp [packetFieldTolerance]; positivity,by dsimp [packetFieldTolerance]; linarith,
    by dsimp [packetFieldTolerance]; linarith,?_⟩
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hb)
  apply hlog.trans
  rw [sub_le_iff_le_add,div_le_iff₀ hb]
  dsimp [packetInterior]
  nlinarith

theorem packet_degree_budget (κ t₀ : ℝ) (hκ : 0<κ) (hκ1 : κ ≤ 1/4)
    (ht : t₀ < 1-κ) :
    ∀ᶠs:ℕ in atTop,
      0 < s ∧ 0 < packetMesh κ s ∧ packetMesh κ s ≤ s ∧
      0 < packetTilt κ s ∧ packetTilt κ s ≤ s ∧
      κ*(s:ℝ) ≤ (s:ℝ)-(packetMesh κ s:ℝ) ∧
      (9/20:ℝ)*((s:ℝ)-(packetMesh κ s:ℝ)) ≤ packetTilt κ s ∧
      t₀ ≤ (packetMesh κ s:ℝ)/(s:ℝ) ∧
      packetMesh κ s-1+packetTilt κ s ≤ s-1 := by
  have hsD : Tendsto (fun s:ℕ => κ*(s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hκ
  have hsT : Tendsto (fun s:ℕ => (1-κ-t₀)*(s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [eventually_ge_atTop 4,hsD.eventually_ge_atTop 20,hsT.eventually_ge_atTop 2]
    with s hs hs20 hs2
  let m := packetMesh κ s
  let k := packetTilt κ s
  have hsR : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hx : 0 ≤ (1-κ)*(s:ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg s)
  have hfloor : (m:ℝ) ≤ (1-κ)*(s:ℝ) := Nat.floor_le hx
  have hfloor' : (1-κ)*(s:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmeshLower : (3 / 4 : ℝ) * (s : ℝ)  ≤  (1 - κ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg s)
  have hm : m ≤ s := by exact_mod_cast (show (m:ℝ) ≤ s by nlinarith)
  have hm0 : 0 < m := by
    have : (4:ℝ) ≤ s := by exact_mod_cast hs
    have : (0:ℝ) < m := by linarith
    exact_mod_cast this
  have hcast : ((s-m:ℕ):ℝ)=(s:ℝ)-(m:ℝ) := Nat.cast_sub hm
  have hD20R : (20 : ℝ)  ≤  (s : ℝ) - (m : ℝ) := by nlinarith
  have hD20 : 20 ≤ s-m := by
    rw [← hcast] at hD20R
    exact_mod_cast hD20R
  have hk2 : 2*k ≤ s-m ∧ s-m < 2*k+2 := by
    dsimp [k,packetTilt,m]
    omega
  have hk0 : 0 < k := by omega
  have hkS : k ≤ s := by omega
  have hkR : (9/20:ℝ)*((s:ℝ)-(m:ℝ)) ≤ k := by
    have h1 : ((2 * k : ℕ) : ℝ)  ≤  ((s - m : ℕ) : ℝ) := by
      exact_mod_cast hk2.1
    have h2 : ((s - m : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
      exact_mod_cast hk2.2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hcast] at h1 h2
    nlinarith
  refine ⟨by omega,hm0,hm,hk0,hkS,by nlinarith,hkR,?_,by dsimp [m,k] at *; omega⟩
  rw [le_div_iff₀ hsR]
  nlinarith

theorem packetMesh_tendsto_atTop (κ : ℝ) (hκ : κ < 1) :
    Tendsto (packetMesh κ) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < 1-κ))

def packetCenterIndex (m : ℕ) (y : ℝ) : ℤ := ⌊(m:ℝ)*(1+y)/2⌋
def packetPhase (m : ℕ) (y : ℝ) : ℝ :=
  (packetCenterIndex m y:ℝ)+1/2-(m:ℝ)*(1+y)/2
def packetIndex (m : ℕ) (y : ℝ) (j : ℤ) : ℕ := (packetCenterIndex m y+j).toNat

theorem packetPhase_bound (m : ℕ) (y : ℝ) : |packetPhase m y| ≤ 1/2 := by
  have h0 := Int.floor_le ((m:ℝ)*(1+y)/2)
  have h1 := Int.lt_floor_add_one ((m:ℝ)*(1+y)/2)
  unfold packetPhase packetCenterIndex
  apply abs_le.mpr
  constructor <;> linarith

theorem packetIndex_properties (N m s : ℕ) (hm : 8*(N+2) ≤ m) (hs : 0 < s)
    (y : ℝ) (hy : |y| ≤ 1/4) :
    ∀j∈symmetricIndices N,packetIndex m y j < m ∧
      (s:ℝ)*(meshNode m (packetIndex m y j)-y)/2=
        samplePoint ((m:ℝ)/(s:ℝ)) (packetPhase m y) j := by
  intro j hj
  have hm0 : 0 < m := by omega
  have hmR : (8:ℝ)*(N+2) ≤ m := by exact_mod_cast hm
  have hfloor := Int.floor_le ((m:ℝ)*(1+y)/2)
  have hfloor' := Int.lt_floor_add_one ((m:ℝ)*(1+y)/2)
  have hjs := Finset.mem_Icc.mp hj
  have hjlo : -(N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hjs.1
  have hjhi : (j:ℝ) ≤ N := by exact_mod_cast hjs.2
  have hpos : 0 ≤ packetCenterIndex m y+j := by
    have he : (0:ℝ) ≤ (packetCenterIndex m y:ℝ)+(j:ℝ) := by
      dsimp [packetCenterIndex]
      have hmy := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (Nat.cast_nonneg m)
      nlinarith
    exact_mod_cast he
  have hlt : packetCenterIndex m y+j < (m:ℤ) := by
    have he : (packetCenterIndex m y:ℝ)+(j:ℝ) < (m:ℝ) := by
      dsimp [packetCenterIndex]
      have hmy := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (Nat.cast_nonneg m)
      nlinarith
    exact_mod_cast he
  have hcast : (packetIndex m y j:ℤ)=packetCenterIndex m y+j := Int.toNat_of_nonneg hpos
  have hindex : (packetIndex m y j : ℤ) < (m : ℤ) := by
    rw [hcast]
    exact hlt
  refine ⟨by exact_mod_cast hindex,?_⟩
  have hcastR : (packetIndex m y j:ℝ)=(packetCenterIndex m y:ℝ)+(j:ℝ) := by exact_mod_cast hcast
  unfold meshNode samplePoint packetPhase
  rw [hcastR]
  field_simp
  ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Complex MeasureTheory Set Filter
namespace Erdos1152.V5

theorem uniform_corrected_sampling
    (C σ t₀ ε : ℝ) (hC : 0 < C) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (hσ : σ < Real.pi*t₀) (hε : 0<ε) :
    ∃N:ℕ,1 ≤ N ∧ ∃T K:ℝ,0 < T ∧ 0 < K ∧
      ∀t θ:ℝ,t₀ ≤ t→t ≤ 1→|θ| ≤ 1/2→
      ∀g:ℂ→ℂ,Differentiable ℂ g→(∀x:ℝ,(g x).im=0)→
      (∀z,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6)→
      ∃c:ℤ→ℝ,
        (∀j∈symmetricIndices N,|samplePoint t θ j| ≤ T) ∧
        (∑j∈symmetricIndices N,realSign j*c j)=0 ∧
        (∑j∈symmetricIndices N,realSign j*samplePoint t θ j*c j)=0 ∧
        (∀ξ:ℝ,|finiteSincSum t θ N c ξ-(g ξ).re| ≤ ε) ∧
        (∀ξ:ℝ,2*T ≤ |ξ|→|finiteSincSum t θ N c ξ| ≤ K/|ξ|^3) := by
  let A := 16*C+correctionBudget C t₀
  have hA : 0 < A := by dsimp [A,correctionBudget]; positivity
  have hlim := samplingTail_tendsto.const_mul A
  simp only [mul_zero] at hlim
  have hsmall : ∀ᶠN in atTop,A*samplingTail N<ε := by
    simpa using hlim.eventually_lt_const hε
  obtain ⟨N,hN,hNerr⟩ := (Filter.eventually_ge_atTop 1 |>.and hsmall).exists
  let T := ((N:ℝ)+2)/t₀
  let W := ∑'j:ℤ,latticeWeight j
  let D := ((2*N+1:ℕ):ℝ)*(C+correctionBudget C t₀*W)*T^2
  let K := 2*D/(Real.pi*t₀)
  have hT : 0 < T := by dsimp [T]; positivity
  have hW : 0 ≤ W := tsum_nonneg (fun j => latticeWeight_nonneg j)
  have hD : 0 < D := by dsimp [D,correctionBudget]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨N,hN,T,K,hT,hK,?_⟩
  intro t θ ht ht1 hθ g hgd hreal hg
  let c := correctedSample g t θ N
  have htpos := ht₀.trans_le ht
  have hv : ∀j∈symmetricIndices N,|samplePoint t θ j| ≤ T := by
    intro j hj
    have hjabs : |(j:ℝ)| ≤ N := by
      have hh := Finset.mem_Icc.mp hj
      exact abs_le.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
    have hadd : |(j:ℝ)+θ| ≤ (N:ℝ)+2 := (abs_add_le _ _).trans (by linarith)
    unfold samplePoint T
    rw [abs_div,abs_of_pos htpos]
    exact div_le_div₀ (by positivity) hadd ht₀ ht
  have htail : samplingTail N ≤ W := by
    dsimp [samplingTail,W]
    exact sub_le_self _ (Finset.sum_nonneg (fun j hj => latticeWeight_nonneg j))
  have hcorr : |correctionLeft g t θ N|+|correctionRight g t θ N| ≤ 
      correctionBudget C t₀*W := by
    apply (correction_bound g hgd C σ t₀ t θ hC.le ht₀ ht ht1 hθ hσ hg N).trans
    exact mul_le_mul_of_nonneg_left htail (by dsimp [correctionBudget]; positivity)
  have hc : ∀j,|c j| ≤ C+correctionBudget C t₀*W := by
    intro j
    have hsample : |realSamples g t θ j| ≤ C := by
      apply (Complex.abs_re_le_norm _).trans
      have hb := hg (samplePoint t θ j:ℂ)
      simp only [Complex.ofReal_im,abs_zero,mul_zero,Real.exp_zero,mul_one] at hb
      apply hb.trans
      apply div_le_self hC.le
      exact one_le_pow₀ (by linarith [norm_nonneg (samplePoint t θ j : ℂ)] : 1 ≤ 1+‖(samplePoint t θ j:ℂ)‖)
    dsimp [c,correctedSample]
    apply (abs_add_le _ _).trans
    by_cases hj0 : j=0
    · simp only [if_pos hj0]
      linarith [abs_nonneg (correctionRight g t θ N)]
    · by_cases hj1 : j=1
      · simp only [if_neg hj0,if_pos hj1,abs_neg]
        linarith [abs_nonneg (correctionLeft g t θ N)]
      · simp only [if_neg hj0,if_neg hj1,abs_zero,add_zero]
        linarith [abs_nonneg (correctionLeft g t θ N),abs_nonneg (correctionRight g t θ N)]
  have hmoment2 : (∑j∈symmetricIndices N,|c j| *(samplePoint t θ j)^2) ≤ D := by
    have hterm : ∀j∈symmetricIndices N,|c j| *(samplePoint t θ j)^2 ≤ 
        (C+correctionBudget C t₀*W)*T^2 := by
      intro j hj
      apply mul_le_mul (hc j)
      · rw [← sq_abs (samplePoint t θ j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv j hj) 2
      · exact sq_nonneg _
      · dsimp [correctionBudget]
        positivity
    have hh := Finset.sum_le_sum hterm
    have hcard : (symmetricIndices N).card=2*N+1 := by
      simp only [symmetricIndices, Int.card_Icc]
      omega
    simpa [D,hcard,mul_assoc] using hh
  obtain ⟨hm0,hm1⟩ := corrected_moments g t θ htpos.ne' N hN
  refine ⟨c,hv,hm0,hm1,?_,?_⟩
  · intro ξ
    exact (corrected_sampling_approximation g hgd hreal C σ t₀ t θ hC.le ht₀ ht ht1
      hθ hσ hg N hN ξ).trans hNerr.le
  · intro ξ hξ
    have he := finite_sinc_cubic_tail t θ htpos N c hm0 hm1 T hT hv ξ hξ
    apply he.trans
    have hden : 0 < |ξ|^3 := by
      have hx : 0 < |ξ| := by linarith
      exact pow_pos hx _
    apply div_le_div_of_nonneg_right _ hden.le
    dsimp [K]
    calc
      (2/(Real.pi*t))*(∑j∈symmetricIndices N,|c j| *(samplePoint t θ j)^2)
         ≤ (2/(Real.pi*t₀))*D := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
          · exact hmoment2
          · exact Finset.sum_nonneg (fun j hj => mul_nonneg (abs_nonneg _) (sq_nonneg _))
          · positivity
      _=2*D/(Real.pi*t₀) := by ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial
namespace Erdos1152.V5

def weightedPacket (F F₁ : ℝ→ℝ) (s m k : ℕ) (y : ℝ) (N : ℕ) (c : ℤ→ℝ) : ℝ[X] :=
  Polynomial.C (Real.exp ((s:ℝ)*F y-(m:ℝ)*extrnalField y)/meshAmplitude m y)*
    tiltPolynomial y (matchedSlope F₁ s m k y) k *
    ∑j∈symmetricIndices N,
      Polynomial.C (c j*meshAmplitude m (meshNode m (packetIndex m y j))*
        Real.exp ((m:ℝ)*extrnalField (meshNode m (packetIndex m y j))))*
        meshBasis m (packetIndex m y j)

private theorem amplitude_pos_on_segment (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    0 < meshAmplitude m u := by
  have hh := abs_le.mp hu
  have hp : 0 ≤ 1+u := by linarith [hh.1]
  have hm : 0 ≤ 1-u := by linarith [hh.2]
  unfold meshAmplitude
  exact mul_pos
    (gammaAmplitude_pos _ (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hp) (by norm_num)))
    (gammaAmplitude_pos _ (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hm) (by norm_num)))

private theorem precompensated_mesh_basis (m j : ℕ) (hm : 0 < m) (hj : j < m)
    (u : ℝ) (hu : |u| ≤ 1) :
    meshAmplitude m (meshNode m j)*Real.exp ((m:ℝ)*extrnalField (meshNode m j))*
      (meshBasis m j).eval u =
      meshAmplitude m u*Real.exp ((m:ℝ)*extrnalField u)*
        cardinalSinc ((m:ℝ)*(u-meshNode m j)/2) := by
  have hA := amplitude_pos_on_segment m (meshNode m j) (meshNode_mem m j hm hj).le
  have he := meshKernel_exact m j hm hj u (abs_le.mp hu)
  have hex : Real.exp ((m:ℝ)*extrnalField u)*
      Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))=
      Real.exp ((m:ℝ)*extrnalField (meshNode m j)) := by
    rw [←Real.exp_add]; congr 1; ring
  calc
    _ = Real.exp ((m:ℝ)*extrnalField u)*
        (meshAmplitude m (meshNode m j)*
          (Real.exp (-(m:ℝ)*(extrnalField u-extrnalField (meshNode m j)))*
            (meshBasis m j).eval u)) := by rw [←hex]; ring
    _ = Real.exp ((m:ℝ)*extrnalField u)*
        (meshAmplitude m (meshNode m j)*
          (cardinalSinc ((m:ℝ)*(u-meshNode m j)/2)*meshAmplitude m u/
            meshAmplitude m (meshNode m j))) := by rw [he]
    _ = _ := by field_simp [hA.ne']

theorem weightedPacket_eval
    (F F₁ : ℝ→ℝ) (N s m k : ℕ) (hs : 0 < s) (hm : 8*(N+2) ≤ m)
    (y : ℝ) (hy : |y| ≤ 1/4) (c : ℤ→ℝ) (u : ℝ) (hu : |u| ≤ 1) :
    Real.exp (-(s:ℝ)*F u)*(weightedPacket F F₁ s m k y N c).eval u =
      matchedEnvelope F F₁ s m k y u*meshAmplitude m u/meshAmplitude m y*
        finiteSincSum ((m:ℝ)/(s:ℝ)) (packetPhase m y) N c ((s:ℝ)*(u-y)/2) := by
  have hm0 : 0 < m := by omega
  have hsR : (s:ℝ)≠0 := by exact_mod_cast hs.ne'
  have hAy := amplitude_pos_on_segment m y (hy.trans (by norm_num))
  have hindices := packetIndex_properties N m s hm hs y hy
  have hterm : ∀j∈symmetricIndices N,
      (c j*meshAmplitude m (meshNode m (packetIndex m y j))*
        Real.exp ((m:ℝ)*extrnalField (meshNode m (packetIndex m y j))))*
          (meshBasis m (packetIndex m y j)).eval u =
      (meshAmplitude m u*Real.exp ((m:ℝ)*extrnalField u))*
        (c j*cardinalSinc (((m:ℝ)/(s:ℝ))*
          ((s:ℝ)*(u-y)/2-samplePoint ((m:ℝ)/(s:ℝ)) (packetPhase m y) j))) := by
    intro j hj
    have hb := precompensated_mesh_basis m (packetIndex m y j) hm0 (hindices j hj).1 u hu
    have harg : ((m:ℝ)/(s:ℝ))*((s:ℝ)*(u-y)/2-
        samplePoint ((m:ℝ)/(s:ℝ)) (packetPhase m y) j)=
        (m:ℝ)*(u-meshNode m (packetIndex m y j))/2 := by
      rw [←(hindices j hj).2]
      field_simp [hsR]
      ring
    rw [harg]
    nlinarith [congrArg (fun a:ℝ => c j*a) hb]
  have hsum := Finset.sum_congr rfl hterm
  rw [←Finset.mul_sum] at hsum
  unfold weightedPacket
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum,
    tiltPolynomial_eval]
  rw [hsum]
  have hex : Real.exp (-(s:ℝ)*F u)*Real.exp ((s:ℝ)*F y-(m:ℝ)*extrnalField y)*
      Real.exp ((m:ℝ)*extrnalField u)=
        Real.exp (-(s:ℝ)*(residualField F s m u-residualField F s m y)) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    unfold residualField
    field_simp [hsR]
    ring
  calc
    _ = (Real.exp (-(s:ℝ)*F u)*Real.exp ((s:ℝ)*F y-(m:ℝ)*extrnalField y)*
          Real.exp ((m:ℝ)*extrnalField u))*
        (1+matchedSlope F₁ s m k y*(u-y))^k*meshAmplitude m u/meshAmplitude m y*
        finiteSincSum ((m:ℝ)/(s:ℝ)) (packetPhase m y) N c ((s:ℝ)*(u-y)/2) := by
          unfold finiteSincSum
          ring
    _ = _ := by rw [hex]; rfl

theorem weightedPacket_degree
    (F F₁ : ℝ→ℝ) (N s m k : ℕ) (hs : 0 < s) (hm : 8*(N+2) ≤ m)
    (y : ℝ) (hy : |y| ≤ 1/4) (c : ℤ→ℝ) :
    (weightedPacket F F₁ s m k y N c).natDegree ≤ m-1+k := by
  have hm0 : 0 < m := by omega
  have hi := packetIndex_properties N m s hm hs y hy
  have hb : ∀j∈symmetricIndices N,(meshBasis m (packetIndex m y j)).natDegree=m-1 := by
    intro j hj
    simpa [meshBasis] using Lagrange.natDegree_basis (meshNode_injective m hm0).injOn
      (Finset.mem_range.mpr (hi j hj).1)
  have hsum : (∑j∈symmetricIndices N,
      Polynomial.C (c j*meshAmplitude m (meshNode m (packetIndex m y j))*
        Real.exp ((m:ℝ)*extrnalField (meshNode m (packetIndex m y j))))*
        meshBasis m (packetIndex m y j)).natDegree ≤ m-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq (hb j hj))
  unfold weightedPacket
  apply Polynomial.natDegree_mul_le.trans
  have htilt : (Polynomial.C (Real.exp ((s:ℝ)*F y-(m:ℝ)*extrnalField y)/meshAmplitude m y)*
      tiltPolynomial y (matchedSlope F₁ s m k y) k).natDegree  ≤  k :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (tiltPolynomial_degree y (matchedSlope F₁ s m k y) k)
  omega

theorem packet_product_error (E A S g η M : ℝ)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hE : |E-1| ≤ η)
    (hA : |A-1| ≤ η) (hS : |S-g| ≤ η) (hg : |g| ≤ M) (hη : 0 ≤ η) :
    |E*A*S-g| ≤ 2*η*(M+η)+η := by
  have hEA : |E*A-1| ≤ 2*η := by
    have he : E*A-1=E*(A-1)+(E-1) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hE0]
    have hh := mul_le_mul_of_nonneg_left hA hE0
    nlinarith
  have hSb : |S| ≤ M+η := by
    have hh := abs_add_le (S-g) g
    rw [sub_add_cancel] at hh
    linarith
  have he : E*A*S-g=(E*A-1)*S+(S-g) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hprod := mul_le_mul hEA hSb (abs_nonneg S) (by positivity : 0 ≤ 2*η)
  linarith

theorem weightedPacket_tail
    (F F₁ : ℝ→ℝ) (N s m k : ℕ) (hs : 0 < s) (hm : 8*(N+2) ≤ m)
    (y u : ℝ) (hy : |y| ≤ 1/4) (hu : |u| ≤ 1) (c : ℤ→ℝ)
    (a A K T : ℝ) (ha : 0 < a) (hA : 0 < A) (hK : 0 ≤ K) (hT : 0 < T)
    (hamin : a ≤ meshAmplitude m y) (hamax : meshAmplitude m u ≤ A)
    (hE0 : 0 ≤ matchedEnvelope F F₁ s m k y u)
    (hE1 : matchedEnvelope F F₁ s m k y u ≤ 1)
    (htail : ∀ξ:ℝ,2*T ≤ |ξ|→
      |finiteSincSum ((m:ℝ)/(s:ℝ)) (packetPhase m y) N c ξ| ≤ K/|ξ|^3)
    (hfar : 2*T ≤ |(s:ℝ)*(u-y)/2|) :
    |Real.exp (-(s:ℝ)*F u)*(weightedPacket F F₁ s m k y N c).eval u| ≤ 
      (A/a)*K/|(s:ℝ)*(u-y)/2|^3 := by
  rw [weightedPacket_eval F F₁ N s m k hs hm y hy c u hu]
  have hAu := amplitude_pos_on_segment m u hu
  have hAy := amplitude_pos_on_segment m y (hy.trans (by norm_num))
  have hratio : meshAmplitude m u/meshAmplitude m y ≤ A/a :=
    div_le_div₀ hA.le hamax ha hamin
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg hE0,abs_of_pos hAu,abs_of_pos hAy]
  have hfirst : matchedEnvelope F F₁ s m k y u*meshAmplitude m u/meshAmplitude m y ≤ A/a := by
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_left (div_nonneg hAu.le hAy.le) hE1).trans hratio
  have hlast := htail _ hfar
  calc
    _ ≤ (A/a)*(K/|(s:ℝ)*(u-y)/2|^3) :=
      mul_le_mul hfirst hlast (abs_nonneg _) (by positivity)
    _=_ := by ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial
namespace Erdos1152.V5
open V4

private theorem amplitude_ratio_near_one (a b η : ℝ) (hη : 0<η) (hη1 : η ≤ 1)
    (ha : |a-1|<η/4) (hb : |b-1|<η/4) :
    0 < b ∧ |a/b-1| ≤ η := by
  have hb0 : 1/2 < b := by have := (abs_lt.mp hb).1; linarith
  refine ⟨by linarith,?_⟩
  have hn : |a-b|<η/2 := (abs_sub_le a 1 b).trans_lt (by
    rw [abs_sub_comm 1 b]
    linarith)
  rw [div_sub_one (by linarith : b≠0),abs_div,abs_of_pos (by linarith : 0 < b)]
  apply (div_le_iff₀ (by linarith : 0 < b)).mpr
  nlinarith

private theorem actual_residual_second_bound (Y : Finset ℝ) (a h b δ : ℝ)
    (s m : ℕ) (hs : 0 < s) (hm : m ≤ s) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hδ : δ ≤ 1)
    (hclose : ∀u,|u| ≤ b→|finiteFieldSecond Y a h u-1/(1-u^2)| ≤ δ) :
    ∀u,|u| ≤ b→|finiteFieldSecond Y a h u-(m:ℝ)/(s:ℝ)/(1-u^2)| ≤ 
      2/(1-b^2)+2 := by
  intro u hu
  have hu1 : |u| < 1 := hu.trans_lt hb1
  have hbden : 0 < 1-b^2 := by nlinarith
  have huden : 0 < 1-u^2 := by nlinarith [(abs_lt.mp hu1).1,(abs_lt.mp hu1).2]
  have hsq : u^2 ≤ b^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hq : 0 ≤ 1/(1-u^2) := by positivity
  have hqb : 1/(1-u^2) ≤ 1/(1-b^2) := by
    exact one_div_le_one_div_of_le hbden (by linarith)
  have ht0 : 0 ≤ (m:ℝ)/(s:ℝ) := by positivity
  have ht1 : (m:ℝ)/(s:ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hs : 0 < (s:ℝ))]
    exact_mod_cast hm
  have he : finiteFieldSecond Y a h u-(m:ℝ)/(s:ℝ)/(1-u^2)=
      (finiteFieldSecond Y a h u-1/(1-u^2))+
        (1-(m:ℝ)/(s:ℝ))*(1/(1-u^2)) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  have hpos : 0 ≤ (1-(m:ℝ)/(s:ℝ))*(1/(1-u^2)) := by positivity
  rw [abs_of_nonneg hpos]
  have hh := mul_le_of_le_one_left hq (show 1-(m:ℝ)/(s:ℝ) ≤ 1 by linarith)
  rw [show 2/(1-b^2) = 2*(1/(1-b^2)) by ring]
  linarith [hclose u hu]

theorem uniform_actual_packet_control (κ t₀ ρ M η A a : ℝ) (N : ℕ)
    (hκ : 0<κ) (hκ1 : κ ≤ 1/4) (ht : t₀ < 1-κ)
    (hρ : 0<ρ) (hM : 0 < M) (hη : 0<η) (hη1 : η ≤ 1)
    (hA : 0 < A) (ha : 0 < a) :
    ∃s₀:ℕ,∀s ≥ s₀,
      0 < s ∧ 8*(N+2) ≤ packetMesh κ s ∧
      packetMesh κ s-1+packetTilt κ s ≤ s-1 ∧
      t₀ ≤ (packetMesh κ s:ℝ)/(s:ℝ) ∧ (packetMesh κ s:ℝ)/(s:ℝ) ≤ 1 ∧
      ∀Y:Finset ℝ,∀x h:ℝ,0 < h→(insideNodes Y x h).card=s→
      (∀j:Fin 3,∀u∈Icc (-packetInterior κ) (packetInterior κ),
        |finiteFieldJet j Y x h u-modelJet j u| ≤ packetFieldTolerance κ)→
      ∀y:ℝ,|y| ≤ 1/4→
        (∀u:ℝ,|u| < 1→
          0 < matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h)
            s (packetMesh κ s) (packetTilt κ s) y u ∧
          matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h)
            s (packetMesh κ s) (packetTilt κ s) y u ≤ 1) ∧
        (∀u:ℝ,|u| ≤ packetInterior κ→
          |meshAmplitude (packetMesh κ s) u/meshAmplitude (packetMesh κ s) y-1| ≤ η) ∧
        (∀ξ:ℝ,|ξ| ≤ ρ→
          |y+2*ξ/(s:ℝ)| ≤ packetInterior κ ∧
          |matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h)
            s (packetMesh κ s) (packetTilt κ s) y (y+2*ξ/(s:ℝ))-1| ≤ η) ∧
        (∀u:ℝ,|u| < 1→packetInterior κ < |u|→
          matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h)
            s (packetMesh κ s) (packetTilt κ s) y u*(A/a)*(M+η) ≤ η) := by
  obtain ⟨hb0,hb1,hδ0,hδκ,hδ1,hend⟩ := packet_field_constants κ hκ hκ1
  let b := packetInterior κ
  let δ := packetFieldTolerance κ
  let C₂ := 2/(1-b^2)+2
  have hbpos : 0 < b := by dsimp [b]; linarith
  have hbden : 0 < 1-b^2 := by dsimp [b]; nlinarith
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hmesh := packetMesh_tendsto_atTop κ (by linarith)
  have hratio := hmesh.eventually (meshAmplitude_uniform_one b hbpos.le hb1 (η/4) (by positivity))
  have hmicro : ∀ᶠs:ℕ in atTop,4*(C₂+2)*ρ^2/(s:ℝ) ≤ η := by
    have hh := tendsto_const_div_atTop_nhds_zero_nat (4*(C₂+2)*ρ^2)
    exact (hh.eventually_lt_const hη).mono (fun _ he => he.le)
  have hexp : Tendsto (fun s:ℕ => Real.exp (-κ*(s:ℝ)/16)*(A/a)*(M+η)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s:ℕ => κ*(s:ℝ)/16) atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro R
      obtain ⟨K,hK⟩ := exists_nat_gt (16*R/κ)
      filter_upwards [eventually_ge_atTop K] with s hs
      have hc : (K:ℝ) ≤ s := by exact_mod_cast hs
      have := (div_lt_iff₀ hκ).mp hK
      nlinarith
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
    simpa only [Function.comp_def, neg_div, neg_mul, mul_zero, zero_mul] using (he.mul_const (A/a)).mul_const (M+η)
  have hsize : ∀ᶠs:ℕ in atTop,8*ρ ≤ (s:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp
    ((packet_degree_budget κ t₀ hκ hκ1 ht).and
      ((hmesh.eventually_ge_atTop (8*(N+2))).and
        (hratio.and (hmicro.and (hsize.and (hexp.eventually_lt_const hη))))))
  refine ⟨s₀,?_⟩
  intro s hs
  obtain ⟨hdeg,hmN,hamp,hmic,hsize,hedge⟩ := hs₀ s hs
  obtain ⟨hs0,hm0,hms,hk0,hks,hslack,hkb,hmt,hdegree⟩ := hdeg
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs0
  have hmt1 : (packetMesh κ s:ℝ)/(s:ℝ) ≤ 1 := by
    rw [div_le_one hsR]; exact_mod_cast hms
  refine ⟨hs0,hmN,hdegree,hmt,hmt1,?_⟩
  intro Y x h hh hcard hclose y hy
  have hcl : ∀u,|u| ≤ b→|finiteField Y x h u-extrnalField u| ≤ δ ∧
      |finiteFieldFirst Y x h u-Real.artanh u| ≤ δ ∧
      |finiteFieldSecond Y x h u-1/(1-u^2)| ≤ δ := by
    intro u hu
    exact ⟨hclose 0 u (abs_le.mp hu),hclose 1 u (abs_le.mp hu),hclose 2 u (abs_le.mp hu)⟩
  have hFd (u : ℝ) (hu : |u| < 1) := hasDerivAt_finiteField Y x h u hh (abs_lt.mp hu)
  have hF₁d (u : ℝ) (hu : |u| < 1) := hasDerivAt_finiteFieldFirst Y x h u hh (abs_lt.mp hu)
  have hglobal := matchedEnvelope_global (finiteField Y x h) (finiteFieldFirst Y x h)
    (finiteFieldSecond Y x h) hFd hF₁d (convexOn_finiteField Y x h hh)
    s (packetMesh κ s) (packetTilt κ s) κ b δ y hs0 hκ hms hslack hkb
    hb0 hb1 hδ0.le hδκ hend hy hcl
  have hα := matchedSlope_bound (finiteFieldFirst Y x h) s (packetMesh κ s)
    (packetTilt κ s) κ δ y hs0 hκ hslack hkb hδ0.le hδκ hy
    (hcl y (by dsimp [b]; linarith)).2.1
  have hres := actual_residual_second_bound Y x h b δ s (packetMesh κ s) hs0 hms
    hbpos.le hb1 hδ1 (fun u hu => (hcl u hu).2.2)
  refine ⟨fun u hu => ⟨(hglobal u hu).1,(hglobal u hu).2.1⟩,?_,?_,?_⟩
  · intro u hu
    exact (amplitude_ratio_near_one _ _ η hη hη1 (hamp u hu)
      (hamp y (by dsimp [b]; linarith))).2
  · intro ξ hξ
    have hd : |2*ξ/(s:ℝ)| ≤ 1/4 := by
      rw [abs_div,abs_mul,abs_of_pos hsR]
      norm_num
      apply (div_le_iff₀ hsR).mpr
      linarith
    have hu : |y+2*ξ/(s:ℝ)| ≤ b := by
      apply (abs_add_le _ _).trans
      dsimp [b]
      linarith
    refine ⟨hu,?_⟩
    have hsmall : |matchedSlope (finiteFieldFirst Y x h) s (packetMesh κ s)
        (packetTilt κ s) y*(y+2*ξ/(s:ℝ)-y)| ≤ 1/2 := by
      rw [add_sub_cancel_left,abs_mul]
      nlinarith [mul_le_mul hα hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4)]
    have he := matchedEnvelope_micro_bound (finiteField Y x h) (finiteFieldFirst Y x h)
      (finiteFieldSecond Y x h) s (packetMesh κ s) (packetTilt κ s) b y
      (y+2*ξ/(s:ℝ)) C₂ hs0 hk0 hks hC₂.le (by dsimp [b]; linarith) hu
      (fun v hv => hFd v (hv.trans_lt hb1))
      (fun v hv => hF₁d v (hv.trans_lt hb1)) hb1 hres hα hsmall
      (hglobal _ (hu.trans_lt hb1)).2.1
    apply he.trans
    have hξsq : ξ^2 ≤ ρ^2 := by
      rw [← sq_abs ξ]
      exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
    calc
      (s:ℝ)*(C₂+2)*(y+2*ξ/(s:ℝ)-y)^2=4*(C₂+2)*ξ^2/(s:ℝ) := by field_simp; ring
      _ ≤ 4*(C₂+2)*ρ^2/(s:ℝ) := by gcongr
      _ ≤ η := hmic
  · intro u hu hbu
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hglobal u hu).2.2 hbu) (by positivity : 0 ≤ A/a))
      (by positivity : 0 ≤ M+η)).trans
    exact hedge.le

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset

namespace Erdos1152.V5

abbrev FourierCircle := AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
abbrev CircleFunction := C(FourierCircle, ℂ)

noncomputable def character (n : ℤ) : CircleFunction := fourier n
noncomputable def circleMeasure : Measure FourierCircle := AddCircle.haarAddCircle

instance : IsProbabilityMeasure circleMeasure := by
  unfold circleMeasure
  infer_instance

@[simp] theorem character_zero (x : FourierCircle) : character 0 x = 1 := by
  simp [character, fourier_zero]

@[simp] theorem character_at_zero (n : ℤ) : character n 0 = 1 := by
  exact fourier_eval_zero n

@[simp] theorem character_add (j k : ℤ) (x : FourierCircle) :
    character (j + k) x = character j x * character k x := fourier_add

@[simp] theorem character_norm (n : ℤ) (x : FourierCircle) :
    ‖character n x‖ = 1 := by
  exact Circle.norm_coe _

theorem character_translate (n : ℤ) (x y : FourierCircle) :
    character n (x + y) = character n x * character n y := by
  simp only [character, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

theorem character_sub (n : ℤ) (x y : FourierCircle) :
    character n (x - y) = character n x * character (-n) y := by
  rw [sub_eq_add_neg, character_translate]
  congr 1
  simp only [character, fourier_apply, smul_neg, neg_smul]

@[simp] theorem character_integral (n : ℤ) :
    ∫ x, character n x ∂circleMeasure = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn]
    let : circleMeasure.IsAddRightInvariant := by
      unfold circleMeasure
      infer_instance
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := circleMeasure) (fourier_add_half_inv_index hn (by positivity))

noncomputable def finiteFourier (s : Finset ℤ) (c : ℤ → ℂ) : CircleFunction :=
  ∑ n ∈ s, c n • character n

@[simp] theorem finiteFourier_apply (s : Finset ℤ) (c : ℤ → ℂ)
    (x : FourierCircle) : finiteFourier s c x = ∑ n ∈ s, c n * character n x := by
  simp [finiteFourier]

theorem integral_character_mul (j k : ℤ) :
    ∫ x, character j x * character k x ∂circleMeasure =
      if j + k = 0 then 1 else 0 := by
  simp only [← character_add, character_integral]

noncomputable def coefficient (f : CircleFunction) (n : ℤ) : ℂ :=
  ∫ x, character (-n) x * f x ∂circleMeasure

theorem coefficient_finiteFourier (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    coefficient (finiteFourier s c) n = if n ∈ s then c n else 0 := by
  classical
  unfold coefficient
  simp only [finiteFourier_apply, mul_sum]
  rw [integral_finsetSum]
  · simp_rw [show ∀ j x, character (-n) x * (c j * character j x) =
        c j * (character (-n) x * character j x) by intros; ring,
      integral_const_mul, integral_character_mul]
    simpa [neg_add_eq_zero, eq_comm] using
      (sum_ite_eq' s n c)
  · intro j hj
    exact (by fun_prop : Continuous fun x : FourierCircle =>
      character (-n) x * (c j * character j x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_coefficient_le (f : CircleFunction) (n : ℤ) :
    ‖coefficient f n‖  ≤  ‖f‖ := by
  unfold coefficient
  simpa using norm_integral_le_of_norm_le_const (μ := circleMeasure)
    (C := ‖f‖) (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, character_norm, one_mul]
      exact f.norm_coe_le_norm x)

noncomputable def circleConvolution (f g : CircleFunction) :
    FourierCircle → ℂ := fun x => ∫ y, f y * g (x-y) ∂circleMeasure

theorem convolution_finiteFourier (s t : Finset ℤ) (c d : ℤ → ℂ)
    (x : FourierCircle) :
    circleConvolution (finiteFourier s c) (finiteFourier t d) x =
      ∑ n ∈ s ∩ t, c n * d n * character n x := by
  classical
  unfold circleConvolution
  simp only [finiteFourier_apply, sum_mul_sum]
  rw [integral_finsetSum]
  · have hInt (j k : ℤ) : Integrable
        (fun y : FourierCircle => c j * character j y * (d k * character k (x-y)))
        circleMeasure :=
      (by fun_prop : Continuous fun y : FourierCircle =>
        c j * character j y * (d k * character k (x-y))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hInner (j : ℤ) := integral_finsetSum t (fun k _ => hInt j k)
    simp_rw [hInner]
    have he (j k : ℤ) :
        (∫ y, (c j * character j y) * (d k * character k (x-y))
          ∂circleMeasure) =
        if j = k then c j * d k * character k x else 0 := by
      simp_rw [character_sub]
      rw [show (fun y => c j * character j y *
            (d k * (character k x * character (-k) y))) =
          fun y => (c j*d k*character k x) *
            (character j y * character (-k) y) by funext y; ring,
        integral_const_mul, integral_character_mul]
      by_cases hjk : j = k
      · simp [hjk]
      · have hne : j + -k ≠ 0 := by
          simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr hjk
        simp [hjk, hne]
    simp_rw [he]
    simp [sum_ite_irrel, sum_filter]
  · intro j hj
    exact (by fun_prop : Continuous fun y : FourierCircle =>
      ∑ k ∈ t, c j * character j y * (d k * character k (x-y))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem norm_convolution_le (f g : CircleFunction) (C : ℝ)
    (hC : ∀ y, ‖g y‖  ≤  C) :
    ∀ x, ‖circleConvolution f g x‖  ≤  (∫ y, ‖f y‖ ∂circleMeasure) * C := by
  intro x
  unfold circleConvolution
  calc
    ‖∫ y, f y * g (x-y) ∂circleMeasure‖
         ≤  ∫ y, ‖f y * g (x-y)‖ ∂circleMeasure := norm_integral_le_integral_norm _
    _  ≤  ∫ y, ‖f y‖ * C ∂circleMeasure := by
      apply integral_mono
      · exact (by fun_prop : Continuous fun y : FourierCircle =>
          ‖f y * g (x-y)‖).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (by fun_prop : Continuous fun y : FourierCircle =>
          ‖f y‖*C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · intro y
        change ‖f y * g (x-y)‖  ≤  ‖f y‖ * C
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    _ = (∫ y, ‖f y‖ ∂circleMeasure)*C := integral_mul_const _ _

theorem exists_common_kernel_vector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι)
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    ∃ a : ι → ℂ, a ≠ 0 ∧ L a = 0 := by
  by_contra h
  have hzero : ∀ a, L a = 0 → a = 0 := by
    intro a ha
    by_contra hn
    exact h ⟨a, hn, ha⟩
  have hinj : Function.Injective L := by
    intro a b hab
    have hz : L (a-b) = 0 := by simp [map_sub, hab]
    exact sub_eq_zero.mp (hzero _ hz)
  have hf := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Module.finrank_self, mul_one] at hf
  exact (not_le_of_gt hcard) hf

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset

namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def circleGrid (L : ℕ) (q : ZMod L) : FourierCircle :=
  ((2 * Real.pi * q.val / L : ℝ) : FourierCircle)

noncomputable def oneSidedDirichlet (L : ℕ) : CircleFunction :=
  ∑ j : Fin L, character (j : ℤ)

noncomputable def fejerGridWeight (L : ℕ) (q : ZMod L) : C(FourierCircle, ℝ) where
  toFun x := ‖oneSidedDirichlet L (x-circleGrid L q)‖^2 / (L : ℝ)^2
  continuous_toFun := by fun_prop

theorem fejerGridWeight_nonneg (L : ℕ) (q : ZMod L) (x : FourierCircle) :
    0  ≤  fejerGridWeight L q x := by
  change 0  ≤  ‖oneSidedDirichlet L (x-circleGrid L q)‖^2 / (L : ℝ)^2
  positivity

theorem character_grid (L : ℕ) [NeZero L] (n : ℤ) (q : ZMod L) :
    character n (circleGrid L q) = ZMod.stdAddChar ((n : ZMod L)*q) := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc
    character n (circleGrid L q) =
        Complex.exp (2 * Real.pi * Complex.I * (n * (q.val : ℤ)) / L) := by
      simp only [circleGrid, character, fourier_coe_apply]
      congr 1
      push_cast
      field_simp [hL, hpi]
      <;> ring
    _ = ZMod.stdAddChar ((n * (q.val : ℤ) : ℤ) : ZMod L) := by
      simpa only [Int.cast_mul] using (ZMod.stdAddChar_coe (N := L) (n * (q.val : ℤ))).symm
    _ = ZMod.stdAddChar ((n : ZMod L) * q) := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem sum_character_grid (L : ℕ) [NeZero L] (n : ℤ) :
    ∑ q : ZMod L, character n (circleGrid L q) =
      if (n : ZMod L) = 0 then (L : ℂ) else 0 := by
  simp only [character_grid]
  split_ifs with hn
  · simp [hn]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L hn)

theorem fin_sub_cast_zero (L : ℕ) [NeZero L] (i j : Fin L) :
    (((i : ℤ)-(j : ℤ) : ℤ) : ZMod L) = 0 ↔ i = j := by
  rw [Int.cast_sub, sub_eq_zero]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt, Fin.ext_iff] using hv
  · intro h; simp [h]

theorem normSq_dirichlet_expansion (L : ℕ) (x : FourierCircle) :
    (‖oneSidedDirichlet L x‖^2 : ℂ) =
      ∑ i : Fin L, ∑ j : Fin L, character ((i:ℤ)-(j:ℤ)) x := by
  have hnorm : (‖oneSidedDirichlet L x‖^2 : ℂ) =
      oneSidedDirichlet L x * conj (oneSidedDirichlet L x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm]
  simp only [oneSidedDirichlet, ContinuousMap.sum_apply, map_sum,
    sum_mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [sub_eq_add_neg, character_add]
  congr 1
  exact (fourier_neg (n := (j:ℤ))).symm

theorem sum_fejerGridWeight (L : ℕ) [NeZero L] (x : FourierCircle) :
    ∑ q : ZMod L, fejerGridWeight L q x = 1 := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hsum (i j : Fin L) :
      ∑ q : ZMod L, character ((i:ℤ)-(j:ℤ)) x *
        character (-((i:ℤ)-(j:ℤ))) (circleGrid L q) =
      if i = j then (L : ℂ) else 0 := by
    rw [← mul_sum, sum_character_grid]
    by_cases h : i = j
    · simp [h]
    · have hz : ((-((i:ℤ)-(j:ℤ)) : ℤ) : ZMod L) ≠ 0 := by
        intro hz
        have hz' : (((i:ℤ)-(j:ℤ) : ℤ) : ZMod L) = 0 := by
          apply neg_eq_zero.mp
          simpa only [Int.cast_neg] using hz
        exact h ((fin_sub_cast_zero L i j).mp hz')
      rw [if_neg hz, mul_zero, if_neg h]
  have hweight (q : ZMod L) :
      (fejerGridWeight L q x : ℂ) =
        (∑ i : Fin L, ∑ j : Fin L,
          character ((i:ℤ)-(j:ℤ)) x *
            character (-((i:ℤ)-(j:ℤ))) (circleGrid L q)) / (L : ℂ)^2 := by
    change ((‖oneSidedDirichlet L (x-circleGrid L q)‖^2 / (L : ℝ)^2 : ℝ) : ℂ) = _
    simp only [Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, normSq_dirichlet_expansion, character_sub]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_one]
  rw [Finset.sum_congr rfl (fun q _ => hweight q), ← Finset.sum_div]
  have hswap :
      (∑ q : ZMod L, ∑ i : Fin L, ∑ j : Fin L,
        character ((i:ℤ)-(j:ℤ)) x *
          character (-((i:ℤ)-(j:ℤ))) (circleGrid L q)) =
      ∑ i : Fin L, ∑ j : Fin L, ∑ q : ZMod L,
        character ((i:ℤ)-(j:ℤ)) x *
          character (-((i:ℤ)-(j:ℤ))) (circleGrid L q) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm
  rw [hswap]
  simp_rw [hsum]
  simp [pow_two, hL]

private theorem finEquiv_apply_eq_natCast (L : ℕ) [NeZero L] (i : Fin L) :
    (ZMod.finEquiv L) i = (i.val : ZMod L) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply Fin.ext
    change i.val = i.val % (n + 1)
    exact (Nat.mod_eq_of_lt i.isLt).symm

theorem grid_dirichlet (L : ℕ) [NeZero L] (p q : ZMod L) :
    oneSidedDirichlet L (circleGrid L p-circleGrid L q) =
      if p = q then (L : ℂ) else 0 := by
  classical
  simp only [oneSidedDirichlet, ContinuousMap.sum_apply, character_sub,
    character_grid, Int.cast_natCast, Int.cast_neg]
  have he (i : Fin L) : ZMod.stdAddChar ((i : ZMod L)*p) *
      ZMod.stdAddChar (-((i : ZMod L))*q) =
      ZMod.stdAddChar ((p-q)*(i : ZMod L)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [he]
  have hEquiv : (∑ i : Fin L, ZMod.stdAddChar ((p-q)*(i : ZMod L))) =
      ∑ i : ZMod L, ZMod.stdAddChar ((p-q)*i) := by
    exact Fintype.sum_equiv (ZMod.finEquiv L).toEquiv _ _ (fun i => by
      change ZMod.stdAddChar ((p-q)*(i : ZMod L)) =
        ZMod.stdAddChar ((p-q)*(ZMod.finEquiv L i))
      rw [finEquiv_apply_eq_natCast L i])
  rw [hEquiv]
  by_cases hpq : p = q
  · simp [hpq]
  · rw [if_neg hpq]
    exact AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar L (sub_ne_zero.mpr hpq))

@[simp] theorem fejerGridWeight_at_grid (L : ℕ) [NeZero L] (p q : ZMod L) :
    fejerGridWeight L q (circleGrid L p) = if p = q then 1 else 0 := by
  change ‖oneSidedDirichlet L (circleGrid L p-circleGrid L q)‖^2 / (L : ℝ)^2 = _
  rw [grid_dirichlet]
  split_ifs <;> simp [Complex.norm_natCast, NeZero.ne L]

noncomputable def fejerGridCombination (L : ℕ) [NeZero L] (a : ZMod L → ℂ) : CircleFunction where
  toFun x := ∑ q : ZMod L, a q * (fejerGridWeight L q x : ℂ)
  continuous_toFun := by fun_prop

@[simp] theorem fejerGridCombination_at_grid (L : ℕ) [NeZero L]
    (a : ZMod L → ℂ) (p : ZMod L) :
    fejerGridCombination L a (circleGrid L p) = a p := by
  simp [fejerGridCombination, fejerGridWeight_at_grid, apply_ite]

theorem norm_fejerGridCombination_le (L : ℕ) [NeZero L]
    (a : ZMod L → ℂ) (C : ℝ) (ha : ∀ q, ‖a q‖  ≤  C) :
    ∀ x, ‖fejerGridCombination L a x‖  ≤  C := by
  intro x
  calc
    ‖∑ q : ZMod L, a q * (fejerGridWeight L q x : ℂ)‖
         ≤  ∑ q : ZMod L, ‖a q * (fejerGridWeight L q x : ℂ)‖ := norm_sum_le _ _
    _  ≤  ∑ q : ZMod L, C * fejerGridWeight L q x := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fejerGridWeight_nonneg L q x)]
      exact mul_le_mul_of_nonneg_right (ha q) (fejerGridWeight_nonneg L q x)
    _ = C := by rw [← mul_sum, sum_fejerGridWeight, mul_one]

noncomputable def fejerGridCombinationLinear (L : ℕ) [NeZero L] :
    (ZMod L → ℂ) →ₗ[ℂ] CircleFunction where
  toFun := fejerGridCombination L
  map_add' a b := by ext x; simp [fejerGridCombination, add_mul, sum_add_distrib]
  map_smul' c a := by ext x; simp [fejerGridCombination, mul_assoc, mul_sum]

theorem exists_normalized_fejer_annihilator (L : ℕ) [NeZero L]
    {κ : Type*} [Fintype κ] (hκ : Fintype.card κ < L)
    (Ψ : CircleFunction →ₗ[ℂ] (κ → ℂ)) :
    ∃ a : ZMod L → ℂ, ∃ p : ZMod L,
      a p = 1 ∧ (∀ q, ‖a q‖  ≤  1) ∧
      Ψ (fejerGridCombination L a) = 0 ∧
      (∀ x, ‖fejerGridCombination L a x‖  ≤  1) ∧
      fejerGridCombination L a (circleGrid L p) = 1 := by
  obtain ⟨a, ha, hΨ⟩ := exists_common_kernel_vector
    (ι := ZMod L) (κ := κ) (by simpa using hκ)
    (Ψ.comp (fejerGridCombinationLinear L))
  obtain ⟨p, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod L))
    (fun q => ‖a q‖) (Finset.univ_nonempty)
  have hap : a p ≠ 0 := by
    intro hzero
    apply ha
    ext q
    have hq := hp.2 q (mem_univ q)
    have hq0 : ‖a q‖  ≤  0 := by simpa [hzero] using hq
    exact norm_le_zero_iff.mp hq0
  let b : ZMod L → ℂ := fun q => (a p)⁻¹ * a q
  have hbn : ∀ q, ‖b q‖  ≤  1 := by
    intro q
    simp only [b, norm_mul, norm_inv]
    rw [inv_mul_eq_div, div_le_one (norm_pos_iff.mpr hap)]
    exact hp.2 q (mem_univ q)
  have hbp : b p = 1 := inv_mul_cancel₀ hap
  have hbΨ : Ψ (fejerGridCombination L b) = 0 := by
    have he : fejerGridCombination L b = (a p)⁻¹ • fejerGridCombination L a := by
      ext x
      simp [b, fejerGridCombination, mul_assoc, mul_sum]
    rw [he, map_smul]
    change (a p)⁻¹ • (Ψ.comp (fejerGridCombinationLinear L)) a = 0
    rw [hΨ, smul_zero]
  exact ⟨b, p, hbp, hbn, hbΨ, norm_fejerGridCombination_le L b 1 hbn,
    by simpa using hbp⟩

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev differencePairs (L : ℕ) (n : ℤ) :=
  {p : Fin L × Fin L // (p.1 : ℤ)-(p.2 : ℤ)=n}

private noncomputable def nonnegDifferenceEquiv (L q : ℕ) :
    Fin (L-q) ≃ differencePairs L (q : ℤ) where
  toFun i := ⟨(⟨q+i, by omega⟩, ⟨i, by omega⟩), by dsimp; omega⟩
  invFun p := ⟨p.1.2, by have := p.2; have := p.1.1.isLt; omega⟩
  left_inv i := by ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; have := p.2; dsimp at *; omega
    · rfl

private def differenceNegEquiv (L : ℕ) (n : ℤ) :
    differencePairs L n ≃ differencePairs L (-n) where
  toFun p := ⟨p.1.swap, by have := p.2; dsimp at *; omega⟩
  invFun p := ⟨p.1.swap, by have := p.2; dsimp at *; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_differencePairs (L : ℕ) (n : ℤ) :
    Fintype.card (differencePairs L n) = L-n.natAbs := by
  obtain ⟨q, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (Fintype.card_congr (nonnegDifferenceEquiv L q)).symm
  · rw [← Fintype.card_congr (differenceNegEquiv L (q : ℤ))]
    simpa using (Fintype.card_congr (nonnegDifferenceEquiv L q)).symm

noncomputable def fejerKernel (L : ℕ) : CircleFunction where
  toFun x := ((‖oneSidedDirichlet L x‖^2 / (L : ℝ) : ℝ) : ℂ)
  continuous_toFun := by fun_prop

private theorem fejerKernel_expansion (L : ℕ) (x : FourierCircle) :
    fejerKernel L x = (L : ℂ)⁻¹ *
      ∑ i : Fin L, ∑ j : Fin L, character ((i:ℤ)-(j:ℤ)) x := by
  change ((‖oneSidedDirichlet L x‖^2 / (L : ℝ) : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, normSq_dirichlet_expansion, div_eq_mul_inv]
  ring

theorem coefficient_fejerKernel (L : ℕ) (n : ℤ) :
    coefficient (fejerKernel L) n = ((L-n.natAbs : ℕ) : ℂ) / L := by
  classical
  unfold coefficient
  simp_rw [fejerKernel_expansion, mul_left_comm (character (-n) _),
    integral_const_mul, mul_sum, ← character_add]
  rw [integral_finsetSum]
  · have hInt (i j : Fin L) : Integrable
        (fun x : FourierCircle => character (-n+((i:ℤ)-(j:ℤ))) x) circleMeasure :=
      (character _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hInner (i : Fin L) := integral_finsetSum Finset.univ (fun j _ => hInt i j)
    simp_rw [hInner, character_integral]
    have he : (∑ i : Fin L, ∑ j : Fin L,
        if -n+((i:ℤ)-(j:ℤ))=0 then (1 : ℂ) else 0) =
        (Fintype.card (differencePairs L n) : ℂ) := by
      rw [← Fintype.sum_prod_type']
      have hp (p : Fin L × Fin L) :
          -n+((p.1:ℤ)-(p.2:ℤ))=0 ↔ (p.1:ℤ)-(p.2:ℤ)=n := by omega
      simp_rw [hp]
      simp only [Finset.sum_boole, differencePairs]
      rw [Fintype.card_subtype]
    rw [he, card_differencePairs, div_eq_mul_inv]
    ring
  · intro i hi
    exact (by fun_prop : Continuous fun x : FourierCircle =>
      ∑ j : Fin L, character (-n+((i:ℤ)-(j:ℤ))) x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem integral_norm_fejerKernel (L : ℕ) [NeZero L] :
    ∫ x, ‖fejerKernel L x‖ ∂circleMeasure = 1 := by
  have hnonneg (x : FourierCircle) :
      0  ≤  ‖oneSidedDirichlet L x‖^2/(L : ℝ) := by positivity
  have he (x : FourierCircle) :
      (‖fejerKernel L x‖ : ℂ) = fejerKernel L x := by
    change (‖((‖oneSidedDirichlet L x‖^2 / (L : ℝ) : ℝ) : ℂ)‖ : ℂ) = _
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hnonneg x)]
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  have hc := coefficient_fejerKernel L 0
  simpa [coefficient, NeZero.ne L] using hc

noncomputable def valleeKernel (L : ℕ) : CircleFunction :=
  (2 : ℂ) • fejerKernel (2*L) - fejerKernel L

theorem integral_norm_valleeKernel_le (L : ℕ) [NeZero L] :
    ∫ x, ‖valleeKernel L x‖ ∂circleMeasure  ≤  3 := by
  have : NeZero (2*L) := ⟨mul_ne_zero (by decide) (NeZero.ne L)⟩
  calc
    _  ≤  ∫ x, 2*‖fejerKernel (2*L) x‖+‖fejerKernel L x‖ ∂circleMeasure := by
      apply integral_mono
      · exact (valleeKernel L).continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (by fun_prop : Continuous fun x : FourierCircle =>
          2*‖fejerKernel (2*L) x‖+‖fejerKernel L x‖).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · intro x
        simpa [valleeKernel, norm_mul] using
          norm_sub_le ((2 : ℂ)*fejerKernel (2*L) x) (fejerKernel L x)
    _ = 3 := by
      rw [integral_add, integral_const_mul, integral_norm_fejerKernel,
        integral_norm_fejerKernel]
      · norm_num
      · exact ((fejerKernel (2*L)).continuous.norm.const_mul 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (fejerKernel L).continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

theorem coefficient_valleeKernel (L : ℕ) (n : ℤ) :
    coefficient (valleeKernel L) n =
      2*(((2*L-n.natAbs : ℕ) : ℂ)/(2*L))-
        (((L-n.natAbs : ℕ) : ℂ)/L) := by
  unfold coefficient valleeKernel
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    mul_sub, mul_left_comm (character (-n) _)]
  rw [integral_sub, integral_const_mul]
  · change 2*coefficient (fejerKernel (2*L)) n-coefficient (fejerKernel L) n = _
    simp [coefficient_fejerKernel]
  · exact (by fun_prop : Continuous fun x : FourierCircle =>
      2*(character (-n) x*fejerKernel (2*L) x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (by fun_prop : Continuous fun x : FourierCircle =>
      character (-n) x*fejerKernel L x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem coefficient_valleeKernel_low (L : ℕ) [NeZero L] (n : ℤ)
    (hn : n.natAbs  ≤  L) : coefficient (valleeKernel L) n = 1 := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [coefficient_valleeKernel, Nat.cast_sub (by omega), Nat.cast_sub hn]
  push_cast
  field_simp [hL]
  ring

theorem coefficient_valleeKernel_high (L : ℕ) (n : ℤ)
    (hn : 2*L  ≤  n.natAbs) : coefficient (valleeKernel L) n = 0 := by
  simp [coefficient_valleeKernel, Nat.sub_eq_zero_of_le hn,
    Nat.sub_eq_zero_of_le (show L  ≤  n.natAbs by omega)]

theorem convolution_character (K : CircleFunction) (n : ℤ) (x : FourierCircle) :
    circleConvolution K (character n) x = character n x * coefficient K n := by
  unfold circleConvolution coefficient
  simp_rw [character_sub]
  rw [show (fun y => K y*(character n x*character (-n) y)) =
      fun y => character n x*(character (-n) y*K y) by funext y; ring,
    integral_const_mul]

theorem vallee_low_character (L : ℕ) [NeZero L] (n : ℤ)
    (hn : n.natAbs  ≤  L) (x : FourierCircle) :
    circleConvolution (valleeKernel L) (character n) x = character n x := by
  simp [convolution_character, coefficient_valleeKernel_low L n hn]

theorem vallee_high_character (L : ℕ) (n : ℤ)
    (hn : 2*L  ≤  n.natAbs) (x : FourierCircle) :
    circleConvolution (valleeKernel L) (character n) x = 0 := by
  simp [convolution_character, coefficient_valleeKernel_high L n hn]

theorem vallee_operator_bound (L : ℕ) [NeZero L] (f : CircleFunction)
    (x : FourierCircle) : ‖circleConvolution (valleeKernel L) f x‖  ≤  3*‖f‖ := by
  exact (norm_convolution_le _ _ ‖f‖ (fun y => f.norm_coe_le_norm y) x).trans
    (mul_le_mul_of_nonneg_right (integral_norm_valleeKernel_le L) (norm_nonneg _))

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset Submodule
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def spectrumSpace (s : Set ℤ) : Submodule ℂ CircleFunction :=
  Submodule.span ℂ (character '' s)

noncomputable def bandSpace (k : ℕ) : Submodule ℂ CircleFunction :=
  spectrumSpace (Set.Icc (-(k:ℤ)) k)

theorem character_mem_spectrum {s : Set ℤ} {j : ℤ} (hj : j∈s) :
    character j∈spectrumSpace s := subset_span ⟨j,hj,rfl⟩

theorem spectrum_mono {s t : Set ℤ} (hst : s ⊆ t) : spectrumSpace s ≤ spectrumSpace t :=
  span_mono (image_mono hst)

theorem spectrum_mul {s t u : Set ℤ} (hsum : ∀j∈s,∀k∈t,j+k∈u)
    {f g : CircleFunction} (hf : f∈spectrumSpace s) (hg : g∈spectrumSpace t) :
    f*g∈spectrumSpace u := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j,hj,rfl⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨k,hk,rfl⟩
      have he : character j*character k=character (j+k) := by
        ext x; exact (character_add j k x).symm
      rw [he]
      exact character_mem_spectrum (hsum j hj k hk)
    | zero => simp
    | add f g hf hg ihf ihg =>
      simpa [mul_add] using (spectrumSpace u).add_mem ihf ihg
    | smul c f hf ih =>
      simpa [mul_smul_comm] using (spectrumSpace u).smul_mem c ih
  | zero => simp
  | add f g hf hg ihf ihg =>
    simpa [add_mul] using (spectrumSpace u).add_mem ihf ihg
  | smul c f hf ih =>
    simpa [smul_mul_assoc] using (spectrumSpace u).smul_mem c ih

theorem band_mul {k l : ℕ} {f g : CircleFunction}
    (hf : f∈bandSpace k) (hg : g∈bandSpace l) : f*g∈bandSpace (k+l) := by
  apply spectrum_mul (s := Set.Icc (-(k:ℤ)) k) (t := Set.Icc (-(l:ℤ)) l) _ hf hg
  intro j hj n hn
  simp only [Set.mem_Icc] at *
  constructor <;> omega

noncomputable def translateCircle (v : FourierCircle) (f : CircleFunction) : CircleFunction where
  toFun x := f (x+v)
  continuous_toFun := by fun_prop

noncomputable def reflectCircle (v : FourierCircle) (f : CircleFunction) : CircleFunction where
  toFun x := f (v-x)
  continuous_toFun := by fun_prop

theorem translate_character (v : FourierCircle) (j : ℤ) :
    translateCircle v (character j) = character j v • character j := by
  ext x
  simp [translateCircle,character_translate,mul_comm]

theorem reflect_character (v : FourierCircle) (j : ℤ) :
    reflectCircle v (character j) = character j v • character (-j) := by
  ext x
  simp [reflectCircle,character_sub]

theorem translate_spectrum (v : FourierCircle) {s : Set ℤ} {f : CircleFunction}
    (hf : f∈spectrumSpace s) : translateCircle v f∈spectrumSpace s := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j,hj,rfl⟩
    rw [translate_character]
    exact (spectrumSpace s).smul_mem _ (character_mem_spectrum hj)
  | zero =>
    change (0 : CircleFunction) ∈ spectrumSpace s
    exact (spectrumSpace s).zero_mem
  | add f g hf hg ihf ihg =>
    have he : translateCircle v (f+g)=translateCircle v f+translateCircle v g := by ext; rfl
    rw [he]; exact (spectrumSpace s).add_mem ihf ihg
  | smul c f hf ih =>
    have he : translateCircle v (c•f)=c•translateCircle v f := by ext; rfl
    rw [he]; exact (spectrumSpace s).smul_mem _ ih

theorem reflect_band (v : FourierCircle) {k : ℕ} {f : CircleFunction}
    (hf : f∈bandSpace k) : reflectCircle v f∈bandSpace k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j,hj,rfl⟩
    rw [reflect_character]
    apply (bandSpace k).smul_mem
    exact character_mem_spectrum (by simp only [Set.mem_Icc] at *; constructor <;> omega)
  | zero =>
    change (0 : CircleFunction) ∈ bandSpace k
    exact (bandSpace k).zero_mem
  | add f g hf hg ihf ihg =>
    have he : reflectCircle v (f+g)=reflectCircle v f+reflectCircle v g := by ext; rfl
    rw [he]; exact (bandSpace k).add_mem ihf ihg
  | smul c f hf ih =>
    have he : reflectCircle v (c•f)=c•reflectCircle v f := by ext; rfl
    rw [he]; exact (bandSpace k).smul_mem _ ih

theorem convolution_add_right (K f g : CircleFunction) (x : FourierCircle) :
    circleConvolution K (f+g) x =circleConvolution K f x+circleConvolution K g x := by
  unfold circleConvolution
  simp only [ContinuousMap.add_apply,mul_add]
  rw [integral_add]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact HasCompactSupport.of_compactSpace _

theorem convolution_smul_right (K f : CircleFunction) (c : ℂ)
    (x : FourierCircle) : circleConvolution K (c•f) x=c*circleConvolution K f x := by
  unfold circleConvolution
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (K _),integral_const_mul]

theorem convolution_sub_right (K f g : CircleFunction) (x : FourierCircle) :
    circleConvolution K (f-g) x =circleConvolution K f x-circleConvolution K g x := by
  unfold circleConvolution
  simp only [ContinuousMap.sub_apply,mul_sub]
  rw [integral_sub]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact HasCompactSupport.of_compactSpace _

theorem vallee_fixes_band (L : ℕ) [NeZero L] {f : CircleFunction}
    (hf : f∈bandSpace L) : ∀x,circleConvolution (valleeKernel L) f x=f x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j,hj,rfl⟩
    intro x
    exact vallee_low_character L j (by
      have : |j| ≤ (L:ℤ) := abs_le.mpr hj
      exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using this)) x
  | zero => simp [circleConvolution]
  | add f g hf hg ihf ihg =>
    intro x
    rw [convolution_add_right,ihf,ihg,ContinuousMap.add_apply]
  | smul c f hf ih =>
    intro x
    rw [convolution_smul_right,ih]
    rfl

theorem vallee_kills_high (L : ℕ) {f : CircleFunction}
    (hf : f∈spectrumSpace {j : ℤ | 2*L ≤ j.natAbs}) :
    ∀x,circleConvolution (valleeKernel L) f x=0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j,hj,rfl⟩
    exact vallee_high_character L j hj
  | zero => simp [circleConvolution]
  | add f g hf hg ihf ihg =>
    intro x
    rw [convolution_add_right,ihf,ihg,add_zero]
  | smul c f hf ih =>
    intro x
    rw [convolution_smul_right,ih,mul_zero]

theorem band_expansion {k : ℕ} {f : CircleFunction} (hf : f∈bandSpace k) :
    ∃c : ℤ→ℂ,f=finiteFourier (Finset.Icc (-(k:ℤ)) k) c := by
  have hs : (Set.Icc (-(k:ℤ)) k)=(Finset.Icc (-(k:ℤ)) k : Set ℤ) := by ext; simp
  rw [bandSpace,spectrumSpace,hs,Submodule.mem_span_image_finset_iff_exists_fun'] at hf
  obtain ⟨c,hc⟩ := hf
  exact ⟨c,hc.symm⟩

theorem fejerGridWeight_band (L : ℕ) [NeZero L] (q : ZMod L) :
    (⟨fun x => (fejerGridWeight L q x : ℂ),by fun_prop⟩ : CircleFunction)
      ∈bandSpace (L-1) := by
  have he : (⟨fun x => (fejerGridWeight L q x : ℂ),by fun_prop⟩ : CircleFunction) =
      (1/(L:ℂ)^2) •
        ∑i:Fin L,∑j:Fin L,translateCircle (-circleGrid L q)
          (character ((i:ℤ)-(j:ℤ))) := by
    ext x
    simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
    change ((‖oneSidedDirichlet L (x-circleGrid L q)‖^2 / (L : ℝ)^2 : ℝ) : ℂ) =
      (1/(L:ℂ)^2) * ∑ i : Fin L, ∑ j : Fin L,
        character ((i:ℤ)-(j:ℤ)) (x + -circleGrid L q)
    simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
      normSq_dirichlet_expansion,sub_eq_add_neg]
    ring
  rw [he]
  apply (bandSpace (L-1)).smul_mem
  apply (bandSpace (L-1)).sum_mem
  intro i hi
  apply (bandSpace (L-1)).sum_mem
  intro j hj
  apply translate_spectrum
  apply character_mem_spectrum
  have hi := i.isLt
  have hj := j.isLt
  simp only [Set.mem_Icc]
  constructor <;> omega

theorem fejerGridCombination_band (L : ℕ) [NeZero L] (a : ZMod L→ℂ) :
    fejerGridCombination L a∈bandSpace (L-1) := by
  have he : fejerGridCombination L a =
      ∑q:ZMod L,a q•(⟨fun x => (fejerGridWeight L q x:ℂ),by fun_prop⟩ : CircleFunction) := by
    ext x; simp [fejerGridCombination]
  rw [he]
  exact (bandSpace (L-1)).sum_mem fun q hq =>
    (bandSpace (L-1)).smul_mem _ (fejerGridWeight_band L q)

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators Real
open Finset Set
namespace Erdos1152.V5

private theorem abel_finite (z w : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), w j*z j =
      w n*(∑ j ∈ range (n+1), z j) +
      ∑ j ∈ range n, (w j-w (j+1))*(∑ k ∈ range (j+1), z k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rw [sum_range_succ (f := fun j =>
      (w j-w (j+1))*(∑ k ∈ range (j+1), z k)) (n := n)]
    rw [sum_range_succ (f := z) (n := n+1)]
    ring

theorem abs_weighted_sum_le (z w : ℕ → ℝ) (n : ℕ) (C : ℝ)
    (hC : 0  ≤  C) (hw : ∀j ≤ n, 0 ≤ w j)
    (hmono : ∀j < n, w (j+1) ≤ w j)
    (hpartial : ∀j ≤ n, |∑k∈range (j+1),z k| ≤ C) :
    |∑j∈range (n+1),w j*z j| ≤ C*w 0 := by
  rw [abel_finite]
  calc
    _  ≤  |w n*(∑j∈range (n+1),z j)|+
        |∑j∈range n,(w j-w (j+1))*(∑k∈range (j+1),z k)| := abs_add_le _ _
    _  ≤  w n*C+∑j∈range n,(w j-w (j+1))*C := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hw n le_rfl)]
        exact mul_le_mul_of_nonneg_left (hpartial n le_rfl) (hw n le_rfl)
      · apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j hj
        have hjn := mem_range.mp hj
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmono j hjn))]
        exact mul_le_mul_of_nonneg_left (hpartial j (by omega))
          (sub_nonneg.mpr (hmono j hjn))
    _ = C*w 0 := by
      rw [← sum_mul, sum_range_sub']
      ring

private theorem sine_step (v t : ℝ) :
    Real.cos (v-t/2)-Real.cos (v+t/2)=2*Real.sin (t/2)*Real.sin v := by
  rw [Real.cos_sub_cos]
  have h1 : (v-t/2+(v+t/2))/2=v := by ring
  have h2 : (v-t/2-(v+t/2))/2=-(t/2) := by ring
  rw [h1,h2,Real.sin_neg]
  ring

theorem partial_sine_identity (a n : ℕ) (t : ℝ) :
    2*Real.sin (t/2)*(∑j∈range n,Real.sin (((a+j : ℕ):ℝ)*t)) =
      Real.cos (((a:ℝ)-1/2)*t)-Real.cos (((a+n:ℕ):ℝ)*t-t/2) := by
  induction n with
  | zero => simp; congr 1 <;> ring
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    have hs := sine_step (((a+n:ℕ):ℝ)*t) t
    rw [← hs]
    push_cast
    ring_nf

private theorem partial_sine_bound (a n : ℕ) {t : ℝ}
    (ht : 0 < t) (htπ : t ≤ Real.pi) :
    |∑j∈range n,Real.sin (((a+j:ℕ):ℝ)*t)| ≤ Real.pi/t := by
  have hs : t/Real.pi ≤ Real.sin (t/2) := by
    have hh := Real.mul_le_sin (by linarith : 0 ≤ t/2) (by linarith : t/2 ≤ Real.pi/2)
    convert hh using 1 <;> field_simp <;> ring
  have hpos : 0 < Real.sin (t/2) := lt_of_lt_of_le (div_pos ht Real.pi_pos) hs
  have hid := congrArg abs (partial_sine_identity a n t)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)),
    abs_of_pos hpos] at hid
  have hb : |Real.cos (((a:ℝ)-1/2)*t)-Real.cos (((a+n:ℕ):ℝ)*t-t/2)| ≤ 2 := by
    apply (abs_sub _ _).trans
    have h₁ := Real.abs_cos_le_one (((a:ℝ)-1/2)*t)
    have h₂ := Real.abs_cos_le_one (((a+n:ℕ):ℝ)*t-t/2)
    linarith
  have hn : |∑j∈range n,Real.sin (((a+j:ℕ):ℝ)*t)| ≤ 1/Real.sin (t/2) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [hb]
  apply hn.trans
  rw [div_le_div_iff₀ hpos ht]
  have := (div_le_iff₀ Real.pi_pos).mp hs
  nlinarith

private theorem weighted_sine_tail (a n : ℕ) (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) (htπ : t ≤ Real.pi) :
    |∑j∈range n,Real.sin (((a+j:ℕ):ℝ)*t)/(a+j:ℕ)| ≤ 
      Real.pi/(t*a) := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    have h := abs_weighted_sum_le
      (fun j => Real.sin (((a+j:ℕ):ℝ)*t))
      (fun j => (1:ℝ)/(a+j:ℕ)) n (Real.pi/t) (by positivity)
      (fun j hj => by positivity)
      (fun j hj => by
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < a+j by omega)
        · exact_mod_cast Nat.le_succ (a+j))
      (fun j hj => partial_sine_bound a (j+1) ht htπ)
    simpa [div_eq_mul_inv, mul_assoc,mul_comm,mul_left_comm] using h

noncomputable def harmonicSine (n : ℕ) (t : ℝ) : ℝ :=
  ∑j∈range n,Real.sin (((j+1:ℕ):ℝ)*t)/(j+1:ℕ)

theorem harmonicSine_split (M d : ℕ) (t : ℝ) : harmonicSine (M+d) t = harmonicSine M t+
    ∑j∈range d,Real.sin (((M+1+j:ℕ):ℝ)*t)/(M+1+j:ℕ) := by
  unfold harmonicSine
  rw [Finset.sum_range_add]
  have h : ∀ j : ℕ, M+j+1 = M+1+j := by intro j; omega
  simp only [h]

set_option maxHeartbeats 1600000 in

theorem harmonicSine_bound_nonneg (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi) : |harmonicSine n t| ≤ 1+Real.pi := by
  by_cases hz : t=0
  · simp [harmonicSine,hz]; positivity
  have ht0 : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
  let M : ℕ := ⌊t⁻¹⌋₊
  have hM : (M:ℝ) ≤ t⁻¹ := Nat.floor_le (by positivity)
  have hM' : t⁻¹ < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hMt : (M:ℝ)*t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hM ht
    simpa [inv_mul_cancel₀ hz] using this
  have hMt' : 1 ≤ ((M:ℝ)+1)*t := by
    have := mul_lt_mul_of_pos_right hM' ht0
    have : 1 < ((M:ℝ)+1)*t := by simpa [inv_mul_cancel₀ hz] using this
    exact this.le
  have hsmall (k : ℕ) (hk : k ≤ M) : |harmonicSine k t| ≤ 1 := by
    calc
      _  ≤  ∑j∈range k,|Real.sin (((j+1:ℕ):ℝ)*t)/(j+1:ℕ)| :=
        abs_sum_le_sum_abs _ _
      _  ≤  ∑j∈range k,t := by
        apply sum_le_sum
        intro j hj
        rw [abs_div,abs_of_pos (by positivity : 0 < ((j+1:ℕ):ℝ)),
          div_le_iff₀ (by positivity)]
        calc
          |Real.sin (((j+1:ℕ):ℝ)*t)| ≤ |((j+1:ℕ):ℝ)*t| := Real.abs_sin_le_abs
          _ = t*((j+1:ℕ):ℝ) := by rw [abs_of_nonneg (by positivity)]; ring
      _  ≤  1 := by
        simp only [sum_const,card_range,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht).trans hMt
  by_cases hn : n ≤ M
  · exact (hsmall n hn).trans (by linarith [Real.pi_pos])
  · have hsplit : harmonicSine n t = harmonicSine M t+
        ∑j∈range (n-M),Real.sin (((M+1+j:ℕ):ℝ)*t)/(M+1+j:ℕ) := by
      have key2 := harmonicSine_split M (n-M) t
      rwa [Nat.add_sub_of_le (le_of_not_ge hn)] at key2
    rw [hsplit]
    have htail := weighted_sine_tail (M+1) (n-M) (by omega) ht0 htπ
    have htail' : Real.pi/(t*((M+1:ℕ):ℝ)) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hMt' Real.pi_pos.le
      push_cast
      nlinarith [hm]
    exact (abs_add_le _ _).trans (add_le_add (hsmall M le_rfl) (htail.trans htail'))

theorem harmonicSine_bound (n : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) :
    |harmonicSine n t| ≤ 1+Real.pi := by
  by_cases ht0 : 0 ≤ t
  · exact harmonicSine_bound_nonneg n ht0 ((le_abs_self t).trans ht)
  · have he : harmonicSine n (-t) = -harmonicSine n t := by
      simp [harmonicSine, mul_neg, Real.sin_neg, neg_div, sum_neg_distrib]
    have h := harmonicSine_bound_nonneg n (by linarith : 0 ≤ -t)
      (by rwa [abs_of_neg (lt_of_not_ge ht0)] at ht)
    simpa [he] using h

noncomputable def privalovLow (A : ℕ) (t : ℝ) : ℝ :=
  ∑j∈range A,Real.cos (((A-1-j:ℕ):ℝ)*t)/(j+1:ℕ)

noncomputable def privalovHigh (A : ℕ) (t : ℝ) : ℝ :=
  ∑j∈range A,Real.cos (((A+1+j:ℕ):ℝ)*t)/(j+1:ℕ)

theorem privalov_split_identity (A : ℕ) (t : ℝ) :
    privalovLow A t-privalovHigh A t =
      2*Real.sin ((A:ℝ)*t)*harmonicSine A t := by
  unfold privalovLow privalovHigh harmonicSine
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjA := mem_range.mp hj
  rw [←sub_div,Real.cos_sub_cos]
  have h1 : ((((A-1-j:ℕ):ℝ)*t+((A+1+j:ℕ):ℝ)*t)/2)=(A:ℝ)*t := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 : ((((A-1-j:ℕ):ℝ)*t-((A+1+j:ℕ):ℝ)*t)/2)=-((j+1:ℕ):ℝ)*t := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  rw [h1,h2]
  simp only [neg_mul,Real.sin_neg]
  ring

theorem privalov_split_bound (A : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) :
    |privalovLow A t-privalovHigh A t| ≤ 2*(1+Real.pi) := by
  rw [privalov_split_identity,abs_mul,abs_mul]
  calc
    |(2:ℝ)| * |Real.sin ((A:ℝ)*t)| * |harmonicSine A t|
         ≤  2*1*(1+Real.pi) := by
          gcongr
          · norm_num
          · exact Real.abs_sin_le_one _
          · exact harmonicSine_bound A ht
    _ = 2*(1+Real.pi) := by ring

@[simp] theorem privalovLow_zero (A : ℕ) :
    privalovLow A 0 = ∑j∈range A,(1:ℝ)/(j+1:ℕ) := by
  simp [privalovLow]

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset Submodule
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def cosineCharacter (n : ℤ) : CircleFunction :=
  (2:ℂ)⁻¹ • (character n+character (-n))

theorem character_coe (n : ℤ) (t : ℝ) :
    character n (t : FourierCircle)=Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) := by
  simp only [character,fourier_coe_apply]
  congr 1
  push_cast
  field_simp

@[simp] theorem cosineCharacter_coe (n : ℤ) (t : ℝ) :
    cosineCharacter n (t:FourierCircle)=(Real.cos ((n:ℝ)*t):ℂ) := by
  simp only [cosineCharacter,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,character_coe]
  rw [show ((-n : ℤ) : ℝ) * t = -((n : ℝ) * t) by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

noncomputable def probeLow (A d : ℕ) : CircleFunction :=
  ∑j∈range A,((j+1:ℕ):ℂ)⁻¹ • cosineCharacter ((d:ℤ)*(A-1-j:ℕ))

noncomputable def probeHigh (A d : ℕ) : CircleFunction :=
  ∑j∈range A,((j+1:ℕ):ℂ)⁻¹ • cosineCharacter ((d:ℤ)*(A+1+j:ℕ))

noncomputable def probeNormalization : ℝ := 2*(1+Real.pi)
noncomputable def boundedProbe (A d : ℕ) : CircleFunction :=
  (probeNormalization:ℂ)⁻¹ • (probeLow A d-probeHigh A d)

noncomputable def harmonicHeight (A : ℕ) : ℝ := ∑j∈range A,(1:ℝ)/(j+1:ℕ)

theorem probeNormalization_pos : 0 < probeNormalization := by
  unfold probeNormalization; positivity

@[simp] theorem probeLow_zero (A d : ℕ) : probeLow A d 0=(harmonicHeight A:ℂ) := by
  simp [probeLow,cosineCharacter,harmonicHeight,div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem harmonicHeight_nonneg (A : ℕ) : 0 ≤ harmonicHeight A := by
  unfold harmonicHeight
  exact sum_nonneg fun _ _ => by positivity

private theorem character_mul_argument (d : ℕ) (n : ℤ) (x : FourierCircle) :
    character ((d:ℤ)*n) x=character n (d•x) := by
  simp only [character,fourier_apply]
  congr 1
  rw [←natCast_zsmul,smul_smul]
  congr 1
  ring

private theorem cosine_mul_argument (d : ℕ) (n : ℤ) (x : FourierCircle) :
    cosineCharacter ((d:ℤ)*n) x=cosineCharacter n (d•x) := by
  simp only [cosineCharacter,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
  rw [character_mul_argument,show -((d:ℤ)*n)=(d:ℤ)*(-n) by ring,
    character_mul_argument]

theorem boundedProbe_norm (A d : ℕ) (x : FourierCircle) :
    ‖boundedProbe A d x‖ ≤ 1 := by
  let t := AddCircle.equivIco (2*Real.pi) (-Real.pi) (d•x)
  have ht : |(t:ℝ)| ≤ Real.pi := by
    have ht₁ := t.2.1
    have ht₂ := t.2.2
    rw [abs_le]
    constructor <;> linarith
  have htx : ((t:ℝ):FourierCircle)=d•x :=
    (AddCircle.equivIco (2*Real.pi) (-Real.pi)).symm_apply_apply _
  have hlo : probeLow A d x=(privalovLow A t:ℂ) := by
    simp only [probeLow,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [cosine_mul_argument,←htx,cosineCharacter_coe]
    simp [privalovLow,div_eq_mul_inv,mul_comm]
  have hhi : probeHigh A d x=(privalovHigh A t:ℂ) := by
    simp only [probeHigh,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [cosine_mul_argument,←htx,cosineCharacter_coe]
    simp [privalovHigh,div_eq_mul_inv,mul_comm]
  simp only [boundedProbe,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    smul_eq_mul,hlo,hhi,←Complex.ofReal_sub,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_pos probeNormalization_pos,inv_mul_eq_div,
    div_le_one probeNormalization_pos]
  exact privalov_split_bound A ht

noncomputable def privalovModes (A : ℕ) : Finset ℤ :=
  ((Finset.Icc (-(2*A:ℕ):ℤ) (2*A:ℕ)).erase (-(A:ℤ))).erase (A:ℤ)

theorem mem_privalovModes (A : ℕ) (n : ℤ) :
    n∈privalovModes A ↔ -(2*A:ℕ) ≤ n ∧ n ≤ (2*A:ℕ) ∧ n≠-(A:ℤ) ∧ n≠(A:ℤ) := by
  simp only [privalovModes,mem_erase,Finset.mem_Icc]
  tauto

theorem card_privalovModes (A : ℕ) (hA : 0 < A) :
    (privalovModes A).card=4*A-1 := by
  unfold privalovModes
  rw [card_erase_of_mem,card_erase_of_mem]
  · simp only [Int.card_Icc]
    omega
  · simp only [Finset.mem_Icc]; constructor <;> omega
  · simp only [mem_erase,Finset.mem_Icc]
    constructor
    · omega
    · constructor <;> omega

private theorem low_modes (A j : ℕ) (hj : j < A) :
    ((A-1-j:ℕ):ℤ)∈privalovModes A ∧ -((A-1-j:ℕ):ℤ)∈privalovModes A := by
  constructor <;> rw [mem_privalovModes] <;> constructor <;> omega

private theorem high_modes (A j : ℕ) (hj : j < A) :
    ((A+1+j:ℕ):ℤ)∈privalovModes A ∧ -((A+1+j:ℕ):ℤ)∈privalovModes A := by
  constructor <;> rw [mem_privalovModes] <;> constructor <;> omega

noncomputable def modulationConstraints (A d m : ℕ)
    (ψ : Fin m → CircleFunction →ₗ[ℂ] ℂ) :
    CircleFunction →ₗ[ℂ] ((↥(privalovModes A)) × Fin m → ℂ) where
  toFun f q := ψ q.2 (character ((d:ℤ)*q.1) * f)
  map_add' f g := by ext q; simp [mul_add]
  map_smul' c f := by ext q; simp [mul_smul_comm]

theorem exists_privalov_grid (A d m : ℕ) (hA : 0 < A) (hm : 0 < m)
    (ψ : Fin m → CircleFunction →ₗ[ℂ] ℂ) :
    ∃ Q : CircleFunction, ∃ t₀ : FourierCircle,
      Q∈bandSpace (4*m*A-1) ∧ Q t₀=1 ∧ (∀x,‖Q x‖ ≤ 1) ∧
      ∀q∈privalovModes A,∀j,ψ j (character ((d:ℤ)*q)*Q)=0 := by
  let L := 4*m*A
  haveI : NeZero L := ⟨by dsimp [L]; positivity⟩
  have hc : Fintype.card (↥(privalovModes A) × Fin m) < L := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,card_privalovModes A hA]
    dsimp [L]
    have hh : (4*A-1)*m < 4*A*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
    nlinarith
  obtain ⟨a,p,hap,han,hΨ,hQn,hQp⟩ := exists_normalized_fejer_annihilator
    L hc (modulationConstraints A d m ψ)
  refine ⟨fejerGridCombination L a,circleGrid L p,fejerGridCombination_band L a,
    hQp,hQn,?_⟩
  intro q hq j
  exact congrFun hΨ (⟨q,hq⟩,j)

private theorem shifted_modulation (v : FourierCircle) (n : ℤ) (Q : CircleFunction) :
    translateCircle v (character n)*Q=character n v • (character n*Q) := by
  rw [translate_character,smul_mul_assoc]

private theorem shifted_cosine (v : FourierCircle) (n : ℤ) (Q : CircleFunction) :
    translateCircle v (cosineCharacter n)*Q =
      (2:ℂ)⁻¹ • (character n v • (character n*Q)+
        character (-n) v • (character (-n)*Q)) := by
  ext x
  simp [translateCircle,cosineCharacter,character_translate]
  ring

theorem privalov_probe_constraints (A d m : ℕ)
    (ψ : Fin m → CircleFunction →ₗ[ℂ] ℂ) (Q : CircleFunction)
    (hQ : ∀q∈privalovModes A,∀j,ψ j (character ((d:ℤ)*q)*Q)=0)
    (v : FourierCircle) (j : Fin m) :
    ψ j (translateCircle v (boundedProbe A d)*Q)=0 := by
  have hp (freq : ℕ→ℕ) (hf : ∀i < A,
      (freq i:ℤ)∈privalovModes A ∧ -(freq i:ℤ)∈privalovModes A) :
      ψ j (translateCircle v (∑i∈range A,((i+1:ℕ):ℂ)⁻¹ •
        cosineCharacter ((d:ℤ)*(freq i:ℤ)))*Q)=0 := by
    have he : translateCircle v (∑i∈range A,((i+1:ℕ):ℂ)⁻¹ •
        cosineCharacter ((d:ℤ)*(freq i:ℤ)))*Q =
        ∑i∈range A,((i+1:ℕ):ℂ)⁻¹ •
          (translateCircle v (cosineCharacter ((d:ℤ)*(freq i:ℤ)))*Q) := by
      ext x; simp [translateCircle,sum_mul,mul_assoc]
    rw [he,map_sum]
    apply sum_eq_zero
    intro i hi
    rw [map_smul,shifted_cosine,map_smul,map_add,map_smul,map_smul]
    have h1 := hQ _ (hf i (mem_range.mp hi)).1 j
    have h2 := hQ _ (hf i (mem_range.mp hi)).2 j
    rw [h1,show -((d:ℤ)*(freq i:ℤ))=(d:ℤ)*(-(freq i:ℤ)) by ring,h2]
    simp
  have hl := hp (fun i => A-1-i) (fun i hi => low_modes A i hi)
  have hh := hp (fun i => A+1+i) (fun i hi => high_modes A i hi)
  change ψ j (translateCircle v (probeLow A d)*Q)=0 at hl
  change ψ j (translateCircle v (probeHigh A d)*Q)=0 at hh
  have he : translateCircle v (boundedProbe A d)*Q =
      (probeNormalization:ℂ)⁻¹ •
        (translateCircle v (probeLow A d)*Q-translateCircle v (probeHigh A d)*Q) := by
    ext x
    simp [translateCircle,boundedProbe]
    ring
  rw [he,map_smul,map_sub,hl,hh,sub_self,smul_zero]

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset Submodule
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def operatorOrbit (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (Q : CircleFunction) (t₀ : FourierCircle) (n : ℤ) : CircleFunction :=
  translateCircle (-t₀) (character n) * reflectCircle t₀ (U (character n*Q))

theorem operatorOrbit_apply (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (Q : CircleFunction) (t₀ τ : FourierCircle) (n : ℤ) :
    operatorOrbit U Q t₀ n τ =
      U (translateCircle (τ-t₀) (character n)*Q) (t₀-τ) := by
  rw [translate_character,smul_mul_assoc,map_smul U]
  change character n (τ + -t₀) * U (character n*Q) (t₀-τ) =
    character n (τ-t₀) * U (character n*Q) (t₀-τ)
  simp only [sub_eq_add_neg]

theorem operatorOrbit_low (U : CircleFunction→ₗ[ℂ]CircleFunction) (k l : ℕ)
    (hfix : ∀f∈bandSpace k,U f=f) (Q : CircleFunction) (hQ : Q∈bandSpace l)
    (t₀ : FourierCircle) (n : ℤ) (hn : n.natAbs+l ≤ k) :
    operatorOrbit U Q t₀ n=reflectCircle t₀ Q := by
  have hchar : character n∈bandSpace n.natAbs := by
    apply character_mem_spectrum
    change -(n.natAbs:ℤ) ≤ n ∧ n ≤ (n.natAbs:ℤ)
    simpa using abs_le.mp (le_refl |n|)
  have hprod : character n*Q∈bandSpace k := by
    apply spectrum_mono (s := Set.Icc (-(n.natAbs+l:ℕ):ℤ) (n.natAbs+l:ℕ))
      (t := Set.Icc (-(k:ℤ)) k) _ (band_mul hchar hQ)
    intro j hj
    simp only [Set.mem_Icc] at *
    constructor <;> omega
  unfold operatorOrbit
  rw [hfix _ hprod]
  ext τ
  change character n (τ + -t₀) * (character n (t₀-τ) * Q (t₀-τ)) = Q (t₀-τ)
  rw [←mul_assoc,←character_translate]
  simp [sub_eq_add_neg,add_assoc]

theorem operatorOrbit_high (U : CircleFunction→ₗ[ℂ]CircleFunction) (k L : ℕ)
    (hrange : ∀f,U f∈bandSpace k) (Q : CircleFunction)
    (t₀ : FourierCircle) (n : ℤ) (hn : k+2*L ≤ n.natAbs) :
    operatorOrbit U Q t₀ n∈spectrumSpace {j:ℤ|2*L ≤ j.natAbs} := by
  unfold operatorOrbit
  apply spectrum_mul (s := {n}) (t := Set.Icc (-(k:ℤ)) k)
  · intro i hi j hj
    have hin : i=n := mem_singleton_iff.mp hi
    subst i
    have hjb : j.natAbs ≤ k := by
      exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using abs_le.mpr hj)
    have htri : n.natAbs ≤ (n+j).natAbs+j.natAbs := by
      have hh := Int.natAbs_add_le (n+j) (-j)
      simpa using hh
    change 2*L ≤ (n+j).natAbs
    omega
  · exact translate_spectrum _ (character_mem_spectrum (mem_singleton n))
  · exact reflect_band t₀ (hrange _)

noncomputable def orbitBlock (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (Q : CircleFunction) (t₀ : FourierCircle) (A d : ℕ) (freq : ℕ→ℕ) : CircleFunction :=
  ∑j∈range A,((j+1:ℕ):ℂ)⁻¹ •
    ((2:ℂ)⁻¹ • (operatorOrbit U Q t₀ ((d:ℤ)*(freq j:ℤ))+
      operatorOrbit U Q t₀ (-((d:ℤ)*(freq j:ℤ)))))

noncomputable def boundedProbeOrbit (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (Q : CircleFunction) (t₀ : FourierCircle) (A d : ℕ) : CircleFunction :=
  (probeNormalization:ℂ)⁻¹ •
    (orbitBlock U Q t₀ A d (fun j => A-1-j)-
      orbitBlock U Q t₀ A d (fun j => A+1+j))

theorem orbitBlock_apply (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (Q : CircleFunction) (t₀ τ : FourierCircle) (A d : ℕ) (freq : ℕ→ℕ) :
    orbitBlock U Q t₀ A d freq τ =
      U (translateCircle (τ-t₀) (∑j∈range A,
        ((j+1:ℕ):ℂ)⁻¹ • cosineCharacter ((d:ℤ)*(freq j:ℤ)))*Q) (t₀-τ) := by
  have he : translateCircle (τ-t₀) (∑j∈range A,
      ((j+1:ℕ):ℂ)⁻¹ • cosineCharacter ((d:ℤ)*(freq j:ℤ)))*Q =
      ∑j∈range A,((j+1:ℕ):ℂ)⁻¹ •
        ((2:ℂ)⁻¹ •
          (translateCircle (τ-t₀) (character ((d:ℤ)*(freq j:ℤ)))*Q+
           translateCircle (τ-t₀) (character (-((d:ℤ)*(freq j:ℤ))))*Q)) := by
    ext x
    simp [translateCircle,cosineCharacter,sum_mul,mul_add,add_mul,mul_assoc]
  rw [he,map_sum]
  simp only [orbitBlock,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.add_apply,map_smul,map_add,smul_eq_mul,operatorOrbit_apply]

theorem boundedProbeOrbit_apply (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (Q : CircleFunction) (t₀ τ : FourierCircle) (A d : ℕ) :
    boundedProbeOrbit U Q t₀ A d τ =
      U (translateCircle (τ-t₀) (boundedProbe A d)*Q) (t₀-τ) := by
  have he : translateCircle (τ-t₀) (boundedProbe A d)*Q =
      (probeNormalization:ℂ)⁻¹ •
        (translateCircle (τ-t₀) (probeLow A d)*Q-
         translateCircle (τ-t₀) (probeHigh A d)*Q) := by
    ext x; simp [translateCircle,boundedProbe]; ring
  rw [he,map_smul U,map_sub U]
  simp only [boundedProbeOrbit,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    smul_eq_mul,orbitBlock_apply,probeLow,probeHigh]

private theorem orbitBlock_low (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (A d L k : ℕ) (hfix : ∀f∈bandSpace k,U f=f)
    (Q : CircleFunction) (hQ : Q∈bandSpace (L-1)) (t₀ : FourierCircle)
    (hbudget : (A-1)*d+(L-1) ≤ k) :
    orbitBlock U Q t₀ A d (fun j => A-1-j)=
      (harmonicHeight A:ℂ) • reflectCircle t₀ Q := by
  have hc (j : ℕ) (hj : j < A) :
      (((d:ℤ)*(A-1-j:ℕ)):ℤ).natAbs+(L-1) ≤ k := by
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have := Nat.mul_le_mul_left d (show A-1-j ≤ A-1 by omega)
    nlinarith
  unfold orbitBlock
  apply ContinuousMap.ext
  intro τ
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.add_apply,smul_eq_mul]
  have hs (j : ℕ) (hj : j∈range A) :
      ((j+1:ℕ):ℂ)⁻¹*((2:ℂ)⁻¹*
        (operatorOrbit U Q t₀ ((d:ℤ)*(A-1-j:ℕ)) τ+
         operatorOrbit U Q t₀ (-((d:ℤ)*(A-1-j:ℕ))) τ)) =
      ((j+1:ℕ):ℂ)⁻¹*reflectCircle t₀ Q τ := by
    rw [operatorOrbit_low U k (L-1) hfix Q hQ t₀ _ (hc j (mem_range.mp hj)),
      operatorOrbit_low U k (L-1) hfix Q hQ t₀ _ (by simpa using hc j (mem_range.mp hj))]
    ring
  rw [sum_congr rfl hs,←sum_mul]
  simp [harmonicHeight,div_eq_mul_inv]

private theorem orbitBlock_high (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (A d L k : ℕ) (hrange : ∀f,U f∈bandSpace k)
    (Q : CircleFunction) (t₀ : FourierCircle) (hbudget : k+2*L ≤ (A+1)*d) :
    orbitBlock U Q t₀ A d (fun j => A+1+j)∈
      spectrumSpace {n:ℤ|2*L ≤ n.natAbs} := by
  unfold orbitBlock
  apply (spectrumSpace _).sum_mem
  intro j hj
  apply (spectrumSpace _).smul_mem
  apply (spectrumSpace _).smul_mem
  apply (spectrumSpace _).add_mem
  · apply operatorOrbit_high U k L hrange
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul_left d (show A+1 ≤ A+1+j by omega)]
  · apply operatorOrbit_high U k L hrange
    simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul_left d (show A+1 ≤ A+1+j by omega)]

theorem finite_privalov (A m : ℕ) (hA : 0 < A) (hm : 0 < m)
    (U : CircleFunction→ₗ[ℂ]CircleFunction)
    (hrange : ∀f,U f∈bandSpace (8*m*A*A))
    (hfix : ∀f∈bandSpace (8*m*A*A),U f=f)
    (ψ : Fin m→CircleFunction→ₗ[ℂ]ℂ) :
    ∃g : CircleFunction,∃z : FourierCircle,
      (∀x,‖g x‖ ≤ 1) ∧ (∀j,ψ j g=0) ∧
      harmonicHeight A/(3*probeNormalization) ≤ ‖U g z‖ := by
  let L := 4*m*A
  let d := 2*L
  let k := 8*m*A*A
  haveI : NeZero L := ⟨by dsimp [L]; positivity⟩
  obtain ⟨Q,t₀,hQband,hQ0,hQnorm,hQψ⟩ := exists_privalov_grid A d m hA hm ψ
  let G := boundedProbeOrbit U Q t₀ A d
  have hlow : orbitBlock U Q t₀ A d (fun j => A-1-j)=
      (harmonicHeight A:ℂ) • reflectCircle t₀ Q := by
    apply orbitBlock_low U A d L k hfix Q hQband t₀
    dsimp [d,L,k]
    have hsub : A-1+1=A := by omega
    nlinarith [Nat.sub_le (4*m*A) 1]
  have hhigh : orbitBlock U Q t₀ A d (fun j => A+1+j)∈
      spectrumSpace {n:ℤ|2*L ≤ n.natAbs} := by
    apply orbitBlock_high U A d L k hrange
    dsimp [d,L,k]
    nlinarith
  have hreflect : reflectCircle t₀ Q∈bandSpace L := by
    apply spectrum_mono _ (reflect_band t₀ hQband)
    intro n hn
    simp only [Set.mem_Icc] at *
    constructor <;> omega
  have hfilter : circleConvolution (valleeKernel L) G 0 =
      (harmonicHeight A/(probeNormalization):ℝ) := by
    change circleConvolution (valleeKernel L)
      ((probeNormalization:ℂ)⁻¹ •
        (orbitBlock U Q t₀ A d (fun j => A-1-j)-
         orbitBlock U Q t₀ A d (fun j => A+1+j))) 0 = _
    rw [convolution_smul_right,convolution_sub_right,hlow,
      convolution_smul_right,vallee_fixes_band L hreflect,
      vallee_kills_high L hhigh]
    simp [reflectCircle,hQ0,div_eq_mul_inv,mul_comm]
  obtain ⟨τ,hτ,hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ: Set FourierCircle).Nonempty) G.continuous.norm.continuousOn
  have hnorm : harmonicHeight A/probeNormalization ≤ 3*‖G τ‖ := by
    have hb := norm_convolution_le (valleeKernel L) G ‖G τ‖
      (fun y => hmax (mem_univ y)) 0
    rw [hfilter,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (harmonicHeight_nonneg A) probeNormalization_pos.le)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (integral_norm_valleeKernel_le L) (norm_nonneg _))
  let g := translateCircle (τ-t₀) (boundedProbe A d)*Q
  refine ⟨g,t₀-τ,?_,?_,?_⟩
  · intro x
    change ‖boundedProbe A d (x+(τ-t₀))*Q x‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (boundedProbe_norm A d _) (hQnorm x)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro j
    exact privalov_probe_constraints A d m ψ Q hQψ (τ-t₀) j
  · have he : G τ=U g (t₀-τ) := boundedProbeOrbit_apply U Q t₀ τ A d
    rw [←he]
    rw [div_le_iff₀ (mul_pos (by norm_num) probeNormalization_pos)]
    have hh := (div_le_iff₀ probeNormalization_pos).mp hnorm
    nlinarith

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset Submodule Polynomial
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

@[simp] theorem character_one_pow (n : ℕ) (x : FourierCircle) :
    character 1 x ^ n=character (n:ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    push_cast
    exact (character_add n 1 x).symm

noncomputable def polynomialCircle (k : ℕ) : ℂ[X] →ₗ[ℂ] CircleFunction where
  toFun p := ⟨fun x => character (-(k:ℤ)) x*p.eval (character 1 x),by fun_prop⟩
  map_add' p q := by ext x; simp [eval_add,mul_add]
  map_smul' c p := by ext x; simp [eval_smul,mul_left_comm]

@[simp] theorem polynomialCircle_apply (k : ℕ) (p : ℂ[X]) (x : FourierCircle) :
    polynomialCircle k p x=character (-(k:ℤ)) x*p.eval (character 1 x) := rfl

@[simp] theorem polynomialCircle_X_pow (k n : ℕ) :
    polynomialCircle k ((Polynomial.X:ℂ[X])^n)=character ((n:ℤ)-k) := by
  ext x
  simp only [polynomialCircle_apply,eval_pow,eval_X,character_one_pow]
  rw [←character_add]
  congr 2
  ring

theorem polynomialCircle_band (k : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 2*k) :
    polynomialCircle k p∈bandSpace k := by
  have he : polynomialCircle k p =
      ∑i∈range (p.natDegree+1),p.coeff i•character ((i:ℤ)-k) := by
    ext x
    rw [polynomialCircle_apply,Polynomial.eval_eq_sum_range,mul_sum]
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro i hi
    rw [character_one_pow,mul_left_comm,←character_add]
    congr 2
    ring
  rw [he]
  apply (bandSpace k).sum_mem
  intro i hi
  apply (bandSpace k).smul_mem
  apply character_mem_spectrum
  have hi := mem_range.mp hi
  simp only [Set.mem_Icc]
  constructor <;> omega

theorem exists_polynomialCircle {k : ℕ} {f : CircleFunction} (hf : f∈bandSpace k) :
    ∃p : ℂ[X],p.natDegree ≤ 2*k ∧ polynomialCircle k p=f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j,hj,rfl⟩
    change -(k:ℤ)  ≤  j ∧ j  ≤  k at hj
    refine ⟨(Polynomial.X:ℂ[X])^(j+k).toNat,?_,?_⟩
    · simp only [natDegree_X_pow]
      omega
    · rw [polynomialCircle_X_pow]
      congr 1
      omega
  | zero => exact ⟨0,by simp,by simp⟩
  | add f g hf hg ihf ihg =>
    rcases ihf with ⟨p,hp,he⟩
    rcases ihg with ⟨q,hq,he'⟩
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),by simp [he,he']⟩
  | smul c f hf ih =>
    rcases ih with ⟨p,hp,he⟩
    exact ⟨c•p,(natDegree_smul_le c p).trans hp,by simp [he]⟩

theorem character_one_injective : Function.Injective (fun x:FourierCircle => character 1 x) := by
  intro x y h
  have h' : AddCircle.toCircle x=AddCircle.toCircle y := by
    apply Subtype.ext
    simpa [character,fourier_one] using h
  exact AddCircle.injective_toCircle (by positivity : (2*Real.pi:ℝ)≠0) h'

noncomputable def circleInterpolation (k : ℕ) (T : Finset FourierCircle) :
    CircleFunction→ₗ[ℂ]CircleFunction where
  toFun f := polynomialCircle k (Lagrange.interpolate T (fun x=>character 1 x)
    (fun x=>character k x*f x))
  map_add' f g := by
    have he : (fun x=>character k x*(f+g) x)=
        (fun x=>character k x*f x)+(fun x=>character k x*g x) := by
      ext x; simp [mul_add]
    rw [he,map_add,map_add]
  map_smul' c f := by
    have he : (fun x=>character k x*(c•f) x)=c•(fun x=>character k x*f x) := by
      ext x; simp [mul_left_comm]
    rw [he,map_smul,map_smul]
    rfl

theorem circleInterpolation_range (k : ℕ) (T : Finset FourierCircle)
    (hT : T.card=2*k+1) (f : CircleFunction) :
    circleInterpolation k T f∈bandSpace k := by
  apply polynomialCircle_band
  have h := Lagrange.degree_interpolate_le (s := T)
    (fun x=>character k x*f x) character_one_injective.injOn
  apply Polynomial.natDegree_le_of_degree_le
  simpa [hT] using h

theorem circleInterpolation_at_node (k : ℕ) (T : Finset FourierCircle)
    (f : CircleFunction) (x : FourierCircle) (hx : x∈T) :
    circleInterpolation k T f x=f x := by
  change character (-(k:ℤ)) x*
    (Lagrange.interpolate T (fun x=>character 1 x)
      (fun x=>character k x*f x)).eval (character 1 x)=f x
  rw [Lagrange.eval_interpolate_at_node _ character_one_injective.injOn hx,
    ←mul_assoc,←character_add]
  simp

theorem circleInterpolation_fixes (k : ℕ) (T : Finset FourierCircle)
    (hT : T.card=2*k+1) (f : CircleFunction) (hf : f∈bandSpace k) :
    circleInterpolation k T f=f := by
  obtain ⟨p,hp,rfl⟩ := exists_polynomialCircle hf
  have hv : ∀x,character k x*polynomialCircle k p x=p.eval (character 1 x) := by
    intro x
    rw [polynomialCircle_apply,←mul_assoc,←character_add]
    simp
  change polynomialCircle k (Lagrange.interpolate T (fun x=>character 1 x)
    (fun x=>character k x*polynomialCircle k p x))=polynomialCircle k p
  simp_rw [hv]
  congr 1
  symm
  apply Lagrange.eq_interpolate character_one_injective.injOn
  rw [hT]
  exact (Polynomial.degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self (2*k))

local instance : Infinite FourierCircle := by
  haveI : Infinite (Set.Ico (0:ℝ) (0+2*Real.pi)) := by
    exact (Set.Ico_infinite (by positivity)).to_subtype
  exact Infinite.of_injective _ (AddCircle.equivIco (2*Real.pi) 0).symm.injective

theorem finite_trigonometric_sampling_witness (A m : ℕ) (hA : 0 < A) (hm : 0 < m)
    (Γ : Finset FourierCircle) (hΓ : Γ.card ≤ 2*(8*m*A*A)+m+1) :
    ∃P : CircleFunction,∃z : FourierCircle,
      P∈bandSpace (8*m*A*A) ∧
      (∀x∈Γ,‖P x‖ ≤ 1) ∧
      harmonicHeight A/(3*probeNormalization) ≤ ‖P z‖ := by
  classical
  let k := 8*m*A*A
  obtain ⟨S,hΓS,hS⟩ := Infinite.exists_superset_card_eq Γ (2*k+m+1) hΓ
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq
    (show 2*k+1 ≤ S.card by omega)
  have hrest : (S\T).card=m := by
    rw [card_sdiff_of_subset hTS,hS,hT]
    omega
  let e : (↥(S\T))≃Fin m := Fintype.equivFinOfCardEq (by simpa using hrest)
  let U := circleInterpolation k T
  let ψ : Fin m→CircleFunction→ₗ[ℂ]ℂ := fun j =>
    { toFun := fun f => U f (e.symm j)
      map_add' := by intro f g; simp
      map_smul' := by intro c f; simp }
  obtain ⟨g,z,hg,hψ,hgz⟩ := finite_privalov A m hA hm U
    (circleInterpolation_range k T hT) (circleInterpolation_fixes k T hT) ψ
  refine ⟨U g,z,circleInterpolation_range k T hT g,?_,hgz⟩
  intro x hx
  by_cases hxT : x∈T
  · rw [circleInterpolation_at_node k T g x hxT]
    exact hg x
  · have hxrest : x∈S\T := mem_sdiff.mpr ⟨hΓS hx,hxT⟩
    have he := hψ (e ⟨x,hxrest⟩)
    change U g (e.symm (e ⟨x,hxrest⟩))=0 at he
    have hz : U g x=0 := by simpa using he
    simp [hz]

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators Real
open Finset Set Filter
namespace Erdos1152.V5

theorem harmonicHeight_double (n : ℕ) (hn : 0 < n) :
    harmonicHeight n+1/2 ≤ harmonicHeight (2*n) := by
  rw [show 2*n=n+n by omega]
  unfold harmonicHeight
  rw [sum_range_add]
  apply add_le_add le_rfl
  calc
    (1:ℝ)/2 = ∑j∈range n,(1:ℝ)/(2*n) := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      field_simp
    _  ≤  ∑j∈range n,(1:ℝ)/(n+j+1:ℕ) := by
      apply sum_le_sum
      intro j hj
      apply one_div_le_one_div_of_le
      · positivity
      · have := mem_range.mp hj
        exact_mod_cast (show n+j+1 ≤ 2*n by omega)

theorem harmonicHeight_pow_two (j : ℕ) :
    1+(j:ℝ)/2 ≤ harmonicHeight (2^j) := by
  induction j with
  | zero => simp [harmonicHeight]
  | succ j ih =>
    have hs := harmonicHeight_double (2^j) (by positivity)
    rw [Nat.mul_comm 2 (2^j)] at hs
    rw [pow_succ]
    push_cast
    nlinarith [hs]

theorem exists_harmonicHeight_ge (B : ℝ) :
    ∃A : ℕ,0 < A ∧ B ≤ harmonicHeight A := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2*B)
  refine ⟨2^j,by positivity,?_⟩
  exact (show B ≤ 1+(j:ℝ)/2 by linarith).trans (harmonicHeight_pow_two j)

def localizationDegree (A q : ℕ) : ℕ := 32*q*A*A
def localizationRadius (A q : ℕ) : ℕ := localizationDegree A q+2*q
noncomputable def localizationInner (A q : ℕ) : ℝ := localizationDegree A q+q
noncomputable def localizationBandwidth (A : ℕ) : ℝ :=
  Real.pi*(32*A*A)/(32*A*A+1)
noncomputable def localizationGamma (A : ℕ) : ℝ :=
  Real.pi/(16*(32*A*A+1))

theorem localization_node_budget (A q : ℕ) :
    2*localizationRadius A q+1=2*(8*(4*q)*A*A)+4*q+1 := by
  unfold localizationRadius localizationDegree
  ring

theorem localization_frequency (A q : ℕ) (hq : 0 < q) :
    Real.pi*localizationDegree A q/localizationInner A q=localizationBandwidth A := by
  unfold localizationInner localizationBandwidth localizationDegree
  push_cast
  have hqr : (q:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hd : (32*(A:ℝ)*A+1)≠0 := by positivity
  field_simp [hqr,hd]

theorem localization_gap (A : ℕ) :
    localizationBandwidth A+16*localizationGamma A=Real.pi ∧
      0 < localizationGamma A := by
  unfold localizationBandwidth localizationGamma
  constructor
  · field_simp
  · positivity

theorem localization_margin (A q : ℕ) :
    (localizationRadius A q:ℝ)-localizationInner A q=q := by
  unfold localizationRadius localizationInner
  push_cast
  ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset Submodule
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def conjugateCircle (f : CircleFunction) : CircleFunction where
  toFun x := conj (f x)
  continuous_toFun := by fun_prop

private theorem conjugate_character (n : ℤ) :
    conjugateCircle (character n)=character (-n) := by
  ext x
  exact (fourier_neg (n := n)).symm

theorem conjugate_band {k : ℕ} {f : CircleFunction} (hf : f∈bandSpace k) :
    conjugateCircle f∈bandSpace k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨n,hn,rfl⟩
    rw [conjugate_character]
    apply character_mem_spectrum
    simp only [Set.mem_Icc] at *
    constructor <;> omega
  | zero =>
    have he : conjugateCircle 0 = (0 : CircleFunction) := by
      ext x
      simp [conjugateCircle]
    rw [he]
    exact (bandSpace k).zero_mem
  | add f g hf hg ihf ihg =>
    have he : conjugateCircle (f+g)=conjugateCircle f+conjugateCircle g := by
      ext x; simp [conjugateCircle]
    rw [he]; exact (bandSpace k).add_mem ihf ihg
  | smul c f hf ih =>
    have he : conjugateCircle (c•f)=conj c•conjugateCircle f := by
      ext x; simp [conjugateCircle]
    rw [he]; exact (bandSpace k).smul_mem _ ih

noncomputable def realPartCircle (f : CircleFunction) : CircleFunction where
  toFun x := ((f x).re:ℂ)
  continuous_toFun := by fun_prop

theorem realPart_band {k : ℕ} {f : CircleFunction} (hf : f∈bandSpace k) :
    realPartCircle f∈bandSpace k := by
  have he : realPartCircle f=(2:ℂ)⁻¹•(f+conjugateCircle f) := by
    ext x
    change ((f x).re : ℂ) = (2 : ℂ)⁻¹ * (f x + conj (f x))
    rw [Complex.add_conj]
    push_cast
    ring
  rw [he]
  exact (bandSpace k).smul_mem _ ((bandSpace k).add_mem hf (conjugate_band hf))

theorem normalized_real_trig_witness {k : ℕ} (Γ : Finset FourierCircle)
    (M : ℝ) (hM : 0 < M) (P : CircleFunction) (hP : P∈bandSpace k)
    (hnodes : ∀x∈Γ,‖P x‖ ≤ 1) (z : FourierCircle) (hz : M ≤ ‖P z‖) :
    ∃Q : CircleFunction,∃t₀ : FourierCircle,
      Q∈bandSpace k ∧ Q t₀=(M:ℂ) ∧
      (∀x,(Q x).im=0) ∧ (∀x,‖Q x‖ ≤ M) ∧ (∀x∈Γ,‖Q x‖ ≤ 1) := by
  obtain ⟨t₀,ht₀,hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ:Set FourierCircle).Nonempty) P.continuous.norm.continuousOn
  have hP0 : 0<‖P t₀‖ := lt_of_lt_of_le hM (hz.trans (hmax (mem_univ z)))
  let c : ℂ := (M:ℂ)/P t₀
  have hc : ‖c‖=M/‖P t₀‖ := by
    simp [c,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hc,div_le_one hP0]
    exact hz.trans (hmax (mem_univ z))
  let Q := realPartCircle (c•P)
  have hQP : Q∈bandSpace k := realPart_band ((bandSpace k).smul_mem c hP)
  have hreal (x) : (Q x).im=0 := by simp [Q,realPartCircle]
  have hnorm (x) : ‖Q x‖ ≤ ‖c‖*‖P x‖ := by
    change ‖((c*P x).re : ℂ)‖  ≤  ‖c‖*‖P x‖
    rw [Complex.norm_real,Real.norm_eq_abs]
    simpa only [norm_mul] using Complex.abs_re_le_norm (c*P x)
  refine ⟨Q,t₀,hQP,?_,hreal,?_,?_⟩
  · change ((c*P t₀).re : ℂ) = (M : ℂ)
    dsimp only [c]
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp hP0)]
    rfl
  · intro x
    apply (hnorm x).trans
    rw [hc]
    calc
      M/‖P t₀‖*‖P x‖ ≤ M/‖P t₀‖*‖P t₀‖ :=
        mul_le_mul_of_nonneg_left (hmax (mem_univ x)) (by positivity)
      _=M := div_mul_cancel₀ _ hP0.ne'
  · intro x hx
    exact (hnorm x).trans ((mul_le_mul hc1 (hnodes x hx) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))

theorem real_trig_sampling (A q : ℕ) (hA : 0 < A) (hq : 0 < q)
    (Γ : Finset FourierCircle) (hΓ : Γ.card ≤ 2*localizationRadius A q+1)
    (M : ℝ) (hM : 0 < M) (hheight : M ≤ harmonicHeight A/(3*probeNormalization)) :
    ∃Q : CircleFunction,∃t₀ : FourierCircle,
      Q∈bandSpace (localizationDegree A q) ∧ Q t₀=(M:ℂ) ∧
      (∀x,(Q x).im=0) ∧ (∀x,‖Q x‖ ≤ M) ∧ (∀x∈Γ,‖Q x‖ ≤ 1) := by
  obtain ⟨P,z,hP,hPn,hPz⟩ := finite_trigonometric_sampling_witness A (4*q) hA
    (by omega) Γ (by rwa [localization_node_budget] at hΓ)
  have hk : 8*(4*q)*A*A=localizationDegree A q := by unfold localizationDegree; ring
  rw [hk] at hP
  exact normalized_real_trig_witness Γ M hM P hP hPn z (hheight.trans hPz)

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real
open MeasureTheory Set Finset
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def trigExtension (k : ℕ) (R : ℝ) (P : CircleFunction) (z : ℂ) : ℂ :=
  ∑n∈Finset.Icc (-(k:ℤ)) k,
    coefficient P n*Complex.exp ((Real.pi*n/R:ℂ)*z*Complex.I)

theorem trigExtension_entire (k : ℕ) (R : ℝ) (P : CircleFunction) :
    Differentiable ℂ (trigExtension k R P) := by
  unfold trigExtension
  fun_prop

theorem trigExtension_real (k : ℕ) (R : ℝ) (P : CircleFunction)
    (hP : P∈bandSpace k) (x : ℝ) :
    trigExtension k R P x=P ((Real.pi*x/R:ℝ):FourierCircle) := by
  obtain ⟨c,hc⟩ := band_expansion hP
  have hcoeff (n : ℤ) (hn : n∈Finset.Icc (-(k:ℤ)) k) : coefficient P n=c n := by
    rw [hc,coefficient_finiteFourier,if_pos hn]
  rw [hc]
  unfold trigExtension
  simp only [finiteFourier_apply]
  apply sum_congr rfl
  intro n hn
  rw [←hc,hcoeff n hn,character_coe]
  congr 2
  push_cast
  ring

private theorem norm_exponential_frequency (n : ℤ) (R : ℝ) (z : ℂ) :
    ‖Complex.exp ((Real.pi*n/R:ℂ)*z*Complex.I)‖=
      Real.exp (-(Real.pi*n/R:ℝ)*z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private theorem frequency_abs_bound {k : ℕ} {n : ℤ}
    (hn : n∈Finset.Icc (-(k:ℤ)) k) {R : ℝ} (hR : 0 < R) :
    |Real.pi*n/R| ≤ Real.pi*k/R := by
  have hb : |(n:ℝ)| ≤ (k:ℝ) := by
    have := abs_le.mpr (Finset.mem_Icc.mp hn)
    exact_mod_cast this
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hR]
  gcongr

private theorem card_int_band (k : ℕ) :
    (Finset.Icc (-(k:ℤ)) k).card = 2*k+1 := by
  rw [Int.card_Icc]
  omega

theorem trigExtension_bound (k : ℕ) (R : ℝ) (hR : 0 < R) (P : CircleFunction)
    (z : ℂ) :
    ‖trigExtension k R P z‖ ≤ (2*k+1:ℕ)*‖P‖*
      Real.exp ((Real.pi*k/R)*|z.im|) := by
  unfold trigExtension
  apply (norm_sum_le _ _).trans
  calc
    (∑n∈Finset.Icc (-(k:ℤ)) k,
      ‖coefficient P n*Complex.exp ((Real.pi*n/R:ℂ)*z*Complex.I)‖)
       ≤ ∑n∈Finset.Icc (-(k:ℤ)) k,‖P‖*Real.exp ((Real.pi*k/R)*|z.im|) := by
        apply sum_le_sum
        intro n hn
        rw [norm_mul,norm_exponential_frequency]
        apply mul_le_mul (norm_coefficient_le P n)
        · apply Real.exp_le_exp.mpr
          calc
            -(Real.pi*n/R)*z.im ≤ |-(Real.pi*n/R)*z.im| := le_abs_self _
            _=|Real.pi*n/R| * |z.im| := by simp [abs_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (frequency_abs_bound hn hR) (abs_nonneg _)
        · positivity
        · positivity
    _=(2*k+1:ℕ)*‖P‖*Real.exp ((Real.pi*k/R)*|z.im|) := by
      simp only [sum_const,nsmul_eq_mul,card_int_band]
      ring

noncomputable def trigDerivative (k : ℕ) (R : ℝ) (P : CircleFunction) (z : ℂ) : ℂ :=
  ∑n∈Finset.Icc (-(k:ℤ)) k,
    coefficient P n*((Real.pi*n/R:ℂ)*Complex.I)*
      Complex.exp ((Real.pi*n/R:ℂ)*z*Complex.I)

theorem trigExtension_derivative (k : ℕ) (R : ℝ) (P : CircleFunction) (z : ℂ) :
    HasDerivAt (trigExtension k R P) (trigDerivative k R P z) z := by
  unfold trigExtension trigDerivative
  apply HasDerivAt.fun_sum
  intro n hn
  simpa only [id_eq,mul_one,mul_assoc,mul_comm,mul_left_comm] using
    (((hasDerivAt_id z).const_mul (Real.pi*n/R:ℂ)).mul_const Complex.I).cexp.const_mul
      (coefficient P n)

theorem trigDerivative_real_bound (k : ℕ) (R : ℝ) (hR : 0 < R)
    (P : CircleFunction) (x : ℝ) :
    ‖trigDerivative k R P x‖ ≤ ((2*k+1:ℕ):ℝ)*‖P‖*(Real.pi*k/R) := by
  unfold trigDerivative
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑n∈Finset.Icc (-(k:ℤ)) k,‖P‖*(Real.pi*k/R) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul,norm_mul,norm_mul,norm_exponential_frequency]
      simp only [Complex.ofReal_im,mul_zero,Real.exp_zero,mul_one,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs]
      rw [show (Real.pi*n/R:ℂ) = ((Real.pi*n/R:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (norm_coefficient_le P n) (frequency_abs_bound hn hR)
        (abs_nonneg _) (norm_nonneg _)
    _=_ := by
      simp only [sum_const,nsmul_eq_mul,card_int_band]
      ring

theorem trigExtension_real_lipschitz (k : ℕ) (R : ℝ) (hR : 0 < R)
    (P : CircleFunction) (x y : ℝ) :
    ‖trigExtension k R P x-trigExtension k R P y‖ ≤ 
      ((2*k+1:ℕ):ℝ)*‖P‖*(Real.pi*k/R)*|x-y| := by
  have hd (t : ℝ) : HasDerivAt (fun u:ℝ => trigExtension k R P u)
      (trigDerivative k R P t) t := (trigExtension_derivative k R P t).comp_ofReal
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t).hasDerivWithinAt)
      (fun t ht => trigDerivative_real_bound k R hR P t)
      (convex_univ : Convex ℝ (Set.univ:Set ℝ))
      (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hb

end Erdos1152.V5
end
end

section
noncomputable section
open scoped BigOperators ComplexConjugate Real Topology
open MeasureTheory Set Finset Filter
namespace Erdos1152.V5
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem fourth_tail_budget {M γ q d : ℝ}
    (hM : 1 ≤ M) (hγ : 0<γ) (hq : M ≤ γ*q) (hd : q ≤ |d|) :
    M*Real.sinc (γ*d)^4 ≤ 1 := by
  have hq0 : 0 < q := by nlinarith
  have hd0 : d≠0 := by intro h; simp [h] at hd; linarith
  have hb := sinc_fourth_tail hγ hd0
  have hx : 1 ≤ γ*|d| := by nlinarith
  have hm : M ≤ γ*|d| := by nlinarith
  have hp : γ*|d| ≤ (γ*|d|)^4 := by
    nlinarith [sq_nonneg (γ*|d|-1),sq_nonneg ((γ*|d|)^2-1)]
  calc
    M*Real.sinc (γ*d)^4 ≤ M*(1/(γ*|d|))^4 :=
      mul_le_mul_of_nonneg_left hb (by linarith)
    _ ≤ 1 := by
      rw [div_pow,one_pow,mul_one_div,div_le_one (by positivity)]
      exact hm.trans hp

theorem local_bernstein_exists (B : ℝ) (hB : 1 < B) :
    ∃ρ : ℕ,∃σ M ℓ K : ℝ,
      0<ρ ∧ 0<σ ∧ σ < Real.pi ∧ 0 < M ∧ 0<ℓ ∧ 0 < K ∧
      ∀Λ : Finset ℝ,(∀x∈Λ,x∈Icc (-(ρ:ℝ)) ρ)→Λ.card ≤ 2*ρ+1→
      ∃g : ℂ→ℂ,∃a b : ℝ,
        Differentiable ℂ g ∧ (∀x:ℝ,(g x).im=0) ∧
        (∀x:ℝ,‖g x‖ ≤ M) ∧
        (∀x∈Λ,‖g x‖ ≤ 1) ∧ (∀x:ℝ,(ρ:ℝ) ≤ |x|→‖g x‖ ≤ 1) ∧
        a < b ∧ b-a=ℓ ∧ Icc a b ⊆ Icc (-(ρ:ℝ)) ρ ∧
        (∀x∈Icc a b,2*B ≤ (g x).re) ∧
        (∀z:ℂ,‖g z‖ ≤ K*Real.exp (σ*|z.im|)) := by
  let M : ℝ := 8*B
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨A,hA,hheight⟩ := exists_harmonicHeight_ge (3*probeNormalization*M)
  have hsampling : M ≤ harmonicHeight A/(3*probeNormalization) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) probeNormalization_pos)]
    nlinarith
  let γ := localizationGamma A
  have hγ : 0<γ := (localization_gap A).2
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 (M/γ))
  have hq0 : 0 < q := by
    have hqpos : (0:ℝ) < q := lt_trans zero_lt_one
      (lt_of_le_of_lt (le_max_left _ _) hq)
    exact_mod_cast hqpos
  have hqM : M ≤ γ*q := by
    have h := lt_of_le_of_lt (le_max_right 1 (M/γ)) hq
    rw [div_lt_iff₀ hγ] at h
    nlinarith
  let k := localizationDegree A q
  let ρ := localizationRadius A q
  let R := localizationInner A q
  let σ := localizationBandwidth A+4*γ
  have hR : 0 < R := by dsimp [R,localizationInner]; positivity
  have hρ : 0<ρ := by dsimp [ρ,localizationRadius]; omega
  have hmargin : (ρ:ℝ)-R=q := localization_margin A q
  have hσ0 : 0<σ := by
    dsimp [σ,localizationBandwidth]
    positivity
  have hσπ : σ < Real.pi := by
    have hg := (localization_gap A).1
    dsimp [σ,γ] at *
    linarith [(localization_gap A).2]
  let D : ℝ := (2*k+1:ℕ)*M*(Real.pi*k/R)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨η,hη,hηs⟩ := exists_sinc_fourth_near_one
  let δ : ℝ := min ((q:ℝ)/2) (min (M/(4*(D+1))) (η/(2*γ)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδq : δ ≤ (q:ℝ)/2 := min_le_left _ _
  have hδD : D*δ ≤ M/4 := by
    have hb : δ ≤ M/(4*(D+1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hb' := (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp hb
    nlinarith
  have hδγ : γ*δ ≤ η := by
    have hb : δ ≤ η/(2*γ) := (min_le_right _ _).trans (min_le_right _ _)
    have hb' := (le_div_iff₀ (by positivity : 0 < 2*γ)).mp hb
    nlinarith
  let K : ℝ := (2*k+1:ℕ)*M
  refine ⟨ρ,σ,M,2*δ,K,hρ,hσ0,hσπ,hM0,by positivity,by dsimp [K]; positivity,?_⟩
  intro Λ hΛ hΛcard
  let θ : ℝ→FourierCircle := fun x => ((Real.pi*x/R:ℝ):FourierCircle)
  let Γ := Λ.image θ
  have hΓ : Γ.card ≤ 2*localizationRadius A q+1 :=
    (Finset.card_image_le).trans hΛcard
  obtain ⟨P,t₀,hP,hP0,hPreal,hPnorm,hPnodes⟩ :=
    real_trig_sampling A q hA hq0 Γ hΓ M hM0 hsampling
  have hPn : ‖P‖ ≤ M := (ContinuousMap.norm_le P hM0.le).mpr hPnorm
  let t := AddCircle.equivIco (2*Real.pi) (-Real.pi) t₀
  have ht : |(t:ℝ)| ≤ Real.pi := by
    have ht₁ := t.2.1
    have ht₂ := t.2.2
    rw [abs_le]
    constructor <;> linarith
  have htc : ((t:ℝ):FourierCircle)=t₀ :=
    (AddCircle.equivIco (2*Real.pi) (-Real.pi)).symm_apply_apply _
  let u₀ : ℝ := R*(t:ℝ)/Real.pi
  have hu₀ : |u₀| ≤ R := by
    dsimp [u₀]
    rw [abs_div,abs_mul,abs_of_pos hR,abs_of_pos Real.pi_pos,
      div_le_iff₀ Real.pi_pos]
    nlinarith
  have hθu : θ u₀=t₀ := by
    rw [←htc]
    congr 1
    dsimp [θ,u₀]
    field_simp
  let F := trigExtension k R P
  have hFreal (x : ℝ) : F x=P (θ x) := trigExtension_real k R P hP x
  have hFu : F u₀=(M:ℂ) := by rw [hFreal,hθu,hP0]
  have hFnorm (x : ℝ) : ‖F x‖ ≤ M := by rw [hFreal]; exact hPnorm _
  have hFlipschitz (x : ℝ) : ‖F x-F u₀‖ ≤ D*|x-u₀| := by
    apply (trigExtension_real_lipschitz k R hR P x u₀).trans
    dsimp [D]
    gcongr
  let g : ℂ→ℂ := fun z => F z * entireSinc ((γ:ℂ)*(z-u₀))^4
  have greal (x : ℝ) : g x=F x*(Real.sinc (γ*(x-u₀))^4:ℝ) := by
    dsimp [g]
    rw [show (γ:ℂ)*((x:ℂ)-(u₀:ℂ))=((γ*(x-u₀):ℝ):ℂ) by push_cast; rfl,
      entireSinc_real]
    norm_cast
  have gnorm (x : ℝ) : ‖g x‖=‖F x‖*Real.sinc (γ*(x-u₀))^4 := by
    rw [greal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sinc_power_nonneg γ (x-u₀))]
  refine ⟨g,u₀-δ,u₀+δ,?_,?_,?_,?_,?_,by linarith,by ring,?_,?_,?_⟩
  · exact (trigExtension_entire k R P).mul
      ((differentiable_entireSinc.comp (by fun_prop)).pow 4)
  · intro x
    rw [greal,hFreal]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hPreal,
      mul_zero,zero_mul,add_zero]
  · intro x
    rw [gnorm]
    exact (mul_le_mul (hFnorm x) (sinc_power_le_one γ (x-u₀))
      (sinc_power_nonneg γ (x-u₀)) hM0.le).trans_eq (mul_one M)
  · intro x hx
    rw [gnorm,hFreal]
    exact (mul_le_mul (hPnodes _ (mem_image_of_mem θ hx))
      (sinc_power_le_one γ (x-u₀)) (sinc_power_nonneg γ (x-u₀)) zero_le_one).trans_eq
      (one_mul 1)
  · intro x hx
    rw [gnorm]
    have hd : (q:ℝ) ≤ |x-u₀| := by
      have htri := abs_sub_le x u₀
      have htri' : |x| ≤ |x-u₀|+|u₀| := by
        simpa using abs_add_le (x-u₀) u₀
      linarith
    exact (mul_le_mul_of_nonneg_right (hFnorm x) (sinc_power_nonneg γ (x-u₀))).trans
      (fourth_tail_budget hM hγ hqM hd)
  · intro x hx
    have hu := abs_le.mp hu₀
    simp only [Set.mem_Icc] at hx ⊢
    constructor <;> linarith
  · intro x hx
    have hxd : |x-u₀| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2]
    have hdiff : |(F x).re-M| ≤ M/4 := by
      have hh := (Complex.abs_re_le_norm (F x-F u₀)).trans
        ((hFlipschitz x).trans (mul_le_mul_of_nonneg_left hxd hD))
      rw [hFu] at hh
      simpa using hh.trans hδD
    have hs : 1/2 ≤ Real.sinc (γ*(x-u₀))^4 := by
      apply hηs
      rw [abs_mul,abs_of_pos hγ]
      exact (mul_le_mul_of_nonneg_left hxd hγ.le).trans hδγ
    rw [greal,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have hf : 3*M/4 ≤ (F x).re := by linarith [(abs_le.mp hdiff).1]
    have hb := mul_le_mul hf hs (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ (F x).re)
    dsimp [M] at *
    nlinarith
  · intro z
    have ht := trigExtension_bound k R hR P z
    have hs := norm_entireSinc_le_exp ((γ:ℂ)*(z-u₀))
    have him : |((γ:ℂ)*(z-u₀)).im|=γ*|z.im| := by
      simp [abs_mul,abs_of_pos hγ]
    rw [him] at hs
    have hs4 := pow_le_pow_left₀ (norm_nonneg _) hs 4
    rw [←norm_pow,←Real.exp_nat_mul] at hs4
    dsimp [g]
    rw [norm_mul]
    calc
      _ ≤ ((2*k+1:ℕ)*M*Real.exp ((Real.pi*k/R)*|z.im|))*
          Real.exp (4*(γ*|z.im|)) := by
            apply mul_le_mul
            · exact ht.trans (by gcongr)
            · convert hs4 using 1 <;> norm_num
            · positivity
            · positivity
      _=K*Real.exp (σ*|z.im|) := by
        rw [mul_assoc,←Real.exp_add]
        dsimp [K,σ,k,R]
        rw [localization_frequency A q hq0]
        congr 2
        ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Real Topology
open MeasureTheory Set Filter
namespace Erdos1152.V5

private theorem exists_sinc_sixth_near_one : ∃η > 0,∀x:ℝ,|x| ≤ η→1/2 ≤ Real.sinc x^6 := by
  have hc := (Real.continuous_sinc.pow 6).continuousAt (x := 0)
  obtain ⟨η,hη,hcη⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  refine ⟨η/2,by positivity,?_⟩
  intro x hx
  have hdist : dist x 0 < η := by
    simpa [Real.dist_eq] using hx.trans_lt (half_lt_self hη)
  have h := hcη hdist
  simp only [Pi.pow_apply,Real.sinc_zero,one_pow,Real.dist_eq] at h
  linarith [(abs_lt.mp h).1]

private theorem sixth_window_decay {ε : ℝ} (hε : 0<ε) (z : ℂ) :
    ‖entireSinc ((ε:ℂ)*z)^6‖ ≤ 
      (2/min 1 ε)^6 * Real.exp (6*ε*|z.im|)/(1+‖z‖)^6 := by
  let c := min 1 ε
  have hc : 0 < c := lt_min (by norm_num) hε
  have hd : c*(1+‖z‖) ≤ 1+ε*‖z‖ := by
    have h1 : c ≤ 1 := min_le_left _ _
    have h2 : c ≤ ε := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg z)]
  have hb := norm_entireSinc_decay ((ε:ℂ)*z)
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    abs_mul,abs_of_pos hε,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hb
  have hb' : ‖entireSinc ((ε:ℂ)*z)‖ ≤ 
      (2/c)*Real.exp (ε*|z.im|)/(1+‖z‖) := by
    apply hb.trans
    have hdn : 0 < c*(1+‖z‖) := by positivity
    calc
      2*Real.exp (ε*|z.im|)/(1+ε*‖z‖)
           ≤ 2*Real.exp (ε*|z.im|)/(c*(1+‖z‖)) := by
            exact div_le_div_of_nonneg_left (by positivity) hdn hd
      _=(2/c)*Real.exp (ε*|z.im|)/(1+‖z‖) := by field_simp
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb' 6
  rw [←norm_pow,div_pow,mul_pow,←Real.exp_nat_mul] at hh
  convert hh using 1 <;> congr 2 <;> ring

theorem local_bernstein_decay_exists (B : ℝ) (hB : 1 < B) :
    ∃ρ : ℕ,∃σ M ℓ C : ℝ,
      0<ρ ∧ 0<σ ∧ σ < Real.pi ∧ 0 < M ∧ 0<ℓ ∧ 0 < C ∧
      ∀Λ : Finset ℝ,(∀x∈Λ,x∈Icc (-(ρ:ℝ)) ρ)→Λ.card ≤ 2*ρ+1→
      ∃g : ℂ→ℂ,∃a b : ℝ,
        Differentiable ℂ g ∧ (∀x:ℝ,(g x).im=0) ∧
        (∀x:ℝ,‖g x‖ ≤ M) ∧
        (∀x∈Λ,‖g x‖ ≤ 1) ∧ (∀x:ℝ,(ρ:ℝ) ≤ |x|→‖g x‖ ≤ 1) ∧
        a < b ∧ b-a=ℓ ∧ Icc a b ⊆ Icc (-(ρ:ℝ)) ρ ∧
        (∀x∈Icc a b,B ≤ (g x).re) ∧
        (∀z:ℂ,‖g z‖ ≤ C*Real.exp (σ*|z.im|)/(1+‖z‖)^6) := by
  obtain ⟨ρ,σ₀,M,ℓ,K,hρ,hσ₀,hσπ,hM,hℓ,hK,hdata⟩ := local_bernstein_exists B hB
  obtain ⟨η,hη,hηs⟩ := exists_sinc_sixth_near_one
  let ε := min ((Real.pi-σ₀)/12) (η/(2*(ρ+1)))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεσ : σ₀+6*ε < Real.pi := by
    have h := min_le_left ((Real.pi-σ₀)/12) (η/(2*(ρ+1)))
    dsimp [ε] at *
    linarith
  have hερ : ε*(ρ:ℝ) ≤ η := by
    have hh : ε ≤ η/(2*(ρ+1)) := min_le_right _ _
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*((ρ:ℝ)+1))).mp hh
    nlinarith
  let C := K*(2/min 1 ε)^6
  refine ⟨ρ,σ₀+6*ε,M,ℓ,C,hρ,by positivity,hεσ,hM,hℓ,by dsimp [C]; positivity,?_⟩
  intro Λ hΛ hcard
  obtain ⟨g₀,a,b,hd,hr,hbound,hnodes,hext,hab,hbl,hsub,hpeak,hgrowth⟩ := hdata Λ hΛ hcard
  let g : ℂ→ℂ := fun z => g₀ z*entireSinc ((ε:ℂ)*z)^6
  have hreal (x : ℝ) : g x=g₀ x*(Real.sinc (ε*x)^6:ℝ) := by
    dsimp [g]
    rw [show (ε:ℂ)*(x:ℂ)=((ε*x:ℝ):ℂ) by push_cast; rfl,entireSinc_real]
    norm_cast
  have hs (x : ℝ) : 0 ≤ Real.sinc (ε*x)^6 ∧ Real.sinc (ε*x)^6 ≤ 1 := by
    refine ⟨by positivity,?_⟩
    have hp := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (ε*x)) 6
    have hp' : |Real.sinc (ε*x)^6|  ≤  1 := by
      simpa only [abs_pow,one_pow] using hp
    exact (le_abs_self _).trans hp'
  have hn (x : ℝ) : ‖g x‖ ≤ ‖g₀ x‖ := by
    rw [hreal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hs x).2
  refine ⟨g,a,b,hd.mul ((differentiable_entireSinc.comp (by fun_prop)).pow 6),?_,
    fun x=>(hn x).trans (hbound x),fun x hx=>(hn x).trans (hnodes x hx),
    fun x hx=>(hn x).trans (hext x hx),hab,hbl,hsub,?_,?_⟩
  · intro x
    rw [hreal]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hr,
      mul_zero,zero_mul,add_zero]
  · intro x hx
    have hxρ : |x| ≤ ρ := abs_le.mpr (hsub hx)
    have hw : 1/2 ≤ Real.sinc (ε*x)^6 := by
      apply hηs
      rw [abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left hxρ hε.le).trans hερ
    rw [hreal,Complex.mul_re]
    simp only [Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
    have hp := hpeak x hx
    nlinarith [mul_le_mul hp hw (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ (g₀ x).re)]
  · intro z
    have hw := sixth_window_decay hε z
    dsimp [g]
    rw [norm_mul]
    calc
      _ ≤ (K*Real.exp (σ₀*|z.im|))*
          ((2/min 1 ε)^6*Real.exp (6*ε*|z.im|)/(1+‖z‖)^6) :=
        mul_le_mul (hgrowth z) hw (norm_nonneg _) (by positivity)
      _=C*Real.exp ((σ₀+6*ε)*|z.im|)/(1+‖z‖)^6 := by
        dsimp [C]
        rw [add_mul,Real.exp_add]
        ring

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial MeasureTheory
namespace Erdos1152.V5
open V4

theorem local_weighted_peak_exists (B : ℝ) (hB : 1 < B) :
    ∃ρ:ℕ,∃b δ ℓ T K:ℝ,∃s₀:ℕ,
      0<ρ ∧ 0 < b ∧ b < 1 ∧ 0<δ ∧ 0<ℓ ∧ 0 < T ∧ 0 < K ∧
      ∀Y:Finset ℝ,∀x h y:ℝ,0 < h→|y| ≤ 1/4→
      s₀ ≤ (insideNodes Y x h).card→
      (∀j:Fin 3,∀u∈Icc (-b) b,|finiteFieldJet j Y x h u-modelJet j u| ≤ δ)→
      (countingNodes Y x h y ρ).card ≤ 2*ρ+1→
      ∃F:ℝ[X],∃α β:ℝ,
        F.natDegree < Y.card ∧
        (∀z∈Y,|F.eval z| ≤ 3/2) ∧
        α<β ∧ β-α=ℓ ∧ Icc α β ⊆ Icc (-(ρ:ℝ)) ρ ∧
        (∀ξ∈Icc α β,B-1 ≤ F.eval (x+h*(y+2*ξ/((insideNodes Y x h).card:ℝ)))) ∧
        (∀z∈Ioo (x-h) (x+h),2*T ≤ |microCoordinate (insideNodes Y x h).card x h y z|→
          |F.eval z| ≤ K/|microCoordinate (insideNodes Y x h).card x h y z|^3) ∧
        (∀z∈outsideNodes Y x h,F.eval z=0) := by
  obtain ⟨ρ,σ,M,ℓ,C,hρ,hσ0,hσπ,hM,hℓ,hC,hbern⟩ := local_bernstein_decay_exists B hB
  let t₀ := (σ/Real.pi+1)/2
  let κ := (1-t₀)/2
  let b := packetInterior κ
  let δ := packetFieldTolerance κ
  let η := min (1/64:ℝ) (1/(16*(M+1)))
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₁ : t₀ < 1 := by
    have := (div_lt_one Real.pi_pos).mpr hσπ
    dsimp [t₀]
    linarith
  have hσt : σ < Real.pi*t₀ := by dsimp [t₀]; field_simp; nlinarith [Real.pi_pos]
  have htlo : 1/2 < t₀ := by dsimp [t₀]; have : 0<σ/Real.pi := div_pos hσ0 Real.pi_pos; linarith
  have hκ : 0<κ := by dsimp [κ]; linarith
  have hκ1 : κ ≤ 1/4 := by dsimp [κ]; linarith
  have htt : t₀ < 1-κ := by dsimp [κ]; linarith
  have hη : 0<η := by dsimp [η]; positivity
  have hη64 : η ≤ 1/64 := min_le_left _ _
  have hηM : η ≤ 1/(16*(M+1)) := min_le_right _ _
  have herr : 2*η*(M+η)+η ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16*(M+1))).mp hηM
    have h1 : η^2 ≤ η := by nlinarith
    nlinarith
  obtain ⟨N,hN,T,K₀,hT,hK₀,hpacket⟩ := uniform_corrected_sampling C σ t₀ η hC ht₀ ht₁.le hσt hη
  obtain ⟨a,A,ha,hA,hamp⟩ := meshAmplitude_global_bounds
  obtain ⟨s₀,hs₀⟩ := uniform_actual_packet_control κ t₀ ρ M η A a N hκ hκ1 htt
    (Nat.cast_pos.mpr hρ) hM hη (by linarith) hA ha
  obtain ⟨hb0,hb1,hδ0,hδκ,hδ1,hend⟩ := packet_field_constants κ hκ hκ1
  let K := (A/a)*K₀
  refine ⟨ρ,b,δ,ℓ,T,K,s₀,hρ,by dsimp [b]; linarith,hb1,hδ0,hℓ,hT,by dsimp [K]; positivity,?_⟩
  intro Y x h y hh hy hsz hclose hgood
  let s := (insideNodes Y x h).card
  let m := packetMesh κ s
  let k := packetTilt κ s
  let θ := packetPhase m y
  let t := (m:ℝ)/(s:ℝ)
  have hsdata := hs₀ s hsz
  obtain ⟨hs,hmN,hdegree,ht,ht1,hcontrol⟩ := hsdata
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have htR : 0 < t := ht₀.trans_le ht
  obtain ⟨hglobal,hratio,hmicro,hedge⟩ := hcontrol Y x h hh rfl hclose y hy
  let Λ := (countingNodes Y x h y ρ).image (microCoordinate s x h y)
  have hΛ : ∀ξ∈Λ,ξ∈Icc (-(ρ:ℝ)) ρ := by
    intro ξ hξ
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hξ
    exact Ico_subset_Icc_self (Finset.mem_filter.mp hz).2
  have hΛcard : Λ.card ≤ 2*ρ+1 := (Finset.card_image_le).trans hgood
  obtain ⟨g,α,β,hgd,hreal,hbound,hnodes,hext,hαβ,hℓeq,hαβsub,hpeak,hgrowth⟩ := hbern Λ hΛ hΛcard
  obtain ⟨c,hv,hm0,hm1,happrox,htail⟩ := hpacket t θ ht ht1 (packetPhase_bound m y)
    g hgd hreal hgrowth
  let P := weightedPacket (finiteField Y x h) (finiteFieldFirst Y x h) s m k y N c
  let F := liftLocalPolynomial Y x h P
  have hPdeg : P.natDegree < s := by
    have hpd := weightedPacket_degree (finiteField Y x h) (finiteFieldFirst Y x h)
      N s m k hs hmN y hy c
    have hle : P.natDegree ≤ s-1 := hpd.trans hdegree
    omega
  have hFeval (u : ℝ) (hu : |u| < 1) :
      F.eval (x+h*u)=
        matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h) s m k y u*
          (meshAmplitude m u/meshAmplitude m y)*finiteSincSum t θ N c ((s:ℝ)*(u-y)/2) := by
    rw [liftLocalPolynomial_eval Y x h u P hh (abs_lt.mp hu) hs]
    simpa [P,m,k,t,θ,mul_div_assoc] using
      weightedPacket_eval (finiteField Y x h) (finiteFieldFirst Y x h) N s m k hs hmN y hy c u hu.le
  have hAyp : 0 < meshAmplitude m y := ha.trans_le (hamp m y (abs_le.mp (hy.trans (by norm_num)))).1
  have hAratio (u : ℝ) (hu : |u| ≤ 1) :
      0 < meshAmplitude m u/meshAmplitude m y ∧ meshAmplitude m u/meshAmplitude m y ≤ A/a := by
    have hhA := hamp m u (abs_le.mp hu)
    have hyA := hamp m y (abs_le.mp (hy.trans (by norm_num)))
    exact ⟨div_pos (ha.trans_le hhA.1) hAyp,
      div_le_div₀ hA.le hhA.2 ha hyA.1⟩
  have hSbound (ξ : ℝ) : |finiteSincSum t θ N c ξ| ≤ M+η := by
    have h1 := abs_add_le (finiteSincSum t θ N c ξ-(g ξ).re) ((g ξ).re)
    rw [sub_add_cancel] at h1
    have h2 := (Complex.abs_re_le_norm (g ξ)).trans (hbound ξ)
    linarith [happrox ξ]
  have hcoord (u : ℝ) : microCoordinate s x h y (x+h*u)=(s:ℝ)*(u-y)/2 := by
    unfold microCoordinate
    field_simp
    ring
  have hnodeSmall (z : ℝ) (hz : z∈insideNodes Y x h) :
      ‖g (microCoordinate s x h y z)‖ ≤ 1 := by
    by_cases hbox : microCoordinate s x h y z∈Ico (-(ρ:ℝ)) ρ
    · exact hnodes _ (Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hbox⟩,rfl⟩)
    · apply hext
      by_contra hn
      have hn' := abs_lt.mp (lt_of_not_ge hn)
      exact hbox ⟨hn'.1.le,hn'.2⟩
  refine ⟨F,α,β,liftLocalPolynomial_degree Y x h P hPdeg,?_,hαβ,hℓeq,hαβsub,?_,?_,?_⟩
  · intro z hz
    by_cases hzI : z∈insideNodes Y x h
    · let u := (z-x)/h
      have hu : |u| < 1 := by
        have hi := (Finset.mem_filter.mp hzI).2
        apply abs_lt.mpr
        constructor
        · rw [lt_div_iff₀ hh]; linarith [hi.1]
        · rw [div_lt_iff₀ hh]; linarith [hi.2]
      have hzrepr : z=x+h*u := by dsimp [u]; field_simp; ring
      have hgsmall : |(g ((s:ℝ)*(u-y)/2)).re| ≤ 1 := by
        have hsml := (Complex.abs_re_le_norm _).trans (hnodeSmall z hzI)
        rw [hzrepr,hcoord] at hsml
        simpa using hsml
      have hSs : |finiteSincSum t θ N c ((s:ℝ)*(u-y)/2)| ≤ 1+η := by
        have he := abs_add_le
          (finiteSincSum t θ N c ((s:ℝ)*(u-y)/2)-(g ((s:ℝ)*(u-y)/2)).re)
          ((g ((s:ℝ)*(u-y)/2)).re)
        rw [sub_add_cancel] at he
        have hap : |finiteSincSum t θ N c ((s:ℝ)*(u-y)/2)-
            (g ((s:ℝ)*(u-y)/2)).re|  ≤  η := by
          simpa using happrox ((s:ℝ)*(u-y)/2)
        linarith
      rw [hzrepr,hFeval u hu,abs_mul,abs_mul,
        abs_of_pos (hglobal u hu).1,abs_of_pos (hAratio u hu.le).1]
      by_cases hub : |u| ≤ b
      · have har : meshAmplitude m u/meshAmplitude m y ≤ 1+η := by
          have := (abs_le.mp (hratio u hub)).2
          linarith
        have hp := mul_le_mul_of_nonneg_left har (hglobal u hu).1.le
        have hfirst : matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h)
            s m k y u*(meshAmplitude m u/meshAmplitude m y) ≤ 1+η := by
          exact hp.trans (mul_le_of_le_one_left (by positivity) (hglobal u hu).2)
        have hmul := mul_le_mul hfirst hSs (abs_nonneg _) (by positivity : 0 ≤ 1+η)
        nlinarith
      · have hfirst := mul_le_mul_of_nonneg_left (hAratio u hu.le).2 (hglobal u hu).1.le
        have hmul := mul_le_mul hfirst (hSbound ((s:ℝ)*(u-y)/2)) (abs_nonneg _)
          (show 0 ≤ matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h) s m k y u*(A/a)
            from mul_nonneg (hglobal u hu).1.le (div_pos hA ha).le)
        have he := hedge u hu (lt_of_not_ge hub)
        linarith
    · have ho : z∈outsideNodes Y x h := Finset.mem_sdiff.mpr ⟨hz,hzI⟩
      rw [liftLocalPolynomial_zero_outside Y x h z P ho,abs_zero]
      norm_num
  · intro ξ hξ
    have hξρ : |ξ| ≤ ρ := abs_le.mpr (hαβsub hξ)
    have hu := (hmicro ξ hξρ).1
    have hu1 : |y+2*ξ/(s:ℝ)| < 1 := hu.trans_lt hb1
    have hco : (s:ℝ)*(y+2*ξ/(s:ℝ)-y)/2=ξ := by field_simp; ring
    have hprod := packet_product_error
      (matchedEnvelope (finiteField Y x h) (finiteFieldFirst Y x h) s m k y (y+2*ξ/(s:ℝ)))
      (meshAmplitude m (y+2*ξ/(s:ℝ))/meshAmplitude m y)
      (finiteSincSum t θ N c ξ) ((g ξ).re) η M
      (hglobal _ hu1).1.le (hglobal _ hu1).2 (hmicro ξ hξρ).2
      (hratio _ hu) (happrox ξ) ((Complex.abs_re_le_norm _).trans (hbound ξ)) hη.le
    rw [hFeval _ hu1,hco]
    have he := (abs_le.mp (hprod.trans herr)).1
    linarith [hpeak ξ hξ]
  · intro z hz hfar
    let u := (z-x)/h
    have hu : |u| < 1 := by
      apply abs_lt.mpr
      constructor
      · rw [lt_div_iff₀ hh]; linarith [hz.1]
      · rw [div_lt_iff₀ hh]; linarith [hz.2]
    have hzrepr : z=x+h*u := by dsimp [u]; field_simp; ring
    have hfar' : 2*T ≤ |(s:ℝ)*(u-y)/2| := by simpa [microCoordinate,u] using hfar
    have he := weightedPacket_tail (finiteField Y x h) (finiteFieldFirst Y x h)
      N s m k hs hmN y u hy hu.le c a A K₀ T ha hA hK₀.le hT
      (hamp m y (abs_le.mp (hy.trans (by norm_num)))).1 (hamp m u (abs_le.mp hu.le)).2
      (hglobal u hu).1.le (hglobal u hu).2 htail hfar'
    rw [hzrepr,liftLocalPolynomial_eval Y x h u P hh (abs_lt.mp hu) hs,hcoord]
    exact he
  · intro z hz
    exact liftLocalPolynomial_zero_outside Y x h z P hz

end Erdos1152.V5
end
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial MeasureTheory Finset
namespace Erdos1152.V5
open V4

theorem actual_weighted_family (H : ℝ) (hH : 1 < H) :
    ∃ρ:ℕ,∃b δ a₀ ℓ₀:ℝ,∃s₀:ℕ,
      0<ρ ∧ 0 < b ∧ b < 1 ∧ 0<δ ∧ 0 < a₀ ∧ 0<ℓ₀ ∧
      ∀Y:Finset ℝ,∀x h:ℝ,0 < h→s₀ ≤ (insideNodes Y x h).card→
      (((insideNodes Y x (h/4)).card:ℝ) ≤ 
        (1/4+1/(16*(ρ:ℝ)))*(insideNodes Y x h).card)→
      (∀j:Fin 3,∀u∈Icc (-b) b,|finiteFieldJet j Y x h u-modelJet j u| ≤ δ)→
      ∃K:ℕ,∃F:ℝ[X],∃α β:Fin K→ℝ,
        0 < K ∧ a₀*(insideNodes Y x h).card ≤ (K:ℝ) ∧
        F.natDegree < Y.card ∧ (∀z∈Y,|F.eval z| ≤ 1) ∧
        (∀i,α i<β i) ∧ (∀i j,i < j→β i ≤ α j) ∧
        (∀i,Ioo (α i) (β i) ⊆ Ioo (x-h) (x+h)) ∧
        (∀i,β i-α i=2*h*ℓ₀/((insideNodes Y x h).card:ℝ)) ∧
        (∀i,∀z∈Ioo (α i) (β i),(nodePolynomial Y).eval z≠0) ∧
        (∀i,∀z∈Ioo (α i) (β i),H < |F.eval z|) ∧
        (∀i,∀z∈Ioo (α i) (β i),0 < (-1:ℝ)^i.val*(F.eval z/(nodePolynomial Y).eval z)) := by
  let B := 8*(H+1)
  have hB : 1 < B := by dsimp [B]; linarith
  obtain ⟨ρ,b,δ,ℓ,T,D,n₀,hρ,hb0,hb1,hδ,hℓ,hT,hD,hlocal⟩ := local_weighted_peak_exists B hB
  obtain ⟨q,hq,hqT,hqρ,hcross⟩ := exists_packet_stride ρ hρ T D hT hD
  let a₀ := 3/(64*(ρ:ℝ)*(ρ+1)*q)
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hρR : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨n₁,hn₁⟩ := exists_nat_gt (max (8*(ρ:ℝ)) (max (1/a₀) (128*(ρ:ℝ)*(ρ+1)/3)))
  let s₀ := max (max 1 n₀) n₁
  refine ⟨ρ,b,δ,a₀,ℓ,s₀,hρ,hb0,hb1,hδ,ha₀,hℓ,?_⟩
  intro Y x h hh hs₀ hcentral hfield
  let s := (insideNodes Y x h).card
  have hs : 0 < s := by dsimp [s₀,s] at *; omega
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn₀ : n₀ ≤ s := by dsimp [s₀,s] at *; omega
  have hn₁s : (n₁:ℝ) ≤ s := by exact_mod_cast (show n₁ ≤ s by dsimp [s₀,s] at *; omega)
  have hsρ : 8*(ρ:ℝ) ≤ s := by have := (le_max_left _ _).trans_lt hn₁; linarith
  have hsa : 1 < a₀*(s:ℝ) := by
    have hn := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn₁
    have hns : 1/a₀ < (s:ℝ) := hn.trans_le hn₁s
    simpa only [mul_comm] using (div_lt_iff₀ ha₀).mp hns
  have hsG : 2 ≤ 3*(s:ℝ)/(64*(ρ:ℝ)*(ρ+1)) := by
    have hn := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn₁
    have hns : 128*(ρ:ℝ)*(ρ+1)/3 < (s:ℝ) := hn.trans_le hn₁s
    rw [le_div_iff₀ (by positivity : 0 < 64*(ρ:ℝ)*(ρ+1))]
    linarith
  let G := goodBoxes Y x h ρ
  have hGbound : 3*(s:ℝ)/(64*(ρ:ℝ)*(ρ+1)) ≤ (G.card:ℝ) := by
    have he := goodBoxes_card_lower Y x h ρ hh hs hρ hcentral
    change 3*(s:ℝ)/(32*ρ*(ρ+1))-2 ≤ (G.card:ℝ) at he
    have hh : 3*(s:ℝ)/(32*ρ*(ρ+1))=2*(3*(s:ℝ)/(64*ρ*(ρ+1))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hh] at he
    linarith
  obtain ⟨r,hrq,hr⟩ := exists_large_residue_class G q hq
  let J := G.filter (fun i => i %q=r)
  let K := J.card
  have hKbound : a₀*(s:ℝ) ≤ (K:ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hGbound hqR.le
    have he : (3*(s:ℝ)/(64*(ρ:ℝ)*(ρ+1)))/(q:ℝ)=a₀*(s:ℝ) := by
      dsimp [a₀]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he] at hdiv
    exact hdiv.trans hr
  have hK : 0 < K := by
    have : (0:ℝ) < K := (by linarith : 0 < a₀*(s:ℝ)).trans_le hKbound
    exact_mod_cast this
  let e : Fin K→ℕ := J.orderEmbOfFin rfl
  have hemem (i : Fin K) : e i∈J := J.orderEmbOfFin_mem rfl i
  have hemono : StrictMono e := (J.orderEmbOfFin rfl).strictMono
  have hegood (i : Fin K) : e i∈G := (mem_filter.mp (hemem i)).1
  have hemod (i j : Fin K) : e i %q=e j %q := by
    exact (mem_filter.mp (hemem i)).2.trans (mem_filter.mp (hemem j)).2.symm
  have heindex (i : Fin K) : e i < numberOfBoxes s ρ :=
    mem_range.mp (mem_filter.mp (hegood i)).1
  let c := fun i => boxCenter s ρ (e i)
  have hc (i : Fin K) : |2*c i/(s:ℝ)| ≤ 1/4 :=
    (box_geometry s ρ (e i) hs hρ (heindex i)).2.2
  have hgood (i : Fin K) : (countingNodes Y x h (2*c i/(s:ℝ)) ρ).card ≤ 2*ρ+1 :=
    (mem_filter.mp (hegood i)).2
  have hdata (i : Fin K) := hlocal Y x h (2*c i/(s:ℝ)) hh (hc i) hn₀ hfield (hgood i)
  choose P a b' hdeg hnode hab hlen hbox hpeak htail hzero using hdata
  have hcsep := selected_centers s ρ q K hρ hq e hemono hemod
  let L := 2*(ρ:ℝ)*q
  have hL : 0 < L := by dsimp [L]; positivity
  have htail' (i : Fin K) (z : ℝ) (hz : z∈Ioo (x-h) (x+h))
      (hfar : 2*T ≤ |(s:ℝ)*(z-x)/(2*h)-c i|) :
      |(P i).eval z| ≤ D/|(s:ℝ)*(z-x)/(2*h)-c i|^3 := by
    have he : microCoordinate s x h (2*c i/(s:ℝ)) z=(s:ℝ)*(z-x)/(2*h)-c i := by
      unfold microCoordinate
      field_simp
    have ht := htail i z hz

    rw [he] at ht
    exact ht hfar
  have hpeak' (i : Fin K) (ξ : ℝ) (hξ : ξ∈Icc (a i) (b' i)) :
      8*(H+1)-1 ≤ (P i).eval (x+2*h*(c i+ξ)/(s:ℝ)) := by
    have hp := hpeak i ξ hξ
    have he : x+h*(2*c i/(s:ℝ)+2*ξ/(s:ℝ))=x+2*h*(c i+ξ)/(s:ℝ) := by ring
    change 8*(H+1)-1  ≤  (P i).eval
      (x+h*(2*c i/(s:ℝ)+2*ξ/(s:ℝ))) at hp
    rwa [he] at hp
  have hzero' (i : Fin K) (z : ℝ) (hz : z∈Y) (hzout : z∉Ioo (x-h) (x+h)) : (P i).eval z=0 := by
    apply hzero i z
    apply Finset.mem_sdiff.mpr
    refine ⟨hz,?_⟩
    intro hi
    exact hzout (mem_filter.mp hi).2
  obtain ⟨F,α,β,hFdeg,hFnode,hαβ,horder,hinside,hlength,hnroot,hFpeak,hFsign⟩ :=
    assemble_packet_family Y x h s K hh hs hK H ρ ℓ T D L (by linarith)
      hρR hℓ hT hD.le hL hqT hqρ hcross hsρ c P a b' hc hcsep.1 hcsep.2
      hdeg hnode hab hlen hbox hpeak' htail' hzero'
  exact ⟨K,F,α,β,hK,hKbound,hFdeg,hFnode,hαβ,horder,hinside,hlength,hnroot,hFpeak,hFsign⟩

end Erdos1152.V5
end
end

section
open Set MeasureTheory Metric Filter
open scoped ENNReal

namespace Erdos1152

theorem finite_disjoint_intervals {a b : ℝ} (hab : a < b) (P : ℝ → ℝ → Prop)
    (hP : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ ε > (0 : ℝ),
      ∃ r : ℝ, 0 < r ∧ r  ≤  ε ∧ P x r) :
    ∃ s : Finset (ℝ × ℝ),
      (∀ z ∈ s, 0 < z.2 ∧ P z.1 z.2 ∧ Icc (z.1 - z.2) (z.1 + z.2)  ⊆  Ioo a b) ∧
      (s : Set (ℝ × ℝ)).Pairwise (fun z w => Disjoint (Icc (z.1 - z.2) (z.1 + z.2))
        (Icc (w.1 - w.2) (w.1 + w.2))) ∧
      (b - a) / 2 < ∑ z ∈ s, 2 * z.2 := by
  classical
  let good := {x : ℝ | ∀ ε > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r  ≤  ε ∧ P x r}
  let t := {z : ℝ × ℝ | 0 < z.2 ∧ P z.1 z.2 ∧ closedBall z.1 z.2  ⊆  Ioo a b}
  have hcover : ∀ x ∈ Ioo a b ∩ good, ∀ ε > (0 : ℝ),
      ∃ z ∈ t, z.2  ≤  ε ∧ z.1 = x := by
    rintro x ⟨hx, hg⟩ ε hε
    let d := min ε (min (x - a) (b - x) / 2)
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨r, hr, hrd, hpr⟩ := hg d hd
    refine ⟨(x, r), ⟨hr, hpr, ?_⟩, hrd.trans (min_le_left _ _), rfl⟩
    intro y hy
    rw [Real.closedBall_eq_Icc] at hy
    have hdx : d  ≤  (x - a) / 2 := (min_le_right _ _).trans (by gcongr; exact min_le_left _ _)
    have hdy : d  ≤  (b - x) / 2 := (min_le_right _ _).trans (by gcongr; exact min_le_right _ _)
    constructor <;> linarith [hy.1, hy.2, hx.1, hx.2]
  obtain ⟨u, hut, huc, hud, hucover⟩ := Vitali.exists_disjoint_covering_ae volume
    (Ioo a b ∩ good) t 3 Prod.snd Prod.fst (fun z => closedBall z.1 z.2)
    (fun _ _ => Subset.rfl) (by
      intro z hz
      rw [Real.volume_closedBall, Real.volume_closedBall]
      norm_num only [ENNReal.coe_ofNat]
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ)  ≤  3)]
      apply le_of_eq
      congr 1
      ring) (by
      intro z hz
      rw [Real.closedBall_eq_Icc, interior_Icc]
      exact nonempty_Ioo.mpr (by linarith [hz.1]))
    (fun _ _ => isClosed_closedBall) hcover
  let : Countable u := huc.to_subtype
  let B := fun z : u => closedBall z.val.1 z.val.2
  have hJ : volume (Ioo a b)  ≤  ∑' z : u, volume (B z) := by
    have hgood : ∀ᵐ x ∂volume, x ∈ Ioo a b → x ∈ good := ae_imp_of_ae_restrict hP
    have hucov : ∀ᵐ x ∂volume, x ∈ Ioo a b ∩ good → x ∈ ⋃ z ∈ u, closedBall z.1 z.2 := by
      apply ae_iff.mpr
      convert hucover using 1
      congr 1
      ext x
      simp [and_assoc]
    have hle : Ioo a b ≤ᵐ[volume] ⋃ z ∈ u, closedBall z.1 z.2 := by
      filter_upwards [hgood, hucov] with x hg hu hx
      exact hu ⟨hx, hg hx⟩
    apply (measure_mono_ae hle).trans
    rw [biUnion_eq_iUnion]
    exact measure_iUnion_le _
  have hhalf : ENNReal.ofReal ((b - a) / 2) < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  have hsum := hhalf.trans_le hJ
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hsum
  obtain ⟨F, hF⟩ := hsum
  refine ⟨F.image Subtype.val, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    simpa only [t, mem_ofPred_eq, Real.closedBall_eq_Icc] using hut w.property
  · intro z hz w hw hzw
    obtain ⟨z', _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hw
    simpa only [Real.closedBall_eq_Icc] using hud z'.property w'.property hzw
  · rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
    have hBfin (z : u) : volume (B z) ≠ ⊤ := by
      change volume (closedBall z.val.1 z.val.2) ≠ ⊤
      rw [Real.volume_closedBall]
      exact ENNReal.ofReal_ne_top
    have hsumfin : (∑ z ∈ F, volume (B z)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun z _ => hBfin z)
    have hr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hsumfin).mpr hF
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_sum (fun z _ => hBfin z)] at hr
    have hBreal (z : u) : (volume (B z)).toReal = 2 * z.val.2 := by
      change (volume (closedBall z.val.1 z.val.2)).toReal = _
      rw [Real.volume_closedBall, ENNReal.toReal_ofReal]
      have := (hut z.property).1
      positivity
    simpa only [hBreal] using hr

end Erdos1152
end

section
open Set MeasureTheory
open scoped ENNReal
open Classical

namespace Erdos1152

theorem preconnected_subset_or_frontier {J L : Set ℝ} (hJ : IsPreconnected J)
    (hJL : (J ∩ L).Nonempty) : J  ⊆  L ∨ (J ∩ frontier L).Nonempty := by
  by_cases h : (J ∩ frontier L).Nonempty
  · exact Or.inr h
  · left
    have hc : J  ⊆  interior L ∪ interior Lᶜ := by
      rw [← compl_frontier_eq_union_interior]
      intro x hx hxf
      exact h ⟨x, hx, hxf⟩
    have hd : Disjoint (interior L) (interior Lᶜ) :=
      disjoint_compl_right.mono interior_subset interior_subset
    rcases hJ.subset_or_subset isOpen_interior isOpen_interior hd hc with hleft | hright
    · exact hleft.trans interior_subset
    · obtain ⟨x, hxJ, hxL⟩ := hJL
      exact ((interior_subset (hright hxJ)) hxL).elim

theorem partition_boundary_loss (m : ℕ) (a : ℕ → ℝ)
    (hleft : a 0 = -1) (hright : a m = 1) (ε : ℝ) (hε : 0  ≤  ε)
    (hmesh : ∀ i < m, a (i + 1) - a i  ≤  ε)
    (L : Set ℝ) (hL : L  ⊆  Segment) (B : Finset ℝ)
    (hB : frontier L  ⊆  (B : Set ℝ)) :
    volume.real L  ≤ 
      volume.real (⋃ i ∈ (Finset.range m).filter
        (fun i => Ioo (a i) (a (i + 1))  ⊆  L), Ioo (a i) (a (i + 1))) +
      2 * B.card * ε := by
  classical
  let G := (Finset.range m).filter fun i => Ioo (a i) (a (i + 1))  ⊆  L
  let U := ⋃ i ∈ G, Ioo (a i) (a (i + 1))
  let Z := (Finset.range (m + 1)).image a
  let V := ⋃ b ∈ B, Icc (b - ε) (b + ε)
  have hU : U  ⊆  Segment := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact hL ((Finset.mem_filter.mp hi).2 hxi)
  have hVfin : volume V ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_biUnion_finset_le B _).trans_lt
    exact ENNReal.sum_lt_top.mpr (fun b _ => by simp)
  have hZfin : volume (Z : Set ℝ) = 0 := Z.finite_toSet.measure_zero volume
  have hsub : L  ⊆  U ∪ (V ∪ (Z : Set ℝ)) := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inr (Or.inr hxZ)
    have hxm : x ∈ Ioc (a 0) (a m) := by
      have hbounds := hL hx
      rw [hleft, hright]
      refine ⟨lt_of_le_of_ne hbounds.1 ?_, hbounds.2⟩
      intro he
      apply hxZ
      exact Finset.mem_image.mpr ⟨0, by simp, by simpa [hleft] using he⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc m a hxm)
    have hi' := Finset.mem_range.mp hi
    have hxi' : x ∈ Ioo (a i) (a (i + 1)) := by
      refine ⟨hxi.1, lt_of_le_of_ne hxi.2 ?_⟩
      intro he
      apply hxZ
      exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), he.symm⟩
    rcases preconnected_subset_or_frontier isPreconnected_Ioo ⟨x, hxi', hx⟩ with hgood | hbad
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hgood⟩, hxi'⟩)
    · obtain ⟨b, hb, hbL⟩ := hbad
      refine Or.inr (Or.inl (mem_iUnion₂.mpr ⟨b, hB hbL, ?_⟩))
      have hm := hmesh i hi'
      constructor <;> linarith [hxi'.1, hxi'.2, hb.1, hb.2]
  have hVbound : volume.real V  ≤  2 * B.card * ε := by
    have hvlen (b : ℝ) : volume.real (Icc (b - ε) (b + ε)) = 2 * ε := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    calc
      _  ≤  ∑ b ∈ B, volume.real (Icc (b - ε) (b + ε)) := measureReal_biUnion_finset_le _ _
      _ = _ := by simp only [hvlen, Finset.sum_const, nsmul_eq_mul]; ring
  have hUfin : volume U ≠ ⊤ := measure_ne_top_of_subset hU (by simp [Segment])
  have hVUfin : volume (V ∪ (Z : Set ℝ)) ≠ ⊤ :=
    measure_union_ne_top hVfin (by rw [hZfin]; exact ENNReal.zero_ne_top)
  have htotalfin := measure_union_ne_top hUfin hVUfin
  have hmeasure := measureReal_mono hsub htotalfin
  have hu := measureReal_union_le U (V ∪ (Z : Set ℝ)) (μ := volume)
  have hv := measureReal_union_le V (Z : Set ℝ) (μ := volume)
  have hZreal : volume.real (Z : Set ℝ) = 0 := by simp [measureReal_def, hZfin]
  change volume.real L  ≤  volume.real U + _
  linarith

theorem ordered_cells_disjoint (a : ℕ → ℝ) (ha : StrictMono a) :
    Pairwise (fun i j => Disjoint (Ioo (a i) (a (i + 1))) (Ioo (a j) (a (j + 1)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hxi.2, hxj.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hxj.2, hxi.1]

theorem exists_uniform_partition (B : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ a : ℕ → ℝ, 0 < m ∧ StrictMono a ∧ a 0 = -1 ∧ a m = 1 ∧
      ∀ L : Set ℝ, L  ⊆  Segment →
        (∃ T : Finset ℝ, frontier L  ⊆  (T : Set ℝ) ∧ T.card  ≤  B) →
        volume.real L <
          volume.real (⋃ i ∈ (Finset.range m).filter
            (fun i => Ioo (a i) (a (i + 1))  ⊆  L), Ioo (a i) (a (i + 1))) + δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (4 * (B + 1 : ℝ)) by positivity)
  let m := n + 1
  let a := fun i : ℕ => -1 + 2 * i / (m : ℝ)
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have ha : StrictMono a := by
    intro i j hij
    dsimp [a]
    have ht : (2 : ℝ) * i / m < 2 * j / m :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hij (by decide : 0 < 2)) hm
    linarith
  have hleft : a 0 = -1 := by simp [a]
  have hright : a m = 1 := by dsimp [a]; field_simp; ring
  refine ⟨m, a, by omega, ha, hleft, hright, fun L hL hB => ?_⟩
  obtain ⟨T, hT, hTB⟩ := hB
  have hmesh (i : ℕ) (_ : i < m) : a (i + 1) - a i  ≤  2 / (m : ℝ) := by
    dsimp [a]
    push_cast
    apply le_of_eq
    ring
  have hb := partition_boundary_loss m a hleft hright (2 / m) (by positivity) hmesh L hL T hT
  have hsmall : 2 * (T.card : ℝ) * (2 / (m : ℝ)) < δ := by
    have hcast : (T.card : ℝ)  ≤  B := by exact_mod_cast hTB
    have hn' : 1 / (m : ℝ) < δ / (4 * (B + 1 : ℝ)) := by simpa [m] using hn
    have hmul := (lt_div_iff₀ (show 0 < 4 * (B + 1 : ℝ) by positivity)).mp hn'
    have hpos : 0 < 1 / (m : ℝ) := by positivity
    rw [show (2 : ℝ) / m = 2 * (1 / m) by ring]
    nlinarith
  linarith

end Erdos1152
end

section
open Set MeasureTheory
open scoped ENNReal
open Classical

namespace Erdos1152

theorem partition_contraction (m : ℕ) (a : ℕ → ℝ) (ha : StrictMono a)
    (L K : Set ℝ) (hL : L  ⊆  Segment) (hK : K  ⊆  L) (hKm : MeasurableSet K)
    (θ : ℝ) (hθ : 0  ≤  θ)
    (hcell : ∀ i < m, volume.real (K ∩ Ioo (a i) (a (i + 1)))  ≤ 
      (1 - θ) * volume.real (Ioo (a i) (a (i + 1))))
    (hcover : 3 / 4 * volume.real L  ≤ 
      volume.real (⋃ i ∈ (Finset.range m).filter
        (fun i => Ioo (a i) (a (i + 1))  ⊆  L), Ioo (a i) (a (i + 1)))) :
    volume.real K  ≤  (1 - 3 * θ / 4) * volume.real L := by
  let G := (Finset.range m).filter fun i => Ioo (a i) (a (i + 1))  ⊆  L
  let J := fun i => Ioo (a i) (a (i + 1))
  let E := ⋃ i ∈ G, J i \ K
  have hJfin (i : ℕ) : volume (J i) ≠ ⊤ := by simp [J]
  have hdis : PairwiseDisjoint (G : Set ℕ) J := by
    intro i _ j _ hij
    exact ordered_cells_disjoint a ha hij
  have hdisE : PairwiseDisjoint (G : Set ℕ) (fun i => J i \ K) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono sdiff_subset sdiff_subset
  have hEsum : volume.real E = ∑ i ∈ G, volume.real (J i \ K) := by
    exact measureReal_biUnion_finset hdisE (fun i _ => measurableSet_Ioo.diff hKm)
      (fun i _ => measure_ne_top_of_subset sdiff_subset (hJfin i))
  have hJsum : volume.real (⋃ i ∈ G, J i) = ∑ i ∈ G, volume.real (J i) :=
    measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ioo) (fun i _ => hJfin i)
  have hremove : θ * volume.real (⋃ i ∈ G, J i)  ≤  volume.real E := by
    rw [hEsum, hJsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hci := hcell i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have heq := measureReal_inter_add_sdiff (μ := volume) (s := J i) hKm (hJfin i)
    rw [inter_comm] at heq
    dsimp [J] at heq ⊢
    linarith
  have hLfin : volume L ≠ ⊤ := measure_ne_top_of_subset hL (by simp [Segment])
  have hsub : E  ⊆  L \ K := by
    intro x hx
    obtain ⟨i, hi, hxJ, hxK⟩ := mem_iUnion₂.mp hx
    exact ⟨(Finset.mem_filter.mp hi).2 hxJ, hxK⟩
  have hupper := measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hLfin)
  rw [measureReal_sdiff hK hKm hLfin] at hupper
  have hcov : 3 / 4 * volume.real L  ≤  volume.real (⋃ i ∈ G, J i) := hcover
  have := mul_le_mul_of_nonneg_left hcov hθ
  nlinarith

end Erdos1152
end

section
open Set MeasureTheory Polynomial

namespace Erdos1152

def IntervalAmplification (X : NodeArray) (r : ℕ → ℕ) (H c : ℝ) (N : ℕ) : Prop :=
  ∀ S : Stage X, S.Above N → ∀ a b : ℝ, -1  ≤  a → a < b → b  ≤  1 →
    ∃ T : Stage X, S.Extends T ∧ T.Above N ∧
      ∀ p : ℕ → ℝ[X], T.Fits r p →
        volume.real (commonLowSet T.rows p H ∩ Ioo a b)  ≤ 
          (1 - c) * volume.real (Ioo a b)

theorem extend_over_intervals {ι : Type*} (X : NodeArray) (r : ℕ → ℕ) (H c : ℝ) (N : ℕ)
    (hamp : IntervalAmplification X r H c N) (S : Stage X) (hS : S.Above N)
    (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, -1  ≤  a i ∧ a i < b i ∧ b i  ≤  1) :
    ∃ T : Stage X, S.Extends T ∧ T.Above N ∧
      ∀ p : ℕ → ℝ[X], T.Fits r p → ∀ i ∈ s,
        volume.real (commonLowSet T.rows p H ∩ Ioo (a i) (b i))  ≤ 
          (1 - c) * volume.real (Ioo (a i) (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, Stage.Extends.refl S, hS, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T, hST, hT, hTp⟩ := ih (fun j hj => hab j (Finset.mem_insert_of_mem hj))
    have hi' := hab i (Finset.mem_insert_self i s)
    obtain ⟨U, hTU, hU, hUp⟩ := hamp T hT (a i) (b i) hi'.1 hi'.2.1 hi'.2.2
    refine ⟨U, hST.trans hTU, hU, fun p hp j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hUp p hp
    · apply le_trans (measureReal_mono (inter_subset_inter_left _ (hTU.lowSet_subset p H))
        (measure_ne_top_of_subset inter_subset_right (by simp)))
      exact hTp p (hp.restrict hTU) j hj

theorem one_batch (X : NodeArray) (r : ℕ → ℕ) (H c δ : ℝ) (N : ℕ)
    (hc : 0  ≤  c) (hδ : 0 < δ) (hamp : IntervalAmplification X r H c N)
    (S : Stage X) (hS : S.Above N) :
    ∃ T : Stage X, S.Extends T ∧ T.Above N ∧
      ∀ p : ℕ → ℝ[X], T.Fits r p → δ  ≤  volume.real (commonLowSet S.rows p H) →
        volume.real (commonLowSet T.rows p H)  ≤ 
          (1 - 3 * c / 4) * volume.real (commonLowSet S.rows p H) := by
  obtain ⟨m, a, hm, ha, hleft, hright, hpart⟩ :=
    exists_uniform_partition (2 + 2 * ∑ n ∈ S.rows, (n + 1 + r n)) (δ / 4) (by positivity)
  obtain ⟨T, hST, hT, hcells⟩ := extend_over_intervals X r H c N hamp S hS (Finset.range m)
    a (fun i => a (i + 1)) (by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      refine ⟨?_, ha (Nat.lt_succ_self i), ?_⟩
      · rw [← hleft]
        exact ha.monotone (Nat.zero_le i)
      · rw [← hright]
        exact ha.monotone (by omega))
  refine ⟨T, hST, hT, fun p hp hsize => ?_⟩
  have hcover := hpart (commonLowSet S.rows p H) inter_subset_left
    (S.boundary_cover r p (hp.restrict hST) H)
  apply partition_contraction m a ha (commonLowSet S.rows p H) (commonLowSet T.rows p H)
    inter_subset_left (hST.lowSet_subset p H) (commonLowSet_measurable _ _ _) c hc
    (fun i hi => hcells p hp i (Finset.mem_range.mpr hi))
  linarith

end Erdos1152
end

section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace Erdos1152

private theorem finite_interval_loss {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (J K : Set ℝ) (hJfin : volume J ≠ ⊤) (hKm : MeasurableSet K)
    (hsub : ∀ i ∈ s, Ioo (a i) (b i)  ⊆  J)
    (hd : PairwiseDisjoint (s : Set ι) (fun i => Ioo (a i) (b i))) (c : ℝ)
    (hlow : ∀ i ∈ s, volume.real (K ∩ Ioo (a i) (b i))  ≤ 
      (1 - c) * volume.real (Ioo (a i) (b i))) :
    volume.real (K ∩ J)  ≤  volume.real J - c * ∑ i ∈ s, volume.real (Ioo (a i) (b i)) := by
  let E := ⋃ i ∈ s, Ioo (a i) (b i) \ K
  have hEsub : E  ⊆  J \ K := by
    rintro x hx
    obtain ⟨i, hi, hxI, hxK⟩ := mem_iUnion₂.mp hx
    exact ⟨hsub i hi hxI, hxK⟩
  have hE : volume.real E = ∑ i ∈ s, volume.real (Ioo (a i) (b i) \ K) :=
    measureReal_biUnion_finset
      (fun i hi j hj hij => (hd hi hj hij).mono sdiff_subset sdiff_subset)
      (fun _ _ => measurableSet_Ioo.diff hKm)
      (fun _ _ => measure_ne_top_of_subset sdiff_subset (by simp))
  have hremove : c * ∑ i ∈ s, volume.real (Ioo (a i) (b i))  ≤  volume.real E := by
    rw [hE, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hsum := measureReal_inter_add_sdiff (μ := volume) (s := Ioo (a i) (b i)) hKm (by simp)
    rw [inter_comm] at hsum
    linarith [hlow i hi]
  have hupper := measureReal_mono hEsub (measure_ne_top_of_subset sdiff_subset hJfin)
  have htotal := measureReal_inter_add_sdiff (μ := volume) (s := J) hKm hJfin
  rw [inter_comm] at htotal
  linarith

theorem intervalAmplification_of_localData (X : NodeArray) (r : ℕ → ℕ) (H c : ℝ)
    (hc : 0  ≤  c)
    (hlocal : ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ ε > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h  ≤  ε ∧ LocalIntervalData X r H c (x - h) (x + h))
    (N : ℕ) : IntervalAmplification X r H (c / 2) N := by
  intro S hS a b ha hab hb
  have hJsub : Ioo a b  ⊆  Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb
  have hlocalJ := ae_restrict_of_ae_restrict_of_subset hJsub hlocal
  obtain ⟨s, hs, hd, hlength⟩ := finite_disjoint_intervals hab
    (fun x h => LocalIntervalData X r H c (x - h) (x + h)) hlocalJ
  have hstep : ∀ T : Stage X, T.Above N → ∀ z ∈ s,
      ∃ U : Stage X, T.Extends U ∧ U.Above N ∧
        ∀ p : ℕ → ℝ[X], U.Fits r p →
          volume.real (commonLowSet U.rows p H ∩ Ioo (z.1 - z.2) (z.1 + z.2))  ≤ 
            (1 - c) * volume.real (Ioo (z.1 - z.2) (z.1 + z.2)) := by
    intro T hT z hz
    exact LocalIntervalData.extend X r H c _ _ (hs z hz).2.1 N T hT
  have hbuild (F : Finset (ℝ × ℝ)) (hF : F  ⊆  s) :
      ∃ T : Stage X, S.Extends T ∧ T.Above N ∧
        ∀ p : ℕ → ℝ[X], T.Fits r p → ∀ z ∈ F,
          volume.real (commonLowSet T.rows p H ∩ Ioo (z.1 - z.2) (z.1 + z.2))  ≤ 
            (1 - c) * volume.real (Ioo (z.1 - z.2) (z.1 + z.2)) := by
    classical
    induction F using Finset.induction_on with
    | empty => exact ⟨S, Stage.Extends.refl S, hS, by simp⟩
    | @insert z F hz ih =>
      obtain ⟨T, hST, hT, hpT⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hF)
      obtain ⟨U, hTU, hU, hpU⟩ := hstep T hT z (hF (Finset.mem_insert_self _ _))
      refine ⟨U, hST.trans hTU, hU, fun p hp w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hpU p hp
      · apply le_trans (measureReal_mono (inter_subset_inter_left _ (hTU.lowSet_subset p H))
          (measure_ne_top_of_subset inter_subset_right (by simp)))
        exact hpT p (hp.restrict hTU) w hw
  obtain ⟨T, hST, hT, hpT⟩ := hbuild s (Finset.Subset.refl _)
  refine ⟨T, hST, hT, fun p hp => ?_⟩
  have hbound := finite_interval_loss s (fun z => z.1 - z.2) (fun z => z.1 + z.2)
    (Ioo a b) (commonLowSet T.rows p H) (by simp) (commonLowSet_measurable _ _ _)
    (fun z hz => Ioo_subset_Icc_self.trans (hs z hz).2.2)
    (fun z hz w hw hzw => (hd hz hw hzw).mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    c (hpT p hp)
  have hsum : (∑ z ∈ s, volume.real (Ioo (z.1 - z.2) (z.1 + z.2))) =
      ∑ z ∈ s, 2 * z.2 := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [Real.volume_real_Ioo_of_le (by linarith [(hs z hz).1])]
    ring
  rw [hsum] at hbound
  rw [Real.volume_real_Ioo_of_le hab.le] at hbound ⊢
  have := mul_le_mul_of_nonneg_left hlength.le hc
  nlinarith

end Erdos1152
end

section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace Erdos1152

theorem exists_small_low_stage (X : NodeArray) (r : ℕ → ℕ) (H c δ : ℝ) (N : ℕ)
    (hc : 0 < c) (hc1 : c  ≤  1) (hδ : 0 < δ)
    (hamp : IntervalAmplification X r H c N) :
    ∃ S : Stage X, S.Above N ∧ ∀ p : ℕ → ℝ[X], S.Fits r p →
      volume.real (commonLowSet S.rows p H) < δ := by
  let q := 1 - 3 * c / 4
  have hq0 : 0  ≤  q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hstage (k : ℕ) : ∃ S : Stage X, S.Above N ∧ ∀ p : ℕ → ℝ[X], S.Fits r p →
      volume.real (commonLowSet S.rows p H) < δ ∨
      volume.real (commonLowSet S.rows p H)  ≤  2 * q ^ k := by
    induction k with
    | zero =>
      refine ⟨Stage.empty X, by simp [Stage.Above, Stage.empty], fun p _ => Or.inr ?_⟩
      norm_num [Stage.empty, commonLowSet, Segment, Real.volume_real_Icc]
    | succ k ih =>
      obtain ⟨S, hS, hpS⟩ := ih
      obtain ⟨T, hST, hT, hpT⟩ := one_batch X r H c δ N hc.le hδ hamp S hS
      refine ⟨T, hT, fun p hp => ?_⟩
      have hmono := measureReal_mono (hST.lowSet_subset p H) (commonLowSet_measure_ne_top _ _ _)
      by_cases hsmall : volume.real (commonLowSet S.rows p H) < δ
      · exact Or.inl (hmono.trans_lt hsmall)
      · right
        have hbound := (hpS p (hp.restrict hST)).resolve_left hsmall
        have hstep := hpT p hp (le_of_not_gt hsmall)
        change volume.real (commonLowSet T.rows p H)  ≤  2 * q ^ (k + 1)
        calc
          _  ≤  q * volume.real (commonLowSet S.rows p H) := hstep
          _  ≤  q * (2 * q ^ k) := mul_le_mul_of_nonneg_left hbound hq0
          _ = _ := by rw [pow_succ]; ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity) hq1
  obtain ⟨S, hS, hpS⟩ := hstage k
  refine ⟨S, hS, fun p hp => ?_⟩
  rcases hpS p hp with h | h
  · exact h
  · linarith

theorem finiteObstruction_of_intervalAmplification (X : NodeArray) (r : ℕ → ℕ)
    (H c : ℝ) (N : ℕ) (hc : 0 < c) (hc1 : c  ≤  1)
    (hamp : IntervalAmplification X r H c N) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ g : ContinuousFunction, ‖g‖  ≤  1 ∧ FiniteObstruction X r H δ N g := by
  obtain ⟨ε, _, hε, hεδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hε0 : 0 < ε := ENNReal.ofReal_pos.mp hε
  obtain ⟨S, hS, hpS⟩ := exists_small_low_stage X r H c ε N hc hc1 hε0 hamp
  obtain ⟨g, hg, hfits⟩ := S.continuous_extension_fits r
  refine ⟨g, hg, S.rows, hS, fun p hp => ?_⟩
  have hsmall := hpS p (hfits p hp)
  apply lt_trans _ hεδ
  apply (ENNReal.toReal_lt_toReal (commonLowSet_measure_ne_top _ _ _) ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hε0.le, measureReal_def] using hsmall

theorem finiteAmplification_of_intervalAmplification (X : NodeArray) (r : ℕ → ℕ)
    (hamp : ∀ H : ℝ, 1 < H → ∃ c : ℝ, 0 < c ∧ c  ≤  1 ∧
      ∀ N : ℕ, IntervalAmplification X r H c N) : FiniteAmplification X r := by
  intro H hH δ hδ N
  obtain ⟨c, hc, hc1, hlocal⟩ := hamp H hH
  exact finiteObstruction_of_intervalAmplification X r H c N hc hc1 (hlocal N) δ hδ

end Erdos1152
end

section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace Erdos1152

theorem finiteObstruction_translate (X : NodeArray) (r : ℕ → ℕ)
    {H M ε : ℝ} {δ : ℝ≥0∞} {N : ℕ} {g : ContinuousFunction} (h : ℝ[X])
    (hg : FiniteObstruction X r H δ (max N h.natDegree) g)
    (hε : 0 < ε) (hH : M + ‖h.toContinuousMapOn Segment‖  ≤  ε * H) :
    FiniteObstruction X r M δ N (h.toContinuousMapOn Segment + ε • g) := by
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨s, fun n hn => (le_max_left _ _).trans (hs n hn), ?_⟩
  intro p hp
  let q := fun n => ε⁻¹ • (p n - h)
  have hq : ∀ n ∈ s, X.Interpolates r g n (q n) := by
    intro n hn
    have hdegree : h.natDegree  ≤  n + 1 + r n := by
      have := (le_max_right N h.natDegree).trans (hs n hn)
      omega
    refine ⟨?_, ?_⟩
    · apply (natDegree_smul_le _ _).trans
      simpa only [max_self] using natDegree_sub_le_of_le (hp n hn).1 hdegree
    · intro i
      have he := (hp n hn).2 i
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
        toContinuousMapOn_apply, toContinuousMap_apply, smul_eq_mul] at he
      simp only [q, eval_smul, eval_sub, smul_eq_mul, he]
      field_simp
      ring
  apply lt_of_le_of_lt (measure_mono ?_) (hg q hq)
  rintro x ⟨hx, hpx⟩
  refine ⟨hx, fun n hn => ?_⟩
  have hh : |h.eval x|  ≤  ‖h.toContinuousMapOn Segment‖ :=
    ContinuousMap.norm_coe_le_norm (h.toContinuousMapOn Segment) ⟨x, hx⟩
  have hb : |(p n).eval x - h.eval x|  ≤  ε * H :=
    (abs_sub _ _).trans ((add_le_add (hpx n hn) hh).trans hH)
  change |(ε⁻¹ • (p n - h)).eval x|  ≤  H
  simp only [eval_smul, eval_sub, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hε]
  exact (inv_mul_le_iff₀ hε).2 hb

theorem dense_finiteObstruction_interior (X : NodeArray) (r : ℕ → ℕ)
    (hamp : FiniteAmplification X r) (M : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) (N : ℕ) :
    Dense (interior {f | FiniteObstruction X r M δ N f}) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro η hη
  obtain ⟨h, hh⟩ := exists_polynomial_near_continuousMap (-1) 1 f (η / 2) (by linarith)
  let ε := η / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨H, hH⟩ := exists_gt (max 1 ((M + 1 + ‖h.toContinuousMapOn Segment‖) / ε))
  have hH1 : 1 < H := (le_max_left _ _).trans_lt hH
  have hHM : M + 1 + ‖h.toContinuousMapOn Segment‖  ≤  ε * H := by
    have hb := (le_max_right _ _).trans_lt hH
    exact (div_lt_iff₀ hε).mp hb |>.le.trans_eq (mul_comm _ _)
  obtain ⟨g, hg, hgood⟩ := hamp H hH1 δ hδ (max N h.natDegree)
  let f' := h.toContinuousMapOn Segment + ε • g
  have hgood' : FiniteObstruction X r (M + 1) δ N f' :=
    finiteObstruction_translate X r h hgood hε hHM
  refine ⟨f', finiteObstruction_interior X r hgood' (by linarith), ?_⟩
  have hnorm : ‖ε • g‖  ≤  ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  have htriangle : ‖f' - f‖  ≤  ‖h.toContinuousMapOn Segment - f‖ + ‖ε • g‖ := by
    calc
      _ = ‖(h.toContinuousMapOn Segment - f) + ε • g‖ := by congr 1; dsimp [f']; abel
      _  ≤  _ := norm_add_le _ _
  rw [dist_comm, dist_eq_norm]
  dsimp [ε] at hnorm
  linarith

end Erdos1152
end

section
open Polynomial MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Erdos1152

theorem exists_all_finiteObstructions (X : NodeArray) (r : ℕ → ℕ)
    (hamp : FiniteAmplification X r) :
    ∃ f : ContinuousFunction, ∀ M N k : ℕ,
      FiniteObstruction X r M ((k + 1 : ℝ≥0∞)⁻¹) N f := by
  let U : ℕ × ℕ × ℕ → Set ContinuousFunction := fun i =>
    interior {f | FiniteObstruction X r i.1 ((i.2.2 + 1 : ℝ≥0∞)⁻¹) i.2.1 f}
  have hopen : ∀ i, IsOpen (U i) := fun _ => isOpen_interior
  have hdense : ∀ i, Dense (U i) := fun i =>
    dense_finiteObstruction_interior X r hamp i.1 (ENNReal.inv_pos.mpr (by simp)) i.2.1
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨f, fun M N k => ?_⟩
  change f ∈ {g | FiniteObstruction X r M ((k + 1 : ℝ≥0∞)⁻¹) N g}
  exact interior_subset (mem_iInter.mp hf (M, N, k))

theorem common_tail_null (X : NodeArray) (r : ℕ → ℕ) (f : ContinuousFunction)
    (hf : ∀ M N k : ℕ, FiniteObstruction X r M ((k + 1 : ℝ≥0∞)⁻¹) N f)
    (p : ℕ → ℝ[X]) (hp : ∀ n, X.Interpolates r f n (p n)) (M N : ℕ) :
    volume (Segment ∩ {x | ∀ n  ≥  N, |(p n).eval x|  ≤  (M : ℝ)}) = 0 := by
  by_contra hzero
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hzero
  obtain ⟨s, hs, hf⟩ := hf M N k
  have hbound := hf p (fun n _ => hp n)
  have hsub : Segment ∩ {x | ∀ n  ≥  N, |(p n).eval x|  ≤  (M : ℝ)}  ⊆ 
      commonLowSet s p M := by
    rintro x ⟨hx, hpx⟩
    exact ⟨hx, fun n hn => hpx n (hs n hn)⟩
  have hi : (k + 1 : ℝ≥0∞)⁻¹  ≤  (k : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (le_add_of_nonneg_right zero_le_one)
  exact (lt_irrefl _ ((measure_mono hsub).trans_lt (hbound.trans_le hi) |>.trans hk))

theorem ae_unbounded_of_finiteAmplification (X : NodeArray) (r : ℕ → ℕ)
    (hamp : FiniteAmplification X r) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment, ∀ M N : ℕ,
        ∃ n  ≥  N, (M : ℝ) < |(p n).eval x| := by
  obtain ⟨f, hf⟩ := exists_all_finiteObstructions X r hamp
  refine ⟨f, fun p hp => ?_⟩
  apply ae_all_iff.mpr
  intro M
  apply ae_all_iff.mpr
  intro N
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  apply ae_iff.mpr
  apply measure_mono_null _ (common_tail_null X r f hf p hp M N)
  intro x hx
  simp only [mem_ofPred_eq, Classical.not_imp, not_exists, not_and, not_lt] at hx
  exact hx

theorem limsup_eq_top_of_unbounded (u : ℕ → ℝ)
    (hu : ∀ M N : ℕ, ∃ n  ≥  N, (M : ℝ) < u n) :
    limsup (fun n => (u n : EReal)) atTop = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro y
  obtain ⟨M, hM⟩ := exists_nat_gt y
  have hf : ∃ᶠ n in atTop, ((M : ℝ) : EReal)  ≤  (u n : EReal) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, hu⟩ := hu M N
    exact ⟨n, hn, by exact_mod_cast hu.le⟩
  exact (EReal.coe_lt_coe_iff.mpr hM).trans_le (le_limsup_of_frequently_le hf)

theorem ae_limsup_eq_top_of_finiteAmplification (X : NodeArray) (r : ℕ → ℕ)
    (hamp : FiniteAmplification X r) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ := by
  obtain ⟨f, hf⟩ := ae_unbounded_of_finiteAmplification X r hamp
  refine ⟨f, fun p hp => ?_⟩
  filter_upwards [hf p hp] with x hx
  exact limsup_eq_top_of_unbounded _ hx

end Erdos1152
end

section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos1152

theorem finiteAmplification_of_localAmplification (X : NodeArray) (r : ℕ → ℕ)
    (hlocal : LocalAmplification X r) : FiniteAmplification X r := by
  apply finiteAmplification_of_intervalAmplification X r
  intro H hH
  obtain ⟨c, hc, hc1, hlocalH⟩ := hlocal H hH
  refine ⟨c / 2, by positivity, by linarith, fun N => ?_⟩
  exact intervalAmplification_of_localData X r H c hc.le hlocalH N

theorem ae_limsup_eq_top_of_localAmplification (X : NodeArray) (r : ℕ → ℕ)
    (hlocal : LocalAmplification X r) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ :=
  ae_limsup_eq_top_of_finiteAmplification X r
    (finiteAmplification_of_localAmplification X r hlocal)

theorem ae_limsup_eq_top_of_cardinalGrowth_minimal (X : NodeArray) (r : ℕ → ℕ)
    (A : Set ℝ) (hR : RemezChebyshevInequality)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (hg : CardinalGrowthCover X A) (hm : LocalAmplificationMinimal X r A) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ :=
  ae_limsup_eq_top_of_localAmplification X r
    (localAmplification_of_above_minimal X r A
      (localAmplificationAbove_of_cardinalGrowthCover X r hR hr A hg) hm)

end Erdos1152
end

section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace Erdos1152

theorem ae_limsup_eq_top_of_cardinalGrowth_minimal_coarse
    (X : NodeArray) (r : ℕ → ℕ) (A : Set ℝ)
    (hr : Tendsto (fun n => (r n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
    (hg : CardinalGrowthCover X A) (hm : LocalAmplificationMinimal X r A) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ := by
  apply ae_limsup_eq_top_of_localAmplification X r
  exact localAmplification_of_above_minimal X r A
    (localAmplificationAbove_of_cardinalGrowthCover_coarse X r hr A hg) hm

end Erdos1152
end

section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos1152.V4

theorem ae_limsup_eq_top_of_canonical_minimal
    (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ)/(n+1 : ℝ)) atTop (𝓝 0))
    (hm : LocalAmplificationMinimal X r (canonicalHighRegion X)) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ := by
  exact ae_limsup_eq_top_of_cardinalGrowth_minimal_coarse X r
    (canonicalHighRegion X) hr (cardinalGrowthCover_canonical X) hm

end Erdos1152.V4
end

section
noncomputable section
open scoped Topology Real
open Real Set Filter Polynomial MeasureTheory Finset
namespace Erdos1152.V5
open V4

theorem low_measure_of_fin_family
    (Y : Finset ℝ) (F : ℝ[X]) (K d : ℕ) (a b : Fin K→ℝ)
    (α β H ℓ c : ℝ) (hαβ : α<β) (hℓ : 0 ≤ ℓ)
    (hF : F.natDegree ≤ Y.card+d)
    (hab : ∀i,a i < b i) (horder : ∀i j,i < j→b i ≤ a j)
    (hinside : ∀i,Ioo (a i) (b i) ⊆ Ioo α β)
    (hlen : ∀i,ℓ ≤ b i-a i)
    (hnode : ∀i,∀z∈Ioo (a i) (b i),(nodePolynomial Y).eval z≠0)
    (hpeak : ∀i,∀z∈Ioo (a i) (b i),H < |F.eval z|)
    (hsign : ∀i,∀z∈Ioo (a i) (b i),0 < (-1:ℝ)^i.val*(F.eval z/(nodePolynomial Y).eval z))
    (hbudget : 2*c*(β-α) ≤ ((K:ℝ)-d-1)*ℓ) :
    ∀p:ℝ[X],p.natDegree ≤ Y.card+d→(∀z∈Y,p.eval z=F.eval z)→
      volume.real ({z | |p.eval z| ≤ H}∩Ioo α β) ≤ (1-c)*volume.real (Ioo α β) := by
  let a' := fun i:ℕ => if hi:i < K then a ⟨i,hi⟩ else 0
  let b' := fun i:ℕ => if hi:i < K then b ⟨i,hi⟩ else 0
  apply V3.low_measure_of_alternating_polynomial Y F K d a' b' α β H ℓ c hαβ hℓ hF
  · intro i hi
    simpa [a',b',hi] using hab ⟨i,hi⟩
  · intro i hi j hj hij
    simpa [a',b',hi,hj] using horder ⟨i,hi⟩ ⟨j,hj⟩ hij
  · intro i hi
    simpa [a',b',hi] using hinside ⟨i,hi⟩
  · intro i hi
    simpa [a',b',hi] using hlen ⟨i,hi⟩
  · intro i hi
    simpa [a',b',hi] using hnode ⟨i,hi⟩
  · intro i hi
    simpa [a',b',hi] using hpeak ⟨i,hi⟩
  · intro i hi
    simpa [a',b',hi] using hsign ⟨i,hi⟩
  · exact hbudget

theorem localAmplificationMinimal_canonical (X : NodeArray) (r : ℕ→ℕ)
    (hr : Tendsto (fun n => (r n:ℝ)/(n+1:ℝ)) atTop (𝓝 0)) :
    LocalAmplificationMinimal X r (canonicalHighRegion X) := by
  intro H hH
  obtain ⟨ρ,b,δ,a,ℓ,s₀,hρ,hb0,hb1,hδ,ha,hℓ,hfamily⟩ := actual_weighted_family H hH
  let c := min (1/2:ℝ) (a*ℓ/8)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcA : c ≤ a*ℓ/8 := min_le_right _ _
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [ae_minimum_choose_field_scale X r hr ρ hρ b δ hb0 hb1 hδ] with x hx
  intro hnot ε hε
  obtain ⟨h,hh,hεh,hleft,hright,hm,hrows⟩ := hx hnot ε hε
  refine ⟨h,hh,hεh,?_⟩
  intro S N₀
  obtain ⟨hgeo,hsinf,hexcess⟩ := hrows S
  let s := fun j => (insideNodes (unassignedNodes X S (canonicalRows X j)) x h).card
  let d := fun j => r (canonicalRows X j)+S.card
  have hsmall : Tendsto (fun j => ((d j:ℝ)+1)/(s j:ℝ)) atTop (𝓝 0) := by
    have hone := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hsinf
    have hhlim := hexcess.add hone
    convert hhlim using 1
    · ext j
      dsimp [d,s]
      push_cast
      ring
    · ring
  have hlater : ∀ᶠj in atTop,N₀ ≤ canonicalRows X j :=
    (canonicalRows_tendsto X).eventually_ge_atTop N₀
  have hlenough : ∀ᶠj in atTop,s₀ ≤ s j := hsinf.eventually_ge_atTop s₀
  have hdsmall : ∀ᶠj in atTop,((d j:ℝ)+1)/(s j:ℝ) < a/2 :=
    hsmall.eventually_lt_const (half_pos ha)
  obtain ⟨j,hjgeo,hjrow,hjs,hjd⟩ := (hgeo.and (hlater.and (hlenough.and hdsmall))).exists
  let n := canonicalRows X j
  let Y := unassignedNodes X S n
  have hspos : 0 < (insideNodes Y x h).card := hjgeo.1
  have hsR : 0 < ((insideNodes Y x h).card:ℝ) := by exact_mod_cast hspos
  have hfield : ∀q:Fin 3,∀u∈Icc (-b) b,|finiteFieldJet q Y x h u-modelJet q u| ≤ δ :=
    fun q u hu => (hjgeo.2.2 q u hu).le
  obtain ⟨K,F,α,β,hK,hKa,hFdeg,hFnode,hαβ,horder,hinside,hlength,hnode,hpeak,hsign⟩ :=
    hfamily Y x h hh hjs hjgeo.2.1 hfield
  let v : Segment→ℝ := fun z => F.eval (z:ℝ)
  refine ⟨n,hjrow,v,?_,?_⟩
  · intro i hi
    apply hFnode
    exact (mem_unassignedNodes X S n _).mpr ⟨i,hi,rfl⟩
  · intro p hp hvalues
    have hbudgetDegree : p.natDegree ≤ Y.card+d j := by
      have hcard := unassignedNodes_card X S n
      dsimp [Y,d,n] at *
      omega
    have hvaluesY : ∀z∈Y,p.eval z=F.eval z := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := (mem_unassignedNodes X S n z).mp hz
      exact hvalues i hi
    have hFbudget : F.natDegree ≤ Y.card+d j := by omega
    let w := 2*h*ℓ/((insideNodes Y x h).card:ℝ)
    have hw : 0 < w := by dsimp [w]; positivity
    have hd : (d j:ℝ)+1 ≤ a*((insideNodes Y x h).card:ℝ)/2 := by
      have ht := (div_lt_iff₀ hsR).mp hjd
      nlinarith
    have hKgap : a*((insideNodes Y x h).card:ℝ)/2 ≤ (K:ℝ)-d j-1 := by linarith
    have htotal : 2*c*((x+h)-(x-h)) ≤ ((K:ℝ)-d j-1)*w := by
      have hm := mul_le_mul_of_nonneg_right hKgap hw.le
      have he : (a*((insideNodes Y x h).card:ℝ)/2)*w=a*h*ℓ := by dsimp [w]; field_simp
      rw [he] at hm
      have hcMul := mul_le_mul_of_nonneg_right hcA (by positivity : 0 ≤ 4*h)
      nlinarith
    exact low_measure_of_fin_family Y F K (d j) α β (x-h) (x+h) H w c
      (by linarith) hw.le hFbudget hαβ horder hinside
      (fun i => (hlength i).ge) hnode hpeak hsign htotal p hbudgetDegree hvaluesY

end Erdos1152.V5
end
end

section
open Polynomial MeasureTheory Filter
open scoped Topology
namespace Erdos1152.V5

theorem ae_limsup_eq_top
    (X : NodeArray) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ)/(n+1 : ℝ)) atTop (𝓝 0)) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n, X.Interpolates r f n (p n)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ := by
  exact V4.ae_limsup_eq_top_of_canonical_minimal X r hr
    (localAmplificationMinimal_canonical X r hr)

end Erdos1152.V5
end

section
open Polynomial MeasureTheory Filter
open scoped Topology

namespace Erdos1152.V5

noncomputable def strictEpsilonExcess (ε : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌈(n + 1 : ℝ) * |ε (n + 1)|⌉₊

theorem strictEpsilonExcess_ratio_le (ε : ℕ → ℝ) (n : ℕ) :
    (strictEpsilonExcess ε n : ℝ) / (n + 1 : ℝ)  ≤ 
      |ε (n + 1)| + 1 / (n + 1 : ℝ) := by
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hceil : (strictEpsilonExcess ε n : ℝ)  ≤ 
      (n + 1 : ℝ) * |ε (n + 1)| + 1 := by
    simpa only [strictEpsilonExcess] using
      (Nat.ceil_lt_add_one
        (mul_nonneg hN.le (abs_nonneg (ε (n + 1))))).le
  calc
    (strictEpsilonExcess ε n : ℝ) / (n + 1 : ℝ)  ≤ 
        ((n + 1 : ℝ) * |ε (n + 1)| + 1) / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right hceil hN.le
    _ = |ε (n + 1)| + 1 / (n + 1 : ℝ) := by
      field_simp [hN.ne']

theorem strictEpsilonExcess_sublinear (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (strictEpsilonExcess ε n : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => ε (n + 1)) atTop (𝓝 0) :=
    hε.comp (tendsto_add_atTop_nat 1)
  have habs : Tendsto (fun n : ℕ => |ε (n + 1)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).comp hshift
  have hinv : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n : ℕ => |ε (n + 1)| + 1 / (n + 1 : ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_add] using habs.add hinv
  exact squeeze_zero
    (fun n => div_nonneg (Nat.cast_nonneg _) (by positivity))
    (strictEpsilonExcess_ratio_le ε) hupper

theorem natDegree_le_strictEpsilonExcess (ε : ℕ → ℝ) (n : ℕ) (p : ℝ[X])
    (hdegree : WithBot.map (fun d : ℕ => (d : ℝ)) p.degree <
      (↑((n + 1 : ℝ) * (1 + ε (n + 1))) : WithBot ℝ)) :
    p.natDegree  ≤  n + 1 + strictEpsilonExcess ε n := by
  classical
  by_cases hp : p = 0
  · subst p
    simp
  have hd : (p.natDegree : ℝ) < (n + 1 : ℝ) * (1 + ε (n + 1)) := by
    simpa only [Polynomial.degree_eq_natDegree hp, Nat.cast_withBot, WithBot.map_coe,
      WithBot.coe_lt_coe] using hdegree
  have hmajor : (n + 1 : ℝ) * ε (n + 1)  ≤ 
      (n + 1 : ℝ) * |ε (n + 1)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hceil : (n + 1 : ℝ) * |ε (n + 1)|  ≤ 
      (strictEpsilonExcess ε n : ℝ) := by
    simpa only [strictEpsilonExcess] using
      Nat.le_ceil ((n + 1 : ℝ) * |ε (n + 1)|)
  have hbound : (p.natDegree : ℝ)  ≤ 
      (n + 1 : ℝ) + (strictEpsilonExcess ε n : ℝ) := by
    nlinarith
  exact_mod_cast hbound

theorem ae_limsup_eq_top_strict_epsilon
    (X : NodeArray) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ f : ContinuousFunction, ∀ p : ℕ → ℝ[X],
      (∀ n,
        WithBot.map (fun d : ℕ => (d : ℝ)) (p n).degree <
          (↑((n + 1 : ℝ) * (1 + ε (n + 1))) : WithBot ℝ) ∧
        ∀ i, (p n).eval (X.node n i : ℝ) = f (X.node n i)) →
      ∀ᵐ x ∂volume.restrict Segment,
        limsup (fun n => ((|(p n).eval x| : ℝ) : EReal)) atTop = ⊤ := by
  obtain ⟨f, hf⟩ := ae_limsup_eq_top X (strictEpsilonExcess ε)
    (strictEpsilonExcess_sublinear ε hε)
  refine ⟨f, ?_⟩
  intro p hp
  apply hf p
  intro n
  exact ⟨natDegree_le_strictEpsilonExcess ε n (p n) (hp n).1, (hp n).2⟩

end Erdos1152.V5
end

theorem Conjectures.Erdos.P1152 :
letI := Classical.propDecidable;
open Filter MeasureTheory in
open scoped Topology Polynomial in
∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
      (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
          ∀ p : ℕ → ℝ[X],
            (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
            (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
              ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
                ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  classical
  intro nodes hcard hmem ε _ hε
  let e : ∀ n : ℕ, Fin (n + 1) ≃ {x // x ∈ nodes (n + 1)} := fun n =>
    ((nodes (n + 1)).equivFinOfCardEq (hcard (n + 1))).symm
  let X : Erdos1152.NodeArray :=
    { node := fun n i => ⟨((e n i : {x // x ∈ nodes (n + 1)}) : ℝ), hmem (n + 1) _ (e n i).2⟩
      injective := fun n i j h =>
        (e n).injective (Subtype.ext (congrArg (fun s : Erdos1152.Segment => (s : ℝ)) h)) }
  obtain ⟨f, hf⟩ := Erdos1152.V5.ae_limsup_eq_top_strict_epsilon X ε hε
  have h01 : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨fun x => f (Set.projIcc (-1 : ℝ) 1 h01 x), ?_, ?_⟩
  · exact (f.continuous.comp continuous_projIcc).continuousOn
  intro p hdeg hinterp
  have key := hf (fun n => p (n + 1)) (by
    intro n
    constructor
    · have h := hdeg (n + 1) (by omega)
      by_cases hp : p (n + 1) = 0
      · rw [hp, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hp]
        simp only [Nat.cast_withBot, WithBot.map_coe, WithBot.coe_lt_coe]
        push_cast at h
        linarith
    · intro i
      have h : Polynomial.eval (((e n i : {x // x ∈ nodes (n + 1)}) : ℝ)) (p (n + 1)) =
          f (Set.projIcc (-1 : ℝ) 1 h01 (((e n i : {x // x ∈ nodes (n + 1)}) : ℝ))) :=
        hinterp (n + 1) _ (e n i).2
      rw [Set.projIcc_of_mem h01 (hmem (n + 1) _ (e n i).2)] at h
      exact h)
  filter_upwards [key] with t ht hconv
  have hshift : Filter.Tendsto (fun n => (p (n + 1)).eval t) Filter.atTop
      (nhds (f (Set.projIcc (-1 : ℝ) 1 h01 t))) :=
    hconv.comp (Filter.tendsto_add_atTop_nat 1)
  have hE : Filter.Tendsto (fun n => ((|(p (n + 1)).eval t| : ℝ) : EReal)) Filter.atTop
      (nhds ((|f (Set.projIcc (-1 : ℝ) 1 h01 t)| : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hshift.abs
  rw [hE.limsup_eq] at ht
  exact EReal.coe_ne_top _ ht
