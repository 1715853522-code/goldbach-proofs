import Mathlib
import Conjectures.JoshiAbc.ThetaRatioNorm

noncomputable section
open Filter Topology
namespace AbcTate
variable {p : ℕ} [Fact p.Prime]

private def e (q : Padic p) (n : ℕ) :=
  (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1)
private def E (q : Padic p) := 1 + 240 * ∑' n, e q n
private def u (q : Padic p) (n : ℕ) := (1-q^(n+1))^24
private def U (q : Padic p) := ∏' n, u q n

private theorem small_add {x : Padic p} (h : ‖x‖ < 1) : ‖1+x‖ = 1 := by
  have ha := IsUltrametricDist.norm_add_le_max (1 : Padic p) x
  rw [norm_one, max_eq_left h.le] at ha
  refine le_antisymm ha ?_
  by_contra! hbad
  have hb := IsUltrametricDist.norm_add_le_max (1+x) (-x)
  rw [add_neg_cancel_right, norm_one, norm_neg] at hb
  exact (not_lt_of_ge hb) (max_lt hbad h)

private theorem mul_diff {a b c d : Padic p} {s : ℝ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hab : ‖a-b‖ ≤ s) (hcd : ‖c-d‖ ≤ s) : ‖a*c-b*d‖ ≤ s := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul, norm_mul]
  exact max_le ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by simpa using hcd))
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (by simpa using hab))

private theorem pow_diff {x y : Padic p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_diff (by simpa using pow_le_one₀ (norm_nonneg x) hx (n:=n)) hy ih le_rfl

private theorem pow_succ_le (q : Padic p) (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖q^(n+1)‖ ≤ ‖q‖ := by
  rw [norm_pow, pow_succ]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq (n:=n)) (norm_nonneg q)

private theorem term_le (q : Padic p) (n : ℕ) : ‖e q n‖ ≤ ‖q‖^(n+1) := by
  rw [e, norm_mul, norm_pow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one (Padic p) ((n+1).divisors.sum (fun d => d^3))) (pow_nonneg (norm_nonneg q) (n+1))

private theorem geom (q : Padic p) (hq : ‖q‖ < 1) : Summable (fun n : ℕ => ‖q‖^(n+1)) := by
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg q) hq)

private theorem esum (q : Padic p) (hq : ‖q‖ < 1) : Summable (e q) :=
  (geom q hq).of_norm_bounded (term_le q)

private theorem enorm (q : Padic p) (hq : ‖q‖ < 1) : ‖E q‖ = 1 := by
  apply small_add
  rw [norm_mul]
  have hs : ‖∑' n, e q n‖ ≤ ‖q‖ := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg q)
    intro n
    exact (term_le q n).trans (by simpa using pow_succ_le q hq.le n)
  have hc : ‖(240 : Padic p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Padic p) 240
  exact lt_of_le_of_lt (by simpa using (mul_le_mul hc hs (norm_nonneg _) zero_le_one)) hq

private theorem ediff (x y : Padic p) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖E x - E y‖ ≤ ‖x-y‖ := by
  rw [E, E, add_sub_add_left_eq_sub, ← mul_sub, ← (esum x hx).tsum_sub (esum y hy), norm_mul]
  have hs : ‖∑' n, (e x n - e y n)‖ ≤ ‖x-y‖ := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro n
    rw [e, e, ← mul_sub, norm_mul]
    simpa only [one_mul] using mul_le_mul (IsUltrametricDist.norm_natCast_le_one (Padic p) ((n+1).divisors.sum (fun d => d^3))) (pow_diff hx.le hy.le (n+1)) (norm_nonneg _) zero_le_one
  have hc : ‖(240 : Padic p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Padic p) 240
  simpa using mul_le_mul hc hs (norm_nonneg _) zero_le_one

private theorem uprod (q : Padic p) (hq : ‖q‖ < 1) : Multipliable (u q) := by
  have h : Multipliable (fun n : ℕ => 1 + -(q^(n+1))) := by
    apply multipliable_one_add_of_summable
    simpa using geom q hq
  change Multipliable (fun n : ℕ => (1-q^(n+1))^24)
  simpa only [sub_eq_add_neg] using h.pow 24

private theorem uf_norm (q : Padic p) (hq : ‖q‖ < 1) (n : ℕ) : ‖1-q^(n+1)‖ = 1 := by
  rw [sub_eq_add_neg]
  apply small_add
  simpa using lt_of_le_of_lt (pow_succ_le q hq.le n) hq

private theorem unorm (q : Padic p) (hq : ‖q‖ < 1) : ‖U q‖ = 1 := by
  have h := (uprod q hq).hasProd.norm
  have hv : (fun n => ‖u q n‖) = fun _ => (1 : ℝ) := by
    funext n
    simp [u, uf_norm q hq n]
  rw [hv] at h
  exact h.unique hasProd_one

private theorem udiff (x y : Padic p) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖U x-U y‖ ≤ ‖x-y‖ := by
  have hlim := ((uprod x hx).hasProd.sub (uprod y hy).hasProd).norm
  apply le_of_tendsto' hlim
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    apply mul_diff
    · simp [u, uf_norm x hx a]
    · simp [norm_prod, u, uf_norm y hy]
    · apply (pow_diff (uf_norm x hx a).le (uf_norm y hy a).le 24).trans
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      apply pow_diff hx.le hy.le
    · exact ih

private def g (q : Padic p) := E q ^ 3 / U q

private theorem gnorm (x : Padic p) (hx : ‖x‖ < 1) : ‖g x‖ = 1 := by
  simp [g, norm_div, norm_pow, enorm x hx, unorm x hx]

private theorem gdiff (x y : Padic p) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖g x-g y‖ ≤ ‖x-y‖ := by
  have ux : U x ≠ 0 := norm_ne_zero_iff.mp (by rw [unorm x hx]; norm_num)
  have uy : U y ≠ 0 := norm_ne_zero_iff.mp (by rw [unorm y hy]; norm_num)
  rw [g, g, div_sub_div _ _ ux uy, norm_div, norm_mul, unorm x hx, unorm y hy, one_mul, div_one]
  rw [mul_comm (U x) (E y ^ 3)]
  apply mul_diff
  · simp [norm_pow, enorm x hx]
  · exact (unorm x hx).le
  · exact (pow_diff (enorm x hx).le (enorm y hy).le 3).trans (ediff x y hx hy)
  · rw [norm_sub_rev]
    exact udiff x y hx hy

private theorem small_fixed {K : Type*} [NormedField K] [CompleteSpace K] (G : K → K) (j : K)
    (hj : 1 < ‖j‖) (hG : ∀ x, ‖x‖ < 1 → ‖G x‖ = 1)
    (hL : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → ‖G x-G y‖ ≤ ‖x-y‖) :
    ∃ q : K, ‖q‖ = ‖j‖⁻¹ ∧ j⁻¹ * G q = q := by
  let r : ℝ := ‖j‖⁻¹
  have hr0 : 0 < r := inv_pos.mpr (lt_trans zero_lt_one hj)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hj
  let B : Set K := Metric.closedBall (0 : K) r
  let _ : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hr0.le⟩⟩
  let _ : CompleteSpace B := completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have hb (x : B) : ‖(x : K)‖ < 1 := by
    have H : dist (x : K) 0 ≤ r := x.property
    rw [dist_zero_right] at H
    exact H.trans_lt hr1
  let f (x : B) : B := ⟨j⁻¹ * G x, by
    change dist (j⁻¹ * G x) 0 ≤ r
    simpa only [dist_zero_right, norm_mul, norm_inv, hG x (hb x), mul_one] using (le_refl r)⟩
  let k : NNReal := ⟨r, hr0.le⟩
  have hc : ContractingWith k f := by
    refine ⟨hr1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (j⁻¹ * G x) (j⁻¹ * G y) ≤ r * dist (x : K) (y : K)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left (hL x y (hb x) (hb y)) hr0.le
  let q : B := ContractingWith.fixedPoint f hc
  have heq : j⁻¹ * G q = (q : K) := congrArg Subtype.val (hc.fixedPoint_isFixedPt (f:=f))
  refine ⟨q, ?_, heq⟩
  calc ‖(q : K)‖ = ‖j⁻¹ * G q‖ := congrArg norm heq.symm
       _ = ‖j‖⁻¹ := by rw [norm_mul, norm_inv, hG q (hb q), mul_one]

theorem inverse (J : ℚ) (hj : 1 < ‖(J : Padic p)‖) :
    ∃ q : Padic p,
      (0 < ‖q‖ ∧ ‖q‖ < 1 ∧
        Summable (fun n : ℕ => (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1)) ∧
        Multipliable (fun n : ℕ => (1-q^(n+1))^24) ∧
        (∏' n : ℕ, (1-q^(n+1))^24) ≠ 0 ∧
          (1+240*∑' n : ℕ, (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1))^3 =
            (J : Padic p)*q*∏' n : ℕ, (1-q^(n+1))^24) ∧ ‖q‖ = ‖(J : Padic p)‖⁻¹ := by
  let j : Padic p := J
  obtain ⟨q, hn, hfix⟩ := small_fixed (@g p _) j hj gnorm gdiff
  have hpos : 0 < ‖q‖ := hn.trans_gt (inv_pos.mpr (lt_trans zero_lt_one hj))
  have hlt : ‖q‖ < 1 := hn.trans_lt (inv_lt_one_of_one_lt₀ hj)
  have hu : U q ≠ 0 := norm_ne_zero_iff.mp (by rw [unorm q hlt]; norm_num)
  have hjn : j ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hj)
  have hgj : g q = j*q := by
    have H := congrArg (j*·) hfix
    change j*(j⁻¹*g q) = j*q at H
    rwa [← mul_assoc, mul_inv_cancel₀ hjn, one_mul] at H
  refine ⟨q, ⟨hpos, hlt, esum q hlt, uprod q hlt, hu, ?_⟩, hn⟩
  change E q ^ 3 = j*q*U q
  calc E q^3 = g q * U q := (div_mul_cancel₀ _ hu).symm
       _ = j*q*U q := congrArg (· * U q) hgj

end AbcTate

namespace AbcTheta

noncomputable def term {K : Type*} [Field K] (q x : K) (n : ℤ) : K :=
  q^(n*(n+1)/2) * x^(2*n+1)

noncomputable def theta {K : Type*} [NormedField K] (q x : K) : K := ∑' n : ℤ, term q x n

theorem unit_norms {K : Type*} [NormedField K] [IsUltrametricDist K]
    (z : K) (hz : IsPrimitiveRoot z 7) : ‖z‖ = 1 ∧ ‖z + z⁻¹‖ = 1 := by
  have hz0 : z ≠ 0 := hz.ne_zero (by decide)
  have hz7 := congrArg norm hz.pow_eq_one
  rw [norm_pow, norm_one] at hz7
  have hz1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : 7 ≠ 0)).mp hz7
  have hs := hz.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at hs
  have hid : (z + z⁻¹) * (1 + z^3 + z^4) = -1 := by
    apply mul_left_cancel₀ hz0
    rw [← mul_assoc, mul_add z z z⁻¹, mul_inv_cancel₀ hz0]
    linear_combination hs
  have hup : ‖z + z⁻¹‖ ≤ 1 := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    simp [hz1]
  have hup' : ‖1 + z^3 + z^4‖ ≤ 1 := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · apply (IsUltrametricDist.norm_add_le_max _ _).trans
      simp [norm_pow, hz1]
    · simp [norm_pow, hz1]
  have hn := congrArg norm hid
  rw [norm_mul, norm_neg, norm_one] at hn
  have h := mul_le_mul_of_nonneg_left hup' (norm_nonneg (z + z⁻¹))
  rw [hn, mul_one] at h
  exact ⟨hz1, le_antisymm hup h⟩

theorem rows {p : ℕ} [Fact p.Prime] (q : Padic p) (h0 : 0 < ‖q‖) (h1 : ‖q‖ < 1) :
    let q' := algebraMap (Padic p) (PadicComplex p) q
    (∃ r z : PadicComplex p, r^14 = q' ∧ IsPrimitiveRoot z 7) ∧
      ∀ r z : PadicComplex p, r^14 = q' → IsPrimitiveRoot z 7 →
        (∀ j : ℕ, j ≤ 3 → Summable (term q' (r^j*z)) ∧ theta q' (r^j*z) ≠ 0) ∧
        (2/14 : ℝ) * Real.log ‖q‖ =
          (∑ j ∈ Finset.Icc 1 3, Real.log ‖theta q' z / theta q' (r^j*z)‖) / 3 := by
  classical
  intro q'
  have hex : ‖q'‖ = ‖q‖ := PadicComplex.norm_extends' p q
  constructor
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q' (by decide : 0 < 14)
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicComplex p) 7
    exact ⟨r, z, hr, hz⟩
  intro r z hr hz
  have hr14 : ‖r‖ ^ 14 = ‖q‖ := by rw [← norm_pow, hr, hex]
  have hr0 : 0 < ‖r‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg r)
    rw [he, zero_pow (by decide : 14 ≠ 0)] at hr14
    linarith
  have hr1 : ‖r‖ < 1 := by
    by_contra! h
    have hh : 1 ≤ ‖r‖ ^ 14 := one_le_pow₀ h
    linarith
  obtain ⟨hz1, hsum⟩ := unit_norms z hz
  have hratio (j : ℕ) (hj : 0 < j) (hlt : j < 7) :
      ‖theta q' z / theta q' (r^j*z)‖ = ‖r‖^j := by
    rw [← hr]
    exact Conjectures.JoshiAbc.ThetaRatioNorm (PadicComplex p) r z 7 j hr0 hr1 hz1 hsum hj hlt
  have ratio_ne (j : ℕ) (hj : 0 < j) (hlt : j < 7) :
      theta q' z / theta q' (r^j*z) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hratio j hj hlt]
    exact pow_pos hr0 j
  have hn : theta q' z ≠ 0 := by
    intro hn
    have h := ratio_ne 1 (by decide) (by decide)
    simp [hn] at h
  constructor
  · intro j hj
    have hi : theta q' (r^j*z) ≠ 0 := by
      by_cases hj0 : j = 0
      · simpa [hj0] using hn
      intro he
      have h := ratio_ne j (by omega) (by omega)
      simp [he] at h
    refine ⟨?_, hi⟩
    by_contra h
    exact hi (tsum_eq_zero_of_not_summable h)
  · have hl := congrArg Real.log hr14
    rw [Real.log_pow] at hl
    have hI : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      hratio 1 (by decide) (by decide), hratio 2 (by decide) (by decide),
      hratio 3 (by decide) (by decide), Real.log_pow]
    norm_num at hl ⊢
    linarith

end AbcTheta

namespace AbcFrey

def freyJ (a b : ℕ) : ℚ :=
  256 * ((a : ℚ)^2 + a*b + (b : ℚ)^2)^3 / ((a : ℚ)*b*(a+b))^2

def depth (a b p : ℕ) : ℕ :=
  2 * (a*b*(a+b)).factorization p - (if p = 2 then 8 else 0)

lemma numerator_unit {a b p : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (hdiv : p ∣ a*b*(a+b)) : ¬ p ∣ a^2 + a*b + b^2 := by
  intro hnum
  have common (ha : p ∣ a) (hb : p ∣ b) : False := by
    have h := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have impliesB (h : p ∣ a*(a+b)) : p ∣ b := by
    have hsum : p ∣ a*(a+b) + b^2 := by convert hnum using 1; ring
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right h).mp hsum)
  rcases hp.dvd_mul.mp hdiv with hprod | hsum
  · rcases hp.dvd_mul.mp hprod with ha | hb
    · exact common ha (impliesB (dvd_mul_of_dvd_left ha _))
    · have hsum' : p ∣ b*(a+b) + a^2 := by convert hnum using 1; ring
      have h := (Nat.dvd_add_right (dvd_mul_of_dvd_left hb (a+b))).mp hsum'
      exact common (hp.dvd_of_dvd_pow h) hb
  · have hb := impliesB (dvd_mul_of_dvd_right hsum _)
    exact common ((Nat.dvd_add_left hb).mp hsum) hb

lemma norm_nat {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    ‖(n : Padic p)‖ = ((p : ℝ)⁻¹)^n.factorization p := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, inv_pow, Nat.multiplicity_eq_factorization (Fact.out : p.Prime)]

lemma norm_256 {p : ℕ} [Fact p.Prime] :
    ‖(256 : Padic p)‖ = ((p : ℝ)⁻¹)^(if p = 2 then 8 else 0 : ℕ) := by
  rw [show (256 : Padic p) = (2:Padic p)^8 by norm_num, norm_pow]
  split_ifs with hp
  · subst p
    simpa only [Nat.cast_ofNat] using congrArg (fun x : ℝ => x^8) (Padic.norm_p (p := 2))
  · have hnd : ¬ p ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    rw [← Nat.cast_ofNat (R := Padic p) (n := 2), norm_nat (by decide : 2 ≠ 0),
      Nat.factorization_eq_zero_of_not_dvd hnd]
    simp

lemma norm_freyJ {a b p : ℕ} [Fact p.Prime] (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hdiv : p ∣ a*b*(a+b)) (hd : 0 < depth a b p) :
    ‖(freyJ a b : Padic p)‖ = (p : ℝ)^(depth a b p) := by
  let m := a*b*(a+b)
  let t := a^2+a*b+b^2
  let e := if p = 2 then 8 else 0
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hnorm : ‖(t : Padic p)‖ = 1 := by
    rw [norm_nat ht, Nat.factorization_eq_zero_of_not_dvd (numerator_unit Fact.out hab hdiv), pow_zero]
  have hcast : (freyJ a b : Padic p) = 256*(t : Padic p)^3/(m : Padic p)^2 := by
    simp [freyJ, t, m]
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsplit : 2 * m.factorization p = depth a b p + e := by
    change 0 < 2 * m.factorization p - e at hd
    change _ = (2 * m.factorization p - e) + e
    omega
  have hpow : (p : ℝ)^(2*m.factorization p) = (p:ℝ)^(depth a b p)*(p:ℝ)^e := by
    rw [← pow_add]; exact congrArg (fun k : ℕ => (p:ℝ)^k) hsplit
  rw [hcast, norm_div, norm_mul, norm_pow, norm_pow, hnorm, one_pow, mul_one,
    norm_256, norm_nat hm, ← pow_mul, Nat.mul_comm _ 2, inv_pow, inv_pow, div_inv_eq_mul, hpow]
  change ((p:ℝ)^e)⁻¹ * ((p:ℝ)^(depth a b p)*(p:ℝ)^e) = _
  field_simp

end AbcFrey

namespace AbcLift

noncomputable def radLog (a b : ℕ) : ℝ := Real.log ((a*b*(a+b)).primeFactors.prod id : ℕ)
def depth (a b p : ℕ) := 2 * (a*b*(a+b)).factorization p - (if p = 2 then 8 else 0)
def poles (a b : ℕ) := (a*b*(a+b)).primeFactors.filter (fun p => 0 < depth a b p)
noncomputable def Q (a b : ℕ) : ℝ := (∑ p ∈ poles a b, (depth a b p : ℝ) * Real.log p) / 14

private lemma qBound (a b : ℕ) :
    2 * Real.log (a*b*(a+b) : ℕ) - 8 * Real.log 2 ≤ 14 * Q a b := by
  classical
  let n := a*b*(a+b)
  have main (p : ℕ) (hp : p ∈ n.primeFactors) :
      2 * ((n.factorization p : ℝ) * Real.log p) ≤
        (depth a b p : ℝ) * Real.log p + (if p = 2 then 8 * Real.log 2 else 0) := by
    by_cases h : p = 2
    · subst p
      have hn : 2 * n.factorization 2 ≤ depth a b 2 + 8 := by simp [depth, n]; omega
      have hn' : 2 * (n.factorization 2 : ℝ) ≤ (depth a b 2 : ℝ) + 8 := by exact_mod_cast hn
      change 2 * ((n.factorization 2 : ℝ) * Real.log 2) ≤ (depth a b 2 : ℝ) * Real.log 2 + 8 * Real.log 2
      nlinarith [mul_le_mul_of_nonneg_right hn' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    · simp [depth, h, n, mul_assoc]
  have hs := Finset.sum_le_sum main
  have hsum : (∑ p ∈ n.primeFactors, (if p = 2 then 8 * Real.log 2 else 0)) ≤ 8 * Real.log 2 := by
    simp only [Finset.sum_ite_eq']; split <;> first | rfl | positivity
  have hf : (∑ p ∈ poles a b, (depth a b p : ℝ) * Real.log p) =
      ∑ p ∈ n.primeFactors, (depth a b p : ℝ) * Real.log p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp h
    have hz : depth a b p = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨hp,Nat.pos_of_ne_zero hn⟩)
    simp [hz]
  have hlog : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
    Real.log_nat_eq_sum_factorization n
  rw [← Finset.mul_sum, ← hlog, Finset.sum_add_distrib] at hs
  change 2 * Real.log (n : ℝ) - _ ≤ _
  unfold Q
  rw [hf]
  linarith

private def rad (n : ℕ) := n.primeFactors.prod id

private lemma radPos {n : ℕ} (hn : 0 < n) : 0 < rad n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn

private lemma radMul (s t : ℕ) (hs : 0 < s) (ht : 0 < t) : rad (s*t) ≤ rad s*t := by
  have hp := Finset.prod_union_inter (s₁ := s.primeFactors) (s₂ := t.primeFactors) (f := id)
  have hdiv : rad (s*t) ∣ rad s * rad t := by
    refine ⟨(s.primeFactors ∩ t.primeFactors).prod id, ?_⟩
    simpa [rad, Nat.primeFactors_mul hs.ne' ht.ne'] using hp.symm
  exact (Nat.le_of_dvd (Nat.mul_pos (radPos hs) (radPos ht)) hdiv).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)))

private lemma radLift {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let c := a+b
    let u := c^2-b^2
    let v := b^2
    radLog u v ≤ radLog a b + Real.log c + Real.log 2 := by
  let c := a+b
  let u := c^2-b^2
  let v := b^2
  have hc : 0 < c := by dsimp [c]; omega
  have hu : u = a*(c+b) := by dsimp [u,c]; exact Nat.sub_eq_of_eq_add (by ring)
  have huv : u+v = c^2 := by dsimp [u,v]; exact Nat.sub_add_cancel (Nat.pow_le_pow_left (by dsimp [c]; omega) 2)
  have hp : 0 < a*b*c := by positivity
  have ht : 0 < c+b := by omega
  have hdiv : u*v*(u+v) ∣ (a*b*c*(c+b))^2 := by
    refine ⟨a*(c+b), ?_⟩
    rw [huv,hu]; dsimp [v]; ring
  have hsub := Nat.primeFactors_mono hdiv (by positivity)
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at hsub
  have hd : rad (u*v*(u+v)) ∣ rad (a*b*c*(c+b)) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hr := (Nat.le_of_dvd (radPos (Nat.mul_pos hp ht)) hd).trans (radMul _ _ hp ht)
  have hs : c+b ≤ c*2 := by dsimp [c]; omega
  have hnat := hr.trans (Nat.mul_le_mul_left (rad (a*b*c)) hs)
  change Real.log (rad (u*v*(u+v)) : ℝ) ≤ Real.log (rad (a*b*c) : ℝ) + Real.log (c : ℝ) + Real.log 2
  have huvpos : 0 < u*v*(u+v) := by rw [huv,hu]; dsimp [v]; positivity
  have hl := Real.log_le_log (Nat.cast_pos.mpr (radPos huvpos) : (0 : ℝ) < rad (u*v*(u+v))) (Nat.cast_le.mpr hnat)
  push_cast at hl
  rw [Real.log_mul (by exact_mod_cast (radPos hp).ne') (by positivity), Real.log_mul (by positivity) (by norm_num)] at hl
  linarith

private lemma growth {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let c := a+b
    let u := c^2-b^2
    let v := b^2
    5 * Real.log c - 2*Real.log 2 ≤ Real.log (u*v*(u+v) : ℕ) := by
  let c := a+b
  let u := c^2-b^2
  let v := b^2
  have hc : 0 < c := by dsimp [c]; omega
  have hb : 0 < b := by omega
  have hu : u = a*(c+b) := by dsimp [u,c]; exact Nat.sub_eq_of_eq_add (by ring)
  have huv : u+v = c^2 := by dsimp [u,v]; exact Nat.sub_add_cancel (Nat.pow_le_pow_left (by dsimp [c]; omega) 2)
  have hcu : c ≤ u := by rw [hu]; calc
    c ≤ c+b := by omega
    _ = 1*(c+b) := by simp
    _ ≤ a*(c+b) := Nat.mul_le_mul_right _ ha
  have hcv : c^2 ≤ 4*v := by
    have hb2 : c ≤ 2*b := by dsimp [c]; omega
    calc
      c^2 ≤ (2*b)^2 := Nat.pow_le_pow_left hb2 _
      _ = 4*v := by dsimp [v]; ring
  have hnat : c^5 ≤ 4*(u*v*(u+v)) := by
    rw [huv]
    calc
      c^5 = c*c^2*c^2 := by ring
      _ ≤ u*(4*v)*c^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hcu hcv)
      _ = _ := by ring
  have hpos : 0 < u*v*(u+v) := by rw [huv,hu]; dsimp [v]; positivity
  have hl := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hc 5) : (0 : ℝ) < ((c^5 : ℕ) : ℝ)) (Nat.cast_le.mpr hnat)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast hpos.ne')] at hl
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  change 5 * Real.log (c : ℝ) - 2*Real.log 2 ≤ Real.log (u*v*(u+v) : ℕ)
  norm_num only [Nat.cast_ofNat] at hl
  linarith

private lemma swapRad (a b : ℕ) : radLog b a = radLog a b := by
  unfold radLog
  rw [Nat.mul_comm b a, Nat.add_comm b a]

theorem lift (measured : ℕ → ℕ → ℝ → Prop)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → measured a b (-2 * Q a b)) :
    ∀ ε : ℝ, 0 < ε →
      (∀ K : ℝ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
        (1+ε)*radLog a b + K < Real.log (a+b : ℕ)) →
      let δ := ε / (2+ε)
      ∀ K : ℝ, ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ Nat.Coprime a b ∧
        let c := a+b
        let u := c^2 - b^2
        let v := b^2
        (1+ε)*radLog a b + K < Real.log c ∧ Nat.Coprime u v ∧
          (1+δ)*radLog u v + K < Real.log (u+v : ℕ) ∧
          ∃ R : ℝ, measured u v R ∧
            (20/21 : ℝ)*(1+δ)*radLog u v + K < R + (14/3 : ℝ)*Q u v := by
  intro ε he H δ K
  have hden : 0 < 2+ε := by linarith
  have hdpos : 0 < δ := div_pos he hden
  have hd : 0 < 1-δ := by dsimp [δ]; rw [sub_pos, div_lt_one hden]; linarith
  have hid : (1-δ)*(1+ε) = 1+δ := by dsimp [δ]; field_simp; ring
  let D := 2*(|K|+1)+4*Real.log 2
  let B := max K ((D+(1+δ)*Real.log 2)/(1-δ))
  have hh : ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a.Coprime b ∧ (1+ε)*radLog a b+B < Real.log (a+b : ℕ) := by
    obtain ⟨a,b,ha,hb,hab,hs⟩ := H B
    rcases le_total a b with h | h
    · exact ⟨a,b,ha,h,hab,hs⟩
    · exact ⟨b,a,hb,h,hab.symm,by simpa only [swapRad b a, Nat.add_comm b a] using hs⟩
  obtain ⟨a,b,ha,hab,hco,hs⟩ := hh
  let c := a+b
  let u := c^2-b^2
  let v := b^2
  have hb : 0 < b := by omega
  have hc : 0 < c := by dsimp [c]; omega
  have hbc : b ≤ c := by dsimp [c]; omega
  have huv : u+v=c^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left hbc 2)
  have huvco : Nat.Coprime u v := by
    apply (Nat.coprime_sub_self_left (Nat.pow_le_pow_left hbc 2)).mpr
    simpa only [c, Nat.add_comm b a] using (Nat.coprime_self_add_left.mpr hco).pow 2 2
  have hu : 0 < u := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by dsimp [c]; omega) (by decide : 2 ≠ 0))
  have hv : 0 < v := pow_pos hb 2
  have hrad : radLog u v ≤ radLog a b + Real.log c + Real.log 2 := radLift ha hb
  have hbase := mul_lt_mul_of_pos_left hs hd
  change (1-δ)*((1+ε)*radLog a b+B) < (1-δ)*Real.log c at hbase
  rw [mul_add, ←mul_assoc, hid] at hbase
  have hkB : K ≤ B := le_max_left _ _
  have hDB : D+(1+δ)*Real.log 2 ≤ (1-δ)*B := by
    rw [mul_comm (1-δ) B, ← div_le_iff₀ hd]; exact le_max_right _ _
  have hr := mul_le_mul_of_nonneg_left hrad (by linarith : 0 ≤ 1+δ)
  have hroom : (1+δ)*radLog u v+D < 2*Real.log c := by nlinarith only [hbase,hDB,hr]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDK : K ≤ D := by dsimp [D]; linarith [le_abs_self K,abs_nonneg K]
  have hg : 5 * Real.log c - 2*Real.log 2 ≤ Real.log (u*v*(u+v) : ℕ) := growth ha hab
  have hq := qBound u v
  refine ⟨a,b,ha,hab,hco,lt_of_le_of_lt (add_le_add_right hkB _) hs,huvco,?_, -2*Q u v, hm u v hu hv huvco,?_⟩
  · change (1+δ)*radLog u v+K < Real.log (u+v : ℕ)
    rw [huv,Nat.cast_pow,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    linarith
  · change (20/21 : ℝ)*(1+δ)*radLog u v+K < -2*Q u v+(14/3 : ℝ)*Q u v
    dsimp [D] at hroom
    nlinarith only [hroom,hg,hq,le_abs_self K,abs_nonneg K,hl2]

end AbcLift

noncomputable section
namespace AbcVolume

def poles (a b : ℕ) : Finset ℕ :=
  (a*b*(a+b)).primeFactors.filter (fun p => 0 < AbcFrey.depth a b p)

def Q (a b : ℕ) : ℝ :=
  (∑ p ∈ poles a b, (AbcFrey.depth a b p : ℝ)*Real.log p)/14

def tate {p : ℕ} [Fact p.Prime] (q : Padic p) (J : ℚ) : Prop :=
  let e := fun n : ℕ => (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1)
  let u := fun n : ℕ => (1-q^(n+1))^24
  0 < ‖q‖ ∧ ‖q‖ < 1 ∧ Summable e ∧ Multipliable u ∧ (∏' n : ℕ, u n) ≠ 0 ∧
    (1+240*∑' n : ℕ, e n)^3 = (J : Padic p)*q*∏' n : ℕ, u n

def rows (p n : ℕ) (hp : p.Prime) (J : ℚ) (v : ℝ) : Prop := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ∃ q : Padic p, tate q J ∧ ‖q‖ = (p : ℝ)⁻¹^n ∧
    let q' := algebraMap (Padic p) (PadicComplex p) q
    (∃ r z : PadicComplex p, r^14 = q' ∧ IsPrimitiveRoot z 7) ∧
    ∀ r z : PadicComplex p, r^14 = q' → IsPrimitiveRoot z 7 →
      (∀ j : ℕ, j ≤ 3 → Summable (AbcTheta.term q' (r^j*z)) ∧ AbcTheta.theta q' (r^j*z) ≠ 0) ∧
      v = (∑ j ∈ Finset.Icc 1 3, Real.log ‖AbcTheta.theta q' z / AbcTheta.theta q' (r^j*z)‖)/3

def measured (a b : ℕ) (R : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ p ∈ poles a b, ∃ hp : p.Prime,
    rows p (AbcFrey.depth a b p) hp (AbcFrey.freyJ a b) (v p)) ∧ R = ∑ p ∈ poles a b, v p

theorem local_volume
    (inverseTate : ∀ (p : ℕ) [Fact p.Prime] (J : ℚ), 1 < ‖(J : Padic p)‖ →
      ∃ q : Padic p, tate q J ∧ ‖q‖ = ‖(J : Padic p)‖⁻¹)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) : measured a b (-2*Q a b) := by
  classical
  let v (p : ℕ) : ℝ := (2/14:ℝ)*Real.log (((p:ℝ)⁻¹)^(AbcFrey.depth a b p))
  refine ⟨v, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp'
    letI : Fact p.Prime := ⟨hprime⟩
    have hj := AbcFrey.norm_freyJ ha hb hab hdiv hd
    have hj1 : 1 < ‖(AbcFrey.freyJ a b : Padic p)‖ := by
      rw [hj]; exact one_lt_pow₀ (by exact_mod_cast hprime.one_lt) hd.ne'
    obtain ⟨q,hq,hn⟩ := inverseTate p (AbcFrey.freyJ a b) hj1
    have he : ‖q‖ = (p:ℝ)⁻¹^(AbcFrey.depth a b p) := by rw [hn,hj,inv_pow]
    refine ⟨hprime,q,hq,he,?_⟩
    dsimp only [v]
    rw [← he]
    exact AbcTheta.rows q hq.1 hq.2.1
  · calc
      -2 * Q a b = (-2/14:ℝ) * ∑ p ∈ poles a b, (AbcFrey.depth a b p:ℝ)*Real.log p := by
        unfold Q; ring
      _ = ∑ p ∈ poles a b, v p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        simp only [v, Real.log_pow, Real.log_inv]
        ring

end AbcVolume
end

theorem Conjectures.JoshiAbc.RedTeamCounterexampleThetaVolume : (by
  classical
  exact
    let freyJ := fun (a b : ℕ) =>
      256 * ((a : ℚ)^2 + a*b + (b : ℚ)^2)^3 / ((a : ℚ)*b*(a+b))^2
    let depth := fun (a b p : ℕ) =>
      2 * (a*b*(a+b)).factorization p - (if p = 2 then 8 else 0)
    let poles := fun (a b : ℕ) => (a*b*(a+b)).primeFactors.filter (fun p => 0 < depth a b p)
    let Q := fun (a b : ℕ) =>
      (∑ p ∈ poles a b, (depth a b p : ℝ) * Real.log p) / 14
    let radLog := fun (a b : ℕ) => Real.log ((a*b*(a+b)).primeFactors.prod id : ℕ)
    let rows := fun (p n : ℕ) (hp : p.Prime) (J : ℚ) (v : ℝ) => by
      letI : Fact (Nat.Prime p) := ⟨hp⟩
      exact
        let tate := fun (q : Padic p) (J : ℚ) =>
          let e := fun n : ℕ => (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1)
          let u := fun n : ℕ => (1 - q^(n+1))^24
          0 < ‖q‖ ∧ ‖q‖ < 1 ∧ Summable e ∧ Multipliable u ∧ (∏' n : ℕ, u n) ≠ 0 ∧
            (1 + 240 * ∑' n : ℕ, e n)^3 = (J : Padic p) * q * ∏' n : ℕ, u n
        let term := fun (q x : PadicComplex p) (n : ℤ) =>
          q^(n*(n+1)/2) * x^(2*n+1)
        let theta := fun (q x : PadicComplex p) => ∑' n : ℤ, term q x n
        ∃ q : Padic p, tate q J ∧ ‖q‖ = (p : ℝ)⁻¹ ^ n ∧
          let q' := algebraMap (Padic p) (PadicComplex p) q
          (∃ r ζ : PadicComplex p, r^14 = q' ∧ IsPrimitiveRoot ζ 7) ∧
          ∀ r ζ : PadicComplex p, r^14 = q' → IsPrimitiveRoot ζ 7 →
            (∀ j : ℕ, j ≤ 3 → Summable (term q' (r^j*ζ)) ∧ theta q' (r^j*ζ) ≠ 0) ∧
            v = (∑ j ∈ Finset.Icc 1 3, Real.log ‖theta q' ζ / theta q' (r^j*ζ)‖) / 3
    let measured := fun (a b : ℕ) (R : ℝ) =>
      ∃ v : ℕ → ℝ, (∀ p ∈ poles a b, ∃ hp : p.Prime, rows p (depth a b p) hp (freyJ a b) (v p)) ∧
        R = ∑ p ∈ poles a b, v p
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      measured a b (-2 * Q a b)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ K : ℝ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
        (1+ε)*radLog a b + K < Real.log (a+b : ℕ)) →
      let δ := ε / (2+ε)
      ∀ K : ℝ, ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ Nat.Coprime a b ∧
        let c := a+b
        let u := c^2 - b^2
        let v := b^2
        (1+ε)*radLog a b + K < Real.log c ∧ Nat.Coprime u v ∧
          (1+δ)*radLog u v + K < Real.log (u+v : ℕ) ∧
          ∃ R : ℝ, measured u v R ∧
            (20/21 : ℝ)*(1+δ)*radLog u v + K < R + (14/3 : ℝ)*Q u v)) := by
  have h := AbcVolume.local_volume (fun p _ J hJ => AbcTate.inverse (p := p) J hJ)
  exact ⟨h, AbcLift.lift AbcVolume.measured h⟩
