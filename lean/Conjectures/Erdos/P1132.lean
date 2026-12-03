import Mathlib

/-!
# Erdos Problem 1132

Adapted from lefttosolve2/open-math-agents
(proofs/Erdos1132.erdos_1132.parts.i.lean and
proofs/Erdos1132.erdos_1132.parts.ii.lean, Apache License 2.0)
for standalone Mathlib verification.
Upstream statement definitions (lagrangeBasis and lebesgueFunction) are
inlined from google-deepmind/formal-conjectures
(FormalConjectures/ErdosProblems/1132.lean, Apache License 2.0).
-/

namespace Erdos1132

noncomputable def lagrangeBasis (n : ℕ) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∏ i ∈ (Finset.range n).erase k, (t - x i)) / ∏ i ∈ (Finset.range n).erase k, (x k - x i)

noncomputable def lebesgueFunction (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, |lagrangeBasis n x k t|

end Erdos1132

section
-- Sol's definitions, and their agreement with the upstream ones
noncomputable def Erdos1132Proof.lagrangeBasisL (n : ℕ) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Lagrange.basis (Finset.range n) x k).eval t

noncomputable def Erdos1132Proof.lebesgueFunctionL (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  Finset.sum (Finset.range n) fun k => |Erdos1132Proof.lagrangeBasisL n x k t|

theorem Erdos1132Proof.lebesgueFunction_eq :
    Erdos1132.lebesgueFunction = Erdos1132Proof.lebesgueFunctionL := by
  funext n x t
  unfold Erdos1132.lebesgueFunction Erdos1132Proof.lebesgueFunctionL
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Erdos1132.lagrangeBasis Erdos1132Proof.lagrangeBasisL
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [div_eq_mul_inv, mul_comm]
end

section
-- InterpTools
open Finset Filter Polynomial
open scoped BigOperators

namespace Erdos1132Proof

noncomputable def W (x : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) := ∏ k ∈ s, |t - x k|
noncomputable def D (x : ℕ → ℝ) (n k : ℕ) := W x ((range n).erase k) (x k)

theorem W_nonneg (x : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) : 0 ≤ W x s t :=
  prod_nonneg fun _ _ => abs_nonneg _

theorem W_pos {x : ℕ → ℝ} {s : Finset ℕ} {t : ℝ} (h : ∀ k ∈ s, t ≠ x k) :
    0 < W x s t := prod_pos fun k hk => abs_pos.mpr (sub_ne_zero.mpr (h k hk))

theorem D_pos {x : ℕ → ℝ} (hx : Function.Injective x) (n k : ℕ) : 0 < D x n k :=
  W_pos fun _ hi => fun h => (mem_erase.mp hi).1 (hx h).symm

theorem W_succ (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    W x (range (n + 1)) t = W x (range n) t * |t - x n| := by
  simp [W, prod_range_succ]

theorem D_split (x : ℕ → ℝ) {p n k : ℕ} (hk : k < p) (hp : p ≤ n) :
    D x n k = D x p k * W x (Ico p n) (x k) := by
  have h : (range n).erase k = (range p).erase k ∪ Ico p n := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  unfold D W
  rw [h, prod_union]
  exact disjoint_left.mpr (by simp only [mem_erase, mem_range, mem_Ico]; omega)

theorem abs_basis_eq (x : ℕ → ℝ) (n k : ℕ) (t : ℝ) :
    |Erdos1132Proof.lagrangeBasisL n x k t| = W x ((range n).erase k) t / D x n k := by
  simp only [Erdos1132Proof.lagrangeBasisL, Lagrange.basis, eval_prod, Lagrange.basisDivisor,
    eval_mul, eval_C, eval_sub, eval_X, prod_mul_distrib, abs_mul, abs_inv, abs_prod,
    W, D, prod_inv_distrib, div_eq_mul_inv]
  exact mul_comm ..

theorem abs_basis_mul (x : ℕ → ℝ) (hx : Function.Injective x) {n k : ℕ}
    (hk : k < n) (t : ℝ) :
    |Erdos1132Proof.lagrangeBasisL n x k t| * (|t - x k| * D x n k) = W x (range n) t := by
  rw [abs_basis_eq]
  simp only [W]
  rw [← mul_prod_erase _ _ (mem_range.mpr hk)]
  field_simp [(D_pos hx n k).ne']

theorem continuous_W (x : ℕ → ℝ) (s : Finset ℕ) : Continuous (W x s) := by
  unfold W
  fun_prop

theorem continuous_L (x : ℕ → ℝ) (n : ℕ) :
    Continuous (Erdos1132Proof.lebesgueFunctionL n x) := by
  unfold Erdos1132Proof.lebesgueFunctionL Erdos1132Proof.lagrangeBasisL
  exact continuous_finsetSum _ fun k _ => (Polynomial.continuous _).abs

theorem eval_le_L (x : ℕ → ℝ) (hx : Function.Injective x) {n : ℕ}
    (P : ℝ[X]) (hP : P.degree < n) (t B : ℝ)
    (hB : ∀ k < n, |P.eval (x k)| ≤ B) :
    |P.eval t| ≤ B * Erdos1132Proof.lebesgueFunctionL n x t := by
  have he := Lagrange.eq_interpolate (s := range n) hx.injOn (f := P) (by simpa using hP)
  have h := congrArg (eval t) he
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at h
  calc
    _ = |∑ k ∈ range n, P.eval (x k) * Erdos1132Proof.lagrangeBasisL n x k t| := congrArg abs h
    _ ≤ ∑ k ∈ range n, |P.eval (x k) * Erdos1132Proof.lagrangeBasisL n x k t| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      rw [Erdos1132Proof.lebesgueFunctionL, mul_sum]
      exact sum_le_sum fun k hk => by rw [abs_mul]; gcongr; exact hB k (mem_range.mp hk)

noncomputable def angleMap (a : ℝ) : ℝ := Real.cos (Real.pi * a)

theorem angleMap_mem (a : ℝ) : angleMap a ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem angleMap_strictAnti : StrictAntiOn angleMap (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  apply Real.strictAntiOn_cos
  · exact ⟨mul_nonneg Real.pi_pos.le ha.1, mul_le_of_le_one_right Real.pi_pos.le ha.2⟩
  · exact ⟨mul_nonneg Real.pi_pos.le hb.1, mul_le_of_le_one_right Real.pi_pos.le hb.2⟩
  · exact mul_lt_mul_of_pos_left hab Real.pi_pos

theorem angleMap_interior {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    angleMap a ∈ Set.Ioo (-1 : ℝ) 1 := by
  constructor
  · simpa [angleMap] using angleMap_strictAnti (Set.Ioo_subset_Icc_self ha)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) ha.2
  · simpa [angleMap] using angleMap_strictAnti (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (Set.Ioo_subset_Icc_self ha) ha.1

theorem angle_exists {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, angleMap a = x := by
  refine ⟨Real.arccos x / Real.pi, ⟨by positivity [Real.arccos_nonneg x], ?_⟩, ?_⟩
  · exact (div_le_iff₀ Real.pi_pos).2 (by simpa using Real.arccos_le_pi x)
  · simpa [angleMap, mul_div_cancel₀ _ Real.pi_ne_zero] using Real.cos_arccos hx.1 hx.2

theorem angleMap_deriv (a : ℝ) : HasDerivAt angleMap (- (Real.pi * Real.sin (Real.pi * a))) a := by
  have h := (Real.hasDerivAt_cos (Real.pi * a)).comp a ((hasDerivAt_id a).const_mul Real.pi)
  change HasDerivAt (fun w => Real.cos (Real.pi * w)) _ a
  rw [mul_comm Real.pi (Real.sin (Real.pi*a))]
  simpa [Function.comp_def] using h

theorem angleMap_slope {a b l u : ℝ} (hab : a < b)
    (h : ∀ z ∈ Set.Ioo a b, l ≤ Real.pi * Real.sin (Real.pi * z) ∧
                             Real.pi * Real.sin (Real.pi * z) ≤ u) :
    l * (b - a) ≤ angleMap a - angleMap b ∧ angleMap a - angleMap b ≤ u * (b - a) := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope angleMap hab
    (by unfold angleMap; fun_prop) (fun z _ => (angleMap_deriv z).differentiableAt.differentiableWithinAt)
  rw [(angleMap_deriv c).deriv] at he
  have h₁ := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  constructor
  · linarith [mul_le_mul_of_nonneg_right (h c hc).1 (sub_nonneg.mpr hab.le)]
  · linarith [mul_le_mul_of_nonneg_right (h c hc).2 (sub_nonneg.mpr hab.le)]

theorem abs_sub_le_two {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) : |a-b| ≤ 2 := abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩

noncomputable def peak (a : ℝ) : ℝ[X] := 1 - C (1 / 4) * (X - C a)^2

theorem degree_peak (a : ℝ) : (peak a).natDegree ≤ 2 := by
  unfold peak
  refine (natDegree_sub_le _ _).trans ?_
  simp only [natDegree_one, zero_le, sup_of_le_right]
  refine natDegree_mul_le.trans ?_
  simp [natDegree_pow]

theorem eval_peak (a t : ℝ) : (peak a).eval t = 1 - (t-a)^2/4 := by
  simp [peak]; ring

theorem peak_exp {a t : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    |((peak a)^m).eval t| ≤ Real.exp (- ((m : ℝ) * (t-a)^2/4)) := by
  rw [eval_pow, eval_peak]
  have hab := abs_sub_le_two ht ha
  have hsq : (t-a)^2 ≤ 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (t-a)]
  have hq : 0 ≤ 1 - (t-a)^2/4 := by linarith
  rw [abs_of_nonneg (pow_nonneg hq _), show Real.exp (-( (m : ℝ)*(t-a)^2/4)) =
      (Real.exp (-(t-a)^2/4))^m by rw [← Real.exp_nat_mul]; congr 1; ring]
  apply pow_le_pow_left₀ hq
  linarith [Real.add_one_le_exp (-(t-a)^2/4)]
end Erdos1132Proof
end

section
-- InterpGrid
open Finset Filter Polynomial MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Erdos1132Proof

theorem angleMap_lower {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : 2 * (a-b)^2 ≤ |angleMap a - angleMap b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, ← neg_sub, neg_sq]
    exact this hb ha (by linarith)
  have hs₁ : b-a ≤ Real.sin (Real.pi * (b-a)/2) := by
    have h := Real.mul_le_sin (x := Real.pi * (b-a)/2) (by positivity [sub_nonneg.mpr hab])
      (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (show b-a ≤ 1 by linarith [ha.1,hb.2]) Real.pi_pos.le])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have hs₂ : b-a ≤ Real.sin (Real.pi * (b+a)/2) := by
    by_cases h : b+a ≤ 1
    · have H := Real.mul_le_sin (x := Real.pi * (b+a)/2) (by positivity [ha.1, hb.1])
        (by linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
      rw [show 2 / Real.pi * (Real.pi * (b + a) / 2) = b+a by field_simp] at H
      linarith [ha.1]
    · have H := Real.mul_le_sin (x := Real.pi * (2-(b+a))/2)
        (by positivity [show 0 ≤ 2-(b+a) by linarith [ha.2, hb.2]])
        (by nlinarith [mul_le_mul_of_nonneg_left (show 2-(b+a) ≤ 1 by linarith) Real.pi_pos.le])
      rw [show 2 / Real.pi * (Real.pi * (2 - (b + a)) / 2) = 2-(b+a) by field_simp,
        show Real.pi * (2-(b+a))/2 = Real.pi - Real.pi * (b+a)/2 by ring,
        Real.sin_pi_sub] at H
      linarith [hb.2]
  have hcos : angleMap a - angleMap b =
      2 * Real.sin (Real.pi * (b+a)/2) * Real.sin (Real.pi * (b-a)/2) := by
    unfold angleMap
    rw [Real.cos_sub_cos]
    rw [show (Real.pi*a + Real.pi*b)/2 = Real.pi*(b+a)/2 by ring,
        show (Real.pi*a - Real.pi*b)/2 = -(Real.pi*(b-a)/2) by ring, Real.sin_neg]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr (angleMap_strictAnti.antitoneOn ha hb hab)), hcos]
  rw [show 2*(a-b)^2=(2*(b-a))*(b-a) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs₂ (by norm_num)) hs₁
    (sub_nonneg.mpr hab) (mul_nonneg (by norm_num) ((sub_nonneg.mpr hab).trans hs₂))

noncomputable def mesh (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/8 : ℝ))

theorem mesh_pos {n : ℕ} (hn : 0 < n) : 0 < mesh n := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem mesh_anti {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : mesh b ≤ mesh a :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha) (by exact_mod_cast hab) (by norm_num)

theorem eventually_peak_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^4 * Real.exp (-(c*n) * (mesh n)^4) < 1 := by
  have H : Tendsto (fun v : ℝ => v ^ (8 : ℝ) * Real.exp (-(c*v))) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 c hc
  have H' := H.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    tendsto_natCast_atTop_atTop)
  filter_upwards [H'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)), eventually_ge_atTop 1]
    with n hn h₁
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change ((n : ℝ) ^ (1/2 : ℝ)) ^ (8 : ℝ) * Real.exp (-(c * (n:ℝ) ^ (1/2 : ℝ))) < 1 at hn
  rw [← Real.rpow_mul hp.le, show (1/2:ℝ)*8 = (4:ℕ) by norm_num, Real.rpow_natCast] at hn
  have he : - (c * n) * mesh n ^ 4 = -(c*(n:ℝ) ^ (1/2 : ℝ)) := by
    unfold mesh
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, show -(1/8:ℝ) * (4:ℕ) = -(1/2:ℝ) by norm_num]
    rw [neg_mul, mul_assoc]
    congr 1
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hp]
    norm_num
  rwa [he]

theorem eventually_mesh_cover {x θ : ℕ → ℝ} (hx : Function.Injective x)
    (hθ : ∀ k, θ k ∈ Set.Icc (0 : ℝ) 1) (hmap : ∀ k, angleMap (θ k) = x k)
    {E : Set ℝ} (hE : E ⊆ Set.Icc 0 1)
    (hL : ∀ᶠ n : ℕ in atTop, ∀ a ∈ E,
      Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ E, ∃ k < n, |θ k-a| < mesh n := by
  filter_upwards [hL, eventually_peak_small (by norm_num : (0:ℝ)<1/8), eventually_ge_atTop 8]
    with n hLn hsmall hn a ha
  by_contra! h
  let m := n/4
  have hdeg : ((peak (angleMap a))^m).degree < (n : WithBot ℕ) := by
    by_cases hz : (peak (angleMap a))^m = 0
    · simp [hz]
    apply (natDegree_lt_iff_degree_lt hz).mp
    rw [natDegree_pow]
    have := Nat.mul_le_mul_left m (degree_peak (angleMap a))
    dsimp [m] at *; omega
  have hm : (n:ℝ)/8 ≤ (m:ℝ) := (div_le_iff₀ (by norm_num)).mpr (by
    exact_mod_cast (show n ≤ m*8 by dsimp [m]; omega))
  have hh : ∀ k < n, |((peak (angleMap a))^m).eval (x k)| ≤
      Real.exp (-((1/8 : ℝ)*n)*(mesh n)^4) := by
    intro k hk
    rw [← hmap k]
    apply (peak_exp (angleMap_mem a) (angleMap_mem (θ k)) m).trans
    apply Real.exp_le_exp.mpr
    have H := angleMap_lower (hθ k) (hE ha)
    have hs : 2 * (mesh n)^2 ≤ |angleMap (θ k)-angleMap a| := by
      rw [← sq_abs] at H
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mesh_pos (by omega)).le (h k hk) 2)
        (by norm_num)).trans H
    have hs' : 4 * mesh n ^ 4 ≤ (angleMap (θ k)-angleMap a)^2 := by
      calc _ = (2 * (mesh n)^2)^2 := by ring
           _ ≤ _ := by rw [← sq_abs (angleMap (θ k)-angleMap a)]; exact pow_le_pow_left₀ (by positivity) hs 2
    have hs'' := mul_le_mul hm hs' (by positivity) (Nat.cast_nonneg m)
    linarith
  have hp := eval_le_L x hx _ hdeg (angleMap a) _ hh
  rw [eval_pow, eval_peak, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, one_pow,
    abs_one] at hp
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_le_self (Nat.cast_nonneg n)
  have he : (n:ℝ) ≤ (n:ℝ)^4 := by nlinarith [pow_le_pow_right₀ hnR (show 1 ≤ 4 by decide)]
  have := mul_le_mul_of_nonneg_left ((hLn a ha).trans (hlog.trans he))
    (Real.exp_pos (-((1/8 : ℝ)*n)*(mesh n)^4)).le
  rw [mul_comm] at hsmall
  linarith

noncomputable def grid (m j : ℕ) (u : ℝ) : ℝ :=
  ((j : ℝ) + if Even j then u else 1-u) / m

theorem grid_in_cell {m j : ℕ} (hj : j < m) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    grid m j u ∈ Set.Ioo ((j:ℝ)/m) ((j+1:ℝ)/m) := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold grid
  split <;> constructor <;> gcongr <;> linarith [hu.1,hu.2]

theorem grid_mem {m j : ℕ} (hj : j < m) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    grid m j u ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := grid_in_cell hj hu
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact ⟨(by positivity : 0 ≤ (j:ℝ)/m).trans_lt h₁, h₂.trans_le <|
    (div_le_one hm).2 (by exact_mod_cast (show j+1 ≤ m by omega))⟩

theorem grid_inj {m : ℕ} {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Set.InjOn (fun j => angleMap (grid m j u)) (range m : Set ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have eq := angleMap_strictAnti.injOn (Set.Ioo_subset_Icc_self (grid_mem hi hu))
    (Set.Ioo_subset_Icc_self (grid_mem hj hu)) h
  have hh : ∀ a b : ℕ, a < m → b < m → a < b → grid m a u < grid m b u := by
    intro a b ha hb hab
    exact (grid_in_cell ha hu).2.trans <| (div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.succ_le_of_lt hab)) (Nat.cast_nonneg m)).trans_lt (grid_in_cell hb hu).1
  exact le_antisymm (le_of_not_gt (fun H => (hh j i hj hi H).ne eq.symm))
    (le_of_not_gt (fun H => (hh i j hi hj H).ne eq))

open Polynomial.Chebyshev in
theorem grid_eval {m j : ℕ} (hj : j < m) (u : ℝ) :
    (T ℝ (m:ℤ)).eval (angleMap (grid m j u)) = Real.cos (Real.pi * u) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [angleMap, T_real_cos, Int.cast_natCast, grid,
    show (m:ℝ) * (Real.pi * (((j:ℝ) + if Even j then u else 1-u) / m)) =
      (j:ℝ)*Real.pi + Real.pi * (if Even j then u else 1-u) by field_simp]
  split_ifs with he
  · obtain ⟨d, hd⟩ := he
    rw [hd, Nat.cast_add, show ((d:ℝ)+d)*Real.pi + Real.pi*u = Real.pi*u + (d:ℝ)*(2*Real.pi) by ring]
    exact Real.cos_add_nat_mul_two_pi _ _
  · have ho : Odd j := Nat.not_even_iff_odd.mp he
    obtain ⟨d, hd⟩ := ho
    rw [hd, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
      show (2*(d:ℝ)+1)*Real.pi + Real.pi*(1-u) = -(Real.pi*u) + ((d+1:ℕ):ℝ)*(2*Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]

open Polynomial.Chebyshev in
theorem grid_poly {m : ℕ} (hmp : 0 < m) {u : ℝ} (hmu : u ∈ Set.Ioo (0:ℝ) 1) :
    T ℝ (m:ℤ) - C (Real.cos (Real.pi*u)) =
      C ((2:ℝ)^(m-1)) * ∏ i ∈ range m, (X - C (angleMap (grid m i u))) := by
  let y := fun j => angleMap (grid m j u)
  let P := T ℝ (m:ℤ) - C (Real.cos (Real.pi*u))
  let Q : ℝ[X] := ∏ i ∈ range m, (X - C (y i))
  change P = C ((2:ℝ)^(m-1)) * Q
  have hT : (T ℝ (m:ℤ)).natDegree = m := by simp [natDegree_T]
  have hT' : (T ℝ (m:ℤ)).degree = (m : WithBot ℕ) := by simp [degree_T]
  have hPm : P.natDegree = m := by
    exact (natDegree_sub_eq_left_of_natDegree_lt (by simpa [hT] using hmp)).trans hT
  have hPnz : P ≠ 0 := by intro e; simp [e] at hPm; omega
  have hlead : P.leadingCoeff = (2:ℝ)^(m-1) := by
    rw [show P.leadingCoeff = (T ℝ (m:ℤ)).leadingCoeff by
      unfold P; apply leadingCoeff_sub_of_degree_lt
      rw [hT']; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hmp)]
    simp [leadingCoeff_T]
  have hQ : Q.Monic := monic_prod_X_sub_C y _
  have hQm : Q.natDegree = m := by simp [Q]
  apply eq_of_degree_sub_lt_of_eval_index_eq (range m) (grid_inj hmu)
  · have hC : (C ((2:ℝ)^(m-1)) * Q).natDegree = m := by rw [natDegree_C_mul (by positivity),hQm]
    have hcl : (C ((2:ℝ)^(m-1)) * Q).leadingCoeff = (2:ℝ)^(m-1) := by
      simp [leadingCoeff_mul, hQ.leadingCoeff]
    have hPdeg : P.degree = (m : WithBot ℕ) := by rw [degree_eq_natDegree hPnz, hPm]
    rw [card_range, ← hPdeg]
    apply degree_sub_lt_left _ hPnz (hlead.trans hcl.symm)
    rw [hPdeg, degree_eq_natDegree (mul_ne_zero (by simp) hQ.ne_zero), hC]
  · intro i hi
    change P.eval (y i) = _
    unfold P
    rw [eval_sub, eval_C, show (T ℝ (m:ℤ)).eval (y i) = _ from grid_eval (mem_range.mp hi) u,
      sub_self, eval_mul, eval_C]
    change 0 = _ * Q.eval (y i)
    suffices Q.eval (y i) = 0 by simp [this]
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero hi (sub_self _)

open Polynomial.Chebyshev in
theorem grid_denoms {m : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (1/4 : ℝ) (3/4)) :
    ∀ j < m, (m:ℝ)/2^(m:ℕ) ≤ D (fun j => angleMap (grid m j u)) m j := by
  intro j hj
  let y := fun j => angleMap (grid m j u)
  let P := T ℝ (m:ℤ) - C (Real.cos (Real.pi*u))
  have hmu : u ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hmp : 0 < m := by omega
  have hprod : P = C ((2:ℝ)^(m-1)) * ∏ i ∈ range m, (X - C (y i)) := grid_poly hmp hmu
  have hd₁ : |P.derivative.eval (y j)| = 2^(m-1) * D y m j := by
    rw [hprod, ← mul_prod_erase _ _ (mem_range.mpr hj), ← mul_assoc, derivative_mul,
      eval_add, eval_mul, derivative_mul]
    simp only [derivative_C, zero_mul, mul_zero, derivative_sub, derivative_X, sub_zero, zero_add,
      mul_one, eval_mul, eval_C, eval_sub, eval_X, sub_self, add_zero, abs_mul, abs_of_nonneg
        (show 0 ≤ (2:ℝ)^(m-1) by positivity), D, W, eval_prod, abs_prod]
  have hd₂ : (m:ℝ)/2 ≤ |P.derivative.eval (y j)| := by
    let z := Real.pi * grid m j u
    have hz : 0 < z ∧ z < Real.pi := by
      obtain ⟨h₁,h₂⟩ := grid_mem hj hmu
      exact ⟨mul_pos Real.pi_pos h₁, by nlinarith [mul_lt_mul_of_pos_left h₂ Real.pi_pos]⟩
    have H : (fun t : ℝ => (T ℝ (m:ℤ)).eval (Real.cos t)) = fun t => Real.cos ((m:ℝ)*t) := by
      ext t; simp [T_real_cos]
    have h := ((T ℝ (m:ℤ)).hasDerivAt (Real.cos z)).comp z (Real.hasDerivAt_cos z)
    change HasDerivAt (fun t => (T ℝ (m:ℤ)).eval (Real.cos t)) _ z at h
    rw [H] at h
    have h' := (Real.hasDerivAt_cos ((m:ℝ)*z)).comp z ((hasDerivAt_id z).const_mul (m:ℝ))
    have h'' := h.unique (by simpa [Function.comp_def] using h')
    have hc : Real.cos ((m:ℝ)*z) = Real.cos (Real.pi*u) := by
      rw [← Int.cast_natCast (R := ℝ) m, ← T_real_cos]
      exact grid_eval hj u
    have hs : (1/2:ℝ) ≤ |Real.sin ((m:ℝ)*z)| := by
      have hcu : |Real.cos (Real.pi*u)| ≤ Real.sqrt 2 / 2 := by
        apply abs_le.mpr
        constructor
        · have hh := Real.strictAntiOn_cos.antitoneOn
            (show Real.pi*u ∈ Set.Icc 0 Real.pi from ⟨by positivity [hmu.1],by nlinarith [Real.pi_pos,hmu.2]⟩)
            (show 3*Real.pi/4 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
            (by nlinarith [mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le])
          rw [show 3*Real.pi/4 = Real.pi - Real.pi/4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at hh
          linarith
        · have hh := Real.strictAntiOn_cos.antitoneOn
            (show Real.pi/4 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
            (show Real.pi*u ∈ Set.Icc 0 Real.pi from ⟨by positivity [hmu.1],by nlinarith [Real.pi_pos,hmu.2]⟩)
            (by nlinarith [mul_le_mul_of_nonneg_left hu.1 Real.pi_pos.le])
          rwa [Real.cos_pi_div_four] at hh
      have hcs := pow_le_pow_left₀ (abs_nonneg _) hcu 2
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hcs
      have Hs := Real.sin_sq_add_cos_sq ((m:ℝ)*z)
      rw [hc] at Hs
      nlinarith [sq_abs (Real.sin ((m:ℝ)*z)),abs_nonneg (Real.sin ((m:ℝ)*z))]
    have hh := congrArg abs h''
    simp only [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hh
    have hg : |(T ℝ (m:ℤ)).derivative.eval (Real.cos z)| * |Real.sin z| ≤
        |(T ℝ (m:ℤ)).derivative.eval (Real.cos z)| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    simp only [P, y, derivative_sub, derivative_C, sub_zero]
    change (m:ℝ)/2 ≤ |(T ℝ (m:ℤ)).derivative.eval (Real.cos z)|
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m)]
  rw [hd₁] at hd₂
  rw [div_le_iff₀ (by positivity)]
  have hm : 2^m = (2:ℝ)^(m-1) * 2 := by
    conv_lhs => rw [show m = m-1+1 by omega, pow_succ]
  change (m:ℝ) ≤ D y m j * 2^m
  rw [hm]
  linarith only [hd₂]

open Polynomial.Chebyshev in
theorem grid_basis_bdd {m : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (1/4 : ℝ) (3/4))
    {j : ℕ} (hj : j < m) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |Erdos1132Proof.lagrangeBasisL m (fun j => angleMap (grid m j u)) j t| ≤ 2*m := by
  let y := fun j => angleMap (grid m j u)
  let P := T ℝ (m:ℤ) - C (Real.cos (Real.pi*u))
  have hm : 0 < m := by omega
  have hmu : u ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have he : |P.eval t| = 2^(m-1) * W y (range m) t := by
    unfold P
    rw [grid_poly hm hmu, eval_mul, eval_C, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(m-1))]
    simp [y, W, eval_prod, abs_prod]
  have hder : ∀ z ∈ Set.Icc (-1:ℝ) 1, |P.derivative.eval z| ≤ (m:ℝ)^2 := by
    intro z hz
    simpa [P, derivative_T_eval_one] using abs_iterate_derivative_T_real_le (m:ℤ) 1 (abs_le.mpr hz)
  have hPv : P.eval (y j) = 0 := by simp [P, y, grid_eval hj]
  have hLip : |P.eval t| ≤ (m:ℝ)^2 * |t-y j| := by
    have hyy : y j ∈ Set.Icc (-1:ℝ) 1 := angleMap_mem _
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z => P.eval z)
      (s := Set.Icc (-1:ℝ) 1)
      (fun z _ => (P.hasDerivAt z).differentiableAt)
      (fun z hz => by
        rw [(P.hasDerivAt z).deriv, Real.norm_eq_abs]
        exact hder z hz)
      (convex_Icc _ _) hyy ht
    simpa [Real.norm_eq_abs, hPv] using hh
  by_cases hty : t = y j
  · subst t
    rw [Erdos1132Proof.lagrangeBasisL, Lagrange.eval_basis_self (grid_inj hmu) (mem_range.mpr hj), abs_one]
    exact_mod_cast (show 1 ≤ 2*m by omega)
  · have hh : W y (range m) t = |t-y j| * W y ((range m).erase j) t := by
      unfold W; exact (mul_prod_erase _ _ (mem_range.mpr hj)).symm
    rw [he, hh] at hLip
    have hh₁ : 2^(m-1) * W y ((range m).erase j) t ≤ (m:ℝ)^2 := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr hty))
      linarith only [hLip]
    change |Erdos1132Proof.lagrangeBasisL m y j t| ≤ _
    rw [abs_basis_eq, div_le_iff₀ ((div_pos (by exact_mod_cast hm) (by positivity)).trans_le
      (grid_denoms hu j hj))]
    have hh₂ := grid_denoms hu j hj
    have h2 := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp hh₂
    have H : (2:ℝ)^m = 2^(m-1)*2 := by conv_lhs => rw [show m=m-1+1 by omega, pow_succ]
    rw [H] at h2
    change W y ((range m).erase j) t ≤ 2 * (m:ℝ) * D y m j
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(m-1) by positivity)
    nlinarith only [hh₁, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)]

end Erdos1132Proof
end

section
-- InterpBlocks
open Finset Filter Polynomial
open scoped BigOperators Topology Matrix

namespace Erdos1132Proof

theorem prod_le_mean_pow {ι : Type*} [Fintype ι] {A : ℝ} (_hA : 0 ≤ A)
    (hι : 0 < Fintype.card ι) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i ≤ Fintype.card ι * A) : ∏ i, z i ≤ A ^ Fintype.card ι := by
  let n := Fintype.card ι
  have hn : 0 < (n:ℝ) := by exact_mod_cast hι
  have H := Real.geom_mean_le_arith_mean_weighted (univ : Finset ι) (fun _ => (n:ℝ)⁻¹) z
    (fun _ _ => inv_nonneg.mpr hn.le) (by simp [n, show (Fintype.card ι : ℝ) ≠ 0 from hn.ne'])
    (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i), ← mul_sum] at H
  have H' : (∏ i, z i) ^ (n:ℝ)⁻¹ ≤ A := H.trans <| by
    rw [← div_eq_inv_mul, div_le_iff₀ hn, mul_comm]
    exact hs
  have HH := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => hz i) _) H' n
  rw [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg fun i _ => hz i), inv_mul_cancel₀ hn.ne',
    Real.rpow_one] at HH
  exact HH

theorem det_sq_le {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) : B.det^2 ≤ (m:ℝ)^m := by
  let A := Bᴴ * B
  have hA : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have ht : A.trace ≤ (m:ℝ)*m := by
    unfold A Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1:ℝ) := by
        apply sum_le_sum; intro i _
        apply sum_le_sum; intro j _
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hB j i) 2
        rwa [sq_abs, one_pow, sq] at hh
      _ = _ := by simp
  rw [hA.isHermitian.trace_eq_sum_eigenvalues] at ht
  have hp := prod_le_mean_pow (Nat.cast_nonneg m) (by simpa using hm)
    hA.isHermitian.eigenvalues hA.eigenvalues_nonneg (by simpa using ht)
  have he : A.det = ∏ i, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  rw [← he] at hp
  simpa [A, Matrix.det_mul, Matrix.det_conjTranspose, sq] using hp

theorem angle_sep_le (a b : ℝ) : |angleMap a-angleMap b| ≤ Real.pi*|a-b| := by
  unfold angleMap
  exact (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos])

theorem prod_D_succ (x : ℕ → ℝ) (m : ℕ) :
    ∏ k ∈ range (m+1), D x (m+1) k = (∏ k ∈ range m, D x m k) * W x (range m) (x m)^2 := by
  rw [prod_range_succ]
  have he : ∀ k ∈ range m, D x (m+1) k = D x m k * |x k - x m| := by
    intro k hk
    rw [D_split x (mem_range.mp hk) (Nat.le_succ _)]
    simp [W, Nat.Ico_succ_singleton]
  rw [prod_congr rfl he, prod_mul_distrib]
  rw [show (∏ k ∈ range m, |x k - x m|) = W x (range m) (x m) by simp [W, abs_sub_comm]]
  rw [show D x (m+1) m = W x (range m) (x m) by
    simp [D, range_add_one]]
  ring

theorem vandermonde_sq (x : ℕ → ℝ) (m : ℕ) :
    (Matrix.vandermonde (fun i : Fin m => x i)).det ^ 2 = ∏ k ∈ range m, D x m k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_D_succ, ← ih]
    simp only [Matrix.det_vandermonde, Fin.prod_univ_castSucc (n := m)]
    have he : ∀ i : Fin m,
        (∏ j ∈ Ioi i.castSucc, (x ↑j - x ↑i.castSucc)) =
          (∏ j ∈ Ioi i, (x ↑j - x ↑i)) * (x m - x i) := by
      intro i
      have hI : Ioi i.castSucc = insert (Fin.last m) ((Ioi i).map Fin.castSuccEmb) := by
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [mem_Ioi, mem_insert, true_or]
          exact iff_true_intro (show i.val < m from i.isLt)
        · simp only [mem_Ioi, mem_insert, Finset.mem_map]
          constructor
          · intro h; exact Or.inr ⟨j, h, rfl⟩
          · rintro (h|⟨a, ha, he⟩)
            · have he := congrArg Fin.val h; simp at he; omega
            · exact (Fin.castSuccEmb.injective he : a = j) ▸ ha
      rw [hI, prod_insert (by simp), prod_map]
      simp [mul_comm]
    simp_rw [he, prod_mul_distrib]
    have hv : (∏ j ∈ Ioi (Fin.last m), (x ↑j - x ↑(Fin.last m))) = 1 := by
      rw [show Ioi (Fin.last m) = ∅ by
        ext j; simp only [mem_Ioi, notMem_empty, iff_false]; exact show ¬m < j.val by omega, prod_empty]
    rw [hv, mul_one, mul_pow]
    congr 1
    rw [← sq_abs, abs_prod, Fin.prod_univ_eq_prod_range (fun i => |x m - x i|)]
    rfl

/-- The Vandermonde estimate controls the product of all the Newton denominators. -/
theorem prod_D_upper {x : ℕ → ℝ} (hbox : ∀ k, x k ∈ Set.Icc (-1:ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    ∏ k ∈ range m, D x m k ≤ (m:ℝ)^m / 2^(m*(m-1)-(m-1)*2) := by
  classical
  let P := fun i : Fin m => Polynomial.Chebyshev.T ℝ (i.val:ℤ)
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => (P j).eval (x i))
  have hB : ∀ i j, |B i j| ≤ 1 := by
    intro i j
    obtain ⟨a, ha, hax⟩ := angle_exists (hbox i)
    change |(P j).eval (x i)| ≤ 1
    rw [← hax, angleMap]
    exact (by simp [P, Polynomial.Chebyshev.T_real_cos, Real.abs_cos_le_one])
  have hd := det_sq_le hm B hB
  have hdeg : ∀ i : Fin m, (P i).natDegree = i := by intro i; simp [P, Polynomial.Chebyshev.natDegree_T]
  have hM : (Matrix.of (fun (i j : Fin m) => (P j).coeff i)).det =
      ∏ j : Fin m, (P j).leadingCoeff := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact prod_congr rfl (fun j _ => by simp [Matrix.of_apply, leadingCoeff, hdeg])
    · intro i j hij
      apply coeff_eq_zero_of_natDegree_lt
      simpa [hdeg] using hij
  have hdet : B.det = (Matrix.vandermonde (fun i : Fin m => x i)).det *
      ∏ j : Fin m, (P j).leadingCoeff := by
    unfold B
    rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ _
      (fun i => (hdeg i).le), Matrix.det_mul, hM]
  have hcoeff : (∏ j : Fin m, (P j).leadingCoeff)^2 = (2:ℝ)^(m*(m-1)-(m-1)*2) := by
    simp only [P, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
    rw [Fin.prod_univ_eq_prod_range (fun j => (2:ℝ)^(j-1)), Finset.prod_pow_eq_pow_sum, ← pow_mul]
    congr 1
    have hs : ∀ m : ℕ, (∑ j ∈ range m, (j-1))*2 = m*(m-1)-(m-1)*2 := by
      intro m
      cases m with
      | zero => simp
      | succ v =>
        rw [sum_range_succ']
        simp only [Nat.add_one_sub_one, Nat.zero_sub, add_zero, sum_range_id_mul_two]
        rcases v with _ | v
        · simp
        · simp only [Nat.succ_sub_one]
          have H : (v+1+1)*(v+1) = (v+1)*v + (v+1)*2 := by ring
          change (v+1)*v = (v+1+1)*(v+1) - (v+1)*2
          omega
    exact hs m
  rw [hdet, mul_pow, vandermonde_sq, hcoeff] at hd
  exact (le_div_iff₀ (by positivity)).2 hd

end Erdos1132Proof
end

section
-- InterpMeasure
open Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Erdos1132Proof

noncomputable def dyad (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem dyad_pos (k : ℕ) : 0 < dyad k := by unfold dyad; positivity

theorem dyad_tendsto : Tendsto dyad atTop (𝓝 (0:ℝ)) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem affine_volume (E : Set ℝ) (b a : ℝ) (ha : a ≠ 0) :
    volume ((fun u : ℝ => b + a*u) ⁻¹' E) = ENNReal.ofReal |a⁻¹| * volume E := by
  have he : (fun u : ℝ => b + a*u) ⁻¹' E =
      (a * ·) ⁻¹' ((· + b) ⁻¹' E) := by ext; simp [add_comm]
  rw [he, Real.volume_preimage_mul_left ha, measure_preimage_add_right]

theorem grid_volume {m : ℕ} (hm : 0 < m) (j : ℕ) (E : Set ℝ) :
    volume (grid m j ⁻¹' E) = (m : ℝ≥0∞) * volume E := by
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  unfold grid
  by_cases hj : Even j
  · simp only [if_pos hj]
    rw [show (fun u : ℝ => ((j:ℝ)+u)/m) = (fun u => (j:ℝ)/m + (m:ℝ)⁻¹*u) by ext; ring,
      affine_volume E _ _ (inv_ne_zero hmp.ne'), inv_inv, abs_of_pos hmp]
    simp
  · simp only [if_neg hj]
    rw [show (fun u : ℝ => ((j:ℝ)+(1-u))/m) = (fun u => ((j:ℝ)+1)/m + (-(m:ℝ)⁻¹)*u) by ext; ring,
      affine_volume E _ _ (neg_ne_zero.mpr (inv_ne_zero hmp.ne')), inv_neg, inv_inv, abs_neg, abs_of_pos hmp]
    simp

theorem grid_cont (m j : ℕ) : Continuous (grid m j) := by
  unfold grid
  split <;> fun_prop


open Classical in
/-- At some level of the Chebyshev polynomial, almost all of its level nodes
belong to a set of almost full angular measure. -/
theorem grid_hits {E : Set ℝ} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε)
    (hvol : volume ((Set.Icc (0:ℝ) 1) \ E) < ENNReal.ofReal ε) {m : ℕ} (hm : 0 < m) :
    ∃ u ∈ Set.Icc (1/4 : ℝ) (3/4),
      (1-2*ε) * m ≤ (((range m).filter (fun j => grid m j u ∈ E)).card : ℝ) := by
  classical
  let U := Set.Icc (1/4:ℝ) (3/4)
  let I := fun j : ℕ => Set.Ioo ((j:ℝ)/m) (((j:ℝ)+1)/m)
  let V := fun j => grid m j ⁻¹' (((Set.Icc (0:ℝ) 1) \ E) ∩ I j)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hV : ∀ j, MeasurableSet (V j) := fun j =>
    ((measurableSet_Icc.diff hE).inter measurableSet_Ioo).preimage (grid_cont m j).measurable
  have hI : (range m : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj hij
    wlog hh : i < j generalizing i j
    · exact (this hj hi hij.symm (by omega)).symm
    have h : ((i:ℝ)+1)/m ≤ (j:ℝ)/m := div_le_div_of_nonneg_right
      (by exact_mod_cast (show i+1 ≤ j by omega)) hmR.le
    exact Set.disjoint_left.mpr fun a ha hb => (not_lt_of_ge h) (hb.1.trans ha.2)
  have hsumV : (∑ j ∈ range m, volume (V j)) < (m : ℝ≥0∞) * ENNReal.ofReal ε := by
    simp_rw [V, grid_volume hm]
    rw [← mul_sum, ← measure_biUnion_finset (fun i hi j hj h => (hI hi hj h).mono
      Set.inter_subset_right Set.inter_subset_right) (fun j _ => (measurableSet_Icc.diff hE).inter measurableSet_Ioo)]
    rw [mul_comm (m:ℝ≥0∞), mul_comm (m:ℝ≥0∞)]
    refine ENNReal.mul_lt_mul_left (a := (m:ℝ≥0∞)) (by simp [hm.ne']) (by simp) (lt_of_le_of_lt (measure_mono ?_) hvol)
    intro a ha; obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp ha; exact h.1
  by_contra! h
  have hs : ∀ u : ℝ, U.indicator (fun _ => ENNReal.ofReal (2*ε*m)) u ≤
      ∑ j ∈ range m, (V j).indicator (fun _ => (1 : ℝ≥0∞)) u := by
    intro u
    by_cases hu : u ∈ U
    · rw [Set.indicator_of_mem hu]
      have hu' : u ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
      have he : (∑ j ∈ range m, (V j).indicator (fun _ => (1:ℝ≥0∞)) u) =
          (((range m).filter fun j => grid m j u ∉ E).card : ℝ≥0∞) := by
        simp only [Set.indicator_apply, sum_boole]
        apply congrArg (fun s : Finset ℕ => (s.card : ℝ≥0∞))
        ext j
        simp only [mem_filter, mem_range]
        exact and_congr_right fun hj => ⟨fun h => h.1.2, fun h =>
          ⟨⟨Set.Ioo_subset_Icc_self (grid_mem hj hu'), h⟩, grid_in_cell hj hu'⟩⟩
      rw [he, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      have he' := card_filter_add_card_filter_not (s := range m) (fun j => grid m j u ∈ E)
      rw [card_range] at he'
      have hh := h u hu
      have heR : (((range m).filter fun j => grid m j u ∈ E).card : ℝ) +
        (((range m).filter fun j => grid m j u ∉ E).card : ℝ) = (m:ℝ) := by exact_mod_cast he'
      linarith [hh, heR]
    · rw [Set.indicator_of_notMem hu]; positivity
  have hi := lintegral_mono (μ := (volume : Measure ℝ)) hs
  rw [lintegral_indicator_const measurableSet_Icc, lintegral_finsetSum _
    (fun j _ => measurable_const.indicator (hV j))] at hi
  simp_rw [lintegral_indicator_const (hV _), one_mul] at hi
  have he : ENNReal.ofReal (2*ε*m) * volume U = (m : ℝ≥0∞)*ENNReal.ofReal ε := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hmR.le]
    congr 1; ring
  exact (not_lt_of_ge (he ▸ hi)) hsumV

/-- Large compact sets on which the assumed pointwise bounds are uniform. -/
theorem large_E (x : ℕ → ℝ) (h : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
    ∀ᶠ n : ℕ in atTop, Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n)
    {ε : ℝ} (hε : 0 < ε) : ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Set.Ioo (0:ℝ) 1 ∧
      volume ((Set.Icc (0:ℝ) 1) \ E) < ENNReal.ofReal ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ a ∈ E, Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n := by
  let δ := fun N : ℕ => ((N:ℝ)+2)⁻¹
  let B := fun N => Set.Icc (δ N) (1-δ N) ∩
    ⋂ (n : ℕ) (_ : N ≤ n), {a | Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n}
  have hδ (N : ℕ) : 0 < δ N := by dsimp [δ]; positivity
  have hsub (N : ℕ) : B N ⊆ Set.Ioo (0:ℝ) 1 := fun a ha =>
    ⟨(hδ N).trans_le ha.1.1, ha.1.2.trans_lt (by linarith [hδ N])⟩
  have hcl (N : ℕ) : IsClosed (B N) := isClosed_Icc.inter <| isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_le ((continuous_L x n).comp (by unfold angleMap; fun_prop)) continuous_const
  have hmono : Monotone B := by
    intro i j hij a ha
    have hle : δ j ≤ δ i := inv_anti₀ (by positivity) (by gcongr)
    exact ⟨⟨hle.trans ha.1.1, ha.1.2.trans (by linarith)⟩,
      Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn =>
        Set.mem_iInter.mp (Set.mem_iInter.mp ha.2 n) (hij.trans hn)⟩
  have hU : (⋃ N, B N) = Set.Ioo (0:ℝ) 1 := by
    refine Set.Subset.antisymm (Set.iUnion_subset hsub) ?_
    intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h a ha)
    have hδ0 : Tendsto δ atTop (𝓝 (0:ℝ)) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
    obtain ⟨j, hj, hja, hjb⟩ := ((eventually_ge_atTop N).and
      ((hδ0.eventually (gt_mem_nhds ha.1)).and (hδ0.eventually (gt_mem_nhds (sub_pos.mpr ha.2))))).exists
    exact Set.mem_iUnion.mpr ⟨j, ⟨⟨hja.le, by linarith⟩, Set.mem_iInter.mpr fun n =>
      Set.mem_iInter.mpr fun hn => hN n (hj.trans hn)⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hmono
  rw [hU, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at ht
  have htR := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).comp ht
  obtain ⟨N, hN⟩ := (htR.eventually (lt_mem_nhds (show 1-ε < (1:ℝ≥0∞).toReal by simp; linarith))).exists
  have hNJ : B N ⊆ (Set.Icc (0:ℝ) 1) := (hsub N).trans Set.Ioo_subset_Icc_self
  refine ⟨B N, isCompact_Icc.of_isClosed_subset (hcl N) hNJ, hsub N, ?_, ?_⟩
  · have hfin : volume (Set.Icc (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hv : volume ((Set.Icc (0:ℝ) 1) \ B N) ≠ ⊤ := ne_top_of_le_ne_top hfin
        (measure_mono Set.sdiff_subset)
    rw [← ENNReal.toReal_lt_toReal hv ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
    change volume.real ((Set.Icc (0:ℝ) 1) \ B N) < ε
    rw [measureReal_sdiff hNJ (hcl N).measurableSet hfin, Real.volume_real_Icc_of_le (by norm_num)]
    change 1-ε < volume.real (B N) at hN
    linarith
  · exact eventually_atTop.mpr ⟨N, fun n hn a ha => Set.mem_iInter.mp (Set.mem_iInter.mp ha.2 n) hn⟩

theorem density_centres {E : Set ℝ} (hE : MeasurableSet E) (hi : E ⊆ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hvol : volume ((Set.Icc (0:ℝ) 1) \ E) < ENNReal.ofReal ε) :
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ E ∧ volume ((Set.Icc (0:ℝ) 1) \ F) < ENNReal.ofReal ε ∧
      ∃ K : ℕ, ∀ a ∈ F, ∀ k ≥ K,
        volume.real (Metric.closedBall a (dyad k) \ E) ≤ dyad k / 1000 := by
  let f := fun K => E ∩ ⋂ (k : ℕ) (_ : K ≤ k),
    {a | volume.real (Metric.closedBall a (dyad k) \ E) ≤ dyad k / 1000}
  have hmeas : ∀ K, MeasurableSet (f K) := by
    intro K
    refine hE.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
    have h : MeasurableSet {ab : ℝ × ℝ | dist ab.2 ab.1 ≤ dyad k ∧ ab.2 ∉ E} := by
      exact (isClosed_le (by fun_prop : Continuous (fun ab : ℝ × ℝ => dist ab.2 ab.1)) continuous_const).measurableSet.inter
        (hE.compl.preimage measurable_snd)
    exact measurableSet_le (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h).ennreal_toReal measurable_const
  have hfsub : ∀ K, f K ⊆ E := fun _ => Set.inter_subset_left
  have hmono : Monotone f := by
    intro i j hij a ha
    exact ⟨ha.1, Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk =>
      Set.mem_iInter.mp (Set.mem_iInter.mp ha.2 k) (hij.trans hk)⟩
  have hae : ∀ᵐ a ∂(volume : Measure ℝ).restrict E, a ∈ ⋃ K, f K := by
    filter_upwards [ae_restrict_mem hE,
      IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) E 0] with a ha ht
    have hg := ht (fun _ : ℕ => a) dyad
      (tendsto_nhdsWithin_iff.mpr ⟨dyad_tendsto, Eventually.of_forall fun k => dyad_pos k⟩)
       (Eventually.of_forall fun k => by simp)
    have hgR := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).comp hg
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hgR.eventually (lt_mem_nhds
      (by norm_num : (1 - 1/2000:ℝ) < (1:ℝ≥0∞).toReal)))
    refine Set.mem_iUnion.mpr ⟨K,ha,Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk => ?_⟩
    let B := Metric.closedBall a (dyad k)
    have hB : volume.real B = 2 * dyad k := by
      unfold B
      rw [Real.closedBall_eq_Icc, Real.volume_real_Icc_of_le (by linarith [dyad_pos k])]
      ring
    have hfin : volume B ≠ ⊤ := by unfold B; rw [Real.closedBall_eq_Icc,Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hq := hK k hk
    change 1-1/2000 < (volume (E ∩ B) / volume B).toReal at hq
    rw [ENNReal.toReal_div] at hq
    change 1-1/2000 < volume.real (E ∩ B) / volume.real B at hq
    rw [hB] at hq
    change volume.real (B \ E) ≤ _
    rw [show B \ E = B \ (E ∩ B) by ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto,
      measureReal_sdiff Set.inter_subset_right (hE.inter measurableSet_closedBall) hfin, hB]
    linarith [(lt_div_iff₀ (show 0 < 2*dyad k by positivity [dyad_pos k])).mp hq]
  have heq : volume (⋃ K, f K) = volume E := by
    apply measure_congr
    filter_upwards [(ae_restrict_iff' hE).mp hae] with a ha
    exact ⟨fun h => Set.iUnion_subset hfsub h, ha⟩
  have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hmono
  rw [heq] at ht
  have hJfin : volume (Set.Icc (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hJfin (measure_mono (hi.trans Set.Ioo_subset_Icc_self))
  have hR := (ENNReal.tendsto_toReal hEfin).comp ht
  have hpre : 1-ε < volume.real E := by
    have hfin := ne_top_of_le_ne_top hJfin (measure_mono (Set.sdiff_subset : (Set.Icc (0:ℝ) 1) \ E ⊆ (Set.Icc (0:ℝ) 1)))
    have H : volume.real ((Set.Icc (0:ℝ) 1) \ E) < ε := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le] using
        (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hvol
    rw [measureReal_sdiff (hi.trans Set.Ioo_subset_Icc_self) hE hJfin,
      Real.volume_real_Icc_of_le (by norm_num)] at H
    linarith
  obtain ⟨K,hK⟩ := (hR.eventually (lt_mem_nhds hpre)).exists
  refine ⟨f K, hmeas K, hfsub K, ?_, K, fun a ha k hk => Set.mem_iInter.mp (Set.mem_iInter.mp ha.2 k) hk⟩
  have hfin := ne_top_of_le_ne_top hJfin (measure_mono (Set.sdiff_subset : (Set.Icc (0:ℝ) 1) \ f K ⊆ (Set.Icc (0:ℝ) 1)))
  rw [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
  change volume.real ((Set.Icc (0:ℝ) 1) \ f K) < ε
  rw [measureReal_sdiff ((hfsub K).trans (hi.trans Set.Ioo_subset_Icc_self)) (hmeas K) hJfin,
    Real.volume_real_Icc_of_le (by norm_num)]
  change 1-ε < volume.real (f K) at hK
  linarith

end Erdos1132Proof
end

section
-- InterpGrowth
open Finset Filter Polynomial MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Erdos1132Proof

theorem degree_lt_of_nat_lt {P : ℝ[X]} {n : ℕ} (h : P.natDegree < n) : P.degree < n := by
  by_cases hp : P = 0
  · simp [hp]
  · exact (natDegree_lt_iff_degree_lt hp).mp h

noncomputable def Wpoly (x : ℕ → ℝ) (s : Finset ℕ) : ℝ[X] := ∏ i ∈ s, (X - C (x i))

theorem Wpoly_abs (x : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) : |(Wpoly x s).eval t| = W x s t := by
  simp [Wpoly, W, eval_prod, abs_prod]

open Classical in
/-- Localized Chebyshev interpolation tests force almost all of the initial segment to
lie close to the chosen large set. -/
theorem count_near {x θ : ℕ → ℝ} (hx : Function.Injective x)
    (hθ : ∀ k, θ k ∈ Set.Icc (0:ℝ) 1) (hmap : ∀ k, angleMap (θ k) = x k)
    {E F : Set ℝ} (hE : E ⊆ Set.Icc 0 1) (hF : F ⊆ E) (hFm : MeasurableSet F)
    {B : ℕ} (hB : 8 ≤ B) (hvol : volume (Set.Icc (0:ℝ) 1 \ F) < ENNReal.ofReal (1/(B:ℝ)))
    (hL : ∀ᶠ n : ℕ in atTop, ∀ a ∈ E,
      Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n) :
    ∀ᶠ n : ℕ in atTop,
      (1-4/(B:ℝ))*n ≤ (((range n).filter fun i => ∃ a ∈ F, |θ i-a| < mesh n).card : ℝ) := by
  classical
  have hBR : (8:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : 0 < (B:ℝ) := by linarith
  filter_upwards [hL, eventually_ge_atTop (2*B), eventually_peak_small (c := 1/(2*(B:ℝ))) (by positivity)]
    with n hLn hn hsmall
  let d := n/B
  let m := n-2*d
  have hd_le : (d:ℝ) ≤ (n:ℝ)/B := by
    rw [le_div_iff₀ hBp]
    exact_mod_cast Nat.div_mul_le_self n B
  have hd_ge : (n:ℝ)/(2*B) ≤ d := by
    have he := Nat.mod_add_div n B
    have hf := Nat.mod_lt n (show 0 < B by omega)
    change n % B + B*d = n at he
    have h₁ : (n:ℝ) < (d:ℝ)*B+B := by
      exact_mod_cast (show n < d*B+B by rw [mul_comm d B]; omega)
    have h₂ : 2*(B:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2d : 2*d < n := by
    have h := (le_div_iff₀ hBp).mp hd_le
    have h' := mul_le_mul_of_nonneg_left hBR (Nat.cast_nonneg d)
    exact_mod_cast (show (2:ℝ)*d < n by linarith)
  have hm : 0 < m := by dsimp [m]; omega
  have hmle : m ≤ n := Nat.sub_le n _
  have hmd : m + 2*d = n := Nat.sub_add_cancel h2d.le
  obtain ⟨u,hu,hits⟩ := grid_hits hFm (by positivity : 0 < 1/(B:ℝ)) hvol hm
  let a := fun j => grid m j u
  let y := fun j => angleMap (a j)
  let s := (range m).filter (fun j => a j ∈ F)
  let g := (range n).filter (fun i => ∃ a ∈ F, |θ i-a| < mesh n)
  have hcount : (1-4/(B:ℝ))*n ≤ (s.card:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hd_le (show (0:ℝ) ≤ 2 by norm_num)
    have h' := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast hmle)
      (show (0:ℝ) ≤ 2/(B:ℝ) by positivity)
    have hh : (m:ℝ)+2*d = n := by exact_mod_cast hmd
    change (1-2*(1/(B:ℝ)))*m ≤ (s.card:ℝ) at hits
    nlinarith only [h,h',hh,hits,show 2*(1/(B:ℝ))*(m:ℝ)=2/(B:ℝ)*(m:ℝ) by ring,
      show 2*((n:ℝ)/B)+2/(B:ℝ)*n = (4/(B:ℝ))*n by ring]
  refine hcount.trans ?_
  by_contra! hcard
  have hcard' : g.card < s.card := by exact_mod_cast hcard
  have hU : u ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  let Q := fun j : s => Lagrange.basis (range m) y j * peak (y j)^d
  let T : (s → ℝ) →ₗ[ℝ] ℝ[X] :=
    { toFun := fun f => ∑ j : s, f j • Q j
      map_add' := by intro f g; simp [add_smul, sum_add_distrib]
      map_smul' := by intro c f; simp [smul_sum, mul_smul] }
  let R : (s → ℝ) →ₗ[ℝ] (g → ℝ) :=
    { toFun := fun f i => (T f).eval (x i)
      map_add' := by intro f g; ext i; simp
      map_smul' := by intro c f; ext i; simp [eval_smul] }
  have hR : ¬Function.Injective R := by
    intro h
    have hr := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
    exact (not_le_of_gt hcard') hr
  obtain ⟨f₁,f₂,he,hh⟩ := Function.not_injective_iff.mp hR
  let f := f₁-f₂
  have hf : f ≠ 0 := sub_ne_zero.mpr hh
  have hfR : R f = 0 := by simp [f, he]
  have hnns : Nonempty s := Finset.nonempty_coe_sort.mpr (card_pos.mp (by omega))
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset s) (fun i => |f i|) univ_nonempty
  have hfj : 0 < |f j| := by
    by_contra! H
    apply hf; ext i
    exact abs_eq_zero.mp (le_antisymm ((hj i (mem_univ i)).trans H) (abs_nonneg _))
  have hdegQ : ∀ j : s, (Q j).natDegree ≤ m-1+2*d := by
    intro j
    have hjr : (j:ℕ) ∈ range m := (mem_filter.mp j.prop).1
    apply (natDegree_mul_le (p := Lagrange.basis (range m) y j) (q := peak (y j)^d)).trans
    rw [Lagrange.natDegree_basis (grid_inj hU) hjr, card_range, natDegree_pow]
    exact Nat.add_le_add_left (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d (degree_peak (y j))) _
  have hdeg : (T f).degree < n := by
    apply degree_lt_of_nat_lt
    change (∑ j : s, f j • Q j).natDegree < n
    have h := natDegree_sum_le (univ : Finset s) (fun j => f j • Q j)
    refine h.trans_lt ?_
    apply lt_of_le_of_lt (Finset.sup_le_iff.mpr fun j _ => ?_) (show m-1+2*d < n by omega)
    exact (natDegree_smul_le _ _).trans (hdegQ j)
  have hcheck : ∀ i : s, (T f).eval (y i) = f i := by
    intro i
    change (∑ j : s, f j • Q j).eval (y i) = f i
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
    calc
      _ = f i * (Q i).eval (y i) := by
        apply sum_eq_single i
        · intro l _ hli
          change f l * (Lagrange.basis (range m) y l * peak (y l)^d).eval (y i) = 0
          rw [eval_mul, Lagrange.eval_basis_of_ne (fun h => hli (Subtype.ext h)) (mem_filter.mp i.prop).1]
          ring
        · simp
      _ = _ := by
        change f i * (Lagrange.basis (range m) y i * peak (y i)^d).eval (y i) = _
        rw [eval_mul, Lagrange.eval_basis_self (show Set.InjOn y (range m : Set ℕ) from grid_inj hU)
          (mem_filter.mp i.prop).1]
        simp [peak]
  let b : ℝ := Real.exp (-(1/(2*(B:ℝ))*n) * mesh n ^ 4)
  have hP : ∀ i < n, |(T f).eval (x i)| ≤ 2*(n:ℝ)^2 * |f j| * b := by
    intro i hi
    by_cases hgi : i ∈ g
    · have hh := congrFun hfR ⟨i,hgi⟩
      change (T f).eval (x i) = 0 at hh
      simp only [hh, abs_zero]; positivity [Real.exp_pos (-(1/(2*(B:ℝ))*n) * mesh n ^ 4)]
    have hi' : ∀ v ∈ F, mesh n ≤ |θ i-v| := by
      simpa only [g, mem_filter, mem_range, hi, true_and, not_exists, not_and, not_lt] using hgi
    have hbox : x i ∈ Set.Icc (-1:ℝ) 1 := hmap i ▸ angleMap_mem (θ i)
    have hv (l : s) : |((peak (y l))^d).eval (x i)| ≤ b := by
      apply (peak_exp (angleMap_mem _) hbox d).trans
      apply Real.exp_le_exp.mpr
      have hlF := (mem_filter.mp l.prop).2
      have H := angleMap_lower (hθ i) (hE (hF hlF))
      rw [hmap i] at H
      have H' : 2 * (mesh n)^2 ≤ |x i-y l| := by
        rw [← sq_abs] at H
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mesh_pos (by omega)).le (hi' _ hlF) 2)
          (by norm_num)).trans H
      have H'' : 4 * (mesh n)^4 ≤ (x i-y l)^2 := by
        calc _ = (2*(mesh n)^2)^2 := by ring
             _ ≤ _ := by rw [← sq_abs (x i-y l)]; exact pow_le_pow_left₀ (by positivity) H' 2
      change -(↑d * (x i-y l)^2/4) ≤ -(1/(2*(B:ℝ))*n) * mesh n ^ 4
      have Hm := mul_le_mul hd_ge H'' (by positivity) (Nat.cast_nonneg d)
      linarith only [Hm, show (n:ℝ)/(2*(B:ℝ)) * (4*mesh n^4) =
        4*(1/(2*(B:ℝ))*n)*mesh n^4 by ring]
    change |(∑ l : s, f l • Q l).eval (x i)| ≤ _
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _l : s, (|f j| * (2*(m:ℝ)) * b) := by
        apply sum_le_sum
        intro l _
        change |f l * (Lagrange.basis (range m) y l * peak (y l)^d).eval (x i)| ≤ _
        simp only [eval_mul, abs_mul]
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul (hj l (mem_univ _))
          (grid_basis_bdd hu (mem_range.mp (mem_filter.mp l.prop).1) hbox)
          (abs_nonneg _) (abs_nonneg _)) (hv l) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        have hs : (s.card:ℝ) ≤ n := by exact_mod_cast (card_filter_le _ _).trans (card_range m ▸ hmle)
        calc (s.card:ℝ) * (|f j| * (2*(m:ℝ)) * b) ≤ (n:ℝ) * (|f j| * (2*(n:ℝ)) * b) := by
               gcongr
             _ = _ := by ring
  have h := eval_le_L x hx _ hdeg (y j) _ hP
  rw [hcheck j] at h
  have hLg := hLn _ (hF (mem_filter.mp j.prop).2)
  have hh₁ : Erdos1132Proof.lebesgueFunctionL n x (y j) ≤ (n:ℝ) := hLg.trans (Real.log_le_self (Nat.cast_nonneg n))
  have hh₂ : (2:ℝ)*(n:ℝ)^2 * (n:ℝ) ≤ (n:ℝ)^4 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (n:ℝ)^3 by positivity)]
  have hp : (n:ℝ)^4 * b < 1 := hsmall
  have hn' : |f j| ≤ |f j| * ((n:ℝ)^4 * b) := by
    refine h.trans ((mul_le_mul_of_nonneg_left hh₁ (by positivity)).trans ?_)
    calc _ = |f j| * ((2*(n:ℝ)^2*n)*b) := by ring
         _ ≤ _ := by gcongr
  exact (not_le_of_gt (mul_lt_of_lt_one_right hfj hp)) hn'

/-- A lower bound on the norm of a monic nodal polynomial restricted to a
set of almost full angular measure. -/
theorem large_norm {x : ℕ → ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    {B : ℕ} (hB : 8 ≤ B) (hvol : volume (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal (1/(B:ℝ)))
    {M : ℕ → ℝ} (hM : ∀ n a, a ∈ E → W x (range n) (angleMap a) ≤ M n) :
    ∀ᶠ n : ℕ in atTop, -(1+10/(B:ℝ)) * n * Real.log 2 ≤ Real.log (M n) := by
  classical
  have hBR : (8:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : 0 < (B:ℝ) := by linarith
  filter_upwards [eventually_ge_atTop (2*B)] with n hn
  let d := (n+1)/B
  let m := n+1+4*d
  have hm : 0 < m := by dsimp [m]; omega
  have hmd : (m:ℝ) = (n:ℝ)+1+4*d := by dsimp [m]; push_cast; ring
  have hd : (d:ℝ)*(B:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.div_mul_le_self (n+1) B
  have hd' : (n:ℝ)+1 < (d:ℝ)*B+B := by
    have he := Nat.mod_add_div (n+1) B
    have hf := Nat.mod_lt (n+1) (show 0 < B by omega)
    change (n+1)%B + B*d = n+1 at he
    exact_mod_cast (show n+1 < d*B+B by rw [mul_comm d B]; omega)
  have hd₁ : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [d]; exact Nat.le_div_iff_mul_le (by omega) |>.2 (by omega))
  have hreg : 2*(B:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨u,hu,hh⟩ := grid_hits hE (by positivity : 0 < 1/(B:ℝ)) hvol hm
  have hbig : (n:ℝ)+1 ≤ (1-2*(1/(B:ℝ)))*m := by
    apply le_of_mul_le_mul_right _ hBp
    rw [hmd]
    field_simp [hBp.ne']
    nlinarith only [hd', hBR, mul_nonneg (show 0 ≤ (B:ℝ)-4 by linarith) (sub_nonneg.mpr hd₁)]
  let y := fun j => angleMap (grid m j u)
  obtain ⟨s,hs,hsc⟩ := exists_subset_card_eq (n := n+1) (by exact_mod_cast hbig.trans hh)
  have hsr : s ⊆ range m := hs.trans (filter_subset _ _)
  have hu' : u ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  let P := Wpoly x (range n)
  have hnP : P.natDegree = n := by simp [P,Wpoly]
  have hMon : P.Monic := monic_prod_X_sub_C x _
  have hInj : Set.InjOn y (s : Set ℕ) := (grid_inj hu').mono (coe_subset.mpr hsr)
  have hInt := Lagrange.eq_interpolate hInj (f := P) (by
    rw [degree_eq_natDegree hMon.ne_zero, hnP, hsc]; exact_mod_cast Nat.lt_succ_self n)
  have hcoeff := congrArg (fun Q : ℝ[X] => Q.coeff n) hInt
  have hc : ∀ j ∈ s, |(Lagrange.basis s y j).coeff n| ≤ 2^(m+(m-(n+1)))/(m:ℝ) := by
    intro j hj
    have hjr := hsr hj
    have hs' : s.erase j ⊆ (range m).erase j := erase_subset_erase _ hsr
    let V := (range m).erase j \ s.erase j
    have hV : V.card = m-(n+1) := by
      have h := card_sdiff_add_card_eq_card hs'
      change V.card + (s.erase j).card = ((range m).erase j).card at h
      rw [card_erase_of_mem hjr, card_erase_of_mem hj, card_range,hsc] at h
      omega
    have hD : D y m j ≤ W y (s.erase j) (y j) * (2:ℝ)^(m-(n+1)) := by
      unfold D W
      rw [← prod_sdiff hs', mul_comm]
      gcongr
      rw [← hV, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => abs_sub_le_two (angleMap_mem _) (angleMap_mem _)
    have hden := grid_denoms hu j (mem_range.mp hjr)
    have hmR : (0:ℝ) < m := by exact_mod_cast hm
    have hp : 0 < W y (s.erase j) (y j) := by
      have hx := (div_pos hmR (by positivity)).trans_le (hden.trans hD)
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ (2:ℝ)^(m-(n+1)) by positivity)]
    have hdeg : (Lagrange.basis s y j).natDegree = n := by rw [Lagrange.natDegree_basis hInj hj,hsc]; simp
    rw [show (Lagrange.basis s y j).coeff n = (Lagrange.basis s y j).leadingCoeff by rw [leadingCoeff,hdeg],
      Lagrange.leadingCoeff_basis hInj hj, abs_inv, abs_prod]
    change (W y (s.erase j) (y j))⁻¹ ≤ _
    rw [le_div_iff₀ hmR, inv_mul_eq_div, div_le_iff₀ hp, pow_add]
    have h := (div_le_iff₀ (show 0 < (2:ℝ)^m by positivity)).mp (hden.trans hD)
    nlinarith only [h]
  have hlim : 1 ≤ M n * (2:ℝ)^(m+(m-(n+1))) := by
    have hEval : ∀ j ∈ s, |P.eval (y j)| ≤ M n := by
      intro j hj
      change |(Wpoly x (range n)).eval (y j)| ≤ _
      rw [Wpoly_abs]
      exact hM n _ (mem_filter.mp (hs hj)).2
    have hpM : 0 ≤ M n := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
      exact (abs_nonneg _).trans (hEval j hj)
    have hh : (1:ℝ) = ∑ j ∈ s, P.eval (y j) * (Lagrange.basis s y j).coeff n := by
      have hP1 : P.coeff n = 1 := by rw [← hnP]; exact hMon.leadingCoeff
      simpa only [hP1, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] using hcoeff
    calc
      1 = |∑ j ∈ s, P.eval (y j) * (Lagrange.basis s y j).coeff n| := by rw [← hh,abs_one]
      _ ≤ ∑ j ∈ s, |P.eval (y j) * (Lagrange.basis s y j).coeff n| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ s, M n * (2:ℝ)^(m+(m-(n+1)))/(m:ℝ) := by
        apply sum_le_sum; intro j hj; rw [abs_mul, mul_div_assoc]
        exact mul_le_mul (hEval j hj) (hc j hj) (abs_nonneg _) hpM
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, hsc]
        have h := (show n+1 ≤ m by dsimp [m]; omega)
        rw [← mul_div_assoc, div_le_iff₀ (show (0:ℝ) < m by exact_mod_cast hm)]
        have hh := mul_le_mul_of_nonneg_right (show ((n+1:ℕ):ℝ) ≤ m by exact_mod_cast h)
          (show 0 ≤ M n * (2:ℝ)^(m+(m-(n+1))) by positivity)
        linarith only [hh]
  have hMpos : 0 < M n := by
    by_contra! hh; linarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ (2:ℝ)^(m+(m-(n+1))) by positivity)]
  have hh₀ := Real.log_le_log (by norm_num : (0:ℝ)<1) hlim
  rw [Real.log_one, Real.log_mul hMpos.ne' (by positivity), Real.log_pow] at hh₀
  have he : ((m+(m-(n+1)):ℕ):ℝ) ≤ (1+10/(B:ℝ))*n := by
    have heq : m+(m-(n+1)) = n+1+8*d := by dsimp [m]; omega
    rw [heq]; push_cast
    apply le_of_mul_le_mul_right _ hBp
    field_simp [hBp.ne']
    nlinarith
  linarith [mul_le_mul_of_nonneg_right he (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

end Erdos1132Proof
end

section
-- InterpGaps
open Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Erdos1132Proof

theorem W_erase {x : ℕ → ℝ} {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (t : ℝ) :
    W x s t = |t-x i| * W x (s.erase i) t := (mul_prod_erase _ _ hi).symm

theorem W_between {x : ℕ → ℝ} {s : Finset ℕ} {a b t : ℝ}
    (ht₁ : a < t) (ht₂ : t < b) (hs : ∀ k ∈ s, x k ≤ a ∨ b ≤ x k) :
    min (W x s a) (W x s b) ≤ W x s t := by
  let v : ℝ := (t-a)/(b-a)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have hv' : 0 ≤ 1-v := by dsimp [v]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have ht : t = (1-v)*a+v*b := by dsimp [v]; field_simp [show b-a ≠ 0 by linarith]; ring
  have hA : ∀ k ∈ s, |a - x k| ^ (1-v) * |b - x k| ^ v ≤ |t-x k| := by
    intro k hk
    have hh := Real.geom_mean_le_arith_mean2_weighted hv' hv (abs_nonneg (a-x k))
      (abs_nonneg (b-x k)) (show 1-v+v=1 by ring)
    apply hh.trans_eq
    rcases hs k hk with h|h
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-x k), abs_of_nonneg (by linarith : 0 ≤ b-x k),
        abs_of_nonneg (by linarith : 0 ≤ t-x k), ht]; ring
    · rw [abs_of_nonpos (by linarith : a-x k ≤ 0), abs_of_nonpos (by linarith : b-x k ≤ 0),
        abs_of_nonpos (by linarith : t-x k ≤ 0), ht]; ring
  have hp := Finset.prod_le_prod₀ (s := s) (fun k _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)) hA
  rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _),
    Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _)] at hp
  change W x s a ^ (1-v) * W x s b ^ v ≤ W x s t at hp
  have hm : 0 ≤ min (W x s a) (W x s b) := le_min (W_nonneg ..) (W_nonneg ..)
  refine le_trans ?_ hp
  calc
    _ = (min (W x s a) (W x s b)) ^ (1-v) * (min (W x s a) (W x s b)) ^ v := by
      by_cases h : min (W x s a) (W x s b) = 0
      · have h₁ : 0 < v := div_pos (by linarith) (by linarith)
        simp [h, Real.zero_rpow h₁.ne']
      · rw [← Real.rpow_add (lt_of_le_of_ne hm (Ne.symm h)), show 1-v+v=1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm (min_le_left ..) hv') (Real.rpow_le_rpow hm (min_le_right ..) hv)
      (Real.rpow_nonneg hm _) (Real.rpow_nonneg (W_nonneg ..) _)

theorem reciprocal_gap {x : ℕ → ℝ} (hx : Function.Injective x) {p i j : ℕ}
    (hi : i < p) (hj : j < p) (hij : x j < x i)
    (hgap : ∀ k < p, ¬ (x j < x k ∧ x k < x i))
    {t M : ℝ} (hM : 0 < M) (ht : W x (range p) t ≤ M)
    (hl : (x i-x j)/16 ≤ t-x j) (hr : (x i-x j)/16 ≤ x i-t) :
    (x i-x j)/(256*M) ≤ (D x p i)⁻¹ + (D x p j)⁻¹ := by
  let s := ((range p).erase i).erase j
  have hij' : i ≠ j := fun e => (ne_of_gt hij) (congrArg x e)
  have hs : ∀ k ∈ s, x k ≤ x j ∨ x i ≤ x k := by
    intro k hk
    have hh := hgap k (mem_range.mp (mem_erase.mp (mem_erase.mp hk).2).2)
    by_cases h : x j < x k
    · exact Or.inr (le_of_not_gt fun he => hh ⟨h,he⟩)
    · exact Or.inl (le_of_not_gt h)
  have htj : x j < t := by linarith
  have hti : t < x i := by linarith
  have hI : W x (range p) t = (x i-t) * ((t-x j)*W x s t) := by
    rw [W_erase (mem_range.mpr hi), W_erase (mem_erase.mpr ⟨hij'.symm,mem_range.mpr hj⟩),
      abs_of_neg (by linarith : t-x i<0), abs_of_pos (by linarith : 0<t-x j)]
    ring
  have hd₁ : D x p i = (x i-x j)*W x s (x i) := by
    rw [D, W_erase (mem_erase.mpr ⟨hij'.symm,mem_range.mpr hj⟩), abs_of_pos (sub_pos.mpr hij)]
  have hd₂ : D x p j = (x i-x j)*W x s (x j) := by
    rw [D, W_erase (mem_erase.mpr ⟨hij',mem_range.mpr hi⟩), abs_sub_comm, abs_of_pos (sub_pos.mpr hij), erase_right_comm]
  have hab : 0 < x i-x j := sub_pos.mpr hij
  have H : (x i-x j) * min (D x p i) (D x p j) ≤ 256 * M := by
    have h := W_between htj hti hs
    have h' := mul_le_mul hr hl (by positivity) (by linarith : 0 ≤ x i-t)
    have h'' := mul_le_mul h' h (le_min (W_nonneg ..) (W_nonneg ..)) (by positivity [sub_pos.mpr hti,sub_pos.mpr htj])
    rw [hI] at ht
    rw [hd₁,hd₂, ← mul_min_of_nonneg _ _ hab.le]
    rw [min_comm (W x s (x i))]
    linarith only [ht,h'']
  have hinv (c : ℝ) (hc : 0 < c) (h : (x i-x j)*c ≤ 256*M) :
      (x i-x j)/(256*M) ≤ c⁻¹ := by
    rw [← one_div, le_div_iff₀ hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simpa using h
  rcases le_total (D x p i) (D x p j) with h|h
  · rw [min_eq_left h] at H
    linarith [hinv _ (D_pos hx p i) H, inv_nonneg.mpr (D_pos hx p j).le]
  · rw [min_eq_right h] at H
    linarith [hinv _ (D_pos hx p j) H, inv_nonneg.mpr (D_pos hx p i).le]

theorem band_sine {a r : ℝ}
    (hsmall : 8*Real.pi*r ≤ Real.sin (Real.pi*a)) :
    ∀ z, |z-a| ≤ 4*r → (Real.pi*Real.sin (Real.pi*a))/2 ≤ Real.pi*Real.sin (Real.pi*z) ∧
      Real.pi*Real.sin (Real.pi*z) ≤ 2*(Real.pi*Real.sin (Real.pi*a)) := by
  intro z hz
  have hh := Real.abs_sin_sub_sin_le (Real.pi*z) (Real.pi*a)
  rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hh
  have H := abs_le.mp (hh.trans (mul_le_mul_of_nonneg_left hz Real.pi_pos.le))
  have hr : 0 ≤ r := by linarith only [abs_nonneg (z-a), hz]
  have h₁ : Real.sin (Real.pi*a)/2 ≤ Real.sin (Real.pi*z) := by linarith
  have h₂ : Real.sin (Real.pi*z) ≤ 2*Real.sin (Real.pi*a) := by
    linarith only [H.2, hsmall, mul_nonneg Real.pi_pos.le hr]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le, mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]

open Classical in
theorem band_mass {x θ : ℕ → ℝ} (hx : Function.Injective x)
    (hθ : ∀ k, θ k ∈ Set.Icc (0:ℝ) 1) (hmap : ∀ k, angleMap (θ k) = x k)
    {E : Set ℝ} {p : ℕ} {M : ℝ} (hM : 0 < M)
    (hMp : ∀ a ∈ E, W x (range p) (angleMap a) ≤ M)
    {q : ℝ} (hq : 0 < q) (hcover : ∀ a ∈ E, ∃ i < p, |θ i-a| < q)
    {y r L : ℝ} (hr : 0 < r) (hq' : q ≤ r/100) (hLp : 0 < L)
    (hslope : ∀ a b : ℝ, y ≤ a → a < b → b ≤ y+r →
      L*(b-a) ≤ angleMap a-angleMap b ∧ angleMap a-angleMap b ≤ 4*L*(b-a))
    (hm : volume.real (Set.Icc (y+r/2) (y+r) \ E) ≤ r/100) :
    1/(32768*M) ≤ ∑ i ∈ (range p).filter (fun i => θ i ∈ Set.Ioo (y+r/2) (y+r)),
      1 / (|angleMap y - x i| * D x p i) := by
  classical
  let s := (range p).filter (fun i => θ i ∈ Set.Ioo (y+r/2) (y+r))
  have hs (i : ℕ) (hi : i ∈ s) : i < p ∧ θ i ∈ Set.Ioo (y+r/2) (y+r) := by
    simpa [s] using hi
  let A := Set.Icc (y+r/2) (y+r)
  have hfin : volume (A \ E) ≠ ⊤ := ne_top_of_le_ne_top (by unfold A; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.sdiff_subset)
  have hmeet (a b : ℝ) (ha : y+r/2 ≤ a) (hb : b ≤ y+r) (hab : r/100 < b-a) :
      ∃ z ∈ E, a < z ∧ z < b := by
    by_contra! hh
    have he : Set.Ioo a b ⊆ A \ E := by
      intro t ht
      exact ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, fun h => (not_lt_of_ge (hh t h ht.1)) ht.2⟩
    have h := (measureReal_mono he hfin).trans hm
    rw [Real.volume_real_Ioo_of_le (by linarith)] at h
    linarith
  obtain ⟨v,hv,hv₁,hv₂⟩ := hmeet (y+11*r/20) (y+3*r/5) (by linarith) (by linarith) (by linarith)
  obtain ⟨w,hw,hw₁,hw₂⟩ := hmeet (y+9*r/10) (y+19*r/20) (by linarith) (by linarith) (by linarith)
  obtain ⟨i,hi,hi'⟩ := hcover v hv
  obtain ⟨j,hj,hj'⟩ := hcover w hw
  have hvi := abs_lt.mp hi'
  have hwj := abs_lt.mp hj'
  have his : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi, by constructor <;> linarith⟩
  have hjs : j ∈ s := mem_filter.mpr ⟨mem_range.mpr hj, by constructor <;> linarith⟩
  have hspan : r/4 ≤ θ j - θ i := by linarith
  have hθinj : Function.Injective θ := fun a b he => hx (by rw [← hmap a, ← hmap b, he])
  let V := s.image θ
  have hVcard : V.card = s.card := card_image_of_injective _ hθinj
  have hV₂ : 2 ≤ V.card := by
    apply (show (2:ℕ) = ({θ i, θ j}:Finset ℝ).card by rw [card_pair]; intro h; linarith [hspan]).trans_le
    apply card_le_card
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact mem_image_of_mem _ his
    · exact mem_image_of_mem _ hjs
  let d := V.card - 1
  have hd : V.card = d+1 := by dsimp [d]; omega
  let z := V.orderEmbOfFin hd
  have hzM (l : Fin (d+1)) : z l ∈ V := V.orderEmbOfFin_mem hd l
  choose f hf hfz using (fun l : Fin (d+1) => mem_image.mp (hzM l))
  have hfi : Function.Injective f := by
    intro a b hab
    apply z.injective
    rw [← hfz a, ← hfz b, hab]
  have hfs : ∀ l, θ (f l) ∈ Set.Ioo (y+r/2) (y+r) := fun l => (hs _ (hf l)).2
  have hzS (l : Fin (d+1)) : z l ∈ Set.Ioo (y+r/2) (y+r) := hfz l ▸ hfs l
  have hz_span : r/4 ≤ z (Fin.last d) - z 0 := by
    have aa : θ i ∈ V := mem_image_of_mem _ his
    have bb : θ j ∈ V := mem_image_of_mem _ hjs
    obtain ⟨a,ha⟩ := (show Set.range z = (V : Set ℝ) from V.range_orderEmbOfFin hd).superset aa
    obtain ⟨b,hb⟩ := (show Set.range z = (V : Set ℝ) from V.range_orderEmbOfFin hd).superset bb
    rw [← ha, ← hb] at hspan
    linarith [z.monotone (Fin.zero_le a), z.monotone (Fin.le_last b)]
  let l := fun k : Fin d => z k.castSucc
  let u := fun k : Fin d => z k.succ
  have hlt (k : Fin d) : l k < u k := z.strictMono Fin.castSucc_lt_succ
  let mid := fun k => Set.Ioo (l k+(u k-l k)/4) (u k-(u k-l k)/4)
  let bad := (univ : Finset (Fin d)).filter (fun k => Disjoint (mid k) E)
  let good := (univ : Finset (Fin d)).filter (fun k => ¬ Disjoint (mid k) E)
  have hbad : ∑ k ∈ bad, (u k-l k)/2 ≤ r/100 := by
    have hdj : (bad : Set (Fin d)).PairwiseDisjoint mid := by
      intro a ha b hb hab
      wlog hab' : a < b generalizing a b
      · exact (this hb ha hab.symm (lt_of_le_of_ne (le_of_not_gt hab') hab.symm)).symm
      have hle : u a ≤ l b := z.monotone (by change a.val+1 ≤ b.val; exact Nat.succ_le_of_lt hab')
      exact Set.disjoint_left.mpr fun t ht ht' => by linarith [ht.2, ht'.1, hlt a,hlt b]
    have hsub : ∀ k ∈ bad, mid k ⊆ A \ E := by
      intro k hk t ht
      have hh := Set.disjoint_left.mp ((mem_filter.mp hk).2) ht
      exact ⟨⟨by linarith [(hzS k.castSucc).1,ht.1,hlt k],by linarith [(hzS k.succ).2,ht.2,hlt k]⟩,hh⟩
    have hmeasure : (∑ k ∈ bad, volume.real (mid k)) ≤ r / 100 := by
      rw [← measureReal_biUnion_finset hdj (fun _ _ => measurableSet_Ioo) (fun _ _ => by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
      exact (measureReal_mono (Set.iUnion₂_subset hsub) hfin).trans hm
    refine le_trans (le_of_eq ?_) hmeasure
    apply sum_congr rfl
    intro k hk
    unfold mid
    rw [Real.volume_real_Ioo_of_le (by linarith [hlt k])]; ring
  have htotal : ∑ k : Fin d, (u k - l k) = z (Fin.last d) - z 0 := by
    rw [sum_sub_distrib]
    have h₁ := Fin.sum_univ_succ z
    have h₂ := Fin.sum_univ_castSucc z
    dsimp only [u,l]
    linarith
  have hg_length : r/5 ≤ ∑ k ∈ good, (u k-l k) := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (Fin d)) (fun k => Disjoint (mid k) E) (fun k => u k-l k)
    change ∑ k ∈ bad, (u k-l k) + ∑ k ∈ good, (u k-l k) = _ at h
    rw [← sum_div] at hbad
    linarith
  have hD (k : Fin d) (hk : k ∈ good) : L*(u k-l k)/(256*M) ≤
      (D x p (f k.castSucc))⁻¹ + (D x p (f k.succ))⁻¹ := by
    have hnde := (mem_filter.mp hk).2
    obtain ⟨a,ha,haE⟩ := Set.not_disjoint_iff.mp hnde
    have hlr : l k < a ∧ a < u k := ⟨by linarith [ha.1,hlt k],by linarith [ha.2,hlt k]⟩
    have hlo : y ≤ l k := by linarith [(hzS k.castSucc).1]
    have hup : u k ≤ y+r := (hzS k.succ).2.le
    have hsl := hslope _ _ hlo (hlt k) hup
    have hgap' : ∀ b < p, ¬ (x (f k.succ) < x b ∧ x b < x (f k.castSucc)) := by
      intro b hb hb'
      have bx : θ b < u k ∧ l k < θ b := by
        have h₁ : u k ∈ Set.Icc (0:ℝ) 1 := by change z k.succ ∈ _; rw [← hfz k.succ]; exact hθ _
        have h₂ : l k ∈ Set.Icc (0:ℝ) 1 := by change z k.castSucc ∈ _; rw [← hfz k.castSucc]; exact hθ _
        rw [← hmap (f k.succ), ← hmap b, ← hmap (f k.castSucc), hfz k.succ,hfz k.castSucc] at hb'
        exact ⟨(angleMap_strictAnti.lt_iff_gt h₁ (hθ b)).mp hb'.1,
          (angleMap_strictAnti.lt_iff_gt (hθ b) h₂).mp hb'.2⟩
      have hbS : b ∈ s := mem_filter.mpr ⟨mem_range.mpr hb, ⟨(hzS k.castSucc).1.trans bx.2, bx.1.trans (hzS k.succ).2⟩⟩
      have hV : θ b ∈ V := mem_image_of_mem _ hbS
      obtain ⟨c,hc⟩ := (show Set.range z = (V : Set ℝ) from V.range_orderEmbOfFin hd).superset hV
      rw [← hc] at bx
      have h₁ := z.strictMono.lt_iff_lt.mp bx.1
      have h₂ := z.strictMono.lt_iff_lt.mp bx.2
      exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt h₂)) h₁
    have h₁ := hslope _ _ hlo hlr.1 (hlr.2.le.trans hup)
    have h₂ := hslope _ _ (hlo.trans hlr.1.le) hlr.2 hup
    have ht₁ : (angleMap (l k)-angleMap (u k))/16 ≤ angleMap a-angleMap (u k) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (u k-l k)/4 ≤ u k-a by linarith [ha.2]) hLp.le]
    have ht₂ : (angleMap (l k)-angleMap (u k))/16 ≤ angleMap (l k)-angleMap a := by
      nlinarith [mul_le_mul_of_nonneg_left (show (u k-l k)/4 ≤ a-l k by linarith [ha.1]) hLp.le]
    have hle := reciprocal_gap hx (hs _ (hf k.castSucc)).1 (hs _ (hf k.succ)).1
      (by rw [← hmap,← hmap,hfz,hfz]; linarith [mul_pos hLp (sub_pos.mpr (hlt k))]) hgap'
      hM (hMp a haE) (by simpa only [← hmap,hfz] using ht₁) (by simpa only [← hmap,hfz] using ht₂)
    apply le_trans _ hle
    gcongr
    simpa only [← hmap,hfz] using hsl.1
  have hsD : L*(r/5)/(256*M) ≤ 2 * ∑ i ∈ s, (D x p i)⁻¹ := by
    have H := sum_le_sum hD
    rw [sum_add_distrib, ← sum_div, ← mul_sum] at H
    have h₁ : ∑ k ∈ good, (D x p (f k.castSucc))⁻¹ ≤ ∑ i ∈ s, (D x p i)⁻¹ := by
      rw [← sum_image (f := fun i => (D x p i)⁻¹) (g := fun k : Fin d => f k.castSucc)
        (fun a _ b _ h => Fin.castSucc_injective _ (hfi h))]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (inv_pos.mpr (D_pos hx _ _)).le)
      exact image_subset_iff.mpr fun a _ => hf _
    have h₂ : ∑ k ∈ good, (D x p (f k.succ))⁻¹ ≤ ∑ i ∈ s, (D x p i)⁻¹ := by
      rw [← sum_image (f := fun i => (D x p i)⁻¹) (g := fun k : Fin d => f k.succ)
        (fun a _ b _ h => Fin.succ_injective _ (hfi h))]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (inv_pos.mpr (D_pos hx _ _)).le)
      exact image_subset_iff.mpr fun a _ => hf _
    have h₃ : L*(r/5)/(256*M) ≤ L*(∑ k ∈ good, (u k-l k))/(256*M) := by gcongr
    linarith only [H,h₁,h₂,h₃]
  have hsX : (∑ i ∈ s, (D x p i)⁻¹) / (4*L*r) ≤ ∑ i ∈ s, 1/(|angleMap y-x i| * D x p i) := by
    rw [sum_div]
    apply sum_le_sum
    intro i hi
    have hh := hslope y (θ i) le_rfl (by linarith [(hs i hi).2.1]) (hs i hi).2.2.le
    have hh' : 0 < angleMap y-x i := by
      rw [← hmap i]; exact (mul_pos hLp (by linarith [(hs i hi).2.1])).trans_le hh.1
    have hb : |angleMap y-x i| ≤ 4*L*r := by
      rw [abs_of_pos hh', ← hmap i]
      exact hh.2.trans (by gcongr; linarith [(hs i hi).2.2])
    rw [inv_eq_one_div, div_div, mul_comm (D x p i)]
    exact one_div_le_one_div_of_le (by positivity [hh', D_pos hx p i]) (mul_le_mul_of_nonneg_right hb (D_pos hx p i).le)
  have hfinal : 1/(32768*M) ≤ (∑ i ∈ s, (D x p i)⁻¹) / (4*L*r) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ L*(r/5)/(256*M)/2 := by
            rw [div_div]; field_simp; nlinarith only [mul_pos hLp hr]
         _ ≤ _ := by linarith
  exact hfinal.trans hsX

end Erdos1132Proof
end

section
-- InterpFinal
open Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Erdos1132Proof

theorem log_prod_D {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, Real.log (D x n i) ≤ (n:ℝ) * Real.log n -
      ((n*(n-1)-(n-1)*2:ℕ):ℝ)*Real.log 2 := by
  rw [← Real.log_prod (fun i _ => (D_pos hx n i).ne')]
  have h := Real.log_le_log (prod_pos (fun i _ => D_pos hx n i)) (prod_D_upper hbox hn)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  exact h

theorem newton_log_sum {x : ℕ → ℝ} (hx : Function.Injective x) (n : ℕ) :
    2 * (∑ i ∈ range n, Real.log (W x (range i) (x i))) =
      ∑ i ∈ range n, Real.log (D x n i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    have HD : ∀ i ∈ range n, Real.log (D x (n+1) i) =
        Real.log (D x n i) + Real.log |x i-x n| := by
      intro i hi
      rw [D_split x (mem_range.mp hi) (Nat.le_succ n)]
      simp only [W, Nat.Ico_succ_singleton, prod_singleton]
      exact Real.log_mul (D_pos hx n i).ne' (abs_pos.mpr (sub_ne_zero.mpr (hx.ne (Nat.ne_of_lt (mem_range.mp hi))))).ne'
    rw [sum_congr rfl HD, sum_add_distrib]
    rw [show D x (n+1) n = W x (range n) (x n) by simp [D, range_add_one]]
    have he : ∑ i ∈ range n, Real.log |x i-x n| = Real.log (W x (range n) (x n)) := by
      unfold W
      rw [Real.log_prod (fun i hi => (abs_pos.mpr (sub_ne_zero.mpr
        (hx.ne (Nat.ne_of_lt (mem_range.mp hi)).symm))).ne')]
      exact sum_congr rfl (fun _ _ => congrArg Real.log (abs_sub_comm ..))
    rw [he]
    ring

theorem mesh_small_dyad (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ k < Nat.log 2 n / 16,
    mesh n ≤ dyad (k+K) / 100 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (100 / dyad K), eventually_ge_atTop 1]
    with n hn hn₁ k hk
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnk : (2:ℝ)^(16*k) ≤ n := by
    exact_mod_cast (le_trans (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (show 16*k ≤ Nat.log 2 n by omega))
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0)))
  have hkbound : (2:ℝ)^k ≤ (n:ℝ)^(1/16:ℝ) := by
    have hf := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(16*k)) hnk (by norm_num : (0:ℝ) ≤ 1/16)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), Nat.cast_mul,
      Nat.cast_ofNat, show (16:ℝ)*(k:ℝ)*(1/16:ℝ)=k by ring, Real.rpow_natCast] at hf
    exact hf
  change 100 / dyad K ≤ (n:ℝ)^(1/16:ℝ) at hn
  have hm : 100 * (2:ℝ)^k ≤ dyad K * ((n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/16:ℝ)) := by
    have hx := (div_le_iff₀ (dyad_pos K)).mp hn
    have hy := mul_le_mul hx hkbound (by positivity) (by positivity [dyad_pos K])
    linarith only [hy]
  rw [← Real.rpow_add hp, show (1/16:ℝ)+1/16=1/8 by norm_num] at hm
  rw [mesh, Real.rpow_neg hp.le, show dyad (k+K) = dyad K * ((2:ℝ)^k)⁻¹ by
    unfold dyad; rw [pow_add, ← inv_pow]; ring]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<100), inv_mul_eq_div, div_le_iff₀ (by positivity),
    ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hm]

theorem log_logNat_le :
    ∀ᶠ p : ℕ in atTop, Real.log p / 32 ≤ ((Nat.log 2 p / 16 : ℕ):ℝ) := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 64, eventually_ge_atTop 1] with p hp hp₁
  have hpR : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hg := Real.log_le_log hpR (show (p:ℝ) ≤ (2:ℝ)^(Nat.log 2 p+1) by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) p).le)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hg
  have hr : (Nat.log 2 p : ℝ) ≤ 16 * (Nat.log 2 p / 16 : ℕ) + 15 := by
    exact_mod_cast (show Nat.log 2 p ≤ 16*(Nat.log 2 p/16)+15 by omega)
  have hd := mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hl₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ (16:ℝ)*((Nat.log 2 p/16:ℕ):ℝ)+16 by positivity)
  change 64 ≤ Real.log p at hp
  nlinarith only [hg,hd,ht,hp]

theorem maxW {x : ℕ → ℝ} {E : Set ℝ} (hE : IsCompact E) (hvol : 0 < volume E)
    (hsub : E ⊆ Set.Icc (0:ℝ) 1) :
    ∃ M : ℕ → ℝ, (∀ n, 0 < M n) ∧
      ∀ n, (∃ a ∈ E, W x (range n) (angleMap a) = M n) ∧
        ∀ a ∈ E, W x (range n) (angleMap a) ≤ M n := by
  classical
  have hne : E.Nonempty := by by_contra! h; simp [h] at hvol
  have hc : Continuous angleMap := by unfold angleMap; fun_prop
  have H (n : ℕ) := hE.exists_isMaxOn hne ((continuous_W x (range n)).comp hc).continuousOn
  choose z hz hmax using H
  refine ⟨fun n => W x (range n) (angleMap (z n)), ?_, fun n => ⟨⟨z n,hz n,rfl⟩, fun a ha => hmax n ha⟩⟩
  intro n
  by_contra! h
  have hn : E ⊆ ⋃ i ∈ range n, {θ | θ ∈ Set.Icc (0:ℝ) 1 ∧ angleMap θ = x i} := by
    intro a ha
    by_contra he
    have hw := W_pos (s := range n) (x := x) (t := angleMap a) (fun i hi h =>
      he (Set.mem_iUnion₂.mpr ⟨i,hi,hsub ha,h⟩))
    exact (not_lt_of_ge ((hmax n ha).trans h)) hw
  have hzero : volume (⋃ i ∈ range n, {θ : ℝ | θ ∈ Set.Icc (0:ℝ) 1 ∧ angleMap θ = x i}) = 0 := by
    apply (measure_biUnion_null_iff (range n).finite_toSet.countable).2
    intro i hi
    by_cases h : ∃ t ∈ Set.Icc (0:ℝ) 1, angleMap t = x i
    · obtain ⟨t,ht,he⟩ := h
      refine le_antisymm ((measure_mono (show {θ | θ ∈ Set.Icc (0:ℝ) 1 ∧ angleMap θ = x i} ⊆ {t} from ?_)).trans (by simp)) (by positivity)
      intro z hz
      exact angleMap_strictAnti.injOn hz.1 ht (hz.2.trans he.symm)
    · rw [show {θ | θ ∈ Set.Icc (0:ℝ) 1 ∧ angleMap θ = x i} = ∅ by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun hz => h ⟨z,hz⟩]
      simp
  exact hvol.ne' (le_antisymm ((measure_mono hn).trans hzero.le) (by positivity))

theorem sum_shells {x θ : ℕ → ℝ} (hx : Function.Injective x)
    (hθ : ∀ i, θ i ∈ Set.Icc (0:ℝ) 1) (hmap : ∀ i, angleMap (θ i) = x i)
    {E F : Set ℝ}
    {K₀ : ℕ} (hden : ∀ a ∈ F, ∀ k ≥ K₀,
      volume.real (Metric.closedBall a (dyad k) \ E) ≤ dyad k / 1000)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hR : ∀ a ∈ F, R₀ ≤ Real.sin (Real.pi*a))
    (K : ℕ) (hK₀ : K₀+2 ≤ K) (hK : 8*Real.pi*dyad K ≤ R₀)
    {p : ℕ} (hp : 0 < p) {M : ℝ} (hM : 0 < M)
    (hMp : ∀ a ∈ E, W x (range p) (angleMap a) ≤ M)
    (hc : ∀ a ∈ E, ∃ i < p, |θ i-a| < mesh p)
    (hmesh : ∀ k < Nat.log 2 p/16, mesh p ≤ dyad (k+K)/100)
    {y a : ℝ} (ha : a ∈ F) (hya : |y-a| < mesh p) :
    ((Nat.log 2 p/16 : ℕ):ℝ)/(32768*M) ≤
      ∑ i ∈ (range p).filter (fun i => y < θ i ∧ θ i < y+dyad K),
        1/(|angleMap y-x i| * D x p i) := by
  classical
  let N := Nat.log 2 p/16
  let r := fun k => dyad (k+K)
  let S := fun k => (range p).filter (fun i => θ i ∈ Set.Ioo (y+r k/2) (y+r k))
  have hS : (range N : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    wlog h : i < j generalizing i j
    · exact (this hj hi hij.symm (by omega)).symm
    have hh : r j ≤ r i/2 := by
      unfold r dyad
      rw [← show (1/2:ℝ)^(i+K+1) = (1/2:ℝ)^(i+K)/2 by rw [pow_succ]; ring]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact disjoint_left.mpr fun k hk hk' => by
      linarith [(mem_filter.mp hk).2.1, (mem_filter.mp hk').2.2]
  have hsum : ∀ k ∈ range N, 1/(32768*M) ≤
      ∑ i ∈ S k, 1/(|angleMap y-x i| * D x p i) := by
    intro k hk
    have hq := hmesh k (mem_range.mp hk)
    have hdist := (abs_lt.mp hya)
    have hrp : 0 < r k := dyad_pos _
    have hrK : r k ≤ dyad K := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hsmall : 8 * Real.pi * r k ≤ Real.sin (Real.pi*a) := by
      nlinarith only [hK, hR a ha, mul_le_mul_of_nonneg_left hrK (show 0 ≤ 8*Real.pi by positivity)]
    have hsin : 0 < Real.sin (Real.pi*a) := hR₀.trans_le (hR a ha)
    let L := (Real.pi * Real.sin (Real.pi*a))/2
    have hLp : 0 < L := by dsimp [L]; positivity
    apply band_mass hx hθ hmap hM hMp (mesh_pos hp) hc hrp hq hLp
    · intro b c hb hbc hc'
      apply angleMap_slope hbc
      intro z hz
      have hzz : |z-a| ≤ 4*r k := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hh := band_sine hsmall z hzz
      exact ⟨hh.1, by dsimp [L]; linarith [hh.2]⟩
    · have he : dyad (k+K-2) = 4*r k := by
        dsimp only [r, dyad]
        conv_rhs => rw [show k+K = (k+K-2)+2 by omega, pow_add]
        ring
      have hball : Metric.closedBall a (dyad (k+K-2)) = Set.Icc (a-4*r k) (a+4*r k) := by
        rw [he, Real.closedBall_eq_Icc]
      have hsub : Set.Icc (y+r k/2) (y+r k) \ E ⊆ Metric.closedBall a (dyad (k+K-2)) \ E := by
        intro b hb
        rw [hball]
        exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, hb.2⟩
      have hf : volume (Metric.closedBall a (dyad (k+K-2)) \ E) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hball, Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.sdiff_subset)
      have ht := (measureReal_mono hsub hf).trans (hden a ha _ (by omega))
      rw [he] at ht
      linarith
  calc
    _ = ∑ _k ∈ range N, 1/(32768*M) := by simp [N, sum_const, div_eq_mul_inv]
    _ ≤ _ := sum_le_sum hsum
    _ = ∑ i ∈ (range N).biUnion S, 1/(|angleMap y-x i| * D x p i) := (sum_biUnion hS).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun a ha =>
      let ⟨k,hk,ha⟩ := mem_biUnion.mp ha
      let ⟨h₁,h₂⟩ := mem_filter.mp ha
      mem_filter.mpr ⟨h₁,by
        have h := dyad_pos (k+K)
        have hg : dyad (k+K) ≤ dyad K := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        change θ a ∈ Set.Ioo (y+r k/2) (y+r k) at h₂
        change 0 < r k at h
        change r k ≤ dyad K at hg
        exact ⟨by linarith [h₂.1], h₂.2.trans_le (by linarith)⟩⟩)
      (fun i hi _ => div_nonneg zero_le_one (mul_nonneg (abs_nonneg _) (D_pos hx p i).le))

open Classical in
/-- A logarithmic amount of reciprocal-denominator weight in a small
one-sided neighbourhood of a recent node. -/
theorem local_mass {x θ : ℕ → ℝ} (hx : Function.Injective x)
    (hθ : ∀ i, θ i ∈ Set.Icc (0:ℝ) 1) (hmap : ∀ i, angleMap (θ i) = x i)
    {E F : Set ℝ} (hE : IsCompact E) (hEi : E ⊆ Set.Ioo (0:ℝ) 1) (hEn : E.Nonempty) (hF : F ⊆ E)
    {K₀ : ℕ} (hden : ∀ a ∈ F, ∀ k ≥ K₀,
      volume.real (Metric.closedBall a (dyad k) \ E) ≤ dyad k / 1000)
    {M : ℕ → ℝ} (hM : ∀ p, 0 < M p)
    (hMp : ∀ p a, a ∈ E → W x (range p) (angleMap a) ≤ M p)
    (hc : ∀ᶠ p : ℕ in atTop, ∀ a ∈ E, ∃ i < p, |θ i-a| < mesh p)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ p : ℕ in atTop, (∃ a ∈ F, |θ p-a| < mesh p) →
      Real.log p / (1048576*M p) ≤
        ∑ i ∈ (range p).filter (fun i => θ p < θ i ∧ θ i < θ p+R),
          1/(|x p-x i| * D x p i) := by
  obtain ⟨a,ha,hm⟩ := hE.exists_isMinOn hEn (f := fun t => Real.sin (Real.pi*t)) (by fun_prop)
  have hsin : 0 < Real.sin (Real.pi*a) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (hEi ha).1) (by nlinarith [mul_lt_mul_of_pos_left (hEi ha).2 Real.pi_pos])
  have h₁ := (dyad_tendsto.const_mul (8*Real.pi)).eventually
    (gt_mem_nhds (show (8*Real.pi)*0 < Real.sin (Real.pi*a) by simpa using hsin))
  obtain ⟨K,hK,hKR,hK₀⟩ := (h₁.and ((dyad_tendsto.eventually (gt_mem_nhds hR)).and
    (eventually_ge_atTop (K₀+2)))).exists
  filter_upwards [hc, mesh_small_dyad K, log_logNat_le, eventually_ge_atTop 1]
    with p hpC hpM hpL hp₁ h
  obtain ⟨b,hb,hnear⟩ := h
  have hs := sum_shells hx hθ hmap hden hsin
    (fun b hb => hm (hF hb)) K hK₀ hK.le (by omega) (hM p) (hMp p) hpC hpM hb hnear
  rw [hmap p] at hs
  apply le_trans _ (hs.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => by positivity [D_pos hx p i])))
  · have h := div_le_div_of_nonneg_right hpL (show 0 ≤ 32768*M p by positivity [hM p])
    convert h using 1; ring
  · intro i hi
    obtain ⟨hin,hi₁,hi₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hin, hi₁,hi₂.trans_le (by linarith)⟩

/-- Record times remain after excluding the ends of short blocks containing
an exceptional node. -/
theorem record_times (A : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad] {s B : ℕ} (hs : 0 < s)
    (hB : 100*s*s ≤ B)
    (hstep : ∀ n, A (n+1) ≤ A n + 3)
    (hgrow : ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*s) ≤ A n)
    (hbad : ∀ᶠ n : ℕ in atTop, (((range n).filter bad).card:ℝ) ≤ 4/(B:ℝ)*n) :
    ∃ᶠ n : ℕ in atTop, (∀ p ≤ n, A p ≤ A n) ∧ ∀ p ∈ Ico (n-s) n, ¬bad p := by
  classical
  by_contra h
  obtain ⟨T,hT⟩ := eventually_atTop.mp (not_frequently.mp h)
  let exc := fun j => j+1 < T ∨ ∃ p ∈ Ico (j+1-s) (j+1), bad p
  let b := fun j => if exc j then (3:ℝ) else 0
  have hrec (j : ℕ) (h : ¬exc j) : ∃ p ≤ j, A (j+1) ≤ A p := by
    by_contra! he
    apply hT (j+1) (le_of_not_gt (fun h₁ => h (Or.inl h₁)))
    refine ⟨?_, fun p hp hb => h (Or.inr ⟨p,hp,hb⟩)⟩
    intro p hp
    rcases Nat.eq_or_lt_of_le hp with h|hp
    · rw [h]
    · exact (he p (by omega)).le
  have hb₀ (i : ℕ) : 0 ≤ b i := by unfold b; split <;> norm_num
  have H : ∀ n, ∀ p ≤ n, A p ≤ A 0 + ∑ j ∈ range n, b j := by
    intro n
    induction n with
    | zero => intro p hp; simp [Nat.eq_zero_of_le_zero hp]
    | succ n ih =>
      intro p hp
      rw [sum_range_succ, ← add_assoc]
      rcases Nat.eq_or_lt_of_le hp with rfl|hh
      · by_cases he : exc n
        · rw [show b n = 3 from if_pos he]
          exact (hstep n).trans (add_le_add_left (ih _ le_rfl) _)
        · obtain ⟨q,hq,hle⟩ := hrec n he
          exact hle.trans ((ih _ hq).trans (le_add_of_nonneg_right (hb₀ _)))
      · exact (ih p (Nat.le_of_lt_succ hh)).trans (le_add_of_nonneg_right (hb₀ _))
  have Hc (n : ℕ) : ((range n).filter exc).card ≤ T + s * ((range n).filter bad).card := by
    let U := ((range n).filter bad).biUnion (fun p => Ico p (p+s))
    have hsu : ((range n).filter exc) ⊆ range T ∪ U := by
      intro j hj
      obtain ⟨hjn,hj⟩ := mem_filter.mp hj
      have hj' := mem_range.mp hjn
      rcases hj with hh|⟨p,hp,hbp⟩
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · have hp' := mem_Ico.mp hp
        exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hbp⟩,
          mem_Ico.mpr ⟨by omega,by omega⟩⟩)
    have ht : #U ≤ s * #((range n).filter bad) := by
      refine card_biUnion_le.trans_eq ?_
      simp [Nat.card_Ico, mul_comm]
    exact (card_le_card hsu).trans ((card_union_le _ _).trans (by simpa using Nat.add_le_add_left ht T))
  have hf : ∀ n, A n ≤ A 0 + 3*(T+s*(((range n).filter bad).card:ℝ)) := by
    intro n
    have := H n n le_rfl
    have hr : (∑ j ∈ range n, b j) = (3:ℝ)*(((range n).filter exc).card:ℝ) := by
      unfold b
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hr] at this
    have hn : (((range n).filter exc).card:ℝ) ≤ T+s*(((range n).filter bad).card:ℝ) := by exact_mod_cast Hc n
    linarith only [this, hn]
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hBR : (100:ℝ)*(s:ℝ)*(s:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hBR
  have hcoef : 12*(s:ℝ)/(B:ℝ) ≤ 1/(4*(s:ℝ)) := by
    rw [div_le_div_iff₀ hBp (by positivity)]
    nlinarith only [hBR, sq_nonneg (s:ℝ)]
  obtain ⟨n,hn₁,hn₂,hn₃⟩ := (hgrow.and (hbad.and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (4*(s:ℝ)*(A 0+3*T))))).exists
  have hnn := hf n
  have hun := mul_le_mul_of_nonneg_left hn₂ (show 0 ≤ (3:ℝ)*s by positivity)
  have huu := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n)
  have ht' : A 0+3*T < (n:ℝ)/(4*s) := (lt_div_iff₀ (by positivity)).2 (by linarith only [hn₃])
  linarith only [hn₁,hnn,hun,huu,ht',show 3*(s:ℝ)*(4/(B:ℝ)*n)=12*s/B*n by ring,
    show (n:ℝ)/(2*s)=2*(n/(4*s)) by ring, show 1/(4*(s:ℝ))*n=n/(4*s) by ring]

end Erdos1132Proof
end

section
-- InterpBlockSum
open Finset Filter
open scoped BigOperators

namespace Erdos1132Proof

noncomputable def newton (x : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (2 * |x j - x i|)

theorem newton_eq (x : ℕ → ℝ) (j : ℕ) : newton x j = (2:ℝ)^j * W x (range j) (x j) := by
  simp [newton, W, prod_mul_distrib]

theorem newton_pos {x : ℕ → ℝ} (hx : Function.Injective x) (j : ℕ) : 0 < newton x j := by
  rw [newton_eq]
  exact mul_pos (by positivity) (W_pos fun i hi he => (Nat.ne_of_lt (mem_range.mp hi)) (hx he).symm)

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_newton_bound {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) {s : ℕ} (hs : 2 ≤ s) :
    2 * (∑ i ∈ range s, Real.log (newton x i)) ≤ (s:ℝ) * (Real.log s + 2*Real.log 2) := by
  have hC (i : ℕ) : Real.log (newton x i) = i * Real.log 2 + Real.log (W x (range i) (x i)) := by
    rw [newton_eq, Real.log_mul (by positivity) (W_pos (fun k hk he =>
      (Nat.ne_of_lt (mem_range.mp hk)) (hx he).symm)).ne', Real.log_pow]
  simp_rw [hC]
  rw [sum_add_distrib, mul_add, newton_log_sum hx, ← sum_mul]
  have hI : (∑ i ∈ range s, (i:ℝ)) * 2 = (s:ℝ)*((s:ℝ)-1) := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one] using
        congrArg (fun m : ℕ => (m:ℝ)) (sum_range_id_mul_two s)
  have hD := log_prod_D hx hbox (show 0 < s by omega)
  have hsub : (s-1)*2 ≤ s*(s-1) := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (s-1) hs
  push_cast [Nat.cast_sub hsub, Nat.cast_sub (by omega : 1 ≤ s)] at hD
  have hb : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linear_combination hD + Real.log 2 * hI + 2 * hb

/-- In a long block, the reciprocals of the normalized Newton products have
large total mass, regardless of the order of the nodes. -/
theorem newton_inv_sum {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) {s : ℕ} (hs : 2 ≤ s)
    {k : ℝ} (hk : 0 < k) (hbig : 4*k^2 < (s:ℝ)) :
    k < ∑ i ∈ range s, (newton x i)⁻¹ := by
  by_contra! hsum
  have hsR : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  let a : ℝ := (s:ℝ)/k
  have ha : 0 < a := div_pos hsR hk
  have hsum₁ : (s:ℝ) * Real.log a - (∑ i ∈ range s, Real.log (newton x i)) ≤
      a * (∑ i ∈ range s, (newton x i)⁻¹) - s := by
    have h : ∑ i ∈ range s, (Real.log a - Real.log (newton x i)) ≤
        ∑ i ∈ range s, (a * (newton x i)⁻¹ - 1) := by
      apply sum_le_sum
      intro i _
      have hpos := newton_pos hx i
      have hi := Real.log_le_sub_one_of_pos (div_pos ha hpos)
      rwa [Real.log_div ha.ne' hpos.ne', div_eq_mul_inv] at hi
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum] using h
  have hsum₂ := mul_le_mul_of_nonneg_left hsum ha.le
  have heq : a*k = s := div_mul_cancel₀ (s:ℝ) hk.ne'
  have hupper := log_newton_bound hx hbox hs
  have hh : 4*(s:ℝ) < a^2 := by
    dsimp [a]
    rw [div_pow, lt_div_iff₀ (by positivity)]
    linear_combination (s:ℝ) * hbig
  have hlog := Real.log_lt_log (by positivity : 0 < 4*(s:ℝ)) hh
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hsR.ne',
    show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hl := mul_lt_mul_of_pos_left hlog hsR
  linarith only [hsum₁, hsum₂, heq, hupper, hl]

/-- Reverse the first `n` indices, leaving the rest fixed. -/
def revIndex (n i : ℕ) : ℕ := if i < n then n-1-i else i

theorem revIndex_of_lt {n i : ℕ} (hi : i < n) : revIndex n i = n-1-i := if_pos hi

theorem revIndex_involutive (n : ℕ) : Function.Involutive (revIndex n) := by
  intro i
  by_cases h : i < n
  · rw [revIndex_of_lt h, revIndex_of_lt (show n-1-i < n by omega)]
    omega
  · simp [revIndex, h]

noncomputable def laterProduct (x : ℕ → ℝ) (n p : ℕ) : ℝ :=
  ∏ q ∈ Ico (p+1) n, (2 * |x p - x q|)

theorem rev_newton (x : ℕ → ℝ) {n j : ℕ} (hj : j < n) :
    newton (x ∘ revIndex n) j = laterProduct x n (revIndex n j) := by
  unfold newton laterProduct
  refine prod_bij (fun i _ => revIndex n i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    rw [revIndex_of_lt (hi'.trans hj), revIndex_of_lt hj, mem_Ico]
    omega
  · exact fun _ _ _ _ h => (revIndex_involutive n).injective h
  · intro q hq
    rw [mem_Ico, revIndex_of_lt hj] at hq
    refine ⟨revIndex n q, mem_range.mpr ?_, revIndex_involutive n q⟩
    rw [revIndex_of_lt hq.2]
    omega
  · intros; rfl

theorem later_inv_sum {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) {s n : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    {k : ℝ} (hk : 0 < k) (hbig : 4*k^2 < (s:ℝ)) :
    k < ∑ p ∈ Ico (n-s) n, (laterProduct x n p)⁻¹ := by
  have h := newton_inv_sum (hx.comp (revIndex_involutive n).injective)
    (fun i => hbox (revIndex n i)) hs hk hbig
  refine h.trans_le (le_of_eq ?_)
  refine sum_bij (fun i _ => revIndex n i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    rw [revIndex_of_lt (hi'.trans_le hsn), mem_Ico]
    omega
  · exact fun _ _ _ _ h => (revIndex_involutive n).injective h
  · intro p hp
    rw [mem_Ico] at hp
    refine ⟨revIndex n p, mem_range.mpr ?_, revIndex_involutive n p⟩
    rw [revIndex_of_lt hp.2]
    omega
  · intro i hi
    rw [rev_newton x ((mem_range.mp hi).trans_le hsn)]

theorem record_bound {M : ℕ → ℝ} (hM : ∀ n, 0 < M n) {s n p : ℕ}
    (hs : 0 < s) (hp : p ∈ Ico (n-s) n)
    (hrec : Real.log (M p) + p * Real.log 2 + (p:ℝ)/s ≤
      Real.log (M n) + n * Real.log 2 + (n:ℝ)/s) :
    M p ≤ 4 * (2:ℝ)^(n-p) * M n := by
  have hp' := mem_Ico.mp hp
  have hnps : ((n-p:ℕ):ℝ) ≤ s := by exact_mod_cast (show n-p ≤ s by omega)
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have h' : ((n-p:ℕ):ℝ)/s ≤ 1 := (div_le_one hsR).2 hnps
  rw [Nat.cast_sub hp'.2.le] at h'
  have hf : Real.log (M p) ≤ Real.log (((2:ℝ)^(n-p))*M n) + 1 := by
    rw [Real.log_mul (by positivity) (hM n).ne', Real.log_pow, Nat.cast_sub hp'.2.le]
    linarith only [hrec, h', show ((n:ℝ)-p)/s = (n:ℝ)/s-p/s by ring]
  have hg := Real.exp_le_exp.mpr hf
  rw [Real.exp_log (hM p), Real.exp_add, Real.exp_log (by positivity [hM n])] at hg
  calc
    M p ≤ (2:ℝ)^(n-p)*M n * Real.exp 1 := hg
    _ ≤ (2:ℝ)^(n-p)*M n * 4 := mul_le_mul_of_nonneg_left
      (Real.exp_one_lt_three.le.trans (by norm_num)) (by positivity [hM n])
    _ = 4 * (2:ℝ)^(n-p)*M n := by ring

end Erdos1132Proof
end

section
-- InterpTransfer
open Finset Filter
open scoped BigOperators

namespace Erdos1132Proof

/-- A uniform bound on how much a product of bounded nonnegative factors can
increase if each factor increases by at most `d`. -/
theorem prod_near_le {α : Type*} (J : Finset α) {v w : α → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ j ∈ J, 0 ≤ v j ∧ v j ≤ 4) (hw : ∀ j ∈ J, 0 ≤ w j ∧ w j ≤ 4)
    (hvw : ∀ j ∈ J, v j ≤ w j+d) :
    ∏ j ∈ J, v j ≤ (∏ j ∈ J, w j) + d*(J.card:ℝ)*4^J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    have hv' := hv j (mem_insert_self j J)
    have hw' := hw j (mem_insert_self j J)
    have h' := hvw j (mem_insert_self j J)
    let P := ∏ i ∈ J, w i
    let e : ℝ := d*(J.card:ℝ)*4^J.card
    have hP : 0 ≤ P := prod_nonneg (fun i hi => (hw i (mem_insert_of_mem hi)).1)
    have hP' : P ≤ (4:ℝ)^J.card := by
      simpa [P] using Finset.prod_le_prod₀ (s := J) (fun i hi => (hw i (mem_insert_of_mem hi)).1)
        (fun i hi => (hw i (mem_insert_of_mem hi)).2)
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hi := ih (fun i hi => hv i (mem_insert_of_mem hi))
      (fun i hi => hw i (mem_insert_of_mem hi)) (fun i hi => hvw i (mem_insert_of_mem hi))
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    calc
      _ ≤ v j * (P+e) := mul_le_mul_of_nonneg_left hi hv'.1
      _ = v j * P + v j * e := mul_add ..
      _ ≤ (w j+d)*P + 4*e := add_le_add (mul_le_mul_of_nonneg_right h' hP)
        (mul_le_mul_of_nonneg_right hv'.2 he)
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hP' hd
        have h₂ : 0 ≤ d*(4:ℝ)^J.card := by positivity
        rw [Nat.cast_succ, pow_succ]
        dsimp only [e]
        nlinarith only [h₁,h₂]


noncomputable def blockRadius (s : ℕ) : ℝ := ((1/67108864:ℝ)) / (8*((s:ℝ)+1)*4^s)

theorem blockRadius_pos (s : ℕ) : 0 < blockRadius s := by unfold blockRadius; positivity

theorem blockRadius_small (s : ℕ) :
    2 * blockRadius s * s * (4:ℝ)^s ≤ ((1/67108864:ℝ)) ∧ 4 * blockRadius s * (4:ℝ)^s < ((1/67108864:ℝ)) := by
  have h : blockRadius s * (4:ℝ)^s * (8*((s:ℝ)+1)) = ((1/67108864:ℝ)) := by
    unfold blockRadius
    have hs : (s:ℝ)+1 ≠ 0 := by positivity
    have hp : (4:ℝ)^s ≠ 0 := by positivity
    field_simp [hs, hp]
  have h₀ := mul_pos (blockRadius_pos s) (show (0:ℝ) < (4:ℝ)^s by positivity)
  have h₁ := mul_nonneg h₀.le (Nat.cast_nonneg (α := ℝ) s)
  constructor <;> nlinarith only [h,h₀,h₁]

theorem laterProduct_nonneg (x : ℕ → ℝ) (n p : ℕ) : 0 ≤ laterProduct x n p :=
  prod_nonneg (fun _ _ => by positivity)

theorem later_product_near {x : ℕ → ℝ} (hbox : ∀ j, x j ∈ Set.Icc (-1:ℝ) 1)
    {s n p i : ℕ} (hp : p ∈ Ico (n-s) n) (hi : |x i - x p| ≤ blockRadius s) :
    ∏ q ∈ Ico (p+1) n, (2*|x i-x q|) ≤ laterProduct x n p + ((1/67108864:ℝ)) := by
  have hp' := mem_Ico.mp hp
  let J := Ico (p+1) n
  have hJ : J.card ≤ s := by dsimp [J]; rw [Nat.card_Ico]; omega
  have hg (a q : ℕ) : 0 ≤ 2*|x a - x q| ∧ 2*|x a - x q| ≤ 4 :=
    ⟨by positivity, by linarith [abs_sub_le_two (hbox a) (hbox q)]⟩
  have H := prod_near_le J (v := fun q => 2*|x i-x q|) (w := fun q => 2*|x p-x q|)
    (d := 2*blockRadius s) (by positivity [blockRadius_pos s])
    (fun q _ => hg i q) (fun q _ => hg p q)
    (fun q _ => by linarith only [hi, abs_sub_le (x i) (x p) (x q)])
  apply H.trans
  change laterProduct x n p + 2 * blockRadius s * (J.card:ℝ) * (4:ℝ)^J.card ≤ _
  refine add_le_add_right (le_trans ?_ (blockRadius_small s).1) _
  have hJR : (J.card:ℝ) ≤ s := by exact_mod_cast hJ
  have hr := (blockRadius_pos s).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hJR (by positivity))
    (pow_le_pow_right₀ (by norm_num) hJ) (by positivity) (by positivity)

theorem expanded_denom {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ j, x j ∈ Set.Icc (-1:ℝ) 1) {s n p i : ℕ} (hp : p ∈ Ico (n-s) n)
    (hip : i < p) (hi : |x i-x p| ≤ blockRadius s) {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    (|z-x i| * D x n i) * (2:ℝ)^(n-p) ≤
      4 * (laterProduct x n p + ((1/67108864:ℝ))) * (|x p-x i| * D x p i) := by
  have hp' := mem_Ico.mp hp
  have hco : Ico p n = insert p (Ico (p+1) n) := by
    ext q
    simp only [mem_Ico, mem_insert]
    omega
  have hd := D_split x hip hp'.2.le
  rw [hco, W, prod_insert (by simp)] at hd
  change D x n i = D x p i * (|x i-x p| * W x (Ico (p+1) n) (x i)) at hd
  have H : ∏ q ∈ Ico (p+1) n, (2*|x i-x q|) =
      (2:ℝ)^(n-(p+1)) * W x (Ico (p+1) n) (x i) := by
    simp [W, prod_mul_distrib, Nat.card_Ico]
  have hn : n-p = n-(p+1)+1 := by omega
  calc
    _ = (2*|z-x i|) * (|x p-x i| * D x p i) * (∏ q ∈ Ico (p+1) n, (2 * |x i-x q|)) := by
      rw [hd, H, hn, pow_succ, abs_sub_comm (x p) (x i)]
      ring
    _ ≤ 4 * (|x p-x i| * D x p i) * (laterProduct x n p + ((1/67108864:ℝ))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity [D_pos hx p i]))
        (later_product_near hbox hp hi) (prod_nonneg fun _ _ => by positivity) (by positivity [D_pos hx p i])
      linarith [abs_sub_le_two hz (hbox i)]
    _ = _ := by ring

/-- At a product-norm record, the small-scale contributions of the recent
nodes transfer to one and the same Lebesgue function. The norm bound first
forces these neighbourhoods to be disjoint; then the reverse Newton sum
forces their aggregate contribution to be too large. -/
theorem block_contradiction {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) {s n : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (hbig : 4*(67108864:ℝ)^2 < (s:ℝ)) {M : ℕ → ℝ} (hM : ∀ p, 0 < M p)
    {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) (hzW : W x (range n) z = M n)
    (hL : Erdos1132Proof.lebesgueFunctionL n x z ≤ Real.log n)
    (hrec : ∀ p ∈ Ico (n-s) n, M p ≤ 4*(2:ℝ)^(n-p)*M n)
    (hlog : ∀ p ∈ Ico (n-s) n, Real.log n/2 ≤ Real.log p)
    {S : ℕ → Finset ℕ} (hS : ∀ p ∈ Ico (n-s) n, ∀ i ∈ S p,
      i < p ∧ |x i-x p| ≤ blockRadius s)
    (hmass : ∀ p ∈ Ico (n-s) n, Real.log p/(1048576*M p) ≤
      ∑ i ∈ S p, 1/(|x p-x i| * D x p i)) : False := by
  classical
  let J := Ico (n-s) n
  let b := fun i => |Erdos1132Proof.lagrangeBasisL n x i z|
  let A := fun p => ∑ i ∈ S p, b i
  let U := laterProduct x n
  have hLn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hSsub (p : ℕ) (hp : p ∈ J) : S p ⊆ range n := fun i hi =>
    mem_range.mpr ((hS p hp i hi).1.trans (mem_Ico.mp hp).2)
  have hA (p : ℕ) (hp : p ∈ J) : A p ≤ Real.log n :=
    (sum_le_sum_of_subset_of_nonneg (hSsub p hp) (fun _ _ _ => abs_nonneg _)).trans hL
  have hm (p : ℕ) (hp : p ∈ J) : 2*((1/67108864:ℝ))*Real.log n ≤ (U p+((1/67108864:ℝ)))*A p := by
    have hpt (i : ℕ) (hi : i ∈ S p) :
        M p * (1/(|x p-x i| * D x p i)) ≤ 16*(U p+((1/67108864:ℝ)))*b i := by
      have ⟨hip,hi'⟩ := hS p hp i hi
      have hb : b i * (|z-x i| * D x n i) = M n :=
        (abs_basis_mul x hx (hip.trans (mem_Ico.mp hp).2) z).trans hzW
      have hv : 0 < |x p-x i| * D x p i := mul_pos
        (abs_pos.mpr (sub_ne_zero.mpr (hx.ne (Nat.ne_of_lt hip).symm))) (D_pos hx p i)
      rw [mul_one_div, div_le_iff₀ hv]
      calc
        M p ≤ 4 * (2:ℝ)^(n-p) * M n := hrec p hp
        _ = (4*b i) * ((|z-x i| * D x n i) * (2:ℝ)^(n-p)) := by rw [← hb]; ring
        _ ≤ (4*b i) * (4*(U p+((1/67108864:ℝ))) * (|x p-x i| * D x p i)) :=
          mul_le_mul_of_nonneg_left (expanded_denom hx hbox hp hip hi' hz) (by dsimp [b]; positivity)
        _ = _ := by ring
    have ht := mul_le_mul_of_nonneg_left (hmass p hp) (hM p).le
    rw [mul_sum, show M p * (Real.log p/(1048576*M p)) = Real.log p/1048576 by
      field_simp [(hM p).ne']] at ht
    have hh := ht.trans (sum_le_sum hpt)
    rw [← mul_sum] at hh
    change Real.log p/1048576 ≤ 16*(U p+((1/67108864:ℝ)))*A p at hh
    linarith only [hh, hlog p hp]
  have hU (p : ℕ) (hp : p ∈ J) : ((1/67108864:ℝ)) ≤ U p := by
    have ht := (hm p hp).trans (mul_le_mul_of_nonneg_left (hA p hp)
      (add_nonneg (laterProduct_nonneg x n p) (by positivity)))
    have hh := le_of_mul_le_mul_right ht hLn
    linarith only [hh]
  have hdisj : (J : Set ℕ).PairwiseDisjoint S := by
    intro p hp q hq hpq
    wlog hpq' : p < q generalizing p q
    · exact (this hq hp hpq.symm (by omega)).symm
    apply disjoint_left.mpr
    intro i hi hi'
    have hpn := mem_Ico.mp hp
    have hqn := mem_Ico.mp hq
    have hclose : |x p-x q| ≤ 2*blockRadius s := by
      linarith only [abs_sub_le (x p) (x i) (x q), abs_sub_comm (x p) (x i),
        (hS p hp i hi).2, (hS q hq i hi').2]
    let I := Ico (p+1) n
    have hqI : q ∈ I := mem_Ico.mpr ⟨by omega, hqn.2⟩
    have hIc : I.card ≤ s := by dsimp [I]; rw [Nat.card_Ico]; omega
    have hprod : ∏ j ∈ I.erase q, (2*|x p-x j|) ≤ (4:ℝ)^s := by
      calc
        _ ≤ ∏ _j ∈ I.erase q, (4:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun j _ => by linarith [abs_sub_le_two (hbox p) (hbox j)])
        _ = (4:ℝ)^(I.erase q).card := prod_const _
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (card_erase_le.trans hIc)
    have hab : U p ≤ 4*blockRadius s*(4:ℝ)^s := by
      change (∏ j ∈ I, (2*|x p-x j|)) ≤ _
      rw [← mul_prod_erase _ _ hqI]
      exact mul_le_mul (by linarith only [hclose]) hprod
        (prod_nonneg fun _ _ => by positivity) (by positivity [blockRadius_pos s])
    exact (not_lt_of_ge (hU p hp)) (hab.trans_lt (blockRadius_small s).2)
  have hinv (p : ℕ) (hp : p ∈ J) : ((1/67108864:ℝ))*Real.log n * (U p)⁻¹ ≤ A p := by
    rw [← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le (by positivity) (hU p hp))]
    have H := (hm p hp).trans (mul_le_mul_of_nonneg_right (show U p+((1/67108864:ℝ)) ≤ 2*U p by
      linarith only [hU p hp]) (sum_nonneg fun _ _ => abs_nonneg _))
    change 2*((1/67108864:ℝ))*Real.log n ≤ 2*U p*A p at H
    linarith only [H]
  have hsum : ∑ p ∈ J, (U p)⁻¹ ≤ 67108864 := by
    apply le_of_mul_le_mul_left _ (show 0 < ((1/67108864:ℝ))*Real.log n by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ J, A p := sum_le_sum hinv
      _ = ∑ i ∈ J.biUnion S, b i := (sum_biUnion hdisj).symm
      _ ≤ Erdos1132Proof.lebesgueFunctionL n x z := sum_le_sum_of_subset_of_nonneg
        (fun i hi => let ⟨p,hp,hi⟩ := mem_biUnion.mp hi; hSsub p hp hi) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := by linarith only [hL]
  exact (not_lt_of_ge hsum) (later_inv_sum hx hbox hs hsn (by norm_num) hbig)

end Erdos1132Proof
end

section
-- InterpConclusion
open Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Erdos1132Proof

theorem norm_record_growth {M : ℕ → ℝ} {s B : ℕ} (hs : 0 < s) (hB : 20*s ≤ B)
    (h : ∀ᶠ n : ℕ in atTop, -(1+10/(B:ℝ))*n*Real.log 2 ≤ Real.log (M n)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*s) ≤ Real.log (M n) + n*Real.log 2 + (n:ℝ)/s := by
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hBR : 20*(s:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : 0 < (B:ℝ) := (mul_pos (by norm_num) hsR).trans_le hBR
  have hc : 10/(B:ℝ) * Real.log 2 ≤ 1/(2*(s:ℝ)) := calc
    _ ≤ 10/(B:ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
    _ = 10/(B:ℝ) := mul_one _
    _ ≤ _ := by rw [div_le_div_iff₀ hBp (by positivity)]; linarith only [hBR]
  filter_upwards [h] with n hn
  have he := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ = (n:ℝ)/s - (1/(2*(s:ℝ)))*n := by ring
    _ ≤ (n:ℝ)/s - (10/(B:ℝ)*Real.log 2)*n := sub_le_sub_left he _
    _ ≤ _ := by linarith only [hn]

theorem norm_record_step {x : ℕ → ℝ} (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1)
    {E : Set ℝ} {M : ℕ → ℝ} (hM : ∀ n, 0 < M n)
    (hMe : ∀ n, (∃ a ∈ E, W x (range n) (angleMap a) = M n) ∧
        ∀ a ∈ E, W x (range n) (angleMap a) ≤ M n) {s : ℕ} (hs : 0 < s) (n : ℕ) :
    Real.log (M (n+1)) + (↑(n+1):ℝ)*Real.log 2 + (↑(n+1):ℝ)/s ≤
      (Real.log (M n) + n*Real.log 2 + (n:ℝ)/s) + 3 := by
  obtain ⟨a,ha,he⟩ := (hMe (n+1)).1
  have hle : M (n+1) ≤ 2*M n := by
    rw [← he, W_succ, mul_comm (2:ℝ)]
    exact mul_le_mul ((hMe n).2 a ha) (abs_sub_le_two (angleMap_mem a) (hbox n))
      (abs_nonneg _) (hM n).le
  have hl := Real.log_le_log (hM (n+1)) hle
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (hM n).ne'] at hl
  have hinv : (1:ℝ)/(s:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hs)).2
    (by exact_mod_cast (show 1 ≤ s by omega))
  push_cast
  linarith only [hl, log_two_le_one, hinv, show ((n:ℝ)+1)/s = (n:ℝ)/s+1/s by ring]

open Classical in
theorem bad_count {θ : ℕ → ℝ} {F : Set ℝ} {B : ℕ}
    (h : ∀ᶠ n : ℕ in atTop,
      (1-4/(B:ℝ))*n ≤ (((range n).filter fun i => ∃ a ∈ F, |θ i-a| < mesh n).card : ℝ)) :
    ∀ᶠ n : ℕ in atTop, (((range n).filter (fun i =>
      0 < i ∧ ¬ ∃ a ∈ F, |θ i-a| < mesh i)).card : ℝ) ≤ 4/(B:ℝ)*n := by
  classical
  filter_upwards [h] with n hn
  let good := fun i => ∃ a ∈ F, |θ i-a| < mesh n
  let bad := fun i => 0 < i ∧ ¬ ∃ a ∈ F, |θ i-a| < mesh i
  have hsub : (range n).filter bad ⊆ (range n).filter (fun i => ¬ good i) := by
    intro i hi
    obtain ⟨hin,hip,hib⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hin, ?_⟩
    rintro ⟨a,ha,hd⟩
    exact hib ⟨a,ha,hd.trans_le (mesh_anti hip (mem_range.mp hin).le)⟩
  have hs : (((range n).filter bad).card:ℝ) ≤ (((range n).filter (fun i => ¬ good i)).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  have he := card_filter_add_card_filter_not (s := range n) good
  rw [card_range] at he
  have heR : (((range n).filter good).card:ℝ) + (((range n).filter (fun i => ¬ good i)).card:ℝ) = n := by
    exact_mod_cast he
  change (1-4/(B:ℝ))*n ≤ (((range n).filter good).card : ℝ) at hn
  change (((range n).filter bad).card : ℝ) ≤ _
  linarith only [hn,hs,heR]

theorem past_half_log {s n p : ℕ} (hn : 2*s+4 ≤ n) (hp : p ∈ Ico (n-s) n) :
    Real.log n/2 ≤ Real.log p := by
  have hh := mem_Ico.mp hp
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnp : (n:ℝ) ≤ 2*(p:ℝ) := by exact_mod_cast (show n ≤ 2*p by omega)
  have hlog := Real.log_le_log hnR (show (n:ℝ) ≤ (p:ℝ)^2 by
    nlinarith only [hnp, mul_nonneg (sub_nonneg.mpr hpR) (Nat.cast_nonneg (α := ℝ) p)])
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith only [hlog]

/-- A logarithmic bound cannot hold eventually at every interior point for
the successive prefixes of one sequence of distinct nodes. -/
private theorem not_eventually_log_aux {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1)
    {s B : ℕ} (hs : 2 ≤ s) (hbig : 4*(67108864:ℝ)^2 < (s:ℝ))
    (hB : 8 ≤ B) (hB' : 20*s ≤ B) (hBrec : 100*s*s ≤ B)
    (h : ∀ a ∈ Set.Ioo (0:ℝ) 1,
      ∀ᶠ n : ℕ in atTop, Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n) : False := by
  classical
  choose θ hθ hmap using fun i => angle_exists (hbox i)
  have hsp : 0 < s := by omega
  have hBR : (8:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : 0 < (B:ℝ) := by linarith
  have hε : 0 < 1/(B:ℝ) := by positivity
  obtain ⟨E,hE,hEi,hvol,hL⟩ := large_E x h hε
  have hEJ := hEi.trans Set.Ioo_subset_Icc_self
  have hEm := hE.isClosed.measurableSet
  have hEn : 0 < volume E := by
    by_contra! he
    have hzero : volume E = 0 := le_antisymm he zero_le
    have H := measure_union_le (μ := volume) (Set.Icc (0:ℝ) 1 \ E) E
    rw [Set.sdiff_union_of_subset hEJ, hzero, add_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at H
    have hsmall : ENNReal.ofReal (1/(B:ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((div_le_one hBp).2 (by linarith))
    exact (not_lt_of_ge H) (hvol.trans_le hsmall)
  obtain ⟨F,hFm,hFE,hFvol,K₀,hden⟩ := density_centres hEm hEi hε hvol
  obtain ⟨M,hM,hMe⟩ := maxW (x := x) hE hEn hEJ
  have hMp : ∀ n a, a ∈ E → W x (range n) (angleMap a) ≤ M n := fun n => (hMe n).2
  have hEn' : E.Nonempty := by
    obtain ⟨a,ha,_⟩ := (hMe 0).1
    exact ⟨a,ha⟩
  let A := fun n : ℕ => Real.log (M n) + n*Real.log 2 + (n:ℝ)/s
  let bad := fun p => 0 < p ∧ ¬ ∃ a ∈ F, |θ p-a| < mesh p
  have hstep : ∀ n, A (n+1) ≤ A n+3 := norm_record_step hbox hM hMe hsp
  have hnorm := large_norm (x := x) (E := E) (M := M) (B := B) hEm hB hvol hMp
  have hgrow : ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*s) ≤ A n := norm_record_growth hsp hB' hnorm
  have hnear := count_near (x := x) (θ := θ) (E := E) (F := F) (B := B) hx hθ hmap hEJ hFE hFm hB hFvol hL
  have hbad : ∀ᶠ n : ℕ in atTop, (((range n).filter bad).card:ℝ) ≤ 4/(B:ℝ)*n := bad_count hnear
  have hrecord := record_times A bad hsp hBrec hstep hgrow hbad
  let R := blockRadius s / Real.pi
  have hR : 0 < R := div_pos (blockRadius_pos s) Real.pi_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (local_mass hx hθ hmap hE hEi hEn' hFE hden hM hMp
    (eventually_mesh_cover hx hθ hmap hEJ hL) hR)
  obtain ⟨n,⟨hnRec,hnGood⟩,hnL,hnLarge⟩ :=
    (hrecord.and_eventually (hL.and (eventually_ge_atTop (N+3*s+4)))).exists
  obtain ⟨a,ha,haW⟩ := (hMe n).1
  let S := fun p => (range p).filter (fun i => θ p < θ i ∧ θ i < θ p+R)
  refine block_contradiction hx hbox hs (by omega) hbig hM (angleMap_mem a) haW (hnL a ha)
    (fun p hp => record_bound hM hsp hp (hnRec p (mem_Ico.mp hp).2.le))
    (fun p hp => past_half_log (s := s) (n := n) (by omega) hp) (S := S) ?_ ?_
  · intro p hp i hi
    obtain ⟨hi,hi₁,hi₂⟩ := mem_filter.mp hi
    refine ⟨mem_range.mp hi, ?_⟩
    have hθd : |θ i-θ p| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd := angle_sep_le (θ i) (θ p)
    rw [hmap i, hmap p] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left hθd Real.pi_pos.le).trans_eq
      (by dsimp [R]; rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]))
  · intro p hp
    have hp' := mem_Ico.mp hp
    apply hN p (by omega)
    by_contra hb
    exact hnGood p hp ⟨by omega,hb⟩

theorem not_eventually_log {x : ℕ → ℝ} (hx : Function.Injective x)
    (hbox : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1)
    (h : ∀ a ∈ Set.Ioo (0:ℝ) 1,
      ∀ᶠ n : ℕ in atTop, Erdos1132Proof.lebesgueFunctionL n x (angleMap a) ≤ Real.log n) : False := by
  let s : ℕ := 2^56
  let B : ℕ := 100*s*s
  exact not_eventually_log_aux hx hbox (s := s) (B := B)
    (by norm_num [s]) (by norm_num [s]) (by norm_num [B,s]) (by norm_num [B,s]) le_rfl h

end Erdos1132Proof
end

section
-- Main
open Filter

theorem Erdos1132Proof.part_i :
    ∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
      ∃ t ∈ Set.Ioo (-1 : ℝ) 1, ∃ C : ℝ, ∃ᶠ n : ℕ in Filter.atTop,
        2 / Real.pi * Real.log n - C < Erdos1132.lebesgueFunction n x t := by
  rw [Erdos1132Proof.lebesgueFunction_eq]
  intro x hbox hx
  have he : ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ᶠ n : ℕ in atTop,
      Real.log n < Erdos1132Proof.lebesgueFunctionL n x (Erdos1132Proof.angleMap a) := by
    by_contra h
    apply Erdos1132Proof.not_eventually_log hx hbox
    intro a ha
    exact (not_frequently.mp (fun hf => h ⟨a,ha,hf⟩)).mono (fun _ hn => le_of_not_gt hn)
  obtain ⟨a,ha,h⟩ := he
  refine ⟨Erdos1132Proof.angleMap a, Erdos1132Proof.angleMap_interior ha, 0, ?_⟩
  refine (h.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn,hn₁⟩ => ?_
  have hπ : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.one_le_pi_div_two])
  have hn₀ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn₁)
  rw [sub_zero]
  exact (mul_le_of_le_one_left hn₀ hπ).trans_lt hn
end

/-!
# Erdős problem 1132, part (ii)

The proof for triangular arrays is by Anonymous, *Sharp pointwise bounds for
Lebesgue functions*, Theorem 1(ii), https://zenodo.org/records/22646508.
The archive erdos-1132-lean.zip is licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Its thirty modules needed
for the almost-everywhere theorem are collected below in dependency order.
The final section specializes the result to initial segments of a sequence and
identifies the two definitions of the Lebesgue function.
-/

-- Erdos1132.Shared.PoissonKernel
/- # The Poisson kernel and its mass

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal

namespace Erdos1132

def poissonKernel (h t : ℝ) : ℝ := h / (Real.pi * (t ^ 2 + h ^ 2))

theorem poissonKernel_pos {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 < poissonKernel h t := by
  unfold poissonKernel
  positivity

theorem poissonKernel_neg (h t : ℝ) : poissonKernel h (-t) = poissonKernel h t := by
  simp [poissonKernel]

theorem continuous_poissonKernel {h : ℝ} (hh : 0 < h) : Continuous (poissonKernel h) := by
  unfold poissonKernel
  have hc : Continuous (fun t : ℝ => Real.pi * (t ^ 2 + h ^ 2)) := by fun_prop
  have hne : ∀ t : ℝ, Real.pi * (t ^ 2 + h ^ 2) ≠ 0 := fun t => ne_of_gt (by positivity)
  exact continuous_const.div hc hne

theorem poissonKernel_eq_cauchyPDF {h : ℝ} (hh : 0 ≤ h) :
    poissonKernel h = ProbabilityTheory.cauchyPDFReal 0 ⟨h, hh⟩ := by
  ext t
  change h / (Real.pi * (t ^ 2 + h ^ 2)) =
    Real.pi⁻¹ * h * ((t - 0) ^ 2 + h ^ 2)⁻¹
  simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
  ring

theorem integrable_poissonKernel {h : ℝ} (hh : 0 ≤ h) : Integrable (poissonKernel h) := by
  rw [poissonKernel_eq_cauchyPDF hh]
  exact ProbabilityTheory.integrable_cauchyPDFReal _

theorem integral_poissonKernel {h : ℝ} (hh : 0 < h) : ∫ t, poissonKernel h t = 1 := by
  rw [poissonKernel_eq_cauchyPDF hh.le]
  apply ProbabilityTheory.integral_cauchyPDFReal_eq_one 0
  change (⟨h, hh.le⟩ : ℝ≥0) ≠ 0
  intro he
  have he' := congrArg (fun a : ℝ≥0 => (a : ℝ)) he
  exact hh.ne' he'

theorem hasDerivAt_poissonPrimitive {h : ℝ} (hh : 0 < h) (x t : ℝ) :
    HasDerivAt (fun y => Real.arctan ((y - x) / h) / Real.pi) (poissonKernel h (t - x)) t := by
  convert! (((((hasDerivAt_id t).sub_const x).div_const h).arctan).div_const Real.pi) using 1
  unfold poissonKernel
  field_simp
  dsimp only [id_eq]
  ring

theorem intervalIntegral_poissonKernel {h : ℝ} (hh : 0 < h) (x a b : ℝ) :
    (∫ t in a..b, poissonKernel h (t - x)) =
      (Real.arctan ((b - x) / h) - Real.arctan ((a - x) / h)) / Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_poissonPrimitive hh x t)
    (((continuous_poissonKernel hh).comp (continuous_id.sub continuous_const)).intervalIntegrable a b)]
  ring

theorem integral_poissonKernel_Icc {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Set.Icc a b, poissonKernel h t) =
      (Real.arctan (b / h) - Real.arctan (a / h)) / Real.pi := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simpa using intervalIntegral_poissonKernel hh 0 a b

theorem poissonKernel_centered_interval {h : ℝ} (hh : 0 < h) {K : ℝ} (hK : 0 ≤ K) :
    (∫ t in Set.Icc (-K * h) (K * h), poissonKernel h t) =
      2 / Real.pi * Real.arctan K := by
  rw [integral_poissonKernel_Icc hh (by nlinarith)]
  simp only [mul_div_cancel_right₀ _ hh.ne', Real.arctan_neg]
  ring

end Erdos1132

end

-- Erdos1132.Shared.Cayley
/- # Cayley coordinates and the Cauchy boundary integral

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Filter Complex Metric Set
open scoped Topology

namespace Erdos1132

def cayley (x h : ℝ) (w : ℂ) : ℂ := x + h * I * (1 + w) / (1 - w)

def inverseCayley (t : ℝ) : ℂ := ((t : ℂ) - I) / ((t : ℂ) + I)

theorem cayley_zero (x h : ℝ) : cayley x h 0 = (x : ℂ) + h * I := by
  simp [cayley]

theorem inverseCayley_denom_ne_zero (t : ℝ) : (t : ℂ) + I ≠ 0 := by
  intro he
  have := congrArg Complex.im he
  norm_num at this

theorem inverseCayley_ne_one (t : ℝ) : inverseCayley t ≠ 1 := by
  rw [inverseCayley, ne_eq, div_eq_one_iff_eq (inverseCayley_denom_ne_zero t)]
  intro he
  have := congrArg Complex.im he
  norm_num at this

theorem norm_inverseCayley (t : ℝ) : ‖inverseCayley t‖ = 1 := by
  rw [inverseCayley, norm_div]
  have hn : ‖(t : ℂ) - I‖ = ‖(t : ℂ) + I‖ := by
    convert! norm_conj ((t : ℂ) + I) using 1
    simp [sub_eq_add_neg]
  rw [hn, div_self (norm_ne_zero_iff.mpr (inverseCayley_denom_ne_zero t))]

theorem cayley_inverseCayley (x h t : ℝ) :
    cayley x h (inverseCayley t) = ((x + h * t : ℝ) : ℂ) := by
  unfold cayley inverseCayley
  push_cast
  field_simp [inverseCayley_denom_ne_zero t]
  ring

theorem cayley_im (x h : ℝ) {w : ℂ} :
    (cayley x h w).im = h * (1 - ‖w‖ ^ 2) / normSq (1 - w) := by
  simp [cayley, div_im, normSq_apply, Complex.sq_norm]
  ring

theorem cayley_im_pos (x : ℝ) {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (cayley x h w).im := by
  rw [cayley_im]
  have hn : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hw1 : 1 - w ≠ 0 := by
    intro he
    have : w = 1 := (sub_eq_zero.mp he).symm
    simp [this] at hw
  exact div_pos (mul_pos hh hn) (normSq_pos.mpr hw1)

theorem analyticAt_cayley (x h : ℝ) {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ (cayley x h) w := by
  unfold cayley
  fun_prop (disch := exact sub_ne_zero.mpr hw.symm)

theorem continuous_inverseCayley : Continuous inverseCayley := by
  unfold inverseCayley
  exact (continuous_ofReal.sub continuous_const).div
    (continuous_ofReal.add continuous_const) inverseCayley_denom_ne_zero

theorem cayley_radial_tendsto (x h t : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => cayley x h ((r n : ℂ) * inverseCayley t)) atTop
      (𝓝 ((x + h * t : ℝ) : ℂ)) := by
  have hc := (analyticAt_cayley x h (inverseCayley_ne_one t)).continuousAt
  have ht : Tendsto (fun n => (r n : ℂ) * inverseCayley t) atTop
      (𝓝 (inverseCayley t)) := by simpa using (continuous_ofReal.tendsto 1 |>.comp hr).mul_const (inverseCayley t)
  simpa only [cayley_inverseCayley, Function.comp_def] using hc.tendsto.comp ht

def cayleyAngle (t : ℝ) : ℝ := 2 * Real.arctan t + Real.pi

theorem hasDerivAt_cayleyAngle (t : ℝ) :
    HasDerivAt cayleyAngle (2 / (1 + t ^ 2)) t := by
  convert! ((Real.hasDerivAt_arctan t).const_mul 2).add_const Real.pi using 1
  simp [div_eq_mul_inv]

theorem injective_cayleyAngle : Function.Injective cayleyAngle := by
  intro x y h
  apply Real.arctan_injective
  dsimp [cayleyAngle] at h
  linarith

theorem range_cayleyAngle : range cayleyAngle = Ioo 0 (2 * Real.pi) := by
  ext θ
  constructor
  · rintro ⟨t, rfl⟩
    have ht := Real.arctan_mem_Ioo t
    dsimp [cayleyAngle]
    constructor <;> linarith [ht.1, ht.2]
  · intro hθ
    refine ⟨Real.tan ((θ - Real.pi) / 2), ?_⟩
    dsimp [cayleyAngle]
    rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
    ring

theorem circleMap_cayleyAngle (t : ℝ) :
    circleMap 0 1 (cayleyAngle t) = inverseCayley t := by
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hc (θ : ℝ) : circleMap 0 1 θ = ⟨Real.cos θ, Real.sin θ⟩ := by
    apply Complex.ext <;> simp [circleMap, Complex.exp_re, Complex.exp_im]
  rw [hc]
  apply Complex.ext <;> simp [cayleyAngle, inverseCayley,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_two_mul, Real.sin_two_mul,
    Real.cos_arctan, Real.sin_arctan]
  · field_simp
    rw [hs]
    ring
  · field_simp
    rw [hs]
    ring

theorem circleMap_cayleyAngle_radius (r t : ℝ) :
    circleMap 0 r (cayleyAngle t) = (r : ℂ) * inverseCayley t := by
  rw [← circleMap_cayleyAngle t]
  simp [circleMap]

/-- Stereographic parametrization expresses a circle mean as a Cauchy integral. -/
theorem circleAverage_eq_cauchy_integral (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage f 0 r = ∫ t, poissonKernel 1 t * f ((r : ℂ) * inverseCayley t) := by
  have hpos (t : ℝ) : 0 < 2 / (1 + t ^ 2) := by positivity
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hasDerivAt_cayleyAngle t).hasDerivWithinAt) injective_cayleyAngle.injOn
    (fun θ => f (circleMap 0 r θ))
  simp only [image_univ, range_cayleyAngle, Measure.restrict_univ, smul_eq_mul,
    abs_of_pos (hpos _)] at h
  rw [Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity),
    integral_Ioc_eq_integral_Ioo, h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [circleMap_cayleyAngle_radius]
  unfold poissonKernel
  field_simp
  ring

open InnerProductSpace in
/-- Boundary limits of a bounded harmonic function in stereographic coordinates. -/
theorem harmonic_boundary_cauchy {u : ℂ → ℝ} {M : ℝ}
    (hu : HarmonicOnNhd u (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M)
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Ico 0 1) (b : ℝ → ℝ)
    (hl : ∀ᵐ t, Tendsto (fun n => u ((r n : ℂ) * inverseCayley t)) atTop (𝓝 (b t))) :
    (∫ t, poissonKernel 1 t * b t) = u 0 := by
  have hm (n : ℕ) (t : ℝ) : (r n : ℂ) * inverseCayley t ∈ ball (0 : ℂ) 1 := by
    simp [mem_ball, dist_eq_norm, norm_inverseCayley,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr n).1, (hr n).2]
  have hcont (n : ℕ) : Continuous (fun t => u ((r n : ℂ) * inverseCayley t)) :=
    hu.contDiffOn.continuousOn.comp_continuous
      (continuous_const.mul continuous_inverseCayley) (hm n)
  have ht := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t => poissonKernel 1 t * u ((r n : ℂ) * inverseCayley t))
    (f := fun t => poissonKernel 1 t * b t)
    (fun t => poissonKernel 1 t * M)
    (fun n => ((continuous_poissonKernel (h := 1) (by norm_num)).mul (hcont n)).aestronglyMeasurable)
    ((integrable_poissonKernel (by norm_num : (0 : ℝ) ≤ 1)).mul_const M)
    (fun n => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos (by norm_num) t)]
      exact mul_le_mul_of_nonneg_left (hb _ (hm n t)) (poissonKernel_pos (by norm_num) t).le)
    (by filter_upwards [hl] with t ht; exact tendsto_const_nhds.mul ht)
  have hav (n : ℕ) : (∫ t, poissonKernel 1 t * u ((r n : ℂ) * inverseCayley t)) = u 0 := by
    rw [← circleAverage_eq_cauchy_integral]
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    apply hu.mono
    apply closedBall_subset_ball
    rw [abs_of_nonneg (hr n).1]
    exact (hr n).2
  have he : (fun n => ∫ t, poissonKernel 1 t * u ((r n : ℂ) * inverseCayley t)) =
      fun _ => u 0 := funext hav
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Erdos1132

end

-- Erdos1132.Interpolation
/- # Interpolation nodes, cardinal polynomials, and Lebesgue functions

Both manuscripts: §1, interpolation nodes and Lebesgue functions.
-/

noncomputable section

open scoped BigOperators
open Polynomial Finset

namespace Erdos1132

/-- A row of distinct interpolation nodes in `[-1, 1]`. -/
structure Nodes (n : ℕ) where
  point : Fin n → ℝ
  injective : Function.Injective point
  mem_interval : ∀ i, point i ∈ Set.Icc (-1) 1

namespace Nodes

variable {n : ℕ} (X : Nodes n)

def cardinal (i : Fin n) : ℝ[X] := Lagrange.basis univ X.point i

def lebesgue (x : ℝ) : ℝ := ∑ i, |(X.cardinal i).eval x|

def nodePolynomial : ℝ[X] := Lagrange.nodal univ X.point

def weight (i : Fin n) : ℝ := Lagrange.nodalWeight univ X.point i

def totalWeight : ℝ := ∑ i, |X.weight i|

def mass (i : Fin n) : ℝ := |X.weight i| / X.totalWeight

def signedMass (i : Fin n) : ℝ := X.weight i / X.totalWeight

theorem weight_ne_zero (i : Fin n) : X.weight i ≠ 0 :=
  Lagrange.nodalWeight_ne_zero X.injective.injOn (mem_univ i)

theorem weight_eq_derivative (i : Fin n) :
    X.weight i = ((X.nodePolynomial.derivative).eval (X.point i))⁻¹ :=
  Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)

theorem totalWeight_pos (hn : 0 < n) : 0 < X.totalWeight := by
  apply sum_pos'
  · intro i _
    exact abs_nonneg _
  · exact ⟨⟨0, hn⟩, mem_univ _, abs_pos.mpr (X.weight_ne_zero _)⟩

theorem mass_pos (hn : 0 < n) (i : Fin n) : 0 < X.mass i :=
  div_pos (abs_pos.mpr (X.weight_ne_zero i)) (X.totalWeight_pos hn)

theorem sum_mass (hn : 0 < n) : ∑ i, X.mass i = 1 := by
  simp only [mass, ← sum_div]
  change X.totalWeight / X.totalWeight = 1
  exact div_self (ne_of_gt (X.totalWeight_pos hn))

theorem abs_signedMass (hn : 0 < n) (i : Fin n) :
    |X.signedMass i| = X.mass i := by
  rw [signedMass, mass, abs_div, abs_of_pos (X.totalWeight_pos hn)]

theorem cardinal_at_node (i j : Fin n) :
    (X.cardinal i).eval (X.point j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [cardinal, Lagrange.eval_basis_self X.injective.injOn]
  · simp [cardinal, h, Lagrange.eval_basis_of_ne h]

theorem lebesgue_at_node (j : Fin n) : X.lebesgue (X.point j) = 1 := by
  simp only [lebesgue, X.cardinal_at_node, apply_ite abs, abs_one, abs_zero]
  simp

theorem lebesgue_nonneg (x : ℝ) : 0 ≤ X.lebesgue x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem continuous_lebesgue : Continuous X.lebesgue := by
  unfold lebesgue
  fun_prop

theorem measurable_lebesgue : Measurable X.lebesgue :=
  X.continuous_lebesgue.measurable

/-- The signed barycentric weights annihilate polynomials of degree below `n - 1`. -/
theorem weight_cancellation {p : ℝ[X]} (hp : p.degree < (n - 1 : ℕ)) :
    ∑ i, X.weight i * p.eval (X.point i) = 0 := by
  have hpn : p.degree < (n : ℕ) :=
    hp.trans_le (by exact_mod_cast Nat.sub_le n 1)
  have h := Lagrange.coeff_eq_sum X.injective.injOn (s := univ) (P := p)
    (by simpa using hpn)
  have hc : p.coeff (n - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hp
  simp only [card_univ, Fintype.card_fin, hc] at h
  apply Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i _
  simp [weight, Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_comm]

theorem signedMass_cancellation {p : ℝ[X]} (hp : p.degree < (n - 1 : ℕ)) :
    ∑ i, X.signedMass i * p.eval (X.point i) = 0 := by
  simp only [signedMass, div_mul_eq_mul_div, ← sum_div, X.weight_cancellation hp, zero_div]

theorem sum_signedMass (hn : 2 ≤ n) : ∑ i, X.signedMass i = 0 := by
  simpa using X.signedMass_cancellation (p := 1)
    (by simp only [degree_one]; exact_mod_cast (show 0 < n - 1 by omega))

theorem split_mass_nonneg (hn : 0 < n) (i : Fin n) :
    0 ≤ X.mass i + X.signedMass i ∧ 0 ≤ X.mass i - X.signedMass i := by
  have h := abs_le.mp (le_of_eq (X.abs_signedMass hn i))
  constructor <;> linarith

theorem sum_split_mass (hn : 2 ≤ n) :
    (∑ i, (X.mass i + X.signedMass i)) = 1 ∧
    (∑ i, (X.mass i - X.signedMass i)) = 1 := by
  simp [sum_add_distrib, sum_sub_distrib, X.sum_mass (by omega), X.sum_signedMass hn]

end Nodes

end Erdos1132

end

-- Erdos1132.Shared.Cauchy
/- # Positive and signed Cauchy transforms of the node weights

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Erdos1132

/-- A finite positive measure of total mass one. -/
structure AtomicProbability (n : ℕ) where
  point : Fin n → ℝ
  mass : Fin n → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  sum_mass : ∑ i, mass i = 1

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def cauchy (z : ℂ) : ℂ := ∑ i, (μ.mass i : ℂ) / (z - μ.point i)

def boundary (x : ℝ) : ℝ := ∑ i, μ.mass i / (x - μ.point i)

def gamma (h x : ℝ) : ℝ := ∑ i, μ.mass i * h / ((x - μ.point i) ^ 2 + h ^ 2)

theorem exists_mass_pos : ∃ i, 0 < μ.mass i := by
  by_contra! h
  have hs := sum_nonpos (s := univ) (fun i _ => h i)
  rw [μ.sum_mass] at hs
  norm_num at hs

theorem gamma_pos {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 < μ.gamma h x := by
  obtain ⟨i, hi⟩ := μ.exists_mass_pos
  refine sum_pos' (fun j _ => div_nonneg (mul_nonneg (μ.mass_nonneg j) hh.le)
    (by positivity)) ⟨i, mem_univ _, ?_⟩
  exact div_pos (mul_pos hi hh) (by positivity)

theorem cauchy_ofReal (x : ℝ) : μ.cauchy x = (μ.boundary x : ℂ) := by
  simp [cauchy, boundary]

theorem neg_im_cauchy (h x : ℝ) :
    -(μ.cauchy ((x : ℂ) + h * Complex.I)).im = μ.gamma h x := by
  simp only [cauchy, Complex.im_sum, ← sum_neg_distrib, gamma]
  apply sum_congr rfl
  intro i _
  simp [Complex.div_im, Complex.normSq_apply, pow_two]

theorem gamma_lower {h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc (-1) 1) (hs : ∀ i, μ.point i ∈ Set.Icc (-1) 1) :
    h / (4 + h ^ 2) ≤ μ.gamma h x := by
  calc
    h / (4 + h ^ 2) = ∑ i, μ.mass i * (h / (4 + h ^ 2)) := by
      rw [← sum_mul, μ.sum_mass, one_mul]
    _ ≤ μ.gamma h x := by
      apply sum_le_sum
      intro i _
      have hi := hs i
      have hsq : (x - μ.point i) ^ 2 ≤ 4 := by
        have h₁ : 0 ≤ 2 - (x - μ.point i) := by linarith [hx.2, hi.1]
        have h₂ : 0 ≤ 2 + (x - μ.point i) := by linarith [hx.1, hi.2]
        nlinarith [mul_nonneg h₁ h₂]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg (μ.mass_nonneg i) hh.le)
        (by positivity) (by linarith)

end AtomicProbability

namespace Nodes

variable {n : ℕ} (X : Nodes n)

def probability (hn : 0 < n) : AtomicProbability n where
  point := X.point
  mass := X.mass
  mass_nonneg i := (X.mass_pos hn i).le
  sum_mass := X.sum_mass hn

def plusProbability (hn : 2 ≤ n) : AtomicProbability n where
  point := X.point
  mass i := X.mass i + X.signedMass i
  mass_nonneg i := (X.split_mass_nonneg (by omega) i).1
  sum_mass := (X.sum_split_mass hn).1

def minusProbability (hn : 2 ≤ n) : AtomicProbability n where
  point := X.point
  mass i := X.mass i - X.signedMass i
  mass_nonneg i := (X.split_mass_nonneg (by omega) i).2
  sum_mass := (X.sum_split_mass hn).2

def signedCauchy (z : ℂ) : ℂ := ∑ i, (X.signedMass i : ℂ) / (z - X.point i)

def signedBoundary (x : ℝ) : ℝ := ∑ i, X.signedMass i / (x - X.point i)

def absoluteTransform (x : ℝ) : ℝ := ∑ i, X.mass i / |x - X.point i|

theorem cauchy_plus (hn : 2 ≤ n) (z : ℂ) :
    (X.plusProbability hn).cauchy z =
      (X.probability (by omega)).cauchy z + X.signedCauchy z := by
  simp [AtomicProbability.cauchy, plusProbability, probability, signedCauchy, add_div,
    sum_add_distrib]

theorem cauchy_minus (hn : 2 ≤ n) (z : ℂ) :
    (X.minusProbability hn).cauchy z =
      (X.probability (by omega)).cauchy z - X.signedCauchy z := by
  simp [AtomicProbability.cauchy, minusProbability, probability, signedCauchy,
    sub_div, sum_sub_distrib]

theorem nodePolynomial_ne_zero {x : ℝ} (hx : ∀ i, x ≠ X.point i) :
    X.nodePolynomial.eval x ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (fun i _ => hx i)

theorem signedBoundary_eq (hn : 0 < n) {x : ℝ} (hx : ∀ i, x ≠ X.point i) :
    X.signedBoundary x = 1 / (X.totalWeight * X.nodePolynomial.eval x) := by
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have h := Lagrange.eval_interpolate_not_at_node (1 : Fin n → ℝ)
    (s := univ) (v := X.point) (fun i _ => hx i)
  simp only [Lagrange.interpolate_one X.injective.injOn hs, Polynomial.eval_one,
    Pi.one_apply, mul_one] at h
  have hp := X.nodePolynomial_ne_zero hx
  have hw := ne_of_gt (X.totalWeight_pos hn)
  have hg : ∑ i, X.weight i / (x - X.point i) = (X.nodePolynomial.eval x)⁻¹ := by
    rw [← one_div, eq_div_iff hp]
    simpa [nodePolynomial, weight, div_eq_mul_inv, mul_comm] using h.symm
  simp only [signedBoundary, signedMass, div_right_comm (X.weight _) X.totalWeight,
    ← sum_div, hg]
  field_simp

theorem lebesgue_transform (hn : 0 < n) {x : ℝ} (hx : ∀ i, x ≠ X.point i) :
    X.lebesgue x = X.absoluteTransform x / |X.signedBoundary x| := by
  have hp := X.nodePolynomial_ne_zero hx
  have hw := ne_of_gt (X.totalWeight_pos hn)
  have hb : X.lebesgue x = |X.nodePolynomial.eval x| * X.totalWeight *
      X.absoluteTransform x := by
    simp only [lebesgue, absoluteTransform, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [cardinal, Lagrange.eval_basis_not_at_node (mem_univ _) (hx i)]
    simp only [abs_mul, abs_inv, mass, nodePolynomial, weight]
    field_simp
  rw [hb, X.signedBoundary_eq hn hx, abs_div, abs_one, abs_mul,
    abs_of_pos (X.totalWeight_pos hn)]
  field_simp

end Nodes

end Erdos1132

end

-- Erdos1132.Shared.IntervalHarmonic
/- # Harmonic measure of a boundary interval

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open Complex Filter InnerProductSpace
open scoped Topology

namespace Erdos1132

def intervalHarmonic (a b : ℝ) (z : ℂ) : ℝ := ((z - a) / (z - b)).arg / Real.pi

theorem interval_quotient_im (a b : ℝ) (z : ℂ) :
    ((z - a) / (z - b)).im = (a - b) * z.im / normSq (z - b) := by
  simp [div_im]
  ring

theorem interval_quotient_im_pos {a b : ℝ} (hab : a < b) {z : ℂ} (hz : z.im < 0) :
    0 < ((z - a) / (z - b)).im := by
  rw [interval_quotient_im]
  have hzb : z - (b : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hab) hz) (normSq_pos.mpr hzb)

theorem abs_intervalHarmonic_le_one (a b : ℝ) (z : ℂ) : |intervalHarmonic a b z| ≤ 1 := by
  rw [intervalHarmonic, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).mpr (abs_arg_le_pi _)

theorem harmonicAt_intervalHarmonic_comp {F : ℂ → ℂ} {z : ℂ} {a b : ℝ}
    (hab : a < b) (hF : AnalyticAt ℂ F z) (hi : (F z).im < 0) :
    HarmonicAt (fun w => intervalHarmonic a b (F w)) z := by
  have hn : F z - (b : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  have hq : AnalyticAt ℂ (fun w => (F w - a) / (F w - b)) z := by
    fun_prop (disch := exact hn)
  have hs : (F z - a) / (F z - b) ∈ slitPlane :=
    Or.inr (ne_of_gt (interval_quotient_im_pos hab hi))
  have hh := (hq.clog hs).harmonicAt_im
  convert! hh.const_smul (c := Real.pi⁻¹) using 1
  funext w
  simp [intervalHarmonic, Complex.log_im, div_eq_mul_inv, mul_comm]

theorem tendsto_intervalHarmonic_real {a b t : ℝ} (hab : a < b)
    (hta : t ≠ a) (htb : t ≠ b) {f : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 (t : ℂ))) (hi : ∀ n, (f n).im < 0) :
    Tendsto (fun n => intervalHarmonic a b (f n)) atTop
      (𝓝 (if a < t ∧ t < b then 1 else 0)) := by
  have hq := (hf.sub_const (a : ℂ)).div (hf.sub_const (b : ℂ))
    (by exact_mod_cast sub_ne_zero.mpr htb)
  have hq' : Tendsto (fun n => (f n - a) / (f n - b)) atTop
      (𝓝 (((t - a) / (t - b) : ℝ) : ℂ)) := by
    convert! hq using 1
    simp
  by_cases ht : a < t ∧ t < b
  · have hneg : (t - a) / (t - b) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr ht.1) (sub_neg.mpr ht.2)
    have hwithin : Tendsto (fun n => (f n - a) / (f n - b)) atTop
        (𝓝[{z : ℂ | 0 ≤ z.im}] (((t - a) / (t - b) : ℝ) : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hq', .of_forall fun n => (interval_quotient_im_pos hab (hi n)).le⟩
    have harg := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hneg rfl).comp hwithin
    simpa [intervalHarmonic, ht, Real.pi_ne_zero] using harg.div_const Real.pi
  · have hpos : 0 < (t - a) / (t - b) := by
      by_cases h : t < a
      · exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hab))
      · have h₁ : a < t := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hta)
        have h₂ : b < t := lt_of_le_of_ne (not_lt.mp (fun h' => ht ⟨h₁, h'⟩)) (Ne.symm htb)
        exact div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    have harg := (continuousAt_arg (Or.inl hpos)).tendsto.comp hq'
    simpa only [intervalHarmonic, if_neg ht, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      arg_ofReal_of_nonneg hpos.le, zero_div, Function.comp_def] using harg.div_const Real.pi

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem cauchy_im_neg {z : ℂ} (hz : 0 < z.im) : (μ.cauchy z).im < 0 := by
  have h := μ.neg_im_cauchy z.im z.re
  rw [Complex.re_add_im] at h
  linarith [μ.gamma_pos hz z.re]

theorem analyticAt_cauchy {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
    AnalyticAt ℂ μ.cauchy z := by
  unfold cauchy
  fun_prop (disch := exact sub_ne_zero.mpr (hz _))

theorem analyticAt_cauchy_upper {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ μ.cauchy z := by
  apply μ.analyticAt_cauchy
  intro i hi
  simp [hi] at hz

end AtomicProbability

end Erdos1132

end

-- Erdos1132.Shared.CauchyRational
/- # Rational formulas and boundary limits for Cauchy transforms

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators
open Polynomial Finset Complex Set

namespace Erdos1132.AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def denominator : ℂ[X] := Lagrange.nodal univ (fun i => (μ.point i : ℂ))

def numerator : ℂ[X] :=
  ∑ i, C (μ.mass i : ℂ) * Lagrange.nodal (univ.erase i) (fun j => (μ.point j : ℂ))

theorem denominator_eval_ne_zero {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
    μ.denominator.eval z ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (fun i _ => hz i)

theorem numerator_eval {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
    μ.numerator.eval z = μ.denominator.eval z * μ.cauchy z := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, cauchy, mul_sum]
  apply sum_congr rfl
  intro i _
  have h := congrArg (Polynomial.eval z)
    (Lagrange.nodal_eq_mul_nodal_erase (v := fun j => (μ.point j : ℂ)) (mem_univ i))
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  have hzi := sub_ne_zero.mpr (hz i)
  apply (mul_right_cancel₀ hzi)
  rw [mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hzi]
  dsimp [denominator]
  linear_combination -(μ.mass i : ℂ) * h

theorem finite_boundary_fiber (v : ℝ) : {t : ℝ | μ.boundary t = v}.Finite := by
  let q : ℂ[X] := C (v : ℂ) * μ.denominator - μ.numerator
  have heval {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
      q.eval z = μ.denominator.eval z * ((v : ℂ) - μ.cauchy z) := by
    simp only [q, eval_sub, eval_mul, eval_C, μ.numerator_eval hz]
    ring
  have hI (i : Fin n) : I ≠ (μ.point i : ℂ) := by
    intro hi
    have := congrArg Complex.im hi
    norm_num at this
  have hq : q ≠ 0 := by
    intro hq
    have h := heval hI
    rw [hq, eval_zero] at h
    have hc : (v : ℂ) = μ.cauchy I := sub_eq_zero.mp
      ((mul_eq_zero.mp h.symm).resolve_left (μ.denominator_eval_ne_zero hI))
    have hi := μ.cauchy_im_neg (z := I) (by simp)
    rw [← hc] at hi
    simp at hi
  have hf : {t : ℝ | q.IsRoot (t : ℂ)}.Finite :=
    Set.Finite.preimage Complex.ofReal_injective.injOn (Polynomial.finite_setOfPred_isRoot hq)
  apply ((Set.finite_range μ.point).union hf).subset
  intro t ht
  by_cases hnode : t ∈ range μ.point
  · exact Or.inl hnode
  · right
    have htn (i : Fin n) : (t : ℂ) ≠ (μ.point i : ℂ) := by
      intro hi
      exact hnode ⟨i, (Complex.ofReal_injective hi).symm⟩
    change q.eval (t : ℂ) = 0
    rw [heval htn, μ.cauchy_ofReal t, ht, sub_self, mul_zero]

theorem ae_regular_boundary_comp (a b : ℝ) {g : ℝ → ℝ} (hg : Function.Injective g) :
    ∀ᵐ t, (∀ i, g t ≠ μ.point i) ∧ μ.boundary (g t) ≠ a ∧ μ.boundary (g t) ≠ b := by
  have hfinite : (range μ.point ∪ {t | μ.boundary t = a} ∪ {t | μ.boundary t = b}).Finite :=
    ((Set.finite_range μ.point).union (μ.finite_boundary_fiber a)).union (μ.finite_boundary_fiber b)
  have hnull := (Set.Finite.preimage hg.injOn hfinite).measure_zero (μ := MeasureTheory.volume)
  have hae : ∀ᵐ t, t ∉ g ⁻¹' (range μ.point ∪ {t | μ.boundary t = a} ∪ {t | μ.boundary t = b}) := by
    apply MeasureTheory.ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with t ht
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
  exact ⟨fun i hi => ht.1.1 ⟨i, hi.symm⟩, ht.1.2, ht.2⟩

end Erdos1132.AtomicProbability

end

-- Erdos1132.Shared.BoundaryMeasure
/- # The boundary harmonic-measure identity

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace Metric Set Complex
open scoped Topology

namespace Erdos1132

def radialRadius (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 1)

theorem radialRadius_mem (j : ℕ) : radialRadius j ∈ Ico 0 1 := by
  have hp : 0 < (j : ℝ) + 1 := by positivity
  have hd : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one hp).mpr
    (by linarith [Nat.cast_nonneg j (α := ℝ)])
  have hd' : 0 < 1 / ((j : ℝ) + 1) := by positivity
  dsimp [radialRadius]
  constructor <;> linarith

theorem tendsto_radialRadius : Tendsto radialRadius atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  convert! hc.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
  norm_num

theorem poisson_integral_affine {h : ℝ} (hh : 0 < h) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y, poissonKernel h (y - x) * f y) =
      ∫ t, poissonKernel 1 t * f (x + h * t) := by
  have hi : Function.Injective (fun t : ℝ => x + h * t) := by
    intro s t hst
    exact (mul_left_cancel₀ hh.ne') (add_left_cancel hst)
  have hs : Function.Surjective (fun t : ℝ => x + h * t) := by
    intro y
    refine ⟨(y - x) / h, ?_⟩
    field_simp
    ring
  have hd (t : ℝ) : HasDerivAt (fun t => x + h * t) h t := by
    convert! ((hasDerivAt_id t).const_mul h).const_add x using 1
    simp
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hi.injOn
    (fun y => poissonKernel h (y - x) * f y)
  simp only [image_univ, hs.range_eq, Measure.restrict_univ, abs_of_pos hh,
    smul_eq_mul] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with t
  unfold poissonKernel
  field_simp
  ring

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem boundary_measure_stereographic {a b h : ℝ} (hab : a < b) (hh : 0 < h) (x : ℝ) :
    (∫ t, poissonKernel 1 t *
      (if a < μ.boundary (x + h * t) ∧ μ.boundary (x + h * t) < b then 1 else 0)) =
      intervalHarmonic a b (μ.cauchy ((x : ℂ) + h * I)) := by
  let u : ℂ → ℝ := fun w => intervalHarmonic a b (μ.cauchy (cayley x h w))
  have hu : HarmonicOnNhd u (ball 0 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hc : 0 < (cayley x h w).im := cayley_im_pos x hh hwn
    have hw1 : w ≠ 1 := by intro he; simp [he] at hwn
    exact harmonicAt_intervalHarmonic_comp hab
      ((μ.analyticAt_cauchy_upper hc).comp (f := cayley x h) (analyticAt_cayley x h hw1))
      (μ.cauchy_im_neg hc)
  let r := radialRadius
  have hr := radialRadius_mem
  have hrt := tendsto_radialRadius
  have hinj : Function.Injective (fun t : ℝ => x + h * t) := by
    intro s t hst
    exact (mul_left_cancel₀ hh.ne') (add_left_cancel hst)
  have hl : ∀ᵐ t, Tendsto (fun j => u ((r j : ℂ) * inverseCayley t)) atTop
      (𝓝 (if a < μ.boundary (x + h * t) ∧ μ.boundary (x + h * t) < b then 1 else 0)) := by
    filter_upwards [μ.ae_regular_boundary_comp a b hinj] with t ht
    have hc := (μ.analyticAt_cauchy (z := ((x + h * t : ℝ) : ℂ))
      (fun i hi => ht.1 i (Complex.ofReal_injective hi))).continuousAt
    have hlim := hc.tendsto.comp (cayley_radial_tendsto x h t hrt)
    rw [μ.cauchy_ofReal] at hlim
    apply tendsto_intervalHarmonic_real hab ht.2.1 ht.2.2 hlim
    intro j
    apply μ.cauchy_im_neg
    apply cayley_im_pos x hh
    simpa [norm_inverseCayley, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hr j).1] using (hr j).2
  have he := harmonic_boundary_cauchy hu (fun w _ => abs_intervalHarmonic_le_one a b _)
    r hr _ hl
  simpa only [u, cayley_zero] using he

/-- Boundary harmonic measure for a finite positive Cauchy transform. -/
theorem boundary_harmonic_measure {a b h : ℝ} (hab : a < b) (hh : 0 < h) (x : ℝ) :
    (∫ y, poissonKernel h (x - y) *
      (if a < μ.boundary y ∧ μ.boundary y < b then 1 else 0)) =
      intervalHarmonic a b (μ.cauchy ((x : ℂ) + h * I)) := by
  rw [← μ.boundary_measure_stereographic hab hh x,
    ← poisson_integral_affine hh x (fun y => if a < μ.boundary y ∧ μ.boundary y < b then 1 else 0)]
  apply integral_congr_ae
  filter_upwards with y
  rw [show x - y = -(y - x) by ring, poissonKernel_neg]

end AtomicProbability

end Erdos1132

end

-- Erdos1132.Shared.PoissonSemigroup
/- # The convolution identity for Poisson kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Filter Complex InnerProductSpace Metric

namespace Erdos1132.AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem norm_cauchy_le {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : h ≤ z.im) :
    ‖μ.cauchy z‖ ≤ 1 / h := by
  have hd (i : Fin n) : h ≤ ‖z - (μ.point i : ℂ)‖ := by
    calc
      h ≤ z.im := hz
      _ ≤ |(z - (μ.point i : ℂ)).im| := by simpa using le_abs_self z.im
      _ ≤ ‖z - (μ.point i : ℂ)‖ := Complex.abs_im_le_norm _
  unfold cauchy
  calc
    _ ≤ ∑ i, ‖(μ.mass i : ℂ) / (z - μ.point i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, μ.mass i / h := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.mass_nonneg i)]
      exact div_le_div_of_nonneg_left (μ.mass_nonneg i) hh (hd i)
    _ = 1 / h := by rw [← Finset.sum_div, μ.sum_mass]

theorem gamma_semigroup_add {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x : ℝ) :
    μ.gamma (h + s) x = ∫ y, poissonKernel s (x - y) * μ.gamma h y := by
  let u : ℂ → ℝ := fun w => -(μ.cauchy (cayley x s w + h * I)).im
  have hu : HarmonicOnNhd u (ball 0 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hc := cayley_im_pos x hs hwn
    have hcz : 0 < (cayley x s w + h * I).im := by simpa using add_pos hc hh
    have hw1 : w ≠ 1 := by intro he; simp [he] at hwn
    have hca : AnalyticAt ℂ (fun w => cayley x s w + h * I) w := by
      have ha := analyticAt_cayley x s hw1
      fun_prop
    exact ((μ.analyticAt_cauchy_upper hcz).comp
      (f := fun w => cayley x s w + h * I) hca).harmonicAt_im.neg
  have hb : ∀ w ∈ ball (0 : ℂ) 1, |u w| ≤ 1 / h := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hc := cayley_im_pos x hs hwn
    change |-(μ.cauchy (cayley x s w + h * I)).im| ≤ 1 / h
    rw [abs_neg]
    apply (Complex.abs_im_le_norm _).trans
    apply μ.norm_cauchy_le hh
    simpa using (le_add_of_nonneg_left hc.le : h ≤ (cayley x s w).im + h)
  have hl : ∀ᵐ t, Tendsto (fun j => u ((radialRadius j : ℂ) * inverseCayley t)) atTop
      (𝓝 (μ.gamma h (x + s * t))) := by
    apply ae_of_all
    intro t
    have hz : 0 < (((x + s * t : ℝ) : ℂ) + h * I).im := by simpa using hh
    have ht := (cayley_radial_tendsto x s t tendsto_radialRadius).add_const ((h : ℂ) * I)
    have hc := ((μ.analyticAt_cauchy_upper hz).continuousAt.tendsto.comp ht)
    have hi := (Complex.continuous_im.tendsto _ |>.comp hc).neg
    simpa only [u, Function.comp_def, μ.neg_im_cauchy] using hi
  have he' := harmonic_boundary_cauchy hu hb radialRadius radialRadius_mem
    (fun t => μ.gamma h (x + s * t)) hl
  have hu0 : u 0 = μ.gamma (h + s) x := by
    change -(μ.cauchy (cayley x s 0 + (h : ℂ) * I)).im = μ.gamma (h + s) x
    rw [cayley_zero, show (x : ℂ) + s * I + h * I = (x : ℂ) + (h + s) * I by ring]
    simpa only [Complex.ofReal_add] using μ.neg_im_cauchy (h + s) x
  rw [hu0, ← poisson_integral_affine hs x (μ.gamma h)] at he'
  rw [← he']
  apply integral_congr_ae
  filter_upwards with y
  rw [show x - y = -(y - x) by ring, poissonKernel_neg]

theorem gamma_semigroup {h s : ℝ} (hh : 0 < h) (hs : h < s) (x : ℝ) :
    μ.gamma s x = ∫ y, poissonKernel (s - h) (x - y) * μ.gamma h y := by
  simpa only [show h + (s - h) = s by ring] using μ.gamma_semigroup_add hh (sub_pos.mpr hs) x

end Erdos1132.AtomicProbability

end

-- Erdos1132.Shared.TruncatedPotential
/- # Harmonic representation of a truncated potential

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Complex
open scoped BigOperators

namespace Erdos1132

theorem inverse_quadratic_integral_bound {η d : ℝ} (hη : 0 ≤ η) (hd : d ≠ 0) :
    (∫ s in η..1, 1 / (d ^ 2 + s ^ 2)) ≤ Real.pi / (2 * |d|) := by
  have hd' : 0 < |d| := abs_pos.mpr hd
  have he : (fun s : ℝ => 1 / (d ^ 2 + s ^ 2)) =
      fun s => (Real.pi / |d|) * poissonKernel |d| s := by
    funext s
    unfold poissonKernel
    rw [sq_abs]
    field_simp
    ring
  rw [he, intervalIntegral.integral_const_mul]
  have hi := intervalIntegral_poissonKernel hd' 0 η 1
  simp only [sub_zero] at hi
  rw [hi]
  have h0 : 0 ≤ Real.arctan (η / |d|) := Real.arctan_nonneg.mpr (div_nonneg hη hd'.le)
  have h1 := Real.arctan_lt_pi_div_two (1 / |d|)
  field_simp
  nlinarith [Real.pi_pos]

theorem quadratic_local_comparison {η s x y v : ℝ} (hη : 0 < η) (hs : η ≤ s) :
    1 / ((x - v) ^ 2 + s ^ 2) ≤
      (1 + |x - y| / η) ^ 2 / ((y - v) ^ 2 + s ^ 2) := by
  let z : ℂ := (x - v : ℝ) + s * I
  let w : ℂ := (y - v : ℝ) + s * I
  have hn : η ≤ ‖z‖ := by
    apply hs.trans
    simpa [z, abs_of_nonneg (hη.le.trans hs)] using Complex.abs_im_le_norm z
  have hw : ‖w‖ ≤ ‖z‖ + |x - y| := by
    have he : w = z + ((y - x : ℝ) : ℂ) := by dsimp [w, z]; push_cast; ring
    rw [he]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using norm_add_le z ((y - x : ℝ) : ℂ)
  have hd : |x - y| ≤ (|x - y| / η) * ‖z‖ := by
    calc
      _ = (|x - y| / η) * η := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have hw' : ‖w‖ ≤ (1 + |x - y| / η) * ‖z‖ := by nlinarith
  have hsq : ‖w‖ ^ 2 ≤ (1 + |x - y| / η) ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg z, sq_nonneg ((1 + |x - y| / η) * ‖z‖ - ‖w‖)]
  have hposx : 0 < (x - v) ^ 2 + s ^ 2 := by nlinarith
  have hposy : 0 < (y - v) ^ 2 + s ^ 2 := by nlinarith
  apply (div_le_div_iff₀ hposx hposy).mpr
  simp only [Complex.sq_norm] at hsq
  simpa [z, w, normSq_apply, ← pow_two] using hsq

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def truncatedPotential (η x : ℝ) : ℝ := (2 / Real.pi) * ∫ s in η..1, μ.gamma s x / s

theorem gamma_div {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    μ.gamma s x / s = ∑ i, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2) := by
  unfold gamma
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem continuousOn_gamma_div {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ContinuousOn (fun s => μ.gamma s x / s) (Ici η) := by
  have hc : ContinuousOn (fun s => ∑ i, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2)) (Ici η) := by
    apply continuousOn_finsetSum
    intro i _
    have hc' : ContinuousOn (fun s : ℝ => (x - μ.point i) ^ 2 + s ^ 2) (Ici η) := by fun_prop
    have hne : ∀ s ∈ Ici η, (x - μ.point i) ^ 2 + s ^ 2 ≠ 0 := fun s hs => ne_of_gt (by
      have : η ≤ s := hs
      nlinarith [sq_nonneg (x - μ.point i)])
    exact continuousOn_const.div hc' hne
  apply hc.congr
  intro s hs
  exact μ.gamma_div (ne_of_gt (lt_of_lt_of_le hη hs)) x

theorem intervalIntegrable_gamma_div {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x : ℝ) :
    IntervalIntegrable (fun s => μ.gamma s x / s) volume η 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hη1]
  exact (μ.continuousOn_gamma_div hη x).mono Icc_subset_Ici_self

theorem truncatedPotential_nonneg {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x : ℝ) :
    0 ≤ μ.truncatedPotential η x := by
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg hη1
  intro s hs
  exact div_nonneg (μ.gamma_pos (lt_of_lt_of_le hη hs.1) x).le (hη.le.trans hs.1)

theorem truncatedPotential_local {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x y : ℝ) :
    μ.truncatedPotential η x ≤ (1 + |x - y| / η) ^ 2 * μ.truncatedPotential η y := by
  unfold truncatedPotential
  rw [mul_left_comm ((1 + |x - y| / η) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hη1 (μ.intervalIntegrable_gamma_div hη hη1 x)
    ((μ.intervalIntegrable_gamma_div hη hη1 y).const_mul _)
  intro s hs
  rw [μ.gamma_div (ne_of_gt (hη.trans_le hs.1)), μ.gamma_div (ne_of_gt (hη.trans_le hs.1)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb := mul_le_mul_of_nonneg_left (quadratic_local_comparison (x := x) (y := y)
    (v := μ.point i) hη hs.1) (μ.mass_nonneg i)
  convert! hb using 1 <;> ring

theorem truncatedPotential_le_absolute {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {x : ℝ} (hx : ∀ i, x ≠ μ.point i) :
    μ.truncatedPotential η x ≤ ∑ i, μ.mass i / |x - μ.point i| := by
  have hi (i : Fin n) : IntervalIntegrable
      (fun s => μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2)) volume η 1 := by
    apply Continuous.intervalIntegrable
    have hc' : Continuous (fun s : ℝ => (x - μ.point i) ^ 2 + s ^ 2) := by fun_prop
    have hne : ∀ s : ℝ, (x - μ.point i) ^ 2 + s ^ 2 ≠ 0 := fun s => ne_of_gt (by
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx i))
      nlinarith [sq_nonneg s])
    exact continuous_const.div hc' hne
  have he : (∫ s in η..1, μ.gamma s x / s) =
      ∑ i, ∫ s in η..1, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2) := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hη1] at hs
    exact μ.gamma_div (ne_of_gt (hη.trans_le hs.1)) x
  rw [truncatedPotential, he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he' : (∫ s in η..1, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2)) =
      μ.mass i * ∫ s in η..1, 1 / ((x - μ.point i) ^ 2 + s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [he']
  have hb := mul_le_mul_of_nonneg_left
    (inverse_quadratic_integral_bound hη.le (sub_ne_zero.mpr (hx i))) (μ.mass_nonneg i)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / Real.pi by positivity)
  convert! hb' using 1
  field_simp

end AtomicProbability
end Erdos1132

end

-- Erdos1132.Shared.LogKernel
/- # The logarithmic average of Poisson kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos1132

def logKernel (h η t : ℝ) : ℝ := (∫ s in Icc η 1, poissonKernel (s - h) t / s) / (-Real.log η)

theorem measurable_poissonKernel : Measurable (fun p : ℝ × ℝ => poissonKernel p.1 p.2) := by
  unfold poissonKernel
  fun_prop

theorem poissonKernel_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    poissonKernel h t ≤ 1 / (Real.pi * h) := by
  unfold poissonKernel
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [Real.pi_pos, sq_nonneg t]

theorem integrableOn_inverse {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun s : ℝ => 1 / s) (Icc η 1) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div continuousOn_id (fun s hs => ne_of_gt (hη.trans_le hs.1))

theorem integral_inverse_Icc {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (∫ s in Icc η 1, 1 / s) = -Real.log η := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη1,
    integral_one_div_of_pos hη zero_lt_one]
  simp

theorem integrable_poisson_mixture {h η : ℝ} (hη : 0 < η) (hhη : h < η) :
    Integrable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) p.2 / p.1)
      ((volume.restrict (Icc η 1)).prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) p.2 / p.1) := by
    unfold poissonKernel
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (integrable_poissonKernel (sub_pos.mpr (hhη.trans_le hs.1)).le).div_const s
  · apply (integrableOn_inverse hη).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsh : 0 < s - h := sub_pos.mpr (hhη.trans_le hs.1)
    have hs0 : 0 < s := hη.trans_le hs.1
    simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (poissonKernel_pos hsh _).le hs0.le),
      integral_div, integral_poissonKernel hsh]

theorem integrable_logKernel {h η : ℝ} (hη : 0 < η) (hhη : h < η) :
    Integrable (logKernel h η) :=
  (integrable_poisson_mixture hη hhη).integral_prod_right.div_const _

theorem logKernel_nonneg {h η : ℝ} (hη : 0 < η) (hhη : h < η) (hη1 : η < 1) (t : ℝ) :
    0 ≤ logKernel h η t := by
  apply div_nonneg _ (neg_nonneg.mpr (Real.log_nonpos hη.le hη1.le))
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact div_nonneg (poissonKernel_pos (sub_pos.mpr (hhη.trans_le hs.1)) t).le (hη.le.trans hs.1)

theorem logKernel_neg (h η t : ℝ) : logKernel h η (-t) = logKernel h η t := by
  simp only [logKernel, poissonKernel_neg]

theorem integral_logKernel {h η : ℝ} (hη : 0 < η) (hhη : h < η) (hη1 : η < 1) :
    (∫ t, logKernel h η t) = 1 := by
  simp only [logKernel]
  rw [integral_div,
    ← integral_integral_swap (integrable_poisson_mixture hη hhη)]
  have he : (∫ s in Icc η 1, ∫ t, poissonKernel (s - h) t / s) = -Real.log η := by
    rw [← integral_inverse_Icc hη hη1.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [integral_div, integral_poissonKernel (sub_pos.mpr (hhη.trans_le hs.1))]
  rw [he, div_self (ne_of_gt (neg_pos.mpr (Real.log_neg hη hη1)))]

theorem poisson_mixture_bound {h η s : ℝ} (hη : 0 < η) (hhη : h < η) (hs : η ≤ s) (t : ℝ) :
    poissonKernel (s - h) t / s ≤ 1 / (Real.pi * (η - h) * η) := by
  have hs0 := hη.trans_le hs
  have hsh := sub_pos.mpr (hhη.trans_le hs)
  calc
    _ ≤ (1 / (Real.pi * (s - h))) / s :=
      div_le_div_of_nonneg_right (poissonKernel_le hsh t) hs0.le
    _ = 1 / (Real.pi * (s - h) * s) := by rw [div_div]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      · exact hs
      · exact hη.le
      · positivity)

theorem continuous_logKernel {h η : ℝ} (hη : 0 < η) (hhη : h < η) :
    Continuous (logKernel h η) := by
  apply Continuous.div_const
  apply continuous_of_dominated (bound := fun _ => 1 / (Real.pi * (η - h) * η))
  · intro t
    have hm : Measurable (fun s => poissonKernel (s - h) t / s) := by
      unfold poissonKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (poissonKernel_pos (sub_pos.mpr (hhη.trans_le hs.1)) t).le (hη.le.trans hs.1))]
    exact poisson_mixture_bound hη hhη hs.1 t
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (continuous_poissonKernel (sub_pos.mpr (hhη.trans_le hs.1))).div_const s

end Erdos1132

end

-- Erdos1132.Shared.KernelOperator
/- # Integral operators for nonnegative convolution kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132

theorem integrable_poisson_mixture_translate {h η : ℝ} (hη : 0 < η) (hhη : h < η) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) (x - p.2) / p.1)
      ((volume.restrict (Icc η 1)).prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) (x - p.2) / p.1) := by
    unfold poissonKernel
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((integrable_poissonKernel (sub_pos.mpr (hhη.trans_le hs.1)).le).comp_sub_left x).div_const s
  · apply (integrableOn_inverse hη).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsh : 0 < s - h := sub_pos.mpr (hhη.trans_le hs.1)
    have hs0 : 0 < s := hη.trans_le hs.1
    simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (poissonKernel_pos hsh _).le hs0.le),
      integral_div, integral_sub_left_eq_self, integral_poissonKernel hsh]

theorem logKernel_operator {h η : ℝ} (hη : 0 < η) (hhη : h < η) (x : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    (∫ y, logKernel h η (x - y) * f y) =
      (∫ s in Icc η 1, (∫ y, poissonKernel (s - h) (x - y) * f y) / s) / (-Real.log η) := by
  have hbase := integrable_poisson_mixture_translate hη hhη x
  have hint : Integrable (fun p : ℝ × ℝ =>
      poissonKernel (p.1 - h) (x - p.2) / p.1 * f p.2)
      ((volume.restrict (Icc η 1)).prod volume) := by
    apply (hbase.norm.const_mul M).mono'
    · exact (hbase.aestronglyMeasurable.mul (hf.comp measurable_snd).aestronglyMeasurable)
    · apply ae_of_all
      intro p
      rw [norm_mul]
      calc
        _ ≤ ‖poissonKernel (p.1 - h) (x - p.2) / p.1‖ * M :=
          mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
        _ = _ := mul_comm _ _
  have he (y : ℝ) : logKernel h η (x - y) * f y =
      (∫ s in Icc η 1, poissonKernel (s - h) (x - y) / s * f y) / (-Real.log η) := by
    rw [integral_mul_const, logKernel]
    ring
  simp_rw [he]
  rw [integral_div, ← integral_integral_swap hint]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  ring

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem continuous_gamma {h : ℝ} (hh : 0 < h) : Continuous (μ.gamma h) := by
  unfold gamma
  apply continuous_finsetSum
  intro i _
  have hc' : Continuous (fun x : ℝ => (x - μ.point i) ^ 2 + h ^ 2) := by fun_prop
  have hne : ∀ x : ℝ, (x - μ.point i) ^ 2 + h ^ 2 ≠ 0 := fun x => ne_of_gt (by positivity)
  exact continuous_const.div hc' hne

theorem gamma_le_one_div {h : ℝ} (hh : 0 < h) (x : ℝ) : μ.gamma h x ≤ 1 / h := by
  rw [← μ.neg_im_cauchy h x]
  calc
    _ ≤ |(μ.cauchy ((x : ℂ) + h * I)).im| := neg_le_abs _
    _ ≤ ‖μ.cauchy ((x : ℂ) + h * I)‖ := abs_im_le_norm _
    _ ≤ 1 / h := μ.norm_cauchy_le hh (by simp)

theorem truncatedPotential_operator {h η : ℝ} (hh : 0 < h) (hhη : h < η) (hη1 : η < 1) (x : ℝ) :
    μ.truncatedPotential η x =
      (2 / Real.pi) * (-Real.log η) * ∫ y, logKernel h η (x - y) * μ.gamma h y := by
  have hη : 0 < η := hh.trans hhη
  have hm := logKernel_operator hη hhη x (μ.continuous_gamma hh).measurable
    (fun y => by rw [abs_of_pos (μ.gamma_pos hh y)]; exact μ.gamma_le_one_div hh y)
  rw [hm]
  have he : (∫ s in Icc η 1, (∫ y, poissonKernel (s - h) (x - y) * μ.gamma h y) / s) =
      ∫ s in η..1, μ.gamma s x / s := by
    rw [intervalIntegral.integral_of_le hη1.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← μ.gamma_semigroup hh (hhη.trans_le hs.1)]
  rw [he, truncatedPotential]
  have hl : Real.log η ≠ 0 := (Real.log_neg hη hη1).ne
  field_simp

end AtomicProbability
end Erdos1132

end

-- Erdos1132.Shared.Chebyshev
/- # Chebyshev approximation to the Cauchy kernel

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

namespace Erdos1132

open Polynomial.Chebyshev

theorem chebyshev_norm_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    ‖(T ℂ k).eval (t : ℂ)‖ ≤ 1 := by
  rw [← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs,
    ← Real.cos_arccos ht.1 ht.2, T_real_cos]
  exact Real.abs_cos_le_one _

private theorem sinh_abs (x : ℝ) : Real.sinh |x| = |Real.sinh x| := by
  by_cases hx : 0 ≤ x
  · simp [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [abs_of_nonpos hx', Real.sinh_neg,
      abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx')]

theorem norm_cos_sq (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.cos_eq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.cos_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.cosh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sinh_ofReal_re, Complex.sin_ofReal_im,
    Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.mul_im, mul_zero, zero_mul, add_zero, sub_zero, zero_sub,
    mul_one]
  have h := congrArg (fun a : ℝ => a * Real.sinh z.im ^ 2)
    (Real.sin_sq_add_cos_sq z.re)
  nlinarith [Real.cosh_sq z.im]

theorem sinh_abs_im_le_norm_cos (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.cos z‖ := by
  rw [sinh_abs]
  have h := norm_cos_sq z
  nlinarith [sq_abs (Real.sinh z.im), abs_nonneg (Real.sinh z.im),
    norm_nonneg (Complex.cos z), sq_nonneg (Real.cos z.re)]

theorem abs_im_cos_le_sinh_abs (z : ℂ) :
    |(Complex.cos z).im| ≤ Real.sinh |z.im| := by
  rw [Complex.cos_eq]
  simp only [Complex.sub_im, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.cosh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sinh_ofReal_re, Complex.sin_ofReal_im,
    Complex.sinh_ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, sub_zero, zero_sub, mul_one,
    abs_neg, abs_mul]
  rw [sinh_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

theorem half_le_arsinh {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) : h / 2 ≤ Real.arsinh h := by
  have hp : 0 < 1 + h := by linarith
  have hs : 1 ≤ Real.sqrt (1 + h ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg h]
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hfrac : h / 2 ≤ 1 - (1 + h)⁻¹ := by
    rw [show 1 - (1 + h)⁻¹ = h / (1 + h) by field_simp; ring]
    apply (le_div_iff₀ hp).mpr
    nlinarith
  exact hfrac.trans (hl.trans (Real.log_le_log hp (by linarith)))

/-- Exponential growth off the interval, in the form used for Cauchy cancellation. -/
theorem chebyshev_norm_lower (k : ℕ) {z : ℂ} {h : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hz : h ≤ |z.im|) :
    Real.sinh ((k : ℝ) * h / 2) ≤ ‖(T ℂ k).eval z‖ := by
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
  have hθ : h / 2 ≤ |θ.im| := by
    apply (half_le_arsinh hh hh1).trans
    rw [← Real.arsinh_sinh |θ.im|]
    exact Real.arsinh_le_arsinh.mpr (hz.trans (abs_im_cos_le_sinh_abs θ))
  rw [T_complex_cos]
  apply le_trans _ (sinh_abs_im_le_norm_cos ((k : ℤ) * θ))
  apply Real.sinh_le_sinh.mpr
  simp only [Int.cast_natCast, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  nlinarith

end Erdos1132

end

-- Erdos1132.Shared.Cancellation
/- # Chebyshev approximation and signed Cauchy cancellation

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators
open Polynomial Finset

namespace Erdos1132.Nodes

variable {n : ℕ} (X : Nodes n)

theorem signedMass_cancellation_complex {p : ℂ[X]} (hp : p.degree < (n - 1 : ℕ)) :
    ∑ i, (X.signedMass i : ℂ) * p.eval (X.point i : ℂ) = 0 := by
  have hinj : Function.Injective (fun i => (X.point i : ℂ)) :=
    Complex.ofReal_injective.comp X.injective
  have hpn : p.degree < (n : ℕ) :=
    hp.trans_le (by exact_mod_cast Nat.sub_le n 1)
  have h := Lagrange.coeff_eq_sum hinj.injOn (s := univ) (P := p)
    (by simpa using hpn)
  have hc : p.coeff (n - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hp
  simp only [card_univ, Fintype.card_fin, hc] at h
  have hw : ∑ i, (X.weight i : ℂ) * p.eval (X.point i : ℂ) = 0 := by
    apply Eq.trans ?_ h.symm
    apply sum_congr rfl
    intro i _
    simp [weight, Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_comm]
  simp only [signedMass, Complex.ofReal_div, div_mul_eq_mul_div, ← sum_div, hw, zero_div]

/-- Polynomial cancellation applied to the divided difference at `z`. -/
theorem cauchy_polynomial_identity {p : ℂ[X]} (hp : p.degree ≤ (n - 1 : ℕ))
    {z : ℂ} (hz : ∀ i, z ≠ (X.point i : ℂ)) :
    p.eval z * X.signedCauchy z =
      ∑ i, (X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ) := by
  let q := p /ₘ (Polynomial.X - C z)
  have hq : q.degree < (n - 1 : ℕ) := by
    by_cases hp0 : p = 0
    · simp [q, hp0]
    · exact (degree_divByMonic_lt p (Polynomial.X - C z) hp0 (by simp)).trans_le hp
  have hc := X.signedMass_cancellation_complex hq
  have hi (i : Fin n) :
      (X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ) =
        p.eval z * ((X.signedMass i : ℂ) / (z - X.point i)) -
          (X.signedMass i : ℂ) * q.eval (X.point i : ℂ) := by
    have h := congrArg (Polynomial.eval (X.point i : ℂ))
      (modByMonic_add_div p (Polynomial.X - C z))
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at h
    have hzi := sub_ne_zero.mpr (hz i)
    field_simp
    linear_combination -(X.signedMass i : ℂ) * h
  simp_rw [hi]
  rw [sum_sub_distrib, hc, sub_zero, ← mul_sum]
  rfl

theorem cauchy_polynomial_bound (hn : 0 < n) {p : ℂ[X]}
    (hp : p.degree ≤ (n - 1 : ℕ)) (hb : ∀ i, ‖p.eval (X.point i : ℂ)‖ ≤ 1)
    {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : h ≤ |z.im|) :
    ‖p.eval z‖ * ‖X.signedCauchy z‖ ≤ 1 / h := by
  have hzn (i : Fin n) : h ≤ ‖z - (X.point i : ℂ)‖ := by
    exact hz.trans (by simpa using Complex.abs_im_le_norm (z - (X.point i : ℂ)))
  have hzne (i : Fin n) : z ≠ (X.point i : ℂ) := by
    intro he
    simpa [he] using hh.trans_le (hzn i)
  rw [← norm_mul, X.cauchy_polynomial_identity hp hzne]
  calc
    ‖∑ i, (X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ)‖
        ≤ ∑ i, ‖(X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, X.mass i / h := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, X.abs_signedMass hn]
      calc
        X.mass i / ‖z - (X.point i : ℂ)‖ * ‖p.eval (X.point i : ℂ)‖
            ≤ X.mass i / ‖z - (X.point i : ℂ)‖ :=
          mul_le_of_le_one_right (div_nonneg (X.mass_pos hn i).le (norm_nonneg _)) (hb i)
        _ ≤ X.mass i / h :=
          div_le_div_of_nonneg_left (X.mass_pos hn i).le hh (hzn i)
    _ = 1 / h := by rw [← sum_div, X.sum_mass hn]

theorem cauchy_chebyshev_bound (hn : 2 ≤ n) {z : ℂ} {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hz : h ≤ |z.im|) :
    ‖X.signedCauchy z‖ ≤ 1 / (h * Real.sinh ((n - 1 : ℕ) * h / 2)) := by
  have hp : (Polynomial.Chebyshev.T ℂ (n - 1 : ℕ)).degree ≤ (n - 1 : ℕ) := by
    simp [Polynomial.Chebyshev.degree_T]
  have hb := X.cauchy_polynomial_bound (by omega) hp
    (fun i => chebyshev_norm_le_one (n - 1) (X.mem_interval i)) hh hz
  have hl := chebyshev_norm_lower (n - 1) hh.le hh1 hz
  have hs : 0 < Real.sinh ((n - 1 : ℕ) * h / 2) := by
    apply Real.sinh_pos_iff.mpr
    have hnn : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  have hm := (mul_le_mul_of_nonneg_right hl (norm_nonneg (X.signedCauchy z))).trans hb
  rw [← div_div]
  apply (le_div_iff₀ hs).mpr
  simpa [mul_comm] using hm

theorem cancellation_ratio_bound (hn : 2 ≤ n) {h x : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hx : x ∈ Set.Icc (-1) 1) :
    ‖X.signedCauchy ((x : ℂ) + h * Complex.I)‖ /
        (X.probability (by omega)).gamma h x ≤
      (4 + h ^ 2) / (h ^ 2 * Real.sinh ((n - 1 : ℕ) * h / 2)) := by
  have hg := (X.probability (by omega)).gamma_lower hh hx X.mem_interval
  have hb := X.cauchy_chebyshev_bound hn hh hh1
    (z := (x : ℂ) + h * Complex.I) (by simp [abs_of_pos hh])
  have hd : 0 < h / (4 + h ^ 2) := by positivity
  calc
    _ ≤ ‖X.signedCauchy ((x : ℂ) + h * Complex.I)‖ / (h / (4 + h ^ 2)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hd hg
    _ ≤ (1 / (h * Real.sinh ((n - 1 : ℕ) * h / 2))) / (h / (4 + h ^ 2)) :=
      div_le_div_of_nonneg_right hb hd.le
    _ = _ := by field_simp

end Erdos1132.Nodes

end

-- Erdos1132.Shared.Scales
/- # Row sizes, heights, and the cancellation error

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open Filter
open scoped Topology

namespace Erdos1132

def rowSize (n : ℕ) : ℝ := n + 2

def height (a : ℝ) (n : ℕ) : ℝ := rowSize n ^ (-a)

theorem rowSize_ge_two (n : ℕ) : 2 ≤ rowSize n := by
  dsimp [rowSize]
  linarith [Nat.cast_nonneg n (α := ℝ)]

theorem rowSize_pos (n : ℕ) : 0 < rowSize n := lt_of_lt_of_le (by norm_num) (rowSize_ge_two n)

theorem tendsto_rowSize : Tendsto rowSize atTop atTop := by
  exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop

theorem height_pos (a : ℝ) (n : ℕ) : 0 < height a n := Real.rpow_pos_of_pos (rowSize_pos n) _

theorem height_le_one {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : height a n ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [rowSize_ge_two n]) (neg_nonpos.mpr ha)

theorem height_lt_one {a : ℝ} (ha : 0 < a) (n : ℕ) : height a n < 1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [rowSize_ge_two n]) (neg_neg_of_pos ha)

theorem height_antitone {a b : ℝ} (hab : b < a) (n : ℕ) : height a n < height b n := by
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith [rowSize_ge_two n]) (neg_lt_neg hab)

theorem tendsto_height {a : ℝ} (ha : 0 < a) : Tendsto (height a) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_rowSize

theorem height_ratio (a b : ℝ) (n : ℕ) : height a n / height b n = height (a - b) n := by
  dsimp [height]
  rw [← Real.rpow_sub (rowSize_pos n)]
  congr 1
  ring

theorem tendsto_height_ratio {a b : ℝ} (hab : b < a) :
    Tendsto (fun n => height a n / height b n) atTop (𝓝 0) := by
  simp_rw [height_ratio]
  exact tendsto_height (sub_pos.mpr hab)

theorem neg_log_height (a : ℝ) (n : ℕ) : -Real.log (height a n) = a * Real.log (rowSize n) := by
  rw [height, Real.log_rpow (rowSize_pos n)]
  ring

theorem rowSize_mul_height (a : ℝ) (n : ℕ) :
    rowSize n * height a n = rowSize n ^ (1 - a) := by
  rw [sub_eq_add_neg, Real.rpow_add (rowSize_pos n), Real.rpow_one]
  rfl

theorem power_exponential_decay {a : ℝ} (ha : a < 1) :
    Tendsto (fun n => rowSize n ^ (2 * a) * Real.exp (-(rowSize n ^ (1 - a)) / 4))
      atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_rowSize
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 * a / (1 - a)) (1 / 4) (by norm_num)).comp ht
  convert! hl using 1
  funext n
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul (rowSize_pos n).le,
    mul_div_cancel₀ _ (sub_ne_zero.mpr ha.ne' )]
  congr 2
  ring

theorem exp_div_four_le_sinh {t : ℝ} (ht : 1 ≤ t) : Real.exp t / 4 ≤ Real.sinh t := by
  have he : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hn : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith


/-- A uniform error bound for every row with `n + 2` distinct nodes. -/
def cancellationError (a : ℝ) (n : ℕ) : ℝ :=
  20 * (rowSize n ^ (2 * a) * Real.exp (-(rowSize n ^ (1 - a)) / 4))

theorem tendsto_cancellationError {a : ℝ} (ha : a < 1) :
    Tendsto (cancellationError a) atTop (𝓝 0) := by
  convert! (power_exponential_decay ha).const_mul 20 using 1
  norm_num

theorem cancellationError_nonneg (a : ℝ) (n : ℕ) : 0 ≤ cancellationError a n := by
  exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (rowSize_pos n).le _) (Real.exp_pos _).le)

theorem eventually_cancellation_bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᶠ n in atTop, ∀ X : Nodes (n + 2), ∀ (x : ℝ), x ∈ Set.Icc (-1) 1 →
      ‖X.signedCauchy ((x : ℂ) + height a n * Complex.I)‖ /
        (X.probability (by omega)).gamma (height a n) x ≤ cancellationError a n := by
  have ht : Tendsto (fun n => rowSize n ^ (1 - a) / 4) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr ha1)).comp tendsto_rowSize).atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn X x hx
  let h := height a n
  have hh : 0 < h := height_pos a n
  have hh1 : h ≤ 1 := height_le_one ha.le n
  have heq : rowSize n ^ (1 - a) / 4 = rowSize n * h / 4 := by
    rw [rowSize_mul_height]
  have harg : rowSize n ^ (1 - a) / 4 ≤ ((n + 2 - 1 : ℕ) : ℝ) * h / 2 := by
    rw [heq]
    have he : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
    rw [he]
    dsimp [rowSize]
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  have hs := (exp_div_four_le_sinh hn).trans (Real.sinh_le_sinh.mpr harg)
  have hden : 0 < h ^ 2 * (Real.exp (rowSize n ^ (1 - a) / 4) / 4) := by positivity
  have hb := X.cancellation_ratio_bound (by omega) hh hh1 hx
  apply hb.trans
  calc
    (4 + h ^ 2) / (h ^ 2 * Real.sinh (((n + 2 - 1 : ℕ) : ℝ) * h / 2))
      ≤ (4 + h ^ 2) / (h ^ 2 * (Real.exp (rowSize n ^ (1 - a) / 4) / 4)) :=
        div_le_div_of_nonneg_left (by positivity) hden (mul_le_mul_of_nonneg_left hs (sq_nonneg h))
    _ ≤ 5 / (h ^ 2 * (Real.exp (rowSize n ^ (1 - a) / 4) / 4)) :=
      div_le_div_of_nonneg_right (by nlinarith) hden.le
    _ = cancellationError a n := by
      have hp : h ^ 2 = (rowSize n ^ (2 * a))⁻¹ := by
        dsimp only [h, height]
        rw [← Real.rpow_mul_natCast (rowSize_pos n).le,
          show (-a) * (2 : ℕ) = -(2 * a) by norm_num; ring,
          Real.rpow_neg (rowSize_pos n).le]
      rw [hp, cancellationError, show -(rowSize n ^ (1 - a)) / 4 = -(rowSize n ^ (1 - a) / 4) by ring,
        Real.exp_neg]
      field_simp
      ring

end Erdos1132

end

-- Erdos1132.Shared.KernelConcentration
/- # Concentration of Poisson and logarithmic kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

theorem arctan_le_self_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hf : Continuous (fun s : ℝ => 1 / (1 + s ^ 2)) := by
    have hc' : Continuous (fun s : ℝ => 1 + s ^ 2) := by fun_prop
    have hne : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s => ne_of_gt (by positivity)
    exact continuous_const.div hc' hne
  have he := integral_one_div_one_add_sq (a := 0) (b := t)
  simp only [Real.arctan_zero, sub_zero] at he
  rw [← he]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on ht (hf.intervalIntegrable 0 t) intervalIntegrable_const
      intro s _
      exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg s])
    _ = t := by simp

theorem poissonKernel_tail_bound {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (∫ t in (Icc (-δ) δ)ᶜ, poissonKernel h t) ≤ 2 * h / (Real.pi * δ) := by
  rw [setIntegral_compl measurableSet_Icc (integrable_poissonKernel hh.le), integral_poissonKernel hh,
    integral_poissonKernel_Icc hh (by linarith)]
  rw [neg_div, Real.arctan_neg]
  have hi := Real.arctan_inv_of_pos (div_pos hδ hh)
  rw [inv_div] at hi
  have hb := arctan_le_self_nonneg (div_nonneg hh.le hδ.le)
  rw [hi] at hb
  have hb' := (le_div_iff₀ hδ).mp hb
  apply (le_div_iff₀ (mul_pos Real.pi_pos hδ)).mpr
  field_simp
  nlinarith

theorem logKernel_setIntegral {h η : ℝ} (hη : 0 < η) (hhη : h < η)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∫ t in E, logKernel h η t) =
      (∫ s in Icc η 1, (∫ t in E, poissonKernel (s - h) t) / s) / (-Real.log η) := by
  have he := logKernel_operator hη hhη 0 (f := E.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hE) (M := 1) (fun y => by
      by_cases hy : y ∈ E <;> simp [hy])
  simp only [zero_sub, logKernel_neg, poissonKernel_neg] at he
  have hid (f : ℝ → ℝ) : (fun y => f y * E.indicator (fun _ => (1 : ℝ)) y) = E.indicator f := by
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  simp_rw [hid, integral_indicator hE] at he
  exact he

theorem logKernel_tail_bound {h η δ : ℝ} (hh : 0 ≤ h) (hη : 0 < η)
    (hhη : h < η) (hη1 : η < 1) (hδ : 0 < δ) :
    (∫ t in (Icc (-δ) δ)ᶜ, logKernel h η t) ≤
      (2 / (Real.pi * δ)) / (-Real.log η) := by
  rw [logKernel_setIntegral hη hhη measurableSet_Icc.compl]
  apply div_le_div_of_nonneg_right _ (neg_nonneg.mpr (Real.log_nonpos hη.le hη1.le))
  have hint : IntegrableOn (fun s => (∫ t in (Icc (-δ) δ)ᶜ, poissonKernel (s - h) t) / s)
      (Icc η 1) := by
    have hm := (integrable_poisson_mixture hη hhη).mono_measure
      (μ := (volume.restrict (Icc η 1)).prod (volume.restrict (Icc (-δ) δ)ᶜ))
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hi := hm.integral_prod_left
    change Integrable _ (volume.restrict (Icc η 1))
    simpa only [integral_div] using hi
  calc
    _ ≤ ∫ _ in Icc η 1, 2 / (Real.pi * δ) := by
      apply setIntegral_mono_on hint (integrable_const _) measurableSet_Icc
      intro s hs
      have hs0 := hη.trans_le hs.1
      have hp := poissonKernel_tail_bound (sub_pos.mpr (hhη.trans_le hs.1)) hδ
      calc
        _ ≤ (2 * (s - h) / (Real.pi * δ)) / s := div_le_div_of_nonneg_right hp hs0.le
        _ ≤ 2 / (Real.pi * δ) := by
          apply (div_le_iff₀ hs0).mpr
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (mul_pos Real.pi_pos hδ).le
          linarith
    _ ≤ 2 / (Real.pi * δ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have hc : 0 ≤ 2 / (Real.pi * δ) := by positivity
      nlinarith

theorem tendsto_logKernel_tail {a b δ : ℝ} (hb : 0 < b) (hba : b < a)
    (hδ : 0 < δ) :
    Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, logKernel (height a n) (height b n) t)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n => -Real.log (height b n)) atTop atTop := by
    simp_rw [neg_log_height]
    exact (Real.tendsto_log_atTop.comp tendsto_rowSize).const_mul_atTop hb
  have hu : Tendsto (fun n => (2 / (Real.pi * δ)) / (-Real.log (height b n))) atTop (𝓝 0) :=
    hl.const_div_atTop _
  apply squeeze_zero (fun n => integral_nonneg fun t =>
    logKernel_nonneg (height_pos b n) (height_antitone hba n) (height_lt_one hb n) t)
    (fun n => logKernel_tail_bound (height_pos a n).le (height_pos b n)
      (height_antitone hba n) (height_lt_one hb n) hδ) hu

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.PoissonLocalization
/- # Localization of the boundary event

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

theorem tendsto_poissonKernel_tail {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, poissonKernel (height a n) t) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => integral_nonneg fun t => (poissonKernel_pos (height_pos a n) t).le)
    (fun n => poissonKernel_tail_bound (height_pos a n) hδ)
  simpa using ((tendsto_height ha).const_mul 2).div_const (Real.pi * δ)

theorem translated_poisson_tail {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (x : ℝ) :
    (∫ y in (Icc (x - R * h) (x + R * h))ᶜ, poissonKernel h (x - y)) ≤ 2 / (Real.pi * R) := by
  have he := integral_sub_left_eq_self
    ((Icc (-(R * h)) (R * h))ᶜ.indicator (poissonKernel h)) volume x
  rw [integral_indicator measurableSet_Icc.compl] at he
  have he' : (∫ y in (Icc (x - R * h) (x + R * h))ᶜ, poissonKernel h (x - y)) =
      ∫ t in (Icc (-(R * h)) (R * h))ᶜ, poissonKernel h t := by
    rw [← he, ← integral_indicator measurableSet_Icc.compl]
    apply integral_congr_ae
    filter_upwards with y
    have hmem : y ∈ Icc (x - R * h) (x + R * h) ↔ x - y ∈ Icc (-(R * h)) (R * h) := by
      constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
    simp only [Set.indicator, Set.mem_compl_iff, ← hmem]

  rw [he']
  have hb := poissonKernel_tail_bound hh (mul_pos hR hh)
  convert! hb using 1
  field_simp

theorem exists_localization_radius {q : ℝ} (hq : 0 < q) :
    ∃ R > 0, 2 / (Real.pi * R) < q / 4 := by
  refine ⟨1 + 8 / (Real.pi * q), by positivity, ?_⟩
  apply (div_lt_iff₀ (show 0 < Real.pi * (1 + 8 / (Real.pi * q)) by positivity)).mpr
  field_simp
  nlinarith [Real.pi_pos]

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.IntervalProbability
/- # Stability of the centered interval probability

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Filter Complex Metric
open scoped Topology

namespace Erdos1132

theorem intervalHarmonic_affine (a b u : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (z : ℂ) :
    intervalHarmonic (u + γ * a) (u + γ * b) z =
      intervalHarmonic a b ((z - u) / γ) := by
  unfold intervalHarmonic
  congr 2
  have hc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have he (v : ℝ) : (z - u) / γ - v = (z - (u + γ * v : ℝ)) / γ := by
    push_cast
    field_simp
    ring
  rw [he a, he b, div_div_div_cancel_right₀ hc]

theorem intervalHarmonic_centered {K : ℝ} (hK : 0 < K) :
    intervalHarmonic (-K) K (-I) = 2 / Real.pi * Real.arctan K := by
  have he : inverseCayley K = -exp ((2 * Real.arctan K : ℝ) * I) := by
    have h := circleMap_cayleyAngle K
    simpa [circleMap, cayleyAngle, Complex.ofReal_add, add_mul, exp_add,
      Complex.exp_pi_mul_I] using h.symm
  have hq : (-I - ((-K : ℝ) : ℂ)) / (-I - (K : ℂ)) = -inverseCayley K := by
    unfold inverseCayley
    push_cast
    rw [show -I - (K : ℂ) = -((K : ℂ) + I) by ring, div_neg_eq_neg_div]
    congr 1
    ring
  rw [intervalHarmonic, hq, he, neg_neg, arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  · ring
  · constructor
    · linarith [Real.arctan_pos.mpr hK, Real.pi_pos]
    · linarith [Real.arctan_lt_pi_div_two K]

theorem centered_probability_gt_half {K : ℝ} (hK : 1 < K) :
    1 / 2 < intervalHarmonic (-K) K (-I) := by
  rw [intervalHarmonic_centered (lt_trans zero_lt_one hK)]
  have h := Real.arctan_strictMono hK
  rw [Real.arctan_one] at h
  have hp := Real.pi_pos
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hp).mpr
  nlinarith

theorem centered_probability_stable {K : ℝ} (hK : 1 < K) :
    ∃ q > 0, ∃ δ > 0, ∀ z : ℂ, ‖z + I‖ < δ →
      (1 + q) / 2 < intervalHarmonic (-K) K z := by
  have hp := centered_probability_gt_half hK
  let q := intervalHarmonic (-K) K (-I) - 1 / 2
  have hq : 0 < q := sub_pos.mpr hp
  have hab : -K < K := by linarith
  have hc : ContinuousAt (intervalHarmonic (-K) K) (-I) := by
    exact (harmonicAt_intervalHarmonic_comp (z := -I) hab analyticAt_id (by simp)).1.continuousAt
  have he : ∀ᶠ z in 𝓝 (-I), (1 + q) / 2 < intervalHarmonic (-K) K z :=
    hc.eventually (lt_mem_nhds (show (1 + q) / 2 < intervalHarmonic (-K) K (-I) by
      dsimp only [q]
      linarith))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨q, hq, δ, hδ, fun z hz => hd ?_⟩
  simpa [dist_eq_norm, sub_neg_eq_add] using hz

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.BoundaryEvents
/- # Boundary events for a positive Cauchy transform

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132

theorem exists_in_two_events {p : ℝ → ℝ} (hp : Integrable p) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∫ y, p y = 1) {A B E T Z : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hZ : volume Z = 0) {q : ℝ}
    (ha : (1 + q) / 2 < ∫ y in A, p y) (hb : (1 + q) / 2 < ∫ y in B, p y)
    (he : (∫ y in Eᶜ, p y) < q / 4) (ht : (∫ y in Tᶜ, p y) < q / 4) (hq : 0 ≤ q) :
    ∃ y, y ∈ E ∧ y ∈ T ∧ y ∈ A ∧ y ∈ B ∧ y ∉ Z := by
  classical
  by_contra hn
  have hi : (∫ y in A, p y) + (∫ y in B, p y) ≤
      1 + (∫ y in Eᶜ, p y) + (∫ y in Tᶜ, p y) := by
    rw [← integral_indicator hA, ← integral_indicator hB, ← integral_indicator hE.compl,
      ← integral_indicator hT.compl, ← hp1,
      ← integral_add (hp.indicator hA) (hp.indicator hB),
      ← integral_add hp (hp.indicator hE.compl),
      ← integral_add (f := fun y => p y + Eᶜ.indicator p y) (hp.add (hp.indicator hE.compl)) (hp.indicator hT.compl)]
    apply integral_mono_ae ((hp.indicator hA).add (hp.indicator hB))
      ((hp.add (hp.indicator hE.compl)).add (hp.indicator hT.compl))
    have hz : ∀ᵐ y : ℝ, y ∉ Z := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hZ
    filter_upwards [hz] with y hy
    have hnot : ¬(y ∈ E ∧ y ∈ T ∧ y ∈ A ∧ y ∈ B) := fun hh => hn ⟨y, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hy⟩
    by_cases hya : y ∈ A <;> by_cases hyb : y ∈ B <;>
      by_cases hye : y ∈ E <;> by_cases hyt : y ∈ T <;>
      simp [hya, hyb, hye, hyt] at hnot ⊢ <;> linarith [hp0 y]
  linarith

theorem normalized_cauchy_displacement {m g : ℂ} {γ : ℝ} (hγ : 0 < γ) (hm : -m.im = γ) :
    ‖(m + g - (m.re : ℂ)) / γ + I‖ = ‖g‖ / γ := by
  have hc : m = (m.re : ℂ) - γ * I := by
    apply Complex.ext <;> simp; linarith
  have he : (m + g - (m.re : ℂ)) / γ + I = g / γ := by
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    rw [hc]
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero]
    field_simp
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def intervalEvent (u v : ℝ) : Set ℝ := {y | u < μ.boundary y ∧ μ.boundary y < v}

theorem measurable_boundary : Measurable μ.boundary := by
  unfold boundary
  fun_prop

theorem measurable_intervalEvent (u v : ℝ) : MeasurableSet (μ.intervalEvent u v) :=
  (measurableSet_lt measurable_const μ.measurable_boundary).inter
    (measurableSet_lt μ.measurable_boundary measurable_const)

theorem intervalEvent_probability {u v h : ℝ} (huv : u < v) (hh : 0 < h) (x : ℝ) :
    (∫ y in μ.intervalEvent u v, poissonKernel h (x - y)) =
      intervalHarmonic u v (μ.cauchy ((x : ℂ) + h * I)) := by
  rw [← μ.boundary_harmonic_measure huv hh x, ← integral_indicator (μ.measurable_intervalEvent u v)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : u < μ.boundary y ∧ μ.boundary y < v <;> simp [intervalEvent, hy]

end AtomicProbability

namespace Nodes

variable {n : ℕ} (X : Nodes n)

theorem boundary_plus (hn : 2 ≤ n) (y : ℝ) :
    (X.plusProbability hn).boundary y = (X.probability (by omega)).boundary y + X.signedBoundary y := by
  simp [AtomicProbability.boundary, plusProbability, probability, signedBoundary, add_div,
    Finset.sum_add_distrib]

theorem boundary_minus (hn : 2 ≤ n) (y : ℝ) :
    (X.minusProbability hn).boundary y = (X.probability (by omega)).boundary y - X.signedBoundary y := by
  simp [AtomicProbability.boundary, minusProbability, probability, signedBoundary, sub_div,
    Finset.sum_sub_distrib]

theorem signedBoundary_small_on_intersection (hn : 2 ≤ n) {u K γ y : ℝ}
    (hp : y ∈ (X.plusProbability hn).intervalEvent (u - K * γ) (u + K * γ))
    (hm : y ∈ (X.minusProbability hn).intervalEvent (u - K * γ) (u + K * γ)) :
    |X.signedBoundary y| < K * γ := by
  change u - K * γ < _ ∧ _ < u + K * γ at hp hm
  rw [X.boundary_plus hn y] at hp
  rw [X.boundary_minus hn y] at hm
  exact abs_lt.mpr ⟨by linarith [hp.1, hm.2], by linarith [hm.1, hp.2]⟩

theorem split_event_probabilities (hn : 2 ≤ n) {K q δ h x : ℝ}
    (hK : 0 < K) (hh : 0 < h)
    (hst : ∀ z : ℂ, ‖z + I‖ < δ → (1 + q) / 2 < intervalHarmonic (-K) K z)
    (hsmall : ‖X.signedCauchy ((x : ℂ) + h * I)‖ /
      (X.probability (by omega)).gamma h x < δ) :
    let γ := (X.probability (by omega)).gamma h x
    let u := ((X.probability (by omega)).cauchy ((x : ℂ) + h * I)).re
    ((1 + q) / 2 < ∫ y in (X.plusProbability hn).intervalEvent (u - K * γ) (u + K * γ),
      poissonKernel h (x - y)) ∧
    ((1 + q) / 2 < ∫ y in (X.minusProbability hn).intervalEvent (u - K * γ) (u + K * γ),
      poissonKernel h (x - y)) := by
  let μ := X.probability (by omega)
  let m := μ.cauchy ((x : ℂ) + h * I)
  let γ := μ.gamma h x
  have hγ : 0 < γ := μ.gamma_pos hh x
  have hm : -m.im = γ := μ.neg_im_cauchy h x
  have hp := hst ((m + X.signedCauchy ((x : ℂ) + h * I) - m.re) / γ)
    (by rw [normalized_cauchy_displacement hγ hm]; exact hsmall)
  have hm' := hst ((m + (-X.signedCauchy ((x : ℂ) + h * I)) - m.re) / γ)
    (by rw [normalized_cauchy_displacement hγ hm, norm_neg]; exact hsmall)
  have he (z : ℂ) : intervalHarmonic (m.re - K * γ) (m.re + K * γ) z =
      intervalHarmonic (-K) K ((z - m.re) / γ) := by
    simpa only [mul_neg, mul_comm γ, neg_mul, sub_eq_add_neg] using
      intervalHarmonic_affine (-K) K m.re hγ.ne' z
  constructor
  · rw [(X.plusProbability hn).intervalEvent_probability (by nlinarith) hh x,
      he, X.cauchy_plus hn]
    exact hp
  · rw [(X.minusProbability hn).intervalEvent_probability (by nlinarith) hh x,
      he, X.cauchy_minus hn]
    exact hm'

end Nodes
end Erdos1132

end

-- Erdos1132.Shared.ApproximateIdentity
/- # Convergence of approximate identities

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace Erdos1132

/-- Concentration at zero tests against every bounded function continuous at zero. -/
theorem probability_kernel_tendsto {k : ℕ → ℝ → ℝ}
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ t, |f t| ≤ M)
    (hc : ContinuousAt f 0) :
    Tendsto (fun n => ∫ t, k n t * f t) atTop (𝓝 (f 0)) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  have hif (n : ℕ) : Integrable (fun t => k n t * f t) :=
    (hi n).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  let d := δ / 2
  have hd0 : 0 < d := by dsimp [d]; positivity
  let B := 2 * M + 1
  have hB : 0 < B := by dsimp [B]; linarith
  filter_upwards [(ht d hd0).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * B) by positivity))]
    with n hn
  have hid : Integrable (fun t => k n t * (f t - f 0)) :=
    (hif n).sub ((hi n).mul_const (f 0)) |>.congr (ae_of_all _ fun t => by dsimp; ring)
  have hie : Integrable ((Icc (-d) d)ᶜ.indicator (k n)) := (hi n).indicator measurableSet_Icc.compl
  have hbound : ∀ t, ‖k n t * (f t - f 0)‖ ≤
      (ε / 2) * k n t + B * (Icc (-d) d)ᶜ.indicator (k n) t := by
    intro t
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk n t), Real.norm_eq_abs]
    by_cases ht' : t ∈ Icc (-d) d
    · have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        dsimp [d] at ht'
        constructor <;> linarith [ht'.1, ht'.2]
      have hsmall : |f t - f 0| < ε / 2 := by simpa [Real.dist_eq] using hd hdist
      simp only [indicator_of_notMem (show t ∉ (Icc (-d) d)ᶜ by simpa), mul_zero, add_zero]
      nlinarith [hk n t]
    · have hdif : |f t - f 0| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hb t, hb 0])
      rw [indicator_of_mem (show t ∈ (Icc (-d) d)ᶜ from ht')]
      dsimp only [B]
      nlinarith [hk n t]
  have heq : (∫ t, k n t * (f t - f 0)) = (∫ t, k n t * f t) - f 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (hif n) ((hi n).mul_const _), integral_mul_const, hm, one_mul]
  have he : ‖(∫ t, k n t * f t) - f 0‖ ≤ ε / 2 + B * ∫ t in (Icc (-d) d)ᶜ, k n t := by
    rw [← heq]
    calc
      _ ≤ ∫ t, ‖k n t * (f t - f 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (ε / 2) * k n t + B * (Icc (-d) d)ᶜ.indicator (k n) t :=
        integral_mono hid.norm (((hi n).const_mul _).add (hie.const_mul _)) hbound
      _ = _ := by
        rw [integral_add ((hi n).const_mul _) (hie.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator measurableSet_Icc.compl, hm, mul_one]
  rw [dist_eq_norm]
  apply he.trans_lt
  have hn' : B * (∫ t in (Icc (-d) d)ᶜ, k n t) < ε / 2 := by
    have := mul_lt_mul_of_pos_left hn hB
    convert! this using 1; field_simp
  linarith

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.SetOverlap
/- # Translation overlap of finite-measure sets

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology symmDiff ENNReal

namespace Erdos1132

def setOverlap (E : Set ℝ) (t : ℝ) : ℝ := ∫ y in E, E.indicator (fun _ => (1 : ℝ)) (y - t)

def translateMap (t : ℝ) : C(ℝ, ℝ) := ⟨fun y => y - t, by fun_prop⟩

theorem continuous_translateMap : Continuous translateMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
  fun_prop

theorem measurePreserving_translateMap (t : ℝ) : MeasurePreserving (translateMap t) volume volume := by
  simpa only [translateMap, ContinuousMap.coe_mk, sub_eq_add_neg] using measurePreserving_add_right volume (-t)

theorem measurable_setOverlap {E : Set ℝ} (hE : MeasurableSet E) : Measurable (setOverlap E) := by
  have hm : Measurable (fun p : ℝ × ℝ => E.indicator (fun _ => (1 : ℝ)) (p.2 - p.1)) :=
    (measurable_const.indicator hE).comp (measurable_snd.sub measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem setOverlap_eq {E : Set ℝ} (hE : MeasurableSet E) (t : ℝ) :
    setOverlap E t = volume.real (E ∩ (translateMap t ⁻¹' E)) := by
  have he : (fun y => E.indicator (fun _ => (1 : ℝ)) (y - t)) =
      (translateMap t ⁻¹' E).indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : y - t ∈ E <;> simp [translateMap, hy]
  rw [setOverlap, he, setIntegral_indicator (hE.preimage (translateMap t).continuous.measurable)]
  simp

theorem setOverlap_zero {E : Set ℝ} (hE : MeasurableSet E) : setOverlap E 0 = volume.real E := by
  rw [setOverlap_eq hE]
  simp [translateMap]

theorem setOverlap_nonneg (E : Set ℝ) (t : ℝ) : 0 ≤ setOverlap E t := by
  apply integral_nonneg
  intro y
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem setOverlap_le {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤) (t : ℝ) :
    setOverlap E t ≤ volume.real E := by
  rw [setOverlap_eq hE]
  exact measureReal_mono inter_subset_left hfin

theorem continuousAt_setOverlap_zero {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤) :
    ContinuousAt (setOverlap E) 0 := by
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero
    (continuous_translateMap.tendsto 0) (.of_forall measurePreserving_translateMap)
    (measurePreserving_translateMap 0) hE.nullMeasurableSet hfin
  have ht' : Tendsto (fun t => volume.real ((translateMap t ⁻¹' E) ∆ E)) (𝓝 0) (𝓝 0) := by
    have he := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
    simpa [Measure.real, translateMap, Function.comp_def] using he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun t => norm_nonneg _) _ ht'
  intro t
  have hpre : MeasurableSet (translateMap t ⁻¹' E) := hE.preimage (translateMap t).continuous.measurable
  have hpfin : volume (translateMap t ⁻¹' E) ≠ ⊤ := by
    rwa [(measurePreserving_translateMap t).measure_preimage hE.nullMeasurableSet]
  have hdsfin : volume ((translateMap t ⁻¹' E) ∆ E) ≠ ⊤ :=
    measure_ne_top_of_subset symmDiff_subset_union (measure_union_lt_top hpfin.lt_top hfin.lt_top).ne
  rw [Real.norm_eq_abs, setOverlap_zero hE, setOverlap_eq hE]
  calc
    _ ≤ volume.real ((E ∩ (translateMap t ⁻¹' E)) ∆ E) :=
      abs_measureReal_sub_le_measureReal_symmDiff' (hE.inter hpre).nullMeasurableSet
        hE.nullMeasurableSet (measure_ne_top_of_subset inter_subset_left hfin) hfin
    _ ≤ _ := measureReal_mono (by intro y hy; simp only [mem_symmDiff, mem_inter_iff] at *; tauto) hdsfin

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.SetEnergy
/- # Kernel energies and leakage from measurable sets

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

def kernelEnergy (k : ℝ → ℝ) (E : Set ℝ) : ℝ := ∫ x in E, ∫ y in E, k (x - y)

def kernelLeakage (k : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : ℝ := ∫ y in Eᶜ, k (x - y)

theorem measurable_kernelLeakage {k : ℝ → ℝ} (hk : Measurable k) (E : Set ℝ) :
    Measurable (kernelLeakage k E) := by
  exact (hk.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem integral_kernel_indicator {k : ℝ → ℝ} {F : Set ℝ} (hF : MeasurableSet F) (x : ℝ) :
    (∫ y in F, k (x - y)) = ∫ t, k t * F.indicator (fun _ => (1 : ℝ)) (x - t) := by
  have he := integral_sub_left_eq_self
    (fun t => k t * F.indicator (fun _ => (1 : ℝ)) (x - t)) volume x
  simp only [sub_sub_cancel] at he
  rw [← he, ← integral_indicator hF]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ F <;> simp [hy]

theorem integrable_kernel_indicator {k : ℝ → ℝ} (hk : Integrable k)
    {E F : Set ℝ} (hEfin : volume E ≠ ⊤) (hF : MeasurableSet F) :
    Integrable (fun p : ℝ × ℝ => k p.2 * F.indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
      ((volume.restrict E).prod volume) := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  apply (hk.comp_snd (volume.restrict E)).mul_bdd (c := 1)
  · exact ((measurable_const.indicator hF).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  · apply ae_of_all
    intro p
    by_cases hp : p.1 - p.2 ∈ F <;> simp [hp]

theorem kernelEnergy_eq_overlap {k : ℝ → ℝ} (hk : Integrable k)
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    kernelEnergy k E = ∫ t, k t * setOverlap E t := by
  unfold kernelEnergy
  simp_rw [integral_kernel_indicator hE]
  rw [integral_integral_swap (integrable_kernel_indicator hk hEfin hE)]
  simp only [integral_const_mul, setOverlap]

theorem integrableOn_kernel_section {k : ℝ → ℝ} (hk : Integrable k)
    {E F : Set ℝ} (hEfin : volume E ≠ ⊤) (hF : MeasurableSet F) :
    IntegrableOn (fun x => ∫ y in F, k (x - y)) E := by
  change Integrable _ (volume.restrict E)
  have hi := (integrable_kernel_indicator hk hEfin hF).integral_prod_left
  simpa only [← integral_kernel_indicator hF] using hi

theorem integral_kernelLeakage {k : ℝ → ℝ} (hk : Integrable k) (hm : ∫ t, k t = 1)
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    (∫ x in E, kernelLeakage k E x) = volume.real E - kernelEnergy k E := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  have he (x : ℝ) : kernelLeakage k E x = 1 - ∫ y in E, k (x - y) := by
    rw [kernelLeakage, setIntegral_compl hE (hk.comp_sub_left x), integral_sub_left_eq_self, hm]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (integrableOn_kernel_section hk hEfin hE)]
  simp [kernelEnergy]

theorem kernelEnergy_tendsto {k : ℕ → ℝ → ℝ}
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    Tendsto (fun n => kernelEnergy (k n) E) atTop (𝓝 (volume.real E)) := by
  simp_rw [kernelEnergy_eq_overlap (hi _) hE hEfin]
  rw [← setOverlap_zero hE]
  exact probability_kernel_tendsto hk hi hm ht (measurable_setOverlap hE)
    (fun t => by rw [abs_of_nonneg (setOverlap_nonneg E t)]; exact setOverlap_le hE hEfin t)
    (continuousAt_setOverlap_zero hE hEfin)

theorem kernelLeakage_tendsto {k : ℕ → ℝ → ℝ}
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    Tendsto (fun n => ∫ x in E, kernelLeakage (k n) E x) atTop (𝓝 0) := by
  simp_rw [integral_kernelLeakage (hi _) (hm _) hE hEfin]
  simpa using (kernelEnergy_tendsto hk hi hm ht hE hEfin).const_sub (volume.real E)

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.SymmetricEnergy
/- # Symmetrization of a positive ratio kernel

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory

namespace Erdos1132

/-- Symmetrizing a positive ratio can only increase the energy of a symmetric kernel. -/
theorem symmetric_ratio_energy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (k : α → α → ℝ) (w : α → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (hs : ∀ x y, k x y = k y x)
    (hw : ∀ x, 0 < w x)
    (hi : Integrable (fun p : α × α => k p.1 p.2) (μ.prod μ))
    (hr : Integrable (fun p : α × α => k p.1 p.2 * (w p.2 / w p.1)) (μ.prod μ)) :
    (∫ p : α × α, k p.1 p.2 ∂μ.prod μ) ≤
      ∫ p : α × α, k p.1 p.2 * (w p.2 / w p.1) ∂μ.prod μ := by
  have hp (x y : α) : 2 * k x y ≤
      k x y * (w y / w x) + k y x * (w x / w y) := by
    have ha : 2 ≤ w y / w x + w x / w y := by
      calc
        2 ≤ (w y * w y + w x * w x) / (w x * w y) := by
          apply (le_div_iff₀ (mul_pos (hw x) (hw y))).mpr
          nlinarith [sq_nonneg (w x - w y)]
        _ = w y / w x + w x / w y := by
          field_simp
    rw [← hs x y]
    nlinarith [mul_le_mul_of_nonneg_left ha (hk x y)]
  have hm := integral_mono (hi.const_mul 2) (hr.add hr.swap)
    (fun p => hp p.1 p.2)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add hr hr.swap] at hm
  change 2 * (∫ p : α × α, k p.1 p.2 ∂μ.prod μ) ≤
    (∫ p : α × α, k p.1 p.2 * (w p.2 / w p.1) ∂μ.prod μ) +
    (∫ p : α × α, (fun q : α × α => k q.1 q.2 * (w q.2 / w q.1)) p.swap
      ∂μ.prod μ) at hm
  have heq := integral_prod_swap (μ := μ) (ν := μ)
    (fun p : α × α => k p.1 p.2 * (w p.2 / w p.1))
  rw [heq] at hm
  linarith

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.EnergyComparison
/- # Comparison of the ratio energy and set energy

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos1132

theorem integrable_on_interval_product {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {E F : Set ℝ} (hE : E ⊆ Icc (-1) 1) (hF : F ⊆ Icc (-1) 1) :
    Integrable f ((volume.restrict E).prod (volume.restrict F)) := by
  have hi : IntegrableOn f ((Icc (-1) 1 : Set ℝ) ×ˢ Icc (-1) 1) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hf.continuousOn
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  exact hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hE le_rfl)
    (Measure.restrict_mono hF le_rfl))

theorem interval_subset_finite {E : Set ℝ} (hE : E ⊆ Icc (-1) 1) : volume E ≠ ⊤ :=
  measure_ne_top_of_subset hE isCompact_Icc.measure_ne_top

theorem cross_energy_swap {k : ℝ → ℝ} (hc : Continuous k) (hs : ∀ t, k (-t) = k t)
    {E F : Set ℝ} (hE : E ⊆ Icc (-1) 1) (hF : F ⊆ Icc (-1) 1) :
    (∫ x in E, ∫ y in F, k (x - y)) = ∫ y in F, ∫ x in E, k (y - x) := by
  have hc' : Continuous (fun p : ℝ × ℝ => k (p.1 - p.2)) := hc.comp (continuous_fst.sub continuous_snd)
  rw [integral_integral_swap (integrable_on_interval_product hc' hE hF)]
  congr 1
  funext y
  congr 1
  funext x
  rw [show x - y = -(y - x) by ring, hs]

theorem kernel_section_le_one {k : ℝ → ℝ} (hi : Integrable k) (hk : ∀ t, 0 ≤ k t)
    (hm : ∫ t, k t = 1) (E : Set ℝ) (x : ℝ) : (∫ y in E, k (x - y)) ≤ 1 := by
  have he := setIntegral_le_integral (s := E) (hi.comp_sub_left x) (ae_of_all _ fun y => hk (x - y))
  simpa only [integral_sub_left_eq_self, hm] using he

theorem cross_energy_le_measure {k : ℝ → ℝ} (hi : Integrable k) (hk : ∀ t, 0 ≤ k t)
    (hm : ∫ t, k t = 1) {E F : Set ℝ} (hEfin : volume E ≠ ⊤) (hF : MeasurableSet F) :
    (∫ x in E, ∫ y in F, k (x - y)) ≤ volume.real E := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  calc
    _ ≤ ∫ _ in E, (1 : ℝ) := integral_mono
      (integrableOn_kernel_section hi hEfin hF) (integrable_const _) (kernel_section_le_one hi hk hm F)
    _ = _ := by simp

theorem kernelEnergy_change_bound {k : ℝ → ℝ} (hc : Continuous k) (hi : Integrable k)
    (hk : ∀ t, 0 ≤ k t) (hs : ∀ t, k (-t) = k t) (hm : ∫ t, k t = 1)
    {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEint : E ⊆ Icc (-1) 1) (hFE : F ⊆ E) :
    |kernelEnergy k E - kernelEnergy k F| ≤ 2 * volume.real (E \ F) := by
  have hEfin := interval_subset_finite hEint
  have hFfin := measure_ne_top_of_subset hFE hEfin
  have hDfin := measure_ne_top_of_subset (sdiff_subset : E \ F ⊆ E) hEfin
  have hFint := hFE.trans hEint
  have hDint := (sdiff_subset : E \ F ⊆ E).trans hEint
  have hsplit₁ := integral_inter_add_sdiff hF (integrableOn_kernel_section hi hEfin hE)
  rw [inter_eq_right.mpr hFE] at hsplit₁
  have hsplit₂ : (∫ x in F, ∫ y in F, k (x - y)) + (∫ x in F, ∫ y in E \ F, k (x - y)) =
      ∫ x in F, ∫ y in E, k (x - y) := by
    rw [← integral_add (integrableOn_kernel_section hi hFfin hF)
      (integrableOn_kernel_section hi hFfin (hE.diff hF))]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [inter_eq_right.mpr hFE] using integral_inter_add_sdiff (s := E) hF (hi.comp_sub_left x).integrableOn
  have h₁ := cross_energy_le_measure hi hk hm hDfin hE
  have h₂ : (∫ x in F, ∫ y in E \ F, k (x - y)) ≤ volume.real (E \ F) := by
    rw [cross_energy_swap hc hs hFint hDint]
    exact cross_energy_le_measure hi hk hm hDfin hF
  have hn₁ : 0 ≤ ∫ x in E \ F, ∫ y in E, k (x - y) :=
    integral_nonneg fun x => integral_nonneg fun y => hk _
  have hn₂ : 0 ≤ ∫ x in F, ∫ y in E \ F, k (x - y) :=
    integral_nonneg fun x => integral_nonneg fun y => hk _
  unfold kernelEnergy
  apply abs_le.mpr
  constructor <;> linarith

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.ChangingSets
/- # Kernel energies on changing measurable sets

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

def goodSet (k : ℝ → ℝ) (E : Set ℝ) (d : ℝ) : Set ℝ := E ∩ {x | kernelLeakage k E x < d}

theorem goodSet_subset (k : ℝ → ℝ) (E : Set ℝ) (d : ℝ) : goodSet k E d ⊆ E := inter_subset_left

theorem measurable_goodSet {k : ℝ → ℝ} (hk : Measurable k) {E : Set ℝ} (hE : MeasurableSet E) (d : ℝ) :
    MeasurableSet (goodSet k E d) :=
  hE.inter (measurableSet_lt (measurable_kernelLeakage hk E) measurable_const)

theorem measure_badSet_le {k : ℝ → ℝ} (hk : Measurable k) (hi : Integrable k) (hk0 : ∀ t, 0 ≤ k t)
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    volume.real (E \ goodSet k E d) ≤ (∫ x in E, kernelLeakage k E x) / d := by
  have hl : Integrable (kernelLeakage k E) (volume.restrict E) :=
    integrableOn_kernel_section hi hEfin hE.compl
  have hmark : d * (volume.restrict E).real {x | d ≤ kernelLeakage k E x} ≤
      ∫ x in E, kernelLeakage k E x := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (volume.restrict E) fun x => integral_nonneg fun y => hk0 (x - y)) hl d
  have he : (volume.restrict E).real {x | d ≤ kernelLeakage k E x} =
      volume.real (E \ goodSet k E d) := by
    simp only [Measure.real]
    rw [Measure.restrict_apply
      (measurableSet_le measurable_const (measurable_kernelLeakage hk E))]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, goodSet, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun _ => h1⟩, fun ⟨h2, h1⟩ => ⟨h1 h2, h2⟩⟩
  rw [he] at hmark
  exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using hmark)

theorem measure_badSet_tendsto {k : ℕ → ℝ → ℝ} (hkm : ∀ n, Measurable (k n))
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => volume.real (E \ goodSet (k n) E d)) atTop (𝓝 0) := by
  have he := (kernelLeakage_tendsto hk hi hm ht hE hEfin).div_const d
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n =>
    measure_badSet_le (hkm n) (hi n) (hk n) hE hEfin hd)
  simpa using he

theorem measure_subsets_tendsto {E : Set ℝ} (hEfin : volume E ≠ ⊤) {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hFE : ∀ n, F n ⊆ E)
    (ht : Tendsto (fun n => volume.real (E \ F n)) atTop (𝓝 0)) :
    Tendsto (fun n => volume.real (F n)) atTop (𝓝 (volume.real E)) := by
  have he := ht.const_sub (volume.real E)
  convert! he using 1
  · funext n
    rw [measureReal_sdiff (hFE n) (hF n) hEfin]
    ring
  · simp

theorem changing_kernelEnergy_tendsto {k : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (k n)) (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hs : ∀ n t, k n (-t) = k n t) (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hFE : ∀ n, F n ⊆ E)
    (hsmall : Tendsto (fun n => volume.real (E \ F n)) atTop (𝓝 0)) :
    Tendsto (fun n => kernelEnergy (k n) (F n)) atTop (𝓝 (volume.real E)) := by
  have hdiff : Tendsto (fun n => kernelEnergy (k n) (F n) - kernelEnergy (k n) E) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hsmall.const_mul 2)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      kernelEnergy_change_bound (hc n) (hi n) (hk n) (hs n) (hm n) hE (hF n) hEint (hFE n)
  have he := hdiff.add (kernelEnergy_tendsto hk hi hm ht hE (interval_subset_finite hEint))
  simpa using he

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.LocalLowBound
/- # A local lower estimate under a low Lebesgue bound

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132.Nodes

variable {n : ℕ} (X : Nodes n)

theorem absoluteTransform_eq_lebesgue_mul (hn : 0 < n) {y : ℝ} (hy : ∀ i, y ≠ X.point i) :
    X.absoluteTransform y = X.lebesgue y * |X.signedBoundary y| := by
  have hg : X.signedBoundary y ≠ 0 := by
    rw [X.signedBoundary_eq hn hy]
    exact one_div_ne_zero (mul_ne_zero (X.totalWeight_pos hn).ne' (X.nodePolynomial_ne_zero hy))
  have he := X.lebesgue_transform hn hy
  exact ((eq_div_iff (abs_ne_zero.mpr hg)).mp he).symm

theorem truncatedPotential_low_bound (hn : 2 ≤ n) {h η K q δ R L x : ℝ}
    (hh : 0 < h) (hhη : h < η) (hη1 : η < 1) (hK : 0 < K) (hq : 0 < q)
    (hR : 0 < R) (hRt : 2 / (Real.pi * R) < q / 4) (hL : 0 ≤ L)
    (hst : ∀ z : ℂ, ‖z + I‖ < δ → (1 + q) / 2 < intervalHarmonic (-K) K z)
    (hsmall : ‖X.signedCauchy ((x : ℂ) + h * I)‖ /
      (X.probability (by omega)).gamma h x < δ)
    {E : Set ℝ} (hE : MeasurableSet E) (hlow : ∀ y ∈ E, X.lebesgue y ≤ L)
    (hx : x ∈ goodSet (poissonKernel h) E (q / 4)) :
    (X.probability (by omega)).truncatedPotential η x ≤
      (1 + R * h / η) ^ 2 * L * K * (X.probability (by omega)).gamma h x := by
  let μ := X.probability (by omega)
  let γ := μ.gamma h x
  let u := (μ.cauchy ((x : ℂ) + h * I)).re
  have hγ : 0 < γ := μ.gamma_pos hh x
  have hη := hh.trans hhη
  have hev := X.split_event_probabilities hn hK hh hst hsmall
  obtain ⟨y, hyE, hyT, hyP, hyM, hyZ⟩ := exists_in_two_events
    ((integrable_poissonKernel hh.le).comp_sub_left x)
    (fun y => (poissonKernel_pos hh (x - y)).le)
    (by rw [integral_sub_left_eq_self, integral_poissonKernel hh])
    ((X.plusProbability hn).measurable_intervalEvent (u - K * γ) (u + K * γ))
    ((X.minusProbability hn).measurable_intervalEvent (u - K * γ) (u + K * γ)) hE measurableSet_Icc
    (Z := range X.point) ((Set.finite_range X.point).measure_zero volume)
    hev.1 hev.2 hx.2 ((translated_poisson_tail hh hR x).trans_lt hRt) hq.le
  have hyn : ∀ i, y ≠ X.point i := fun i he => hyZ ⟨i, he.symm⟩
  have hg : |X.signedBoundary y| < K * γ := X.signedBoundary_small_on_intersection hn hyP hyM
  have hdist : |x - y| ≤ R * h := abs_le.mpr ⟨by linarith [hyT.2], by linarith [hyT.1]⟩
  have hfac : (1 + |x - y| / η) ^ 2 ≤ (1 + R * h / η) ^ 2 := by
    gcongr
  calc
    μ.truncatedPotential η x ≤ (1 + |x - y| / η) ^ 2 * μ.truncatedPotential η y :=
      μ.truncatedPotential_local hη hη1.le x y
    _ ≤ (1 + R * h / η) ^ 2 * μ.truncatedPotential η y :=
      mul_le_mul_of_nonneg_right hfac (μ.truncatedPotential_nonneg hη hη1.le y)
    _ ≤ (1 + R * h / η) ^ 2 * X.absoluteTransform y :=
      mul_le_mul_of_nonneg_left (μ.truncatedPotential_le_absolute hη hη1.le hyn) (sq_nonneg _)
    _ = (1 + R * h / η) ^ 2 * (X.lebesgue y * |X.signedBoundary y|) := by
      rw [X.absoluteTransform_eq_lebesgue_mul (by omega) hyn]
    _ ≤ (1 + R * h / η) ^ 2 * (L * (K * γ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul (hlow y hyE) hg.le (abs_nonneg _) hL
    _ = _ := by ring

end Erdos1132.Nodes

end

-- Erdos1132.AlmostEverywhere.ProofParameters
/- # Parameters for the positive-measure contradiction

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open Filter
open scoped Topology

namespace Erdos1132

theorem exists_proof_parameters {c : ℝ} (hc : 0 < c) (hcπ : c < 2 / Real.pi) :
    ∃ K b a : ℝ, 1 < K ∧ 0 < b ∧ b < a ∧ a < 1 ∧ Real.pi * c * K / (2 * b) < 1 := by
  have hpc : Real.pi * c < 2 := by
    have := (lt_div_iff₀ Real.pi_pos).mp hcπ
    nlinarith
  have hbound : 1 < 2 / (Real.pi * c) := (lt_div_iff₀ (mul_pos Real.pi_pos hc)).mpr (by simpa)
  obtain ⟨K, hK, hKu⟩ := exists_between hbound
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hprod : Real.pi * c * K / 2 < 1 := by
    have := (lt_div_iff₀ (mul_pos Real.pi_pos hc)).mp hKu
    nlinarith
  obtain ⟨b, hb, hb1⟩ := exists_between hprod
  have hb0 : 0 < b := (by positivity : 0 < Real.pi * c * K / 2).trans hb
  obtain ⟨a, hba, ha1⟩ := exists_between hb1
  refine ⟨K, b, a, hK, hb0, hba, ha1, ?_⟩
  exact (div_lt_one (by positivity)).mpr (by linarith)

def localizationFactor (R a b : ℝ) (n : ℕ) : ℝ := (1 + R * height a n / height b n) ^ 2

def energyCoefficient (c K R a b : ℝ) (n : ℕ) : ℝ :=
  (Real.pi * c * K / (2 * b)) * localizationFactor R a b n

theorem tendsto_localizationFactor (R : ℝ) {a b : ℝ} (hba : b < a) :
    Tendsto (localizationFactor R a b) atTop (𝓝 1) := by
  have he := (((tendsto_height_ratio hba).const_mul R).const_add 1).pow 2
  convert! he using 1
  · funext n
    unfold localizationFactor
    ring
  · norm_num

theorem tendsto_energyCoefficient (c K R : ℝ) {a b : ℝ} (hba : b < a) :
    Tendsto (energyCoefficient c K R a b) atTop (𝓝 (Real.pi * c * K / (2 * b))) := by
  convert! (tendsto_localizationFactor R hba).const_mul (Real.pi * c * K / (2 * b)) using 1
  simp

theorem log_rowSize_pos (n : ℕ) : 0 < Real.log (rowSize n) :=
  Real.log_pos (by linarith [rowSize_ge_two n])

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.RatioEnergy
/- # The positive Cauchy-transform ratio energy

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos1132

theorem kernelEnergy_le_of_ratio_bound {k w : ℝ → ℝ}
    (hc : Continuous k) (hi : Integrable k) (hk : ∀ t, 0 ≤ k t)
    (hs : ∀ t, k (-t) = k t) (hwc : Continuous w) (hw : ∀ x, 0 < w x)
    {M : ℝ} (hM : ∀ x, |w x| ≤ M) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) {θ : ℝ}
    (hb : ∀ x ∈ E, (∫ y, k (x - y) * w y) / w x ≤ θ) :
    kernelEnergy k E ≤ θ * volume.real E := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr (interval_subset_finite hEint)
  have hkc : Continuous (fun p : ℝ × ℝ => k (p.1 - p.2)) := hc.comp (continuous_fst.sub continuous_snd)
  have hrc : Continuous (fun p : ℝ × ℝ => k (p.1 - p.2) * (w p.2 / w p.1)) :=
    hkc.mul ((hwc.comp continuous_snd).div (hwc.comp continuous_fst) (fun p => (hw p.1).ne'))
  have hik := integrable_on_interval_product hkc hEint hEint
  have hir := integrable_on_interval_product hrc hEint hEint
  have he := symmetric_ratio_energy (volume.restrict E) (fun x y => k (x - y)) w
    (fun x y => hk (x - y)) (fun x y => by rw [show x - y = -(y - x) by ring, hs]) hw hik hir
  rw [integral_prod _ hik, integral_prod _ hir] at he
  apply he.trans
  have hbound : ∀ x ∈ E, (∫ y in E, k (x - y) * (w y / w x)) ≤ θ := by
    intro x hx
    have hiy : Integrable (fun y => k (x - y) * w y) :=
      (hi.comp_sub_left x).mul_bdd hwc.aestronglyMeasurable (ae_of_all _ hM)
    have hnon : ∀ y, 0 ≤ k (x - y) * w y := fun y => mul_nonneg (hk _) (hw y).le
    have hsub := setIntegral_le_integral (s := E) hiy (ae_of_all _ hnon)
    calc
      _ = (∫ y in E, k (x - y) * w y) / w x := by
        rw [← integral_div]
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ ≤ (∫ y, k (x - y) * w y) / w x := div_le_div_of_nonneg_right hsub (hw x).le
      _ ≤ θ := hb x hx
  calc
    _ ≤ ∫ _ in E, θ := by
      apply setIntegral_mono_on hir.integral_prod_left (integrable_const _) hE
      exact hbound
    _ = _ := by simp [mul_comm]

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.LowSetEnergy
/- # The energy bound on a low-value set

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132

theorem row_energy_bound (n : ℕ) (X : Nodes (n + 2)) {a b c K q δ R : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 ≤ c) (hK : 0 < K) (hq : 0 < q)
    (hR : 0 < R) (hRt : 2 / (Real.pi * R) < q / 4)
    (hst : ∀ z : ℂ, ‖z + I‖ < δ → (1 + q) / 2 < intervalHarmonic (-K) K z)
    {E : Set ℝ} (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1)
    (hsmall : ∀ x ∈ E, ‖X.signedCauchy ((x : ℂ) + height a n * I)‖ /
      (X.probability (by omega)).gamma (height a n) x < δ)
    (hlow : ∀ y ∈ E, X.lebesgue y ≤ c * Real.log (rowSize n)) :
    kernelEnergy (logKernel (height a n) (height b n))
      (goodSet (poissonKernel (height a n)) E (q / 4)) ≤
    energyCoefficient c K R a b n * volume.real (goodSet (poissonKernel (height a n)) E (q / 4)) := by
  let h := height a n
  let η := height b n
  let μ := X.probability (by omega)
  have hh : 0 < h := height_pos a n
  have hη : 0 < η := height_pos b n
  have hhη : h < η := height_antitone hba n
  have hη1 : η < 1 := height_lt_one hb n
  apply kernelEnergy_le_of_ratio_bound (continuous_logKernel hη hhη) (integrable_logKernel hη hhη)
    (logKernel_nonneg hη hhη hη1) (logKernel_neg h η) (μ.continuous_gamma hh) (μ.gamma_pos hh)
    (fun y => by rw [abs_of_pos (μ.gamma_pos hh y)]; exact μ.gamma_le_one_div hh y)
    (measurable_goodSet (continuous_poissonKernel hh).measurable hE _)
    ((goodSet_subset _ _ _).trans hEint)
  intro x hx
  have hlow' := X.truncatedPotential_low_bound (by omega) hh hhη hη1 hK hq hR hRt
    (mul_nonneg hc (log_rowSize_pos n).le) hst (hsmall x hx.1) hE hlow hx
  rw [μ.truncatedPotential_operator hh hhη hη1 x] at hlow'
  change (2 / Real.pi) * (-Real.log (height b n)) *
    (∫ y, logKernel h η (x - y) * μ.gamma h y) ≤
    (1 + R * h / η) ^ 2 * (c * Real.log (rowSize n)) * K * μ.gamma h x at hlow'
  rw [neg_log_height] at hlow'
  have hd : 0 < (2 / Real.pi) * (b * Real.log (rowSize n)) := by
    have := log_rowSize_pos n
    positivity
  apply (div_le_iff₀ (μ.gamma_pos hh x)).mpr
  calc
    _ ≤ ((1 + R * h / η) ^ 2 * (c * Real.log (rowSize n)) * K * μ.gamma h x) /
        ((2 / Real.pi) * (b * Real.log (rowSize n))) := by
      apply (le_div_iff₀ hd).mpr
      nlinarith [hlow']
    _ = energyCoefficient c K R a b n * μ.gamma h x := by
      have hl := (log_rowSize_pos n).ne'
      unfold energyCoefficient localizationFactor
      dsimp only [h, η]
      field_simp

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.UniformLowSet
/- # The null-set contradiction and the set corollary

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace Erdos1132

/-- No positive-measure set supports a uniform bound below the sharp constant infinitely often. -/
theorem uniform_low_set_null (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1)
    (hlow : ∃ᶠ n in atTop, ∀ x ∈ E, (X n).lebesgue x ≤ c * Real.log (rowSize n)) :
    volume E = 0 := by
  by_contra hpos
  have hEfin := interval_subset_finite hEint
  have hEpos : 0 < volume.real E := ENNReal.toReal_pos hpos hEfin
  obtain ⟨K, b, a, hK, hb, hba, ha1, hcoef⟩ := exists_proof_parameters hc hcπ
  have ha : 0 < a := hb.trans hba
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨q, hq, δ, hδ, hstable⟩ := centered_probability_stable hK
  obtain ⟨R, hR, hRt⟩ := exists_localization_radius hq
  let F (n : ℕ) := goodSet (poissonKernel (height a n)) E (q / 4)
  let k (n : ℕ) := logKernel (height a n) (height b n)
  have hFm : ∀ n, MeasurableSet (F n) := fun n =>
    measurable_goodSet (continuous_poissonKernel (height_pos a n)).measurable hE _
  have hFE : ∀ n, F n ⊆ E := fun n => goodSet_subset _ _ _
  have hsmall : Tendsto (fun n => volume.real (E \ F n)) atTop (𝓝 0) :=
    measure_badSet_tendsto
      (fun n => (continuous_poissonKernel (height_pos a n)).measurable)
      (fun n t => (poissonKernel_pos (height_pos a n) t).le)
      (fun n => integrable_poissonKernel (height_pos a n).le)
      (fun n => integral_poissonKernel (height_pos a n))
      (fun δ hδ => tendsto_poissonKernel_tail ha hδ) hE hEfin (by positivity)
  have hmeasure := measure_subsets_tendsto hEfin hFm hFE hsmall
  have henergy : Tendsto (fun n => kernelEnergy (k n) (F n)) atTop (𝓝 (volume.real E)) :=
    changing_kernelEnergy_tendsto
      (fun n => continuous_logKernel (height_pos b n) (height_antitone hba n))
      (fun n => logKernel_nonneg (height_pos b n) (height_antitone hba n) (height_lt_one hb n))
      (fun n => integrable_logKernel (height_pos b n) (height_antitone hba n))
      (fun n => logKernel_neg _ _)
      (fun n => integral_logKernel (height_pos b n) (height_antitone hba n) (height_lt_one hb n))
      (fun δ hδ => tendsto_logKernel_tail hb hba hδ) hE hEint hFm hFE hsmall
  have hcoeflim := (tendsto_energyCoefficient c K R hba).mul hmeasure
  have he : ∃ᶠ n in atTop, kernelEnergy (k n) (F n) ≤
      energyCoefficient c K R a b n * volume.real (F n) := by
    apply (hlow.and_eventually ((eventually_cancellation_bound ha ha1).and
      ((tendsto_cancellationError ha1).eventually (gt_mem_nhds hδ)))).mono
    rintro n ⟨hnlow, hn, hδn⟩
    apply row_energy_bound n (X n) hb hba hc.le hK0 hq hR hRt hstable hE hEint _ hnlow
    intro x hx
    exact (hn (X n) x (hEint hx)).trans_lt hδn
  have hcontr := le_of_tendsto_of_tendsto_of_frequently henergy hcoeflim he
  nlinarith

/-- Every positive-measure set contains a point above the lower bound in every sufficiently large row. -/
theorem eventually_exists_lower_bound (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) (hEpos : 0 < volume E) :
    ∀ᶠ n in atTop, ∃ x ∈ E, c * Real.log (rowSize n) < (X n).lebesgue x := by
  by_contra hnot
  have hlow : ∃ᶠ n in atTop, ∀ x ∈ E, (X n).lebesgue x ≤ c * Real.log (rowSize n) := by
    simpa only [not_eventually, not_exists, not_and, not_lt] using hnot
  exact (ne_of_gt hEpos) (uniform_low_set_null X hc hcπ hE hEint hlow)

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.Main
/- # The sharp almost-everywhere lower bound

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

def eventualLowSet (X : ∀ n, Nodes (n + 2)) (c : ℝ) (N : ℕ) : Set ℝ :=
  Icc (-1) 1 ∩ {x | ∀ n, N ≤ n → (X n).lebesgue x ≤ c * Real.log (rowSize n)}

theorem measurable_eventualLowSet (X : ∀ n, Nodes (n + 2)) (c : ℝ) (N : ℕ) :
    MeasurableSet (eventualLowSet X c N) := by
  apply measurableSet_Icc.inter
  rw [show {x | ∀ n, N ≤ n → (X n).lebesgue x ≤ c * Real.log (rowSize n)} =
      ⋂ n : ℕ, {x | N ≤ n → (X n).lebesgue x ≤ c * Real.log (rowSize n)} by ext; simp]
  apply MeasurableSet.iInter
  intro n
  by_cases hn : N ≤ n
  · simpa only [hn, true_implies] using measurableSet_le (X n).measurable_lebesgue measurable_const
  · simp only [hn, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

theorem eventualLowSet_null (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) (N : ℕ) : volume (eventualLowSet X c N) = 0 := by
  apply uniform_low_set_null X hc hcπ (measurable_eventualLowSet X c N) inter_subset_left
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  exact hx.2 n hn

theorem ae_frequently_lower_bound_pos (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) :
    ∀ᵐ x : ℝ, x ∈ Icc (-1) 1 → ∃ᶠ n in atTop, c * Real.log (rowSize n) < (X n).lebesgue x := by
  have he : ∀ᵐ x : ℝ, ∀ N, x ∉ eventualLowSet X c N := by
    apply ae_all_iff.mpr
    intro N
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using eventualLowSet_null X hc hcπ N
  filter_upwards [he] with x hx hxI
  by_contra hn
  rw [not_frequently] at hn
  have hn' : ∀ᶠ n in atTop, (X n).lebesgue x ≤ c * Real.log (rowSize n) := by
    simpa only [not_lt] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn'
  exact hx N ⟨hxI, hN⟩

/-- Every coefficient below `2 / π` is exceeded infinitely often at almost every interior point. -/
theorem ae_frequently_lower_bound (X : ∀ n, Nodes (n + 2)) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ c < 2 / Real.pi,
      ∃ᶠ n in atTop, c * Real.log (rowSize n) < (X n).lebesgue x := by
  have hr : ∀ r : ℚ, ∀ᵐ x : ℝ, x ∈ Icc (-1) 1 →
      0 < (r : ℝ) → (r : ℝ) < 2 / Real.pi →
        ∃ᶠ n in atTop, (r : ℝ) * Real.log (rowSize n) < (X n).lebesgue x := by
    intro r
    by_cases hr0 : 0 < (r : ℝ)
    · by_cases hrπ : (r : ℝ) < 2 / Real.pi
      · filter_upwards [ae_frequently_lower_bound_pos X hr0 hrπ] with x hx hxI _ _
        exact hx hxI
      · exact ae_of_all _ fun _ _ _ h => (hrπ h).elim
    · exact ae_of_all _ fun _ _ h _ => (hr0 h).elim
  have hr' := ae_all_iff.mpr hr
  filter_upwards [ae_restrict_of_ae hr', ae_restrict_mem measurableSet_Ioo] with x hx hxI
  intro c hc
  obtain ⟨r, hcr, hrπ⟩ := exists_rat_btwn (show max c 0 < 2 / Real.pi from
    max_lt hc (by positivity))
  have hr0 : 0 < (r : ℝ) := (le_max_right c 0).trans_lt hcr
  have hcr' : c < (r : ℝ) := (le_max_left c 0).trans_lt hcr
  apply (hx r ⟨hxI.1.le, hxI.2.le⟩ hr0 hrπ).mono
  intro n hn
  exact (mul_lt_mul_of_pos_right hcr' (log_rowSize_pos n)).trans hn

/-- The almost-everywhere assertion of Theorem 1(ii), with the limsup in the extended reals. -/
theorem ae_lebesgue_limsup_shifted (X : ∀ n, Nodes (n + 2)) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1),
      ((2 / Real.pi : ℝ) : EReal) ≤
        limsup (fun n => (((X n).lebesgue x / Real.log (rowSize n) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_frequently_lower_bound X] with x hx
  apply (le_limsup_iff).mpr
  intro y hy
  obtain ⟨r, hyr, hr⟩ := EReal.exists_rat_btwn_of_lt hy
  apply (hx (r : ℝ) (EReal.coe_lt_coe_iff.mp hr)).mono
  intro n hn
  exact hyr.trans (EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ (log_rowSize_pos n)).mpr hn))

/-- Theorem 1(ii): the sharp almost-everywhere lower bound for an arbitrary triangular array.
Rows `0` and `1` use totalized logarithm and division; `limsup_nat_add`
discards these two rows. See `ae_lebesgue_limsup_shifted` for rows of size at least two. -/
theorem ae_lebesgue_limsup (X : ∀ n, Nodes n) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1),
      ((2 / Real.pi : ℝ) : EReal) ≤
        limsup (fun n => (((X n).lebesgue x / Real.log (n : ℝ) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_lebesgue_limsup_shifted (fun n => X (n + 2))] with x hx
  rw [← limsup_nat_add (fun n => (((X n).lebesgue x / Real.log (n : ℝ) : ℝ) : EReal)) 2]
  simpa only [rowSize, Nat.cast_add, Nat.cast_ofNat] using hx

/-- The sharp strict lower bounds in the original convention of `n` nodes in row `n`. -/
theorem ae_frequently_lower_bound_unshifted (X : ∀ n, Nodes n) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ c < 2 / Real.pi,
      ∃ᶠ (n : ℕ) in atTop, c * Real.log (n : ℝ) < (X n).lebesgue x := by
  filter_upwards [ae_frequently_lower_bound (fun n => X (n + 2))] with x hx
  intro c hc
  apply (tendsto_add_atTop_nat 2).frequently
  simpa only [rowSize, Nat.cast_add, Nat.cast_ofNat] using hx c hc

/-- The positive-measure set corollary with exactly `n` nodes in row `n`. -/
theorem eventually_exists_lower_bound_unshifted (X : ∀ n, Nodes n) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) (hEpos : 0 < volume E) :
    ∀ᶠ (n : ℕ) in atTop, ∃ x ∈ E, c * Real.log (n : ℝ) < (X n).lebesgue x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_exists_lower_bound (fun n => X (n + 2)) hc hcπ hE hEint hEpos)
  apply eventually_atTop.mpr
  refine ⟨N + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 :=
    ⟨n - 2, (Nat.sub_add_cancel (by omega)).symm⟩
  simpa only [rowSize, Nat.cast_add, Nat.cast_ofNat] using hN m (by omega)

end Erdos1132

end

/- ## Specialization to the Formal Conjectures statement -/

section
open Erdos1132 Filter MeasureTheory Finset

namespace Erdos1132Verification

private def prefixNodes (x : ℕ → ℝ) (hx : Function.Injective x)
    (hi : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) : Nodes n :=
  ⟨fun i => x i, fun _ _ h => Fin.ext (hx h), fun i => hi i⟩

private lemma prod_erase_prefix {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    ∏ j ∈ (univ : Finset (Fin n)).erase i, f j =
      ∏ j ∈ (range n).erase i.val, f j := by
  have h := prod_map (univ.erase i) Fin.valEmbedding f
  simpa only [map_erase, Fin.map_valEmbedding_univ, Fin.valEmbedding_apply, Nat.Iio_eq_range] using h.symm

private lemma prefix_lebesgue (x : ℕ → ℝ) (hx : Function.Injective x)
    (hi : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) (t : ℝ) :
    (prefixNodes x hx hi n).lebesgue t = lebesgueFunction n x t := by
  rw [Nodes.lebesgue, lebesgueFunction, Finset.sum_range]
  apply sum_congr rfl
  intro i _
  congr 1
  simp only [Nodes.cardinal, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, prefixNodes,
    prod_mul_distrib, prod_inv_distrib, lagrangeBasis, div_eq_mul_inv]
  rw [prod_erase_prefix i (fun j => x i - x j), prod_erase_prefix i (fun j => t - x j)]
  exact mul_comm _ _

end Erdos1132Verification

open Erdos1132Verification in
theorem Erdos1132Verification.part_ii :
    ∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in Filter.atTop,
          (2 / Real.pi - ε) * Real.log n ≤ Erdos1132.lebesgueFunction n x t := by
  intro x hi hx
  filter_upwards [ae_frequently_lower_bound_unshifted (prefixNodes x hx hi)] with t ht
  intro ε hε
  have h := ht (2 / Real.pi - ε) (sub_lt_self _ hε)
  exact h.mono fun n hn => by simpa only [prefix_lebesgue] using hn.le
end

theorem Conjectures.Erdos.P1132 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open MeasureTheory in
∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
  let L (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range n,
    |(∏ i ∈ (Finset.range n).erase k, (t - x i)) / ∏ i ∈ (Finset.range n).erase k, (x k - x i)|;
  (∃ t ∈ Set.Ioo (-1 : ℝ) 1, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    2 / Real.pi * Real.log n - C < L n t) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    (2 / Real.pi - ε) * Real.log n ≤ L n t)
) := by
  classical
  intro x hbox hx L
  have hL (n : ℕ) (t : ℝ) : L n t = Erdos1132.lebesgueFunction n x t := by
    dsimp only [L, Erdos1132.lebesgueFunction, Erdos1132.lagrangeBasis]
    congr!
  simp only [hL]
  exact ⟨Erdos1132Proof.part_i x hbox hx, Erdos1132Verification.part_ii x hbox hx⟩
