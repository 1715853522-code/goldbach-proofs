import Mathlib
import Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit
import Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction

open scoped BigOperators

namespace Conjectures.JoshiAbc.RedTeamOrderSaturation_aux

open Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction_aux

local instance instFactPrime337_sat : Fact (Nat.Prime 337) := ⟨by norm_num⟩

lemma full_orbit_order_saturation_at_t (z₀ : PadicInt 337) (hz₀ : IsPrimitiveRoot z₀ 7)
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
      C ≤ W ∧ 337 ^ (21 * t) ≤ C.relIndex W ∧ C.relIndex W ≤ 337 ^ (21 * t + 3) ∧
      ∀ s : ℕ, s ≤ t →
        let basis := fun i : Fin 7 => ((337 : TameExt337) ^ s * pi0) ^ i.val
        let ord := fun x : TameExt337 => ∃ a : Fin 7 → PadicInt 337, x = ∑ i : Fin 7, emb337 (a i) * basis i
        let B := (AddSubgroup.closure {x : TameExt337 | ∃ u v : TameExt337, ord u ∧ v ∈ values ∧ x = u * v}).topologicalClosure
        B ≤ W ∧ (∀ x : TameExt337, x ∈ B ↔ ∃ u : TameExt337, ord u ∧ x = r * u) ∧ B.relIndex W = 337 ^ (21 * s) := by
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
  -- 6. Every value in `values` lies in M_sub, and tauFn r = r * (1 + δ) with (1 + δ)⁻¹ ∈ A_sub
  have hval_in_M : ∀ v ∈ values, v ∈ M_sub := by
    intro v hv
    rcases hv with ⟨y, hyQ, rfl⟩ | ⟨y, z, i, j, hyQ, hz, hij, hj3, rfl⟩
    · obtain ⟨uy, _, hy_eq⟩ := fourteenth_root_eq_unit_mul z₀ hz₀ hr_ne0 (hyQ.trans hr14.symm)
      exact (hlog_and_tau y (by rw [hy_eq]; exact hM_mul_A (hA_emb uy) hr_mem_M)).2
    · exact (hlog_and_tau _ (hratio_mem_M y z hyQ hz i j hij hj3)).2
  have htau_r_inv : ∃ u₀ ∈ A_sub, r = u₀ * tauFn r := by
    let coeffInt : ℕ → PadicInt 337 := fun n =>
      ⟨(337 : Padic 337) ^ n / ((n + 1 : ℕ) : Padic 337), norm_logTerm_coeff_le_one n⟩
    have hlog_eq : ∀ n : ℕ, logTermFn r n =
        (337 : TameExt337) * ((-1 : TameExt337) ^ n * emb337 (coeffInt n) * r ^ (n + 1)) := by
      intro n
      unfold logTermFn
      have hcoeff : emb337 (coeffInt n) = (337 : TameExt337) ^ n / ((n + 1 : ℕ) : TameExt337) := by
        change algebraMap (Padic 337) TameExt337 ((337 : Padic 337) ^ n / ((n + 1 : ℕ) : Padic 337)) = _
        rw [map_div₀, map_pow, map_natCast, map_ofNat]
      rw [hcoeff, mul_pow]
      have hn_ne : ((n + 1 : ℕ) : TameExt337) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn_ne]
      rw [pow_succ']
    have hsumm_div : Summable (fun n : ℕ => (-1 : TameExt337) ^ n * emb337 (coeffInt n) * r ^ (n + 1)) := by
      have hgeom : Summable (fun n : ℕ => ‖r‖ ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left ‖r‖).congr fun n => by rw [pow_succ']
      refine Summable.of_norm_bounded hgeom fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg hr_pos.le _) (norm_emb337_le_one _)
    have htau_eq : tauFn r = ∑' n : ℕ, (-1 : TameExt337) ^ n * emb337 (coeffInt n) * r ^ (n + 1) := by
      unfold tauFn
      rw [tsum_congr hlog_eq, hsumm_div.tsum_mul_left]
      have h337_ne : (337 : TameExt337) ≠ 0 := by norm_num
      exact mul_div_cancel_left₀ _ h337_ne
    have hcoeff0 : emb337 (coeffInt 0) = 1 := by
      change algebraMap (Padic 337) TameExt337 ((337 : Padic 337) ^ 0 / ((0 + 1 : ℕ) : Padic 337)) = 1
      simp
    let tail : ℕ → TameExt337 := fun n => (-1 : TameExt337) ^ (n + 1) * emb337 (coeffInt (n + 1)) * r ^ (n + 1)
    have hsumm_tail : Summable tail := by
      have hgeom : Summable (fun n : ℕ => ‖r‖ ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left ‖r‖).congr fun n => by rw [pow_succ']
      refine Summable.of_norm_bounded hgeom fun n => ?_
      dsimp only [tail]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg hr_pos.le _) (norm_emb337_le_one _)
    have hδ_M : (∑' n : ℕ, tail n) ∈ M_sub := by
      refine tsum_mem_closed_addSubgroup hM_closed hsumm_tail fun n => ?_
      dsimp only [tail]
      have hsign : (-1 : TameExt337) ^ (n + 1) ∈ A_sub := hA_pow (A_sub.neg_mem (hA_emb 1)) (n + 1)
      exact hM_mul_A (hA_mul hsign (hA_emb (coeffInt (n + 1)))) (hM_rpow (n + 1) (Nat.succ_pos n))
    have htau_factor : tauFn r = r * (1 + ∑' n : ℕ, tail n) := by
      rw [htau_eq, hsumm_div.tsum_eq_zero_add]
      have h0 : (-1 : TameExt337) ^ 0 * emb337 (coeffInt 0) * r ^ (0 + 1) = r := by
        rw [pow_zero, one_mul, hcoeff0, one_mul, pow_one]
      have hshift : (∑' n : ℕ, (-1 : TameExt337) ^ (n + 1) * emb337 (coeffInt (n + 1)) * r ^ (n + 1 + 1)) =
          r * ∑' n : ℕ, tail n := by
        rw [← hsumm_tail.tsum_mul_left]
        refine tsum_congr fun n => ?_
        dsimp only [tail]
        rw [pow_succ']
        ring
      rw [h0, hshift]
      ring
    obtain ⟨hne, hinvA⟩ := hinv_one_add hδ_M
    refine ⟨(1 + ∑' n : ℕ, tail n)⁻¹, hinvA, ?_⟩
    rw [htau_factor, ← mul_assoc, mul_comm _ r, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  -- 7. Order saturation for every s ≤ t
  have hsat : ∀ s : ℕ, s ≤ t →
      let basis := fun i : Fin 7 => ((337 : TameExt337) ^ s * pi0) ^ i.val
      let ord := fun x : TameExt337 => ∃ a : Fin 7 → PadicInt 337, x = ∑ i : Fin 7, emb337 (a i) * basis i
      let B := (AddSubgroup.closure {x : TameExt337 | ∃ u v : TameExt337, ord u ∧ v ∈ values ∧ x = u * v}).topologicalClosure
      B ≤ W ∧ (∀ x : TameExt337, x ∈ B ↔ ∃ u : TameExt337, ord u ∧ x = r * u) ∧ B.relIndex W = 337 ^ (21 * s) := by
    intro s hst
    dsimp only
    let wS : TameExt337 := (337 : TameExt337) ^ s * pi0
    let basis : Fin 7 → TameExt337 := fun i => wS ^ i.val
    let ord : TameExt337 → Prop := fun x => ∃ a : Fin 7 → PadicInt 337, x = ∑ i : Fin 7, emb337 (a i) * basis i
    let B : AddSubgroup TameExt337 :=
      (AddSubgroup.closure {x : TameExt337 | ∃ u v : TameExt337, ord u ∧ v ∈ values ∧ x = u * v}).topologicalClosure
    let sW : PadicInt 337 := (337 : PadicInt 337) ^ (7 * s + 1)
    have hw7 : wS ^ 7 = emb337 sW := by
      dsimp only [wS, sW]
      rw [mul_pow, ← pow_mul, pi0_pow_seven, map_pow, h337e, show s * 7 = 7 * s by ring, pow_succ]
    let linD : (Fin 7 → PadicInt 337) → TameExt337 := fun a => ∑ i : Fin 7, emb337 (a i) * basis i
    let linrD : (Fin 7 → PadicInt 337) → TameExt337 := fun a => ∑ i : Fin 7, emb337 (a i) * (r * basis i)
    have hlinrD_cont : Continuous linrD := by
      have hterm : ∀ m : Fin 7, Continuous (fun a : Fin 7 → PadicInt 337 => emb337 (a m) * (r * basis m)) :=
        fun m => (continuous_emb337.comp (continuous_apply m)).mul continuous_const
      dsimp only [linrD]
      simp_rw [Fin.sum_univ_seven]
      exact ((((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)).add (hterm 5)).add (hterm 6)
    have hrD_closed : IsClosed (Set.range linrD) := (isCompact_range hlinrD_cont).isClosed
    let linDHom : (Fin 7 → PadicInt 337) →+ TameExt337 :=
      AddMonoidHom.mk' linD fun a b => by
        dsimp only [linD]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply, map_add, add_mul]
    let linrDHom : (Fin 7 → PadicInt 337) →+ TameExt337 :=
      AddMonoidHom.mk' linrD fun a b => by
        dsimp only [linrD]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply, map_add, add_mul]
    let D_sub : AddSubgroup TameExt337 := AddSubgroup.copy linDHom.range (Set.range linD) rfl
    let rD_sub : AddSubgroup TameExt337 := AddSubgroup.copy linrDHom.range (Set.range linrD) rfl
    have hD_iff : ∀ x : TameExt337, x ∈ D_sub ↔ ord x := fun x =>
      ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
    have hrD_iff : ∀ x : TameExt337, x ∈ rD_sub ↔ ∃ u : TameExt337, ord u ∧ x = r * u := by
      intro x
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨linD a, ⟨a, rfl⟩, ?_⟩
        dsimp only [linrD, linD]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        refine ⟨a, ?_⟩
        dsimp only [linrD, linD]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    have hD_wpow : ∀ n : ℕ, wS ^ n ∈ D_sub := by
      intro n
      have hdiv := Nat.div_add_mod n 7
      have hlt : Nat.mod n 7 < 7 := Nat.mod_lt n (by decide)
      refine ⟨fun m => if m.val = Nat.mod n 7 then sW ^ (n / 7) else 0, ?_⟩
      dsimp only [linD, basis]
      rw [Finset.sum_eq_single (⟨Nat.mod n 7, hlt⟩ : Fin 7)]
      · simp only [ite_true, map_pow, ← hw7, ← pow_mul, ← pow_add]
        have : 7 * (n / 7) + Nat.mod n 7 = n := hdiv
        rw [this]
      · intro m _ hm
        have hne : m.val ≠ Nat.mod n 7 := fun h => hm (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hD_mul_emb : ∀ (c : PadicInt 337) {x : TameExt337}, x ∈ D_sub → emb337 c * x ∈ D_sub := by
      rintro c _ ⟨a, rfl⟩
      refine ⟨fun m => c * a m, ?_⟩
      dsimp only [linD]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul]; ring
    have hD_mul : ∀ {x y : TameExt337}, x ∈ D_sub → y ∈ D_sub → x * y ∈ D_sub := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      dsimp only [linD, basis]
      rw [Finset.sum_mul_sum]
      refine AddSubgroup.sum_mem D_sub fun i _ => AddSubgroup.sum_mem D_sub fun j _ => ?_
      have heq : (emb337 (a i) * wS ^ i.val) * (emb337 (b j) * wS ^ j.val) =
          emb337 (a i * b j) * wS ^ (i.val + j.val) := by rw [map_mul, pow_add]; ring
      rw [heq]
      exact hD_mul_emb _ (hD_wpow _)
    have hA_le_D : A_sub ≤ D_sub := by
      rintro _ ⟨a, rfl⟩
      let cR : PadicInt 337 := (337 : PadicInt 337) ^ (t - s) * alpha
      have hr_eq_wS : r = emb337 cR * wS := by
        dsimp only [r, wS, cR]
        rw [map_mul, map_pow, h337e]
        have hpow : (337 : TameExt337) ^ (t - s) * (337 : TameExt337) ^ s = (337 : TameExt337) ^ t := by
          rw [← pow_add, Nat.sub_add_cancel hst]
        calc (337 : TameExt337) ^ t * emb337 alpha * pi0
            = ((337 : TameExt337) ^ (t - s) * (337 : TameExt337) ^ s) * emb337 alpha * pi0 := by rw [hpow]
          _ = (337 : TameExt337) ^ (t - s) * emb337 alpha * ((337 : TameExt337) ^ s * pi0) := by ring
      refine ⟨fun m => a m * cR ^ m.val, ?_⟩
      dsimp only [linA, linD, basis]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hr_eq_wS, map_mul, map_pow, mul_pow]; ring
    have hB_le_rD : B ≤ rD_sub := by
      have hgen : {x : TameExt337 | ∃ u v : TameExt337, ord u ∧ v ∈ values ∧ x = u * v} ⊆ (rD_sub : Set TameExt337) := by
        rintro _ ⟨u, v, hu, hv, rfl⟩
        rcases (hM_iff v).mp (hval_in_M v hv) with ⟨w, hwA, rfl⟩
        rw [SetLike.mem_coe, hrD_iff]
        exact ⟨u * w, (hD_iff _).mp (hD_mul ((hD_iff u).mpr hu) (hA_le_D hwA)), by ring⟩
      have hclos : AddSubgroup.closure {x : TameExt337 | ∃ u v : TameExt337, ord u ∧ v ∈ values ∧ x = u * v} ≤ rD_sub := by
        rw [AddSubgroup.closure_le]
        exact hgen
      exact hrD_closed.closure_subset_iff.mpr hclos
    have hrD_le_B : rD_sub ≤ B := by
      obtain ⟨u₀, hu₀A, hr_u₀⟩ := htau_r_inv
      have hu₀D : u₀ ∈ D_sub := hA_le_D hu₀A
      intro x hx
      rcases (hrD_iff x).mp hx with ⟨u, hu, rfl⟩
      have hmem : r * u = (u * u₀) * tauFn r := by
        conv_lhs => rw [hr_u₀]
        ring
      rw [hmem]
      exact subset_closure (AddSubgroup.subset_closure ⟨u * u₀, tauFn r, (hD_iff _).mp (hD_mul ((hD_iff u).mpr hu) hu₀D), Or.inl ⟨r, hr14, rfl⟩, rfl⟩)
    have hB_eq_rD : B = rD_sub := le_antisymm hB_le_rD hrD_le_B
    let dS : Fin 7 → ℕ := fun m => m.val * s
    have hdiagS := Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.diag_lattice_relIndex
      (p := 337) (e := 7) (K := TameExt337) (by norm_num : 0 < 7)
      (η := (1 : PadicInt 337)) isUnit_one
      (π := pi0) (by simpa [Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom] using pi0_pow_seven)
      hpi0_pos hpi0_lt1 (r := r) hr_pos (tame_residue_field) dS
    rcases hdiagS with ⟨hSdiag_le_W, hSdiag_idx⟩
    let S_diag : AddSubgroup TameExt337 := AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt 337 =>
      ∑ m : Fin 7, Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 (a m) *
        (Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 ((337 : PadicInt 337) ^ dS m) *
          (r * pi0 ^ m.val))))
    have hrD_eq_Sdiag : rD_sub = S_diag := by
      have hterm_eq : ∀ (a : Fin 7 → PadicInt 337) (m : Fin 7),
          emb337 (a m) * (r * basis m) =
            Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 (a m) *
              (Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 ((337 : PadicInt 337) ^ dS m) *
                (r * pi0 ^ m.val)) := by
        intro a m
        dsimp only [basis, wS, dS]
        have heq : Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux.embHom TameExt337 = emb337 := rfl
        rw [heq, mul_pow, ← pow_mul, mul_comm s m.val, map_pow, h337e]
        ring
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        apply AddSubgroup.subset_closure
        refine ⟨a, ?_⟩
        dsimp only [linrD]
        exact Finset.sum_congr rfl fun m _ => (hterm_eq a m).symm
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        dsimp only [linrD]
        exact Finset.sum_congr rfl fun m _ => hterm_eq a m
    have hsum_dS : ∑ m : Fin 7, dS m = 21 * s := by
      simp only [dS, Fin.sum_univ_seven]
      change 0 * s + 1 * s + 2 * s + 3 * s + 4 * s + 5 * s + 6 * s = 21 * s
      ring
    have hB_le_W : B ≤ W := by rw [hB_eq_rD, hrD_eq_Sdiag]; exact hSdiag_le_W
    have hB_mem : ∀ x : TameExt337, x ∈ B ↔ ∃ u : TameExt337, ord u ∧ x = r * u := by
      intro x; rw [hB_eq_rD]; exact hrD_iff x
    have hB_idx : B.relIndex W = 337 ^ (21 * s) := by
      rw [hB_eq_rD, hrD_eq_Sdiag, ← hsum_dS]; exact hSdiag_idx
    exact ⟨hB_le_W, hB_mem, hB_idx⟩
  exact ⟨hconv, hC_le_W, hC_lo, hC_hi, hsat⟩

end Conjectures.JoshiAbc.RedTeamOrderSaturation_aux

open Conjectures.JoshiAbc.RedTeamFreyOrbitRadicalObstruction_aux in
open Conjectures.JoshiAbc.RedTeamOrderSaturation_aux in
theorem Conjectures.JoshiAbc.RedTeamOrderSaturation :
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
              C ≤ W ∧ 337^(21*t) ≤ C.relIndex W ∧ C.relIndex W ≤ 337^(21*t+3) ∧
              ∀ s : ℕ, s ≤ t →
                let basis := fun i : Fin 7 => ((337:E)^s * π₀)^i.val
                let ord := fun x : E => ∃ a : Fin 7 → PadicInt 337, x = ∑ i : Fin 7, emb (a i)*basis i
                let B := (AddSubgroup.closure {x : E | ∃ u v : E, ord u ∧ v ∈ values ∧ x=u*v}).topologicalClosure
                B ≤ W ∧ (∀ x : E, x ∈ B ↔ ∃ u : E, ord u ∧ x=r*u) ∧ B.relIndex W = 337^(21*s) := by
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
  obtain ⟨hr_pos, hr14, hconv, hC_le_W, hC_lo, hC_hi, hsat⟩ :=
    full_orbit_order_saturation_at_t z₀ hz₀ t alpha hα q hq_factor'
  refine ⟨b, hb_prime, hab_le, hb_mod, hcop, q,
    ⟨hq0, hq1, he_s, hu_m, hu_ne, htate_eq⟩, hq_norm,
    (337 : TameExt337) ^ t * emb337 alpha * pi0, hr14, hr_pos, hconv, hC_le_W, hC_lo, hC_hi, hsat⟩
