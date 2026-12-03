import Mathlib

namespace Erdos819

open Finset Filter
open scoped BigOperators Topology

private lemma card_sumset_inter_le (A : Finset ℕ) (N : ℕ) :
    (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card ≤
      ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card := by
  refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
  have hsub : (A ×ˢ A).image (fun p => p.1 + p.2) ⊆
      ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).image (fun p => p.1 + p.2) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases le_total a b with h | h
    · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h⟩, add_comm b a⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma two_mul_card_le_filter (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card = A.card * A.card + A.card := by
  have hswap : ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card =
      ((A ×ˢ A).filter (fun p => p.2 ≤ p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpAB, hle⟩
      rcases Finset.mem_product.mp hpAB with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hle⟩
    · intro p _ q _ hpq
      ext
      · exact congrArg Prod.snd hpq
      · exact congrArg Prod.fst hpq
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqAB, hle⟩
      rcases Finset.mem_product.mp hqAB with ⟨hq1, hq2⟩
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hle⟩, rfl⟩
  have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq heq
      have hpe := (Finset.mem_filter.mp hp).2
      have hqe := (Finset.mem_filter.mp hq).2
      ext <;> omega
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have h1 : ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card =
      ∑ p ∈ A ×ˢ A, if p.1 ≤ p.2 then 1 else 0 := by
    rw [Finset.card_filter]
  have h2 : ((A ×ˢ A).filter (fun p => p.2 ≤ p.1)).card =
      ∑ p ∈ A ×ˢ A, if p.2 ≤ p.1 then 1 else 0 := by
    rw [Finset.card_filter]
  have h3 : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card =
      ∑ p ∈ A ×ˢ A, if p.1 = p.2 then 1 else 0 := by
    rw [Finset.card_filter]
  have hsum : (∑ p ∈ A ×ˢ A, if p.1 ≤ p.2 then 1 else 0) +
      (∑ p ∈ A ×ˢ A, if p.2 ≤ p.1 then 1 else 0) =
      (∑ _p ∈ A ×ˢ A, 1) + ∑ p ∈ A ×ˢ A, if p.1 = p.2 then 1 else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> omega
  have hcard : (∑ _p ∈ A ×ˢ A, 1) = A.card * A.card := by
    rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one]
  omega

private lemma upper_bound_f (N : ℕ) :
    2 * ((((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
      (fun A => (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card)).sup id) ≤
      Nat.sqrt N * Nat.sqrt N + Nat.sqrt N := by
  have hsup : (((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
      (fun A => (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card)).sup id ≤
      (Nat.sqrt N * Nat.sqrt N + Nat.sqrt N) / 2 := by
    refine Finset.sup_le fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
    have hAc : A.card = Nat.sqrt N := (Finset.mem_filter.mp hA).2
    have h1 := card_sumset_inter_le A N
    have h2 := two_mul_card_le_filter A
    rw [hAc] at h2
    dsimp only [id]
    omega
  have heven : 2 ∣ Nat.sqrt N * Nat.sqrt N + Nat.sqrt N := by
    rcases Nat.even_or_odd (Nat.sqrt N) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2 * k * k + k, ?_⟩; rw [hk]; ring
    · refine ⟨2 * k * k + 3 * k + 1, ?_⟩; rw [hk]; ring
  omega

private lemma upper_arith (N fN : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hup : 2 * fN ≤ Nat.sqrt N * Nat.sqrt N + Nat.sqrt N)
    (hsqrt : ⌈1 / (2 * ε)⌉₊ + 1 ≤ Nat.sqrt N) :
    (fN : ℝ) ≤ (1 / 2 + ε) * (N : ℝ) := by
  have hMreal : 1 / (2 * ε) ≤ (Nat.sqrt N : ℝ) := by
    have h1 : 1 / (2 * ε) ≤ (⌈1 / (2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / (2 * ε)⌉₊ + 1 : ℕ) : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hsqrt
    push_cast at h2
    linarith
  have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ 2 * ε * (N : ℝ) := by
    have hs_pos : 0 < (Nat.sqrt N : ℝ) := by
      have : 0 < 1 / (2 * ε) := by positivity
      linarith
    have h1 : 1 ≤ 2 * ε * (Nat.sqrt N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hMreal (show (0 : ℝ) ≤ 2 * ε by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc (Nat.sqrt N : ℝ) = 1 * (Nat.sqrt N : ℝ) := (one_mul _).symm
      _ ≤ (2 * ε * (Nat.sqrt N : ℝ)) * (Nat.sqrt N : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = 2 * ε * (Nat.sqrt N : ℝ) ^ 2 := by ring
      _ ≤ 2 * ε * (N : ℝ) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hupR : (2 : ℝ) * (fN : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) + (Nat.sqrt N : ℝ) := by
    exact_mod_cast hup
  have hsq' : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  linarith

private lemma upper_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
        (fun A => (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card)).sup id : ℕ) : ℝ) ≤
        (1 / 2 + ε) * (N : ℝ) := by
  let M₀ : ℕ := ⌈1 / (2 * ε)⌉₊ + 1
  refine eventually_atTop.mpr ⟨M₀ ^ 2, fun N hN => ?_⟩
  have hM : M₀ ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  exact upper_arith N _ ε hε (upper_bound_f N) hM

private lemma bose_sidon (p : ℕ) [Fact p.Prime] :
    ∃ S : Finset ℕ, S.card = p ∧ (∀ s ∈ S, s ≤ p ^ 2 - 2) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hp2_ge2p : 2 * p ≤ p ^ 2 := by nlinarith
  have hcardF : Nat.card (GaloisField p 2) = p ^ 2 :=
    GaloisField.card p 2 (by norm_num)
  have hcardU : Nat.card (GaloisField p 2)ˣ = p ^ 2 - 1 := by
    have : Fintype (GaloisField p 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardF]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hord_pos : 0 < orderOf g := by
    rw [hord]
    omega
  have hg_not_base : ∀ c : ZMod p, algebraMap (ZMod p) (GaloisField p 2) c ≠ (g : GaloisField p 2) := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, map_zero] at hc
      exact Units.ne_zero g hc.symm
    · have hpow : c ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
      have hpowF : (g : GaloisField p 2) ^ (p - 1) = 1 := by
        rw [← hc, ← map_pow, hpow, map_one]
      have hpowU : g ^ (p - 1) = 1 := by
        apply Units.ext
        push_cast
        exact hpowF
      have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpowU
      have hle : orderOf g ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
      rw [hord] at hle
      omega
  have hlin : ∀ c d : ZMod p,
      algebraMap (ZMod p) (GaloisField p 2) c +
        algebraMap (ZMod p) (GaloisField p 2) d * (g : GaloisField p 2) = 0 →
      c = 0 ∧ d = 0 := by
    intro c d hcd
    have hd0 : d = 0 := by
      by_contra hd
      have hmul : algebraMap (ZMod p) (GaloisField p 2) d * (g : GaloisField p 2) =
          algebraMap (ZMod p) (GaloisField p 2) (-c) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_right hcd
      have hinv : (g : GaloisField p 2) = algebraMap (ZMod p) (GaloisField p 2) (-c * d⁻¹) := by
        calc (g : GaloisField p 2) = (1 : GaloisField p 2) * (g : GaloisField p 2) := (one_mul _).symm
          _ = algebraMap (ZMod p) (GaloisField p 2) (d⁻¹ * d) * (g : GaloisField p 2) := by
              rw [inv_mul_cancel₀ hd, map_one]
          _ = algebraMap (ZMod p) (GaloisField p 2) d⁻¹ *
              (algebraMap (ZMod p) (GaloisField p 2) d * (g : GaloisField p 2)) := by
              rw [map_mul, mul_assoc]
          _ = algebraMap (ZMod p) (GaloisField p 2) d⁻¹ *
              algebraMap (ZMod p) (GaloisField p 2) (-c) := by rw [hmul]
          _ = algebraMap (ZMod p) (GaloisField p 2) (-c * d⁻¹) := by rw [← map_mul, mul_comm]
      exact hg_not_base (-c * d⁻¹) hinv.symm
    have hc0 : c = 0 := by
      rw [hd0, map_zero, zero_mul, add_zero] at hcd
      exact (RingHom.injective (algebraMap (ZMod p) (GaloisField p 2))) (by simpa using hcd)
    exact ⟨hc0, hd0⟩
  have hnz : ∀ a : ZMod p, algebraMap (ZMod p) (GaloisField p 2) a + (g : GaloisField p 2) ≠ 0 := by
    intro a ha
    have h := hlin a 1 (by simpa using ha)
    exact one_ne_zero h.2
  have hex : ∀ a : ZMod p, ∃ k : ℕ, k < p ^ 2 - 1 ∧
      (g ^ k : (GaloisField p 2)ˣ) =
        Units.mk0 (algebraMap (ZMod p) (GaloisField p 2) a + (g : GaloisField p 2)) (hnz a) := by
    intro a
    obtain ⟨m, hm⟩ := hg (Units.mk0
      (algebraMap (ZMod p) (GaloisField p 2) a + (g : GaloisField p 2)) (hnz a))
    have hordZ : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast hord_pos
    let r : ℤ := m % (orderOf g : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg m hordZ.ne'
    have hr_lt : r < (orderOf g : ℤ) := Int.emod_lt_of_pos m hordZ
    refine ⟨r.toNat, ?_, ?_⟩
    · rw [← hord]
      exact Int.toNat_lt hr_nonneg |>.mpr hr_lt
    · have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
      rw [← zpow_natCast g r.toNat, hcast]
      have hmod : g ^ r = g ^ m := by
        rw [zpow_eq_zpow_iff_modEq]
        exact Int.mod_modEq m (orderOf g : ℤ)
      exact hmod.trans hm
  let e : ZMod p → ℕ := fun a => (hex a).choose
  have he_lt : ∀ a : ZMod p, e a < p ^ 2 - 1 := fun a => (hex a).choose_spec.1
  have he_eq : ∀ a : ZMod p,
      ((g : GaloisField p 2) ^ e a) =
        algebraMap (ZMod p) (GaloisField p 2) a + (g : GaloisField p 2) := by
    intro a
    have h := congrArg Units.val (hex a).choose_spec.2
    simpa using h
  have he_inj : Function.Injective e := by
    intro a b hab
    have h1 : algebraMap (ZMod p) (GaloisField p 2) a + (g : GaloisField p 2) =
        algebraMap (ZMod p) (GaloisField p 2) b + (g : GaloisField p 2) := by
      rw [← he_eq a, ← he_eq b, hab]
    have h2 : algebraMap (ZMod p) (GaloisField p 2) a =
        algebraMap (ZMod p) (GaloisField p 2) b := add_right_cancel h1
    exact RingHom.injective (algebraMap (ZMod p) (GaloisField p 2)) h2
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, ZMod.card p]
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩
    have hlt := he_lt a
    omega
  · intro a ha b hb c hc d hd habcd
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨w, _, rfl⟩
    have hprod : (algebraMap (ZMod p) (GaloisField p 2) x + (g : GaloisField p 2)) *
          (algebraMap (ZMod p) (GaloisField p 2) y + (g : GaloisField p 2)) =
        (algebraMap (ZMod p) (GaloisField p 2) z + (g : GaloisField p 2)) *
          (algebraMap (ZMod p) (GaloisField p 2) w + (g : GaloisField p 2)) := by
      rw [← he_eq x, ← he_eq y, ← he_eq z, ← he_eq w, ← pow_add, ← pow_add, habcd]
    have hdiff : algebraMap (ZMod p) (GaloisField p 2) (x * y - z * w) +
        algebraMap (ZMod p) (GaloisField p 2) (x + y - z - w) * (g : GaloisField p 2) = 0 := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hprod
    obtain ⟨hxy, hs⟩ := hlin _ _ hdiff
    have hxy' : x * y = z * w := sub_eq_zero.mp hxy
    have hs' : x + y = z + w := by
      have : x + y - (z + w) = 0 := by linear_combination hs
      exact sub_eq_zero.mp this
    have hfac : (x - z) * (x - w) = 0 := by
      calc (x - z) * (x - w) = x ^ 2 - (z + w) * x + z * w := by ring
        _ = x ^ 2 - (x + y) * x + x * y := by rw [hs', hxy']
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with hxz | hxw
    · have hx : x = z := sub_eq_zero.mp hxz
      have hy : y = w := by rw [hx] at hs'; exact add_left_cancel hs'
      left; exact ⟨congrArg e hx, congrArg e hy⟩
    · have hx : x = w := sub_eq_zero.mp hxw
      have hy : y = z := by rw [hx, add_comm z w] at hs'; exact add_left_cancel hs'
      right; exact ⟨congrArg e hx, congrArg e hy⟩

private lemma two_mul_lower_of_prime (N p : ℕ) (hp : p.Prime) (hN : 4 * p ^ 2 + 1 ≤ N) :
    3 * p ^ 2 - p ≤ 2 * ((((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
      (fun A => (((A ×ˢ A).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card)).sup id) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sq : p ≤ p ^ 2 := by nlinarith
  have hp_4 : 4 ≤ p ^ 2 := by nlinarith
  have hpp : p * p = p ^ 2 := (sq p).symm
  obtain ⟨S, hScard, hSbound, hSidon⟩ := bose_sidon p
  let A1 : Finset ℕ := S.image (fun s => s + 1)
  let A2 : Finset ℕ := S.image (fun s => 3 * p ^ 2 + 1 - s)
  have hA1_card : A1.card = p := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), hScard]
  have hA2_inj : Set.InjOn (fun s => 3 * p ^ 2 + 1 - s) (S : Set ℕ) := by
    intro a ha b hb h
    dsimp only at h
    have ha' := hSbound a ha
    have hb' := hSbound b hb
    omega
  have hA2_card : A2.card = p := by
    rw [Finset.card_image_of_injOn hA2_inj, hScard]
  have hA1_range : ∀ x ∈ A1, 1 ≤ x ∧ x ≤ p ^ 2 - 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hs' := hSbound s hs
    omega
  have hA2_range : ∀ y ∈ A2, 2 * p ^ 2 + 3 ≤ y ∧ y ≤ 3 * p ^ 2 + 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    have hs' := hSbound s hs
    omega
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hA1_range x hx1
    have h2 := hA2_range x hx2
    omega
  have hA12_sub : A1 ∪ A2 ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with h1 | h2
    · have := hA1_range x h1; omega
    · have := hA2_range x h2; omega
  have hA12_card : (A1 ∪ A2).card = 2 * p := by
    rw [Finset.card_union_of_disjoint hdisj12, hA1_card, hA2_card]
    ring
  have h2p_le_sqrt : 2 * p ≤ Nat.sqrt N := by
    refine Nat.le_sqrt.mpr ?_
    calc (2 * p) * (2 * p) = 4 * p ^ 2 := by ring
      _ ≤ N := by omega
  have hrem_card : Nat.sqrt N - 2 * p ≤ (Finset.Icc 1 N \ (A1 ∪ A2)).card := by
    rw [Finset.card_sdiff_of_subset hA12_sub, Nat.card_Icc, hA12_card]
    have hsN : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    omega
  obtain ⟨A3, hA3_sub, hA3_card⟩ := Finset.exists_subset_card_eq hrem_card
  let A : Finset ℕ := (A1 ∪ A2) ∪ A3
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    refine Finset.union_subset hA12_sub ?_
    exact hA3_sub.trans Finset.sdiff_subset
  have hdisj123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_right]
    intro x hx
    exact (Finset.mem_sdiff.mp (hA3_sub hx)).2
  have hA_card : A.card = Nat.sqrt N := by
    rw [Finset.card_union_of_disjoint hdisj123, hA12_card, hA3_card]
    omega
  have hA_mem : A ∈ (Finset.Icc 1 N).powerset.filter (fun X => X.card = Nat.sqrt N) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_card⟩
  let B1 : Finset ℕ := (A1 ×ˢ A1).image (fun q => q.1 + q.2)
  let B2 : Finset ℕ := (A1 ×ˢ A2).image (fun q => q.1 + q.2)
  have hB1_range : ∀ z ∈ B1, 2 ≤ z ∧ z ≤ 2 * p ^ 2 - 2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have h1 := hA1_range a ha
    have h2 := hA1_range b hb
    omega
  have hB2_range : ∀ z ∈ B2, 2 * p ^ 2 + 4 ≤ z ∧ z ≤ 4 * p ^ 2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have h1 := hA1_range a ha
    have h2 := hA2_range b hb
    omega
  have hdisjB : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := hB1_range z hz1
    have h2 := hB2_range z hz2
    omega
  have hB_sub : B1 ∪ B2 ⊆ ((A ×ˢ A).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N := by
    intro z hz
    rw [Finset.mem_inter, Finset.mem_Icc]
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · rcases Finset.mem_image.mp hz1 with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have haA : a ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      have hbA : b ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ hb)
      have hr := hB1_range (a + b) hz1
      exact ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haA, hbA⟩, rfl⟩, by omega⟩
    · rcases Finset.mem_image.mp hz2 with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have haA : a ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      have hbA : b ∈ A := Finset.mem_union_left _ (Finset.mem_union_right _ hb)
      have hr := hB2_range (a + b) hz2
      exact ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haA, hbA⟩, rfl⟩, by omega⟩
  have hB1_lower : p ^ 2 + p ≤ 2 * B1.card := by
    let P1 := (S ×ˢ S).filter (fun q => q.1 ≤ q.2)
    have hP1_card : 2 * P1.card = p ^ 2 + p := by
      have h0 := two_mul_card_le_filter S
      rw [hScard, hpp] at h0
      exact h0
    have hP1_sub : P1.image (fun q => (q.1 + 1) + (q.2 + 1)) ⊆ B1 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hxy).1 with ⟨hx, hy⟩
      exact Finset.mem_image.mpr ⟨(x + 1, y + 1),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩, rfl⟩
    have hP1_inj : Set.InjOn (fun q : ℕ × ℕ => (q.1 + 1) + (q.2 + 1)) (P1 : Set (ℕ × ℕ)) := by
      intro ⟨x, y⟩ hxy ⟨u, v⟩ huv heq
      dsimp only at heq
      have hxyF := Finset.mem_filter.mp hxy
      have huvF := Finset.mem_filter.mp huv
      rcases Finset.mem_product.mp hxyF.1 with ⟨hx, hy⟩
      rcases Finset.mem_product.mp huvF.1 with ⟨hu, hv⟩
      have hle1 : x ≤ y := hxyF.2
      have hle2 : u ≤ v := huvF.2
      have heq' : x + y = u + v := by omega
      rcases hSidon x hx y hy u hu v hv heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · have hxy_eq : x = y := by omega
        subst hxy_eq
        rfl
    have hc := (Finset.card_image_of_injOn hP1_inj).symm.le.trans (Finset.card_le_card hP1_sub)
    omega
  have hB2_lower : p ^ 2 - p ≤ B2.card := by
    have hP2_sub : S.offDiag.image (fun q => (q.1 + 1) + (3 * p ^ 2 + 1 - q.2)) ⊆ B2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, _⟩
      exact Finset.mem_image.mpr ⟨(x + 1, 3 * p ^ 2 + 1 - y),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩, rfl⟩
    have hP2_inj : Set.InjOn (fun q : ℕ × ℕ => (q.1 + 1) + (3 * p ^ 2 + 1 - q.2))
        (S.offDiag : Set (ℕ × ℕ)) := by
      intro ⟨x, y⟩ hxy ⟨u, v⟩ huv heq
      dsimp only at heq
      rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
      rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, _⟩
      have hy' := hSbound y hy
      have hv' := hSbound v hv
      have heq' : x + v = u + y := by omega
      rcases hSidon x hx v hv u hu y hy heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hne rfl)
    have hcard_off : S.offDiag.card = p ^ 2 - p := by
      rw [Finset.offDiag_card, hScard, hpp]
    rw [← hcard_off, ← Finset.card_image_of_injOn hP2_inj]
    exact Finset.card_le_card hP2_sub
  have hcardA : B1.card + B2.card ≤
      ((((Finset.Icc 1 N).powerset.filter (fun X => X.card = Nat.sqrt N)).image
        (fun X => (((X ×ˢ X).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card)).sup id) := by
    have h1 : B1.card + B2.card = (B1 ∪ B2).card := (Finset.card_union_of_disjoint hdisjB).symm
    have h2 : (B1 ∪ B2).card ≤ (((A ×ˢ A).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card :=
      Finset.card_le_card hB_sub
    have h3 : (((A ×ˢ A).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card ≤
        ((((Finset.Icc 1 N).powerset.filter (fun X => X.card = Nat.sqrt N)).image
          (fun X => (((X ×ˢ X).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card)).sup id) := by
      have hmem : (((A ×ˢ A).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card ∈
          ((Finset.Icc 1 N).powerset.filter (fun X => X.card = Nat.sqrt N)).image
            (fun X => (((X ×ˢ X).image (fun q => q.1 + q.2)) ∩ Finset.Icc 1 N).card) :=
        Finset.mem_image_of_mem _ hA_mem
      exact Finset.le_sup (f := id) hmem
    omega
  omega

private lemma pnt_ratio :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx1 : 1 < x := lt_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hx
    exact div_ne_zero (by linarith) (Real.log_pos hx1).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  refine h.congr (fun x => ?_)
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]

private lemma prime_in_short_interval (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * (M : ℝ) < (p : ℝ) ∧ p ≤ M := by
  let η : ℝ := δ / 4
  have hη : 0 < η := by positivity
  have h_low_x : ∀ᶠ x : ℝ in atTop, (1 - η) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have hball := pnt_ratio.eventually (Metric.ball_mem_nhds (1 : ℝ) hη)
    filter_upwards [hball, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    rw [Real.dist_eq, abs_lt] at hx
    have hge : 1 - η ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x := by linarith
    have hm := mul_le_mul_of_nonneg_right hge (div_nonneg hx0.le hlog.le)
    calc (1 - η) * x / Real.log x = (1 - η) * (x / Real.log x) := by ring
      _ ≤ ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) * (x / Real.log x) := hm
      _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by field_simp
  have h_hi_x : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + η) * x / Real.log x := by
    have hball := pnt_ratio.eventually (Metric.ball_mem_nhds (1 : ℝ) hη)
    filter_upwards [hball, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    rw [Real.dist_eq, abs_lt] at hx
    have hle : (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x ≤ 1 + η := by linarith
    have hm := mul_le_mul_of_nonneg_right hle (div_nonneg hx0.le hlog.le)
    calc (Nat.primeCounting ⌊x⌋₊ : ℝ) =
          ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) * (x / Real.log x) := by field_simp
      _ ≤ (1 + η) * (x / Real.log x) := hm
      _ = (1 + η) * x / Real.log x := by ring
  have h_low_M : ∀ᶠ M : ℕ in atTop,
      (1 - η) * (M : ℝ) / Real.log (M : ℝ) ≤ (Nat.primeCounting M : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h_low_x] with M hM
    simpa [Nat.floor_natCast] using hM
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h_scale : Tendsto (fun M : ℕ => (1 - δ) * (M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h1δ_pos
  have h_hi_M : ∀ᶠ M : ℕ in atTop,
      (Nat.primeCounting ⌊(1 - δ) * (M : ℝ)⌋₊ : ℝ) ≤
        (1 + η) * ((1 - δ) * (M : ℝ)) / Real.log ((1 - δ) * (M : ℝ)) :=
    h_scale.eventually h_hi_x
  have h_log_M : ∀ᶠ M : ℕ in atTop,
      (1 - δ / 2) * Real.log (M : ℝ) ≤ Real.log ((1 - δ) * (M : ℝ)) ∧ 2 ≤ (M : ℝ) := by
    have hlog_inf : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hbig : ∀ᶠ M : ℕ in atTop,
        (-2 * Real.log (1 - δ)) / δ ≤ Real.log (M : ℝ) ∧ 2 ≤ (M : ℝ) :=
      (hlog_inf.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop 2)
    filter_upwards [hbig] with M ⟨hl, hM2⟩
    refine ⟨?_, hM2⟩
    have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
    rw [Real.log_mul h1δ_pos.ne' hM0.ne']
    have hmul : -Real.log (1 - δ) ≤ (δ / 2) * Real.log (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ δ / 2 by positivity)
      have hsimp : δ / 2 * ((-2 * Real.log (1 - δ)) / δ) = -Real.log (1 - δ) := by
        field_simp
      linarith
    linarith
  filter_upwards [h_low_M, h_hi_M, h_log_M] with M hlo hhi ⟨hlog_cmp, hM2⟩
  have hM0 : 0 < (M : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < (1 - δ / 2) * Real.log (M : ℝ) := by
    have : 0 < 1 - δ / 2 := by linarith
    positivity
  have hdiv : (1 + η) * ((1 - δ) * (M : ℝ)) / Real.log ((1 - δ) * (M : ℝ)) ≤
      (1 + η) * ((1 - δ) * (M : ℝ)) / ((1 - δ / 2) * Real.log (M : ℝ)) := by
    refine div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog_cmp
  have hcoef : (1 + η) * (1 - δ) < (1 - η) * (1 - δ / 2) := by
    have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ0
    dsimp [η]
    nlinarith
  have hstrict : (1 + η) * ((1 - δ) * (M : ℝ)) / ((1 - δ / 2) * Real.log (M : ℝ)) <
      (1 - η) * (M : ℝ) / Real.log (M : ℝ) := by
    have h1m : 0 < 1 - δ / 2 := by linarith
    rw [div_lt_div_iff₀ hlog2_pos hlog_pos]
    have hlt := mul_lt_mul_of_pos_right hcoef (mul_pos hM0 (sq_pos_of_pos hlog_pos))
    nlinarith [hlt]
  have hcountR : (Nat.primeCounting ⌊(1 - δ) * (M : ℝ)⌋₊ : ℝ) < (Nat.primeCounting M : ℝ) :=
    lt_of_le_of_lt (hhi.trans hdiv) (lt_of_lt_of_le hstrict hlo)
  have hcount : Nat.primeCounting ⌊(1 - δ) * (M : ℝ)⌋₊ < Nat.primeCounting M := by
    exact_mod_cast hcountR
  have ha : Nat.primeCounting ⌊(1 - δ) * (M : ℝ)⌋₊ =
      ((Finset.range (⌊(1 - δ) * (M : ℝ)⌋₊ + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hb : Nat.primeCounting M = ((Finset.range (M + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [ha, hb] at hcount
  have hsub : ¬ ((Finset.range (M + 1)).filter Nat.Prime ⊆
      (Finset.range (⌊(1 - δ) * (M : ℝ)⌋₊ + 1)).filter Nat.Prime) := by
    intro hle
    exact absurd (Finset.card_le_card hle) (by omega)
  rw [Finset.not_subset] at hsub
  obtain ⟨p, hpB, hpA⟩ := hsub
  rw [Finset.mem_filter, Finset.mem_range] at hpB hpA
  have hp_gt : ⌊(1 - δ) * (M : ℝ)⌋₊ < p := by
    by_contra hle
    exact hpA ⟨by omega, hpB.2⟩
  refine ⟨p, hpB.2, ?_, by omega⟩
  have h1 : (⌊(1 - δ) * (M : ℝ)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
  have h2 : (1 - δ) * (M : ℝ) < (⌊(1 - δ) * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

private lemma lower_arith (N M p fN : ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ4 : δ ≤ 1 / 4) (hδε : δ ≤ ε / 2)
    (hN_lo : 4 * M ^ 2 ≤ N) (hN_hi : N ≤ 4 * M ^ 2 + 8 * M + 7)
    (hp2 : 2 ≤ p) (hp_lo : (1 - δ) * (M : ℝ) < (p : ℝ)) (hp_hi : p ≤ M)
    (hM_eps : 16 / ε ≤ (M : ℝ)) (hM1 : 1 ≤ M)
    (h2low : 3 * p ^ 2 - p ≤ 2 * fN) :
    (3 / 8 - ε) * (N : ℝ) ≤ (fN : ℝ) := by
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hlowR : 3 * (p : ℝ) ^ 2 - (p : ℝ) ≤ 2 * (fN : ℝ) := by
    have : ((3 * p ^ 2 - p : ℕ) : ℝ) = 3 * (p : ℝ) ^ 2 - (p : ℝ) := by
      rw [Nat.cast_sub (by nlinarith)]
      push_cast
      ring
    rw [← this]
    exact_mod_cast h2low
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hM_nonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hp_sq_lo : (1 - δ) ^ 2 * (M : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hmul : (1 - δ) * (M : ℝ) ≤ (p : ℝ) := hp_lo.le
    have hsq := pow_le_pow_left₀ (mul_nonneg h1δ_pos.le hM_nonneg) hmul 2
    rwa [mul_pow] at hsq
  have hp_cast : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_hi
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hN_hiR : (N : ℝ) ≤ 4 * (M : ℝ) ^ 2 + 8 * (M : ℝ) + 7 := by exact_mod_cast hN_hi
  have h4M2R : 4 * (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hεM : 16 ≤ ε * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_eps hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have htail : 4 * (M : ℝ) + 3 ≤ (5 / 8) * ε * (N : ℝ) := by
    have h1 : 40 * (M : ℝ) ≤ (5 / 2) * (ε * (M : ℝ)) * (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hεM hM_nonneg
      nlinarith
    have h2 : (5 / 2) * (ε * (M : ℝ)) * (M : ℝ) ≤ (5 / 8) * ε * (N : ℝ) := by
      nlinarith
    linarith
  have hδ0' : 0 ≤ δ := by
    have hlt : (1 - δ) * (M : ℝ) < (M : ℝ) := lt_of_lt_of_le hp_lo hp_cast
    nlinarith
  have hcoef : 3 / 8 - (3 / 8) * ε ≤ 3 / 8 * (1 - δ) ^ 2 := by
    nlinarith [sq_nonneg δ]
  have h1δ_le1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hstep1 : 3 / 8 * (1 - δ) ^ 2 * (4 * (M : ℝ) ^ 2) ≤ (fN : ℝ) + (M : ℝ) / 2 := by
    have h1 : (3 * (p : ℝ) ^ 2 - (p : ℝ)) / 2 ≤ (fN : ℝ) := by linarith
    have h2 : 3 / 8 * (1 - δ) ^ 2 * (4 * (M : ℝ) ^ 2) ≤ (3 * (p : ℝ) ^ 2) / 2 := by linarith
    linarith
  have hstep2 : (3 / 8 - (3 / 8) * ε) * (N : ℝ) ≤ 3 / 8 * (1 - δ) ^ 2 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef hN_nonneg
  have hstep3 : 3 / 8 * (1 - δ) ^ 2 * (8 * (M : ℝ) + 7) ≤ 3 / 8 * (8 * (M : ℝ) + 7) := by
    have : 0 ≤ 8 * (M : ℝ) + 7 := by positivity
    nlinarith
  have hstep4 : 3 / 8 * (1 - δ) ^ 2 * (N : ℝ) ≤
      3 / 8 * (1 - δ) ^ 2 * (4 * (M : ℝ) ^ 2) + 3 / 8 * (1 - δ) ^ 2 * (8 * (M : ℝ) + 7) := by
    have hnn : 0 ≤ 3 / 8 * (1 - δ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hN_hiR hnn
    linarith
  linarith

private lemma lower_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (3 / 8 - ε) * (N : ℝ) ≤
        (((((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
          (fun A => (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card)).sup id : ℕ) : ℝ) := by
  let δ : ℝ := min (1 / 4) (ε / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hδ1 : δ < 1 := by linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (prime_in_short_interval δ hδ0 hδ1)
  let M₁ : ℕ := max M₀ (⌈16 / ε⌉₊ + 1)
  refine eventually_atTop.mpr ⟨4 * M₁ ^ 2 + 1, fun N hN => ?_⟩
  let M : ℕ := Nat.sqrt ((N - 1) / 4)
  have hM_ge_M₁ : M₁ ≤ M := by
    refine Nat.le_sqrt.mpr ?_
    have hM1sq : M₁ * M₁ = M₁ ^ 2 := (sq M₁).symm
    rw [hM1sq]
    omega
  have hM_ge_M₀ : M₀ ≤ M := (le_max_left _ _).trans hM_ge_M₁
  have hM_ge_eps : ⌈16 / ε⌉₊ + 1 ≤ M := (le_max_right _ _).trans hM_ge_M₁
  obtain ⟨p, hp_prime, hp_lo, hp_hi⟩ := hM₀ M hM_ge_M₀
  have h4M2 : 4 * M ^ 2 + 1 ≤ N := by
    have hsq : M * M ≤ (N - 1) / 4 := Nat.sqrt_le ((N - 1) / 4)
    have hMsq : M * M = M ^ 2 := (sq M).symm
    omega
  have h4p2 : 4 * p ^ 2 + 1 ≤ N := by
    have : p ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hp_hi 2
    omega
  have hN_hi : N ≤ 4 * M ^ 2 + 8 * M + 7 := by
    have hlt : (N - 1) / 4 < (M + 1) * (M + 1) := Nat.lt_succ_sqrt ((N - 1) / 4)
    have hsq : (M + 1) * (M + 1) = M ^ 2 + 2 * M + 1 := by ring
    omega
  have hM_eps : 16 / ε ≤ (M : ℝ) := by
    have h1 : 16 / ε ≤ (⌈16 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈16 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_eps
    push_cast at h2
    linarith
  have hM1 : 1 ≤ M := lt_of_lt_of_le (Nat.succ_pos _) hM_ge_eps
  exact lower_arith N M p _ ε δ hε hδ4 hδε (by omega) hN_hi hp_prime.two_le hp_lo hp_hi
    hM_eps hM1 (two_mul_lower_of_prime N p hp_prime h4p2)

private lemma f_eq (N : ℕ) :
    (open scoped Classical in
    letI := Classical.propDecidable;
    (((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
      (fun A => (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card)).sup id) =
    ((((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
      (fun A => (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc 1 N).card)).sup id) := by
  convert rfl

end Erdos819

theorem Conjectures.Erdos.P819 :
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (N : ℕ) := (((Finset.Icc 1 N).powerset.filter (fun A => A.card = Nat.sqrt N)).image
  (fun A => (((A ×ˢ A).image (fun p => p.1+p.2)) ∩ Finset.Icc 1 N).card)).sup id;
∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (3/8-ε)*(N : ℝ) ≤ f N ∧ (f N : ℝ) ≤ (1/2+ε)*N
) := by
  dsimp only
  intro ε hε
  filter_upwards [Erdos819.lower_eventually ε hε, Erdos819.upper_eventually ε hε] with N hlo hhi
  rw [Erdos819.f_eq N]
  exact ⟨hlo, hhi⟩
