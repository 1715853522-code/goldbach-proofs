import Conjectures.Goldbach.DigitalSparseWeightSlices

section
/-!
Generalizes the binomial and exceptional-modulus estimates of ant39140 in
`DigitalSparseWeightSlices.lean` (goldbach-proofs, Apache-2.0) to every fixed interior filling.
The original estimates adapt James Cumberbatch's digitally restricted exceptional-set method,
arXiv:2402.07921v1 (CC BY 4.0).
-/

open scoped BigOperators Classical Topology
open Finset Filter MeasureTheory intervalIntegral
open Conjectures.Goldbach.DigitalSparseWeightSlices_aux

namespace DigitalInterior

lemma choose_sub_le {e : ℝ} {k j r u : ℕ} (hk4 : 4 ≤ k) (he : 0 < e) (heh : e ≤ 1 / 2)
    (hlo : e * (k : ℝ) ≤ j) (hhi : (j : ℝ) ≤ (1 - e) * k)
    (hr : r ≤ k) (hur : u ≤ r) (huj : u ≤ j) :
    (Nat.choose (k - r) (j - u) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (1 - e) ^ r * (Nat.choose k j : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hk4)
  have hej : (0 : ℝ) < j := (mul_pos he hk0).trans_le hlo
  have hj1 : 1 ≤ j := Nat.cast_pos.mp hej
  have hjkR : (j : ℝ) < k := hhi.trans_lt (by nlinarith only [mul_pos he hk0])
  have hjk : j < k := by exact_mod_cast hjkR
  have hbase : 0 < 1 - e := sub_pos.mpr (heh.trans_lt (by norm_num))
  by_cases hjhi : j - u ≤ k - r
  · let p : ℝ := (j : ℝ) / k
    let q : ℝ := ((k - j : ℕ) : ℝ) / k
    have hp0 : 0 ≤ p := by dsimp [p]; positivity
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hpmax : p ≤ 1 - e := (div_le_iff₀ hk0).2 hhi
    have hqmax : q ≤ 1 - e := by
      dsimp [q]
      rw [div_le_iff₀ hk0, Nat.cast_sub hjk.le]
      nlinarith only [hlo]
    have hpq : p + q = 1 := by
      dsimp [p, q]
      have hsub : (j : ℝ) + ((k - j : ℕ) : ℝ) = k := by exact_mod_cast Nat.add_sub_of_le hjk.le
      rw [← add_div, hsub, div_self hk0.ne']
    have hsingle : (Nat.choose (k - r) (j - u) : ℝ) * p ^ (j - u) * q ^ ((k - r) - (j - u)) ≤ 1 := by
      have hmem : j - u ∈ Finset.range ((k - r) + 1) := Finset.mem_range.mpr (by omega)
      calc
        (Nat.choose (k - r) (j - u) : ℝ) * p ^ (j - u) * q ^ ((k - r) - (j - u))
          ≤ ∑ m ∈ Finset.range ((k - r) + 1),
              (Nat.choose (k - r) m : ℝ) * p ^ m * q ^ ((k - r) - m) :=
            Finset.single_le_sum
              (f := fun m => (Nat.choose (k - r) m : ℝ) * p ^ m * q ^ ((k - r) - m))
              (fun m _ => by positivity) hmem
        _ = ∑ m ∈ Finset.range ((k - r) + 1),
              p ^ m * q ^ ((k - r) - m) * (Nat.choose (k - r) m : ℝ) :=
            Finset.sum_congr rfl fun m _ => by ring
        _ = (p + q) ^ (k - r) := (add_pow p q (k - r)).symm
        _ = 1 := by rw [hpq, one_pow]
    have hpow_r : p ^ u * q ^ (r - u) ≤ (1 - e) ^ r := by
      calc
        p ^ u * q ^ (r - u) ≤ (1 - e) ^ u * (1 - e) ^ (r - u) :=
          mul_le_mul (pow_le_pow_left₀ hp0 hpmax u) (pow_le_pow_left₀ hq0 hqmax (r - u))
            (pow_nonneg hq0 _) (by positivity)
        _ = (1 - e) ^ r := by rw [← pow_add, Nat.add_sub_of_le hur]
    have hp_split : p ^ j = p ^ u * p ^ (j - u) := by
      rw [← pow_add, Nat.add_sub_of_le huj]
    have hq_split : q ^ (k - j) = q ^ (r - u) * q ^ ((k - r) - (j - u)) := by
      rw [← pow_add]
      congr 1
      omega
    have hprod : (Nat.choose (k - r) (j - u) : ℝ) * (p ^ j * q ^ (k - j)) ≤ (1 - e) ^ r := by
      calc
        (Nat.choose (k - r) (j - u) : ℝ) * (p ^ j * q ^ (k - j))
          = (p ^ u * q ^ (r - u)) *
              ((Nat.choose (k - r) (j - u) : ℝ) * p ^ (j - u) * q ^ ((k - r) - (j - u))) := by
            rw [hp_split, hq_split]
            ring
        _ ≤ (1 - e) ^ r * 1 :=
          mul_le_mul hpow_r hsingle (by positivity) (by positivity)
        _ = (1 - e) ^ r := mul_one _
    have hmode := one_le_mode_mass hj1 hjk
    change 1 ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) * p ^ j * q ^ (k - j) at hmode
    nlinarith [mul_le_mul_of_nonneg_left hmode (show 0 ≤ (1 - e) ^ r by positivity),
      mul_le_mul_of_nonneg_left hprod (show 0 ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) by positivity)]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    positivity

lemma multiples_in_weightSlice_le {e : ℝ} {b k j r q : ℕ} (hb : 2 ≤ b)
    (hk4 : 4 ≤ k) (he : 0 < e) (heh : e ≤ 1 / 2)
    (hlo : e * (k : ℝ) ≤ j) (hhi : (j : ℝ) ≤ (1 - e) * k)
    (hr : r ≤ k) (hq : b ^ r ≤ q) :
    (((weightSlice b k j).filter (fun n => q ∣ n)).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - e) ^ r * ((weightSlice b k j).card : ℝ) := by
  have hbase : 0 < 1 - e := sub_pos.mpr (heh.trans_lt (by norm_num))
  let Z := (weightSlice b k j).filter (fun n => q ∣ n)
  let U := (Finset.range (r + 1)).biUnion (fun u =>
    if u ≤ j then weightSlice b (k - r) (j - u) else ∅)
  have hmap : Set.MapsTo (fun n => n / b ^ r) (Z : Set ℕ) (U : Set ℕ) := by
    intro n hn
    have hnw : n ∈ weightSlice b k j := (Finset.mem_filter.mp hn).1
    rw [weightSlice_eq_image hb, Finset.mem_image] at hnw
    obtain ⟨I, hI, rfl⟩ := hnw
    obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
    let I_lo := I.filter (fun i => i < r)
    let I_hi := (I.filter (fun i => r ≤ i)).image (fun i => i - r)
    have hsplit : evalDigits b I = evalDigits b I_lo + evalDigits b I_hi * b ^ r := by
      have hp : evalDigits b I = evalDigits b I_lo + evalDigits b (I.filter (fun i => r ≤ i)) := by
        unfold evalDigits
        exact (Finset.sum_filter_add_sum_filter_not I (fun i => i < r) (fun i => b ^ i)).symm.trans
          (by congr 2; ext i; simp)
      rw [hp]
      congr 1
      unfold evalDigits
      rw [Finset.sum_image (by
        intro x hx y hy hxy
        dsimp at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hri : r ≤ i := (Finset.mem_filter.mp hi).2
      rw [← pow_add, Nat.sub_add_cancel hri]
    have hlt : evalDigits b I_lo < b ^ r :=
      evalDigits_lt_pow hb (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    have hdiv : evalDigits b I / b ^ r = evalDigits b I_hi := by
      rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos (by omega) r), Nat.div_eq_of_lt hlt, zero_add]
    have hu_le_r : I_lo.card ≤ r := by
      calc
        I_lo.card ≤ (Finset.range r).card :=
          Finset.card_le_card (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        _ = r := Finset.card_range r
    have hu_le_j : I_lo.card ≤ j :=
      (Finset.card_le_card (Finset.filter_subset _ I)).trans_eq hIcard
    have hcard_hi : I_hi.card = j - I_lo.card := by
      have hsum_card : I_lo.card + (I.filter (fun i => r ≤ i)).card = j := by
        have hc := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => i < r)
        have hfeq : I.filter (fun i => ¬ i < r) = I.filter (fun i => r ≤ i) := by
          ext i; simp
        rw [hfeq, hIcard] at hc
        exact hc
      have hinj_card : I_hi.card = (I.filter (fun i => r ≤ i)).card :=
        Finset.card_image_of_injOn (by
          intro x hx y hy hxy
          dsimp at hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          omega)
      omega
    have hsub_hi : I_hi ⊆ Finset.range (k - r) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hik : i < k := Finset.mem_range.mp (hIsub (Finset.mem_filter.mp hi).1)
      have hri : r ≤ i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    change evalDigits b I / b ^ r ∈ U
    rw [hdiv]
    refine Finset.mem_biUnion.mpr ⟨I_lo.card, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [hu_le_j, ite_true, weightSlice_eq_image hb, Finset.mem_image, Finset.mem_powersetCard]
    exact ⟨I_hi, ⟨hsub_hi, hcard_hi⟩, rfl⟩
  have hinj : Set.InjOn (fun n => n / b ^ r) (Z : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hqx : q ∣ x := (Finset.mem_filter.mp hx).2
    have hqy : q ∣ y := (Finset.mem_filter.mp hy).2
    obtain ⟨P, hP⟩ : ∃ P : ℕ, b ^ r * (y / b ^ r) = P := ⟨b ^ r * (y / b ^ r), rfl⟩
    obtain ⟨Rx, hRx⟩ : ∃ Rx : ℕ, x % b ^ r = Rx := ⟨x % b ^ r, rfl⟩
    obtain ⟨Ry, hRy⟩ : ∃ Ry : ℕ, y % b ^ r = Ry := ⟨y % b ^ r, rfl⟩
    have hx_eq : P + Rx = x := by
      rw [← hP, ← hRx, ← hxy]
      exact Nat.div_add_mod x (b ^ r)
    have hy_eq : P + Ry = y := by
      rw [← hP, ← hRy]
      exact Nat.div_add_mod y (b ^ r)
    have hrx : Rx < b ^ r := hRx ▸ Nat.mod_lt x (pow_pos (by omega) r)
    have hry : Ry < b ^ r := hRy ▸ Nat.mod_lt y (pow_pos (by omega) r)
    by_cases hle : x ≤ y
    · have hsub : y - x < q := by omega
      have hdvd : q ∣ y - x := Nat.dvd_sub hqy hqx
      have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub
      omega
    · have hsub : x - y < q := by omega
      have hdvd : q ∣ x - y := Nat.dvd_sub hqx hqy
      have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub
      omega
  have hcard_le : Z.card ≤ U.card := Finset.card_le_card_of_injOn _ hmap hinj
  have hU_le : (U.card : ℝ) ≤
      ∑ _u ∈ Finset.range (r + 1), ((k + 1 : ℕ) : ℝ) * (1 - e) ^ r * (Nat.choose k j : ℝ) := by
    have h1 : (U.card : ℝ) ≤ ∑ u ∈ Finset.range (r + 1),
        ((if u ≤ j then weightSlice b (k - r) (j - u) else ∅).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans (Finset.sum_le_sum fun u hu => ?_)
    have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    by_cases huj : u ≤ j
    · simp only [huj, ite_true, card_weightSlice hb]
      exact DigitalInterior.choose_sub_le hk4 he heh hlo hhi hr hur huj
    · simp only [huj, ite_false, Finset.card_empty, Nat.cast_zero]
      positivity
  rw [card_weightSlice hb]
  calc
    (Z.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ _u ∈ Finset.range (r + 1), ((k + 1 : ℕ) : ℝ) * (1 - e) ^ r * (Nat.choose k j : ℝ) := hU_le
    _ = ((k + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - e) ^ r * (Nat.choose k j : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

open GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachWeightedMajorResidual GoldbachSignedPairs
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

lemma major_exc_slice_card_le (C_cut : GoldbachMajorCutoff)
    {b k j H N_modes X : ℕ} {L e : ℝ} (hb : 2 ≤ b) (hH : 0 < H)
    (hk4 : 4 ≤ k) (he : 0 < e) (heh : e ≤ 1 / 2)
    (hlo : e * (k : ℝ) ≤ j) (hhi : (j : ℝ) ≤ (1 - e) * k)
    (hX1 : 1 ≤ X)
    (hModes : (@cappedGlobalModes C_cut X L).card ≤ N_modes)
    (hScale : (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ)) :
    (((weightSlice b k j).filter (fun m =>
      (X : ℝ) ^ (81 / 400 : ℝ) <
        (classModulus (@cappedGlobalModes C_cut X L) globalLevel H m : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - e) ^ (k / 12) *
        ((weightSlice b k j).card : ℝ) := by
  have hbase : 0 < 1 - e := sub_pos.mpr (heh.trans_lt (by norm_num))
  let _ : GoldbachMajorCutoff := C_cut
  let S_modes := cappedGlobalModes X L
  let Z := (weightSlice b k j).filter (fun m =>
    (X : ℝ) ^ (81 / 400 : ℝ) < (classModulus S_modes globalLevel H m : ℝ))
  let key (m : ℕ) := divisorClass S_modes globalLevel H m
  have hmap : Set.MapsTo key (Z : Set ℕ) (S_modes.powerset : Set (Finset GlobalMode)) := by
    intro m _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX1
  have hT_pos : 0 < (X : ℝ) ^ (81 / 400 : ℝ) := Real.rpow_pos_of_pos hXR _
  have hfiber (A : Finset GlobalMode) (_ : A ∈ S_modes.powerset) :
      ((Z.filter (fun m => key m = A)).card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - e) ^ (k / 12) * ((weightSlice b k j).card : ℝ) := by
    let q_A : ℕ := A.lcm globalLevel
    by_cases hq : (X : ℝ) ^ (81 / 400 : ℝ) < (q_A : ℝ)
    · have hq0 : 0 < q_A := by exact_mod_cast (hT_pos.trans hq)
      let g : ℕ := Nat.gcd q_A H
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right q_A hH
      have hg_le : g ≤ H := Nat.le_of_dvd hH (Nat.gcd_dvd_right q_A H)
      let q' : ℕ := q_A / g
      have hq_eq : g * q' = q_A := Nat.mul_div_cancel' (Nat.gcd_dvd_left q_A H)
      have hH_eq : g * (H / g) = H := Nat.mul_div_cancel' (Nat.gcd_dvd_right q_A H)
      have hcop : Nat.Coprime q' (H / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hq'_ge : b ^ (k / 12) ≤ q' := by
        have h1 : (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) < (H : ℝ) * (q' : ℝ) := by
          calc
            (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) := hScale
            _ < (q_A : ℝ) := hq
            _ = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq.symm
            _ ≤ (H : ℝ) * (q' : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hg_le) (Nat.cast_nonneg q')
        have h2 : ((b ^ (k / 12) : ℕ) : ℝ) < (q' : ℝ) :=
          lt_of_mul_lt_mul_left h1 (Nat.cast_nonneg H)
        exact (Nat.cast_lt.mp h2).le
      have hsub_mult : Z.filter (fun m => key m = A) ⊆
          (weightSlice b k j).filter (fun m => q' ∣ m) := by
        intro m hm
        obtain ⟨hmZ, hkey⟩ := Finset.mem_filter.mp hm
        have hmw : m ∈ weightSlice b k j := (Finset.mem_filter.mp hmZ).1
        have hdvd_cm : classModulus S_modes globalLevel H m ∣ H * m :=
          classModulus_dvd S_modes globalLevel H m
        change (key m).lcm globalLevel ∣ H * m at hdvd_cm
        rw [hkey] at hdvd_cm
        change q_A ∣ H * m at hdvd_cm
        rw [← hq_eq, ← hH_eq, mul_assoc] at hdvd_cm
        have hdvd_div : q' ∣ (H / g) * m := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_cm
        rw [mul_comm] at hdvd_div
        exact Finset.mem_filter.mpr ⟨hmw, hcop.dvd_of_dvd_mul_right hdvd_div⟩
      have hcard_mult : ((Z.filter (fun m => key m = A)).card : ℝ) ≤
          (((weightSlice b k j).filter (fun m => q' ∣ m)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_mult
      refine hcard_mult.trans ?_
      refine (DigitalInterior.multiples_in_weightSlice_le hb hk4 he heh hlo hhi (Nat.div_le_self k 12) hq'_ge).trans ?_
      have hr_le : ((k / 12 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.div_le_self k 12) 1
      calc
        ((k + 1 : ℕ) : ℝ) * ((k / 12 + 1 : ℕ) : ℝ) * (1 - e) ^ (k / 12) *
            ((weightSlice b k j).card : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 - e) ^ (k / 12) *
              ((weightSlice b k j).card : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr_le (by positivity)) (by positivity))
              (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - e) ^ (k / 12) * ((weightSlice b k j).card : ℝ) := by ring
    · have hempty : Z.filter (fun m => key m = A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        obtain ⟨hmZ, hkey⟩ := Finset.mem_filter.mp hm
        have hgt : (X : ℝ) ^ (81 / 400 : ℝ) < (((key m).lcm globalLevel : ℕ) : ℝ) :=
          (Finset.mem_filter.mp hmZ).2
        rw [hkey] at hgt
        exact hq hgt
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hpow_le : ((S_modes.powerset.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ N_modes := by
    rw [Finset.card_powerset]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hModes
  calc
    (Z.card : ℝ) = ∑ _m ∈ Z, (1 : ℝ) := by simp [nsmul_eq_mul]
    _ = ∑ A ∈ S_modes.powerset, ∑ _m ∈ Z.filter (fun m => key m = A), (1 : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ A ∈ S_modes.powerset, ((Z.filter (fun m => key m = A)).card : ℝ) := by
        simp [nsmul_eq_mul]
    _ ≤ ∑ _A ∈ S_modes.powerset,
          ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - e) ^ (k / 12) * ((weightSlice b k j).card : ℝ) :=
        Finset.sum_le_sum hfiber
    _ = ((S_modes.powerset.card : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * (1 - e) ^ (k / 12) * ((weightSlice b k j).card : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - e) ^ (k / 12) *
          ((weightSlice b k j).card : ℝ) := by
        refine (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans_eq ?_
        ring

end DigitalInterior
end

section
/-!
Generalization of the tilted Riesz-product argument of ant39140 in
`Conjectures.Goldbach.DigitalSparseWeightSlices` (goldbach-proofs, Apache-2.0).
That argument adapts James Cumberbatch, Digitally Restricted Sets and the Goldbach Conjecture:
An Exceptional Set Result, arXiv:2402.07921v1 (CC BY 4.0).
The tilt here is uniform for each fixed interior margin `e`.
-/

section
open scoped BigOperators Classical Topology
open Finset Filter MeasureTheory intervalIntegral
open Conjectures.Goldbach.DigitalSparseWeightSlices_aux

namespace DigitalInterior

noncomputable def thetaBase (e : ℝ) (b : ℕ) : ℝ :=
  1 - e ^ 2 * (1 - Real.cos (Real.pi / (b : ℝ)))

lemma thetaBase_bounds {b : ℕ} (hb : 2 ≤ b) {e : ℝ} (he : 0 < e) (heh : e ≤ 1 / 2) :
    0 ≤ thetaBase e b ∧ thetaBase e b < 1 := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by positivity
  have hpi_lo : 0 < Real.pi / (b : ℝ) := div_pos Real.pi_pos hb0
  have hpi_hi : Real.pi / (b : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hbR
  have hcos_lt : Real.cos (Real.pi / (b : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hpi_hi.trans (by linarith [Real.pi_pos])) hpi_lo
  have hcos_ge : -1 ≤ Real.cos (Real.pi / (b : ℝ)) := Real.neg_one_le_cos _
  have he_sq : e ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ he.le heh 2
  have hprod := mul_le_mul he_sq (sub_le_sub_left hcos_ge 1)
    (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · unfold DigitalInterior.thetaBase
    linarith only [hprod]
  · exact sub_lt_self 1 (mul_pos (sq_pos_of_pos he) (sub_pos.mpr hcos_lt))

lemma norm_rieszFactor_pow_le_interior {b : ℕ} (hb : 2 ≤ b) {e r : ℝ}
    (hr0 : 0 ≤ r) (hquad : e ^ 2 * (1 + r) ^ 2 ≤ 2 * r) {x : ℝ}
    (hx1 : 1 / (2 * (b : ℝ)) ≤ x) (hx2 : x ≤ 1 - 1 / (2 * (b : ℝ))) (s : ℕ) :
    ‖rieszFactor r x‖ ^ (2 * s) ≤ (DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hcos : Real.cos (2 * Real.pi * x) ≤ Real.cos (Real.pi / (b : ℝ)) := by
    have hlo : Real.pi / (b : ℝ) ≤ 2 * Real.pi * x := by
      have h := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have heq : 2 * Real.pi * (1 / (2 * (b : ℝ))) = Real.pi / (b : ℝ) := by field_simp
      linarith
    have hhi : 2 * Real.pi * x ≤ 2 * Real.pi - Real.pi / (b : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have heq : 2 * Real.pi * (1 - 1 / (2 * (b : ℝ))) = 2 * Real.pi - Real.pi / (b : ℝ) := by
        field_simp
      linarith
    by_cases hpi : 2 * Real.pi * x ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hb0.le) hpi hlo
    · have hsub : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi - 2 * Real.pi * x) := by
        rw [Real.cos_two_pi_sub]
      rw [hsub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hb0.le)
        (by linarith) (by linarith)
  have h1mc : 0 ≤ 1 - Real.cos (Real.pi / (b : ℝ)) := by linarith [Real.cos_le_one (Real.pi / (b : ℝ))]
  have hsq : ‖rieszFactor r x‖ ^ 2 ≤ DigitalInterior.thetaBase e b * (1 + r) ^ 2 := by
    rw [norm_rieszFactor_sq]
    unfold DigitalInterior.thetaBase
    have hpen := (mul_le_mul_of_nonneg_right hquad h1mc).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hcos 1) (mul_nonneg (by norm_num) hr0))
    linarith only [hpen]
  calc
    ‖rieszFactor r x‖ ^ (2 * s) = (‖rieszFactor r x‖ ^ 2) ^ s := by rw [pow_mul]
    _ ≤ (DigitalInterior.thetaBase e b * (1 + r) ^ 2) ^ s := pow_le_pow_left₀ (sq_nonneg _) hsq s
    _ = (DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s) := by rw [mul_pow, ← pow_mul]

lemma sum_rieszFactor_shifts_le {b : ℕ} (hb : 2 ≤ b) {e r : ℝ}
    (hr0 : 0 ≤ r) (hquad : e ^ 2 * (1 + r) ^ 2 ≤ 2 * r) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) ≤
      (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) * (1 + r) ^ (2 * s) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by positivity
  have hb_eq : (b - 1) + 1 = b := Nat.sub_add_cancel (by omega)
  by_cases hum : u ≤ 1 / 2
  · have hsplit := Finset.sum_range_succ'
      (fun a : ℕ => ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) (b - 1)
    rw [hb_eq] at hsplit
    rw [hsplit]
    have h0 := norm_rieszFactor_pow_le_trivial hr0 ((u + ((0 : ℕ) : ℝ)) / (b : ℝ)) s
    have hrest : (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + ((k + 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)) ≤
        ((b - 1 : ℕ) : ℝ) * ((DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s)) := by
      calc
        (∑ k ∈ Finset.range (b - 1),
            ‖rieszFactor r ((u + ((k + 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s))
          ≤ ∑ _k ∈ Finset.range (b - 1), (DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hklt : k < b - 1 := Finset.mem_range.mp hk
            have hk1R : (k : ℝ) + 2 ≤ b := by exact_mod_cast (show k + 2 ≤ b by omega)
            have hk0R : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            apply DigitalInterior.norm_rieszFactor_pow_le_interior hb hr0 hquad
            · rw [div_le_div_iff₀ (by positivity) hb0]
              push_cast
              nlinarith
            · have htarget : 1 - 1 / (2 * (b : ℝ)) = (2 * (b : ℝ) - 1) / (2 * (b : ℝ)) := by field_simp
              rw [htarget, div_le_div_iff₀ hb0 (by positivity)]
              push_cast
              nlinarith
        _ = ((b - 1 : ℕ) : ℝ) * ((DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + ((k + 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)) +
          ‖rieszFactor r ((u + ((0 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)
        ≤ ((b - 1 : ℕ) : ℝ) * ((DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s)) + (1 + r) ^ (2 * s) :=
          (add_le_add hrest h0)
      _ = (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) * (1 + r) ^ (2 * s) := by ring
  · have hsplit := Finset.sum_range_succ
      (fun a : ℕ => ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) (b - 1)
    rw [hb_eq] at hsplit
    rw [hsplit]
    have htop := norm_rieszFactor_pow_le_trivial hr0 ((u + ((b - 1 : ℕ) : ℝ)) / (b : ℝ)) s
    have hrest : (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + (k : ℝ)) / (b : ℝ))‖ ^ (2 * s)) ≤
        ((b - 1 : ℕ) : ℝ) * ((DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s)) := by
      calc
        (∑ k ∈ Finset.range (b - 1),
            ‖rieszFactor r ((u + (k : ℝ)) / (b : ℝ))‖ ^ (2 * s))
          ≤ ∑ _k ∈ Finset.range (b - 1), (DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hklt : k < b - 1 := Finset.mem_range.mp hk
            have hk1R : (k : ℝ) + 2 ≤ b := by exact_mod_cast (show k + 2 ≤ b by omega)
            have hk0R : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            apply DigitalInterior.norm_rieszFactor_pow_le_interior hb hr0 hquad
            · rw [div_le_div_iff₀ (by positivity) hb0]
              nlinarith
            · have htarget : 1 - 1 / (2 * (b : ℝ)) = (2 * (b : ℝ) - 1) / (2 * (b : ℝ)) := by field_simp
              rw [htarget, div_le_div_iff₀ hb0 (by positivity)]
              nlinarith
        _ = ((b - 1 : ℕ) : ℝ) * ((DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + (k : ℝ)) / (b : ℝ))‖ ^ (2 * s)) +
          ‖rieszFactor r ((u + ((b - 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)
        ≤ ((b - 1 : ℕ) : ℝ) * ((DigitalInterior.thetaBase e b) ^ s * (1 + r) ^ (2 * s)) + (1 + r) ^ (2 * s) :=
          (add_le_add hrest htop)
      _ = (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) * (1 + r) ^ (2 * s) := by ring

lemma rieszProd_moment_le {b : ℕ} (hb : 2 ≤ b) {e r : ℝ} (he : 0 < e) (heh : e ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hquad : e ^ 2 * (1 + r) ^ 2 ≤ 2 * r) (s : ℕ) :
    ∀ k : ℕ,
      (∫ t in (0 : ℝ)..1, ‖rieszProd b r k t‖ ^ (2 * s)) ≤
        (((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ k := by
  intro k
  induction k with
  | zero =>
    simp [rieszProd]
  | succ k ih =>
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hF_cont : Continuous (fun t : ℝ => ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) :=
      ((rieszProd_continuous b r (k + 1)).norm).pow (2 * s)
    have hG_cont : Continuous (fun u : ℝ => ‖rieszProd b r k u‖ ^ (2 * s)) :=
      ((rieszProd_continuous b r k).norm).pow (2 * s)
    have hadj : (∑ a ∈ Finset.range b,
          ∫ t in ((a : ℝ) / (b : ℝ))..(((a + 1 : ℕ) : ℝ) / (b : ℝ)),
            ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) =
        ∫ t in (0 : ℝ)..1, ‖rieszProd b r (k + 1) t‖ ^ (2 * s) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun a : ℕ => (a : ℝ) / (b : ℝ)) (n := b)
        (fun a _ => hF_cont.intervalIntegrable (μ := volume) _ _)
      simpa [div_self hb0.ne'] using h
    have hpiece (a : ℕ) :
        (∫ t in ((a : ℝ) / (b : ℝ))..(((a + 1 : ℕ) : ℝ) / (b : ℝ)),
          ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) =
          (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
            ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s) *
              ‖rieszProd b r k u‖ ^ (2 * s) := by
      have hdiv := (intervalIntegral.inv_smul_integral_comp_div
        (a := (a : ℝ)) (b := ((a + 1 : ℕ) : ℝ))
        (fun t : ℝ => ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) (b : ℝ)).symm
      have hshift := (intervalIntegral.integral_comp_add_right
        (a := (0 : ℝ)) (b := 1)
        (fun x : ℝ => ‖rieszProd b r (k + 1) (x / (b : ℝ))‖ ^ (2 * s)) (a : ℝ)).symm
      have ha0 : (0 : ℝ) + (a : ℝ) = (a : ℝ) := zero_add _
      have ha1 : (1 : ℝ) + (a : ℝ) = ((a + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [ha0, ha1] at hshift
      rw [hdiv, smul_eq_mul, hshift]
      refine congrArg ((b : ℝ)⁻¹ * ·) ?_
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [rieszProd_succ_apply, norm_mul, mul_pow, mul_div_cancel₀ _ hb0.ne', rieszProd_add_nat]
    have hadj' : (∫ t in (0 : ℝ)..1, ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) =
        (b : ℝ)⁻¹ * ∑ a ∈ Finset.range b,
          ∫ u in (0 : ℝ)..1,
            ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s) *
              ‖rieszProd b r k u‖ ^ (2 * s) := by
      rw [← hadj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hpiece a
    rw [hadj']
    have hsum_int : (∑ a ∈ Finset.range b,
          ∫ u in (0 : ℝ)..1,
            ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s) *
              ‖rieszProd b r k u‖ ^ (2 * s)) =
        ∫ u in (0 : ℝ)..1,
          (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) *
            ‖rieszProd b r k u‖ ^ (2 * s) := by
      rw [← interval_integral_finset_sum]
      · refine intervalIntegral.integral_congr fun u _ => ?_
        rw [Finset.sum_mul]
      · intro a _
        exact ((rieszFactor_shift_continuous r a b s).mul hG_cont).intervalIntegrable (μ := volume) 0 1
    rw [hsum_int]
    let C_step : ℝ := (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) * (1 + r) ^ (2 * s)
    have hmono : (∫ u in (0 : ℝ)..1,
          (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) *
            ‖rieszProd b r k u‖ ^ (2 * s)) ≤
        ∫ u in (0 : ℝ)..1, C_step * ‖rieszProd b r k u‖ ^ (2 * s) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_
        ((hG_cont.const_mul C_step).intervalIntegrable (μ := volume) 0 1) fun u hu => ?_
      · exact ((cont_finset_sum _ _ fun a _ =>
          rieszFactor_shift_continuous r a b s).mul hG_cont).intervalIntegrable (μ := volume) 0 1
      · exact mul_le_mul_of_nonneg_right (DigitalInterior.sum_rieszFactor_shifts_le hb hr0 hquad hu s)
          (pow_nonneg (norm_nonneg _) _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have htheta0 : 0 ≤ DigitalInterior.thetaBase e b := (DigitalInterior.thetaBase_bounds hb he heh).1
    have hC0 : 0 ≤ C_step := by dsimp [C_step]; positivity
    calc
      (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
          (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) *
            ‖rieszProd b r k u‖ ^ (2 * s)
        ≤ (b : ℝ)⁻¹ * (C_step * ∫ u in (0 : ℝ)..1, ‖rieszProd b r k u‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hb0.le)
      _ ≤ (b : ℝ)⁻¹ * (C_step *
            (((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hC0) (inv_nonneg.mpr hb0.le)
      _ = (((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ (k + 1) := by
          rw [pow_succ']
          dsimp [C_step]
          field_simp [hb0.ne']

lemma tilted_slice_moment_le {b k j s : ℕ} {e : ℝ} (hb : 2 ≤ b)
    (hk4 : 4 ≤ k) (he : 0 < e) (heh : e ≤ 1 / 2)
    (hlo : e * (k : ℝ) ≤ j) (hhi : (j : ℝ) ≤ (1 - e) * k)
    (E : Finset ℕ) (hE : E ⊆ weightSlice b k j)
    (η : ℕ → ℂ) (hη : ∀ n ∈ E, ‖η n‖ ≤ 1) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ E, η n * wave (-(n : ℝ) * t)‖ ^ (2 * s)) ≤
      (((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ)) ^ (2 * s) *
        ((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ)) ^ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hek : 0 < e * (k : ℝ) := mul_pos he hkR
  have hj1 : 1 ≤ j := by exact_mod_cast (hek.trans_le hlo)
  have hjk : j < k := by
    exact_mod_cast (show (j : ℝ) < k by linarith only [hhi, hek])
  let r : ℝ := (j : ℝ) / ((k - j : ℕ) : ℝ)
  have hkj0 : (0 : ℝ) < (k - j : ℕ) := by exact_mod_cast (show 0 < k - j by omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hr0 : 0 < r := div_pos hj0 hkj0
  have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub hjk.le
  have hrd : r * ((k - j : ℕ) : ℝ) = j := div_mul_cancel₀ _ hkj0.ne'
  have htotal : (1 + r) * ((k - j : ℕ) : ℝ) = k := by
    rw [add_mul, one_mul, hrd, hsub, sub_add_cancel]
  have heR : e * (1 + r) ≤ r := by
    apply le_of_mul_le_mul_right _ hkj0
    rw [mul_assoc, htotal, hrd]
    exact hlo
  have heOne : e * (1 + r) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hkj0
    rw [mul_assoc, htotal, one_mul, hsub]
    linarith only [hhi]
  have hquad : e ^ 2 * (1 + r) ^ 2 ≤ 2 * r := by
    have hprod := mul_le_mul heR heOne
      (mul_nonneg he.le (by linarith only [hr0.le])) hr0.le
    linarith only [hprod, hr0.le]
  let N := b ^ k
  let c : ℕ → ℂ := fun n => if n ∈ E then starRingEnd ℂ (η n) * ((r ^ j : ℝ) : ℂ) else 0
  let d : ℕ → ℝ := fun n =>
    ∑ I ∈ ((Finset.range k).powerset).filter (fun I => evalDigits b I = n), r ^ I.card
  have hc_supp : ∀ n, N < n → c n = 0 := by
    intro n hn
    dsimp [c]
    split_ifs with hmem
    · exfalso
      have hw := hE hmem
      have hlt : n < b ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
      omega
    · rfl
  have hd_supp : ∀ n, N < n → d n = 0 := by
    intro n hn
    dsimp [d]
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨hIp, rfl⟩ := Finset.mem_filter.mp hI
    have hlt := evalDigits_lt_pow hb (Finset.mem_powerset.mp hIp)
    omega
  have hcd : ∀ n, ‖c n‖ ≤ d n := by
    intro n
    dsimp [c, d]
    split_ifs with hmem
    · have hw := hE hmem
      rw [weightSlice_eq_image hb, Finset.mem_image] at hw
      obtain ⟨I, hI, hIn⟩ := hw
      obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
      have hmem_f : I ∈ ((Finset.range k).powerset).filter (fun J => evalDigits b J = n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIsub, hIn⟩
      have hnorm : ‖starRingEnd ℂ (η n) * ((r ^ j : ℝ) : ℂ)‖ ≤ r ^ j := by
        rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hr0.le j)]
        exact (mul_le_mul_of_nonneg_right (hη n hmem) (pow_nonneg hr0.le j)).trans_eq (one_mul _)
      refine hnorm.trans ?_
      rw [← hIcard]
      exact Finset.single_le_sum (f := fun J => r ^ J.card) (fun _ _ => pow_nonneg hr0.le _) hmem_f
    · rw [norm_zero]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _
  have hK_norm : ∀ t : ℝ,
      (r ^ (2 * s * j)) * ‖∑ n ∈ E, η n * wave (-(n : ℝ) * t)‖ ^ (2 * s) =
        ‖trigPoly N c t‖ ^ (2 * s) := by
    intro t
    have hconj : starRingEnd ℂ (∑ n ∈ E, η n * wave (-(n : ℝ) * t)) =
        ∑ n ∈ E, starRingEnd ℂ (η n) * wave ((n : ℝ) * t) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, neg_mul, wave_neg, starRingEnd_self_apply]
    have hpoly : trigPoly N c t =
        ((r ^ j : ℝ) : ℂ) * starRingEnd ℂ (∑ n ∈ E, η n * wave (-(n : ℝ) * t)) := by
      rw [hconj, Finset.mul_sum]
      unfold trigPoly
      have hsub : E ⊆ Finset.range (N + 1) := by
        intro n hn
        have hlt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp (hE hn)).1
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        simp only [c, hn, ite_true]
        ring
      · intro n _ hnE
        simp [c, hnE]
    rw [hpoly, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr0.le j), mul_pow, ← pow_mul']
  have hQ_eq : ∀ t : ℝ, trigPoly N (fun n => (d n : ℂ)) t = rieszProd b r k t := by
    intro t
    rw [rieszProd_eq_powerset_sum]
    unfold trigPoly
    have hstep : (∑ n ∈ Finset.range (N + 1), (d n : ℂ) * wave ((n : ℝ) * t)) =
        ∑ n ∈ Finset.range (N + 1),
          ∑ I ∈ ((Finset.range k).powerset).filter (fun I => evalDigits b I = n),
            ((r ^ I.card : ℝ) : ℂ) * wave ((evalDigits b I : ℝ) * t) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [d]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [(Finset.mem_filter.mp hI).2]
    rw [hstep]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun I : Finset ℕ => evalDigits b I)
      (t := Finset.range (N + 1))
      (fun I hI => Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (evalDigits_lt_pow hb (Finset.mem_powerset.mp hI))))
      (fun I => ((r ^ I.card : ℝ) : ℂ) * wave ((evalDigits b I : ℝ) * t))
  have hint_le : (r ^ (2 * s * j)) *
        (∫ t in (0 : ℝ)..1, ‖∑ n ∈ E, η n * wave (-(n : ℝ) * t)‖ ^ (2 * s)) ≤
      (((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hK_norm]
    refine (trigPoly_even_moment_le hc_supp hd_supp hcd s).trans ?_
    simp_rw [hQ_eq]
    exact DigitalInterior.rieszProd_moment_le hb he heh hr0.le hquad s k
  have hr_pos : 0 < r ^ (2 * s * j) := pow_pos hr0 _
  rw [← le_div_iff₀' hr_pos] at hint_le
  refine hint_le.trans ?_
  rw [mul_pow, mul_div_assoc]
  have htheta0 : 0 ≤ DigitalInterior.thetaBase e b := (DigitalInterior.thetaBase_bounds hb he heh).1
  have hfac_nonneg : 0 ≤ (((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ))) ^ k := by positivity
  have htilt : ((1 + r) ^ (2 * s)) ^ k / r ^ (2 * s * j) ≤
      (((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ)) ^ (2 * s) := by
    have h1 : ((1 + r) ^ (2 * s)) ^ k = ((1 + r) ^ k) ^ (2 * s) := by
      rw [← pow_mul, mul_comm, pow_mul]
    have h2 : r ^ (2 * s * j) = (r ^ j) ^ (2 * s) := by
      rw [mul_comm, pow_mul]
    rw [h1, h2, ← div_pow, card_weightSlice hb]
    exact pow_le_pow_left₀ (by positivity) (saddle_tilt_le hj1 hjk) (2 * s)
  exact (mul_le_mul_of_nonneg_left htilt hfac_nonneg).trans_eq (mul_comm _ _)

lemma exists_good_moment_exponent {b : ℕ} (hb : 2 ≤ b) {e : ℝ} (he : 0 < e) (heh : e ≤ 1 / 2) :
    ∃ s : ℕ, 2 ≤ s ∧
      (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ) ≤ (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  have hgap : 0 < (b : ℝ) ^ (1 / 20 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hb1 (by norm_num))
  obtain ⟨ht0, ht1⟩ := DigitalInterior.thetaBase_bounds hb he heh
  have htend : Tendsto (fun s : ℕ => ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul ((b - 1 : ℕ) : ℝ)
  have hev := (htend.eventually (gt_mem_nhds hgap)).and (eventually_ge_atTop 2)
  obtain ⟨s, hs_lt, hs2⟩ := hev.exists
  refine ⟨s, hs2, ?_⟩
  rw [div_le_iff₀ hb0]
  have hmul : (b : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) = (b : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (b : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) =
        (b : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hb0]
    norm_num
  rw [hmul]
  linarith

section CircleSlice
open GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachWeightedMajorResidual GoldbachSignedPairs
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

lemma minor_slice_window_card_le (C_cut : GoldbachMajorCutoff)
    {b k j s X : ℕ} {e : ℝ} (hb : 2 ≤ b) (hs : 2 ≤ s)
    (hs_decay : (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ) ≤ (b : ℝ) ^ (-(19 / 20 : ℝ)))
    (hk4 : 4 ≤ k) (he : 0 < e) (heh : e ≤ 1 / 2)
    (hlo : e * (k : ℝ) ≤ j) (hhi : (j : ℝ) ≤ (1 - e) * k)
    (hX1 : 1 ≤ X) (hXbk : X ≤ b ^ k)
    {c_maj : ℝ} (hc_maj : 0 < c_maj)
    (hS_sup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4 * X) (@cutoff C_cut X) →
      ‖primeSeries X t‖ ≤ (X : ℝ) ^ (9 / 10 : ℝ))
    (hS_L2 : (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
      (X : ℝ) ^ (1 + 1 / (40 * (s : ℝ))))
    (E : Finset ℕ) (hE_sub : E ⊆ weightSlice b k j)
    (hE_floor : ∀ m ∈ E, noGoldbachPair m ∧ c_maj * (X : ℝ) ≤ (@majorCoefficient C_cut X m).re) :
    (E.card : ℝ) ≤
      (((k + 1 : ℕ) : ℝ) / c_maj) * ((weightSlice b k j).card : ℝ) *
        (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := by
  let _ : GoldbachMajorCutoff := C_cut
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX1
  have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hs1 : 1 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hterm_norm : ∀ m ∈ E, c_maj * (X : ℝ) ≤ ‖minorCoefficient X m‖ := by
    intro m hm
    obtain ⟨hno, hmaj⟩ := hE_floor m hm
    have hzero := congrArg Complex.re (major_add_minor_eq_zero C_cut (X := X) hno)
    simp only [Complex.add_re, Complex.zero_re] at hzero
    have hnrm := (abs_le.mp (Complex.abs_re_le_norm (minorCoefficient X m))).1
    linarith only [hmaj, hzero, hnrm]
  let η (m : ℕ) : ℂ :=
    if minorCoefficient X m = 0 then 0
    else starRingEnd ℂ (minorCoefficient X m) / ((‖minorCoefficient X m‖ : ℝ) : ℂ)
  have hη_norm : ∀ m ∈ E, ‖η m‖ ≤ 1 := by
    intro m _
    dsimp [η]
    split_ifs with hz
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hη_mul : ∀ m : ℕ, ((‖minorCoefficient X m‖ : ℝ) : ℂ) = η m * minorCoefficient X m := by
    intro m
    dsimp [η]
    split_ifs with hz
    · simp [hz]
    · have hnz : ((‖minorCoefficient X m‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnz]
  let A : Set ℝ := GoldbachNarrowMajor.arcs (4 * X) (cutoff X)
  have hA_meas : MeasurableSet A := GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)
  let K_fun (t : ℝ) : ℝ := ‖∑ m ∈ E, η m * wave (-(m : ℝ) * t)‖
  let S_fun (t : ℝ) : ℝ := ‖primeSeries X t‖
  have hS_cont : Continuous S_fun := (finiteModel_continuous (primeWeight X) (4 * X)).norm
  have hK_cont : Continuous K_fun :=
    (cont_finset_sum E _ fun m _ =>
      continuous_const.mul (wave_continuous.comp (continuous_const.mul continuous_id))).norm
  have hsum_norm : (∑ m ∈ E, ‖minorCoefficient X m‖) ≤
      ∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => (S_fun t) ^ 2 * K_fun t) t := by
    have h1 : (∑ m ∈ E, ‖minorCoefficient X m‖) =
        (∑ m ∈ E, η m * minorCoefficient X m).re := by
      have hc : (((∑ m ∈ E, ‖minorCoefficient X m‖ : ℝ) : ℂ)) =
          ∑ m ∈ E, η m * minorCoefficient X m := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun m _ => hη_mul m
      simpa only [Complex.ofReal_re] using congrArg Complex.re hc
    have h2 : (∑ m ∈ E, η m * minorCoefficient X m) =
        ∫ t in (0 : ℝ)..1,
          Aᶜ.indicator (fun t => (primeSeries X t) ^ 2 *
            (∑ m ∈ E, η m * wave (-(m : ℝ) * t))) t := by
      unfold minorCoefficient
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← interval_integral_finset_sum]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        by_cases htA : t ∈ A
        · have hnot : t ∉ (GoldbachNarrowMajor.arcs (4 * X) (cutoff X))ᶜ := by
            dsimp [A] at htA
            simp [htA]
          have hnotA : t ∉ Aᶜ := hnot
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotA]
        · have hmem : t ∈ (GoldbachNarrowMajor.arcs (4 * X) (cutoff X))ᶜ := htA
          have hmemA : t ∈ Aᶜ := htA
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmemA, integrand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      · intro m _
        have hcont_m : Continuous (integrand X m) :=
          ((finiteModel_continuous (primeWeight X) (4 * X)).pow 2).mul
            (wave_continuous.comp (continuous_const.mul continuous_id))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (((hcont_m.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          hA_meas.compl)).const_mul (η m)
    rw [h1, h2]
    refine (Complex.re_le_norm _).trans ?_
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hcont_prod : Continuous (fun t => (primeSeries X t) ^ 2 *
          (∑ m ∈ E, η m * wave (-(m : ℝ) * t))) :=
        ((finiteModel_continuous (primeWeight X) (4 * X)).pow 2).mul
          (cont_finset_sum E _ fun m _ =>
            continuous_const.mul (wave_continuous.comp (continuous_const.mul continuous_id)))
      exact (((hcont_prod.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        hA_meas.compl)).norm
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact ((((hS_cont.pow 2).mul hK_cont).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)).indicator hA_meas.compl
    · by_cases htA : t ∈ A
      · have hnot : t ∉ Aᶜ := by simp [htA]
        simp [Set.indicator_of_notMem hnot]
      · have hmem : t ∈ Aᶜ := htA
        simp only [Set.indicator_of_mem hmem, norm_mul, norm_pow]
        exact le_rfl
  have hS_pos : 0 < (weightSlice b k j).card := by
    rw [card_weightSlice hb]
    apply Nat.choose_pos
    exact_mod_cast (show (j : ℝ) ≤ k by
      linarith only [hhi, mul_nonneg he.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  let W : ℝ := ((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ)
  have hW_pos : 0 < W := mul_pos (by positivity) (by exact_mod_cast hS_pos)
  let I_K : ℝ := W ^ (2 * s) * (X : ℝ) ^ (-(19 / 20 : ℝ))
  have hIK_pos : 0 < I_K := mul_pos (pow_pos hW_pos _) (Real.rpow_pos_of_pos hXR _)
  have hK_moment : (∫ t in (0 : ℝ)..1, (K_fun t) ^ (2 * s)) ≤ I_K := by
    refine (DigitalInterior.tilted_slice_moment_le hb hk4 he heh hlo hhi E hE_sub η hη_norm).trans ?_
    dsimp only [I_K, W]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW_pos.le _)
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbase_nonneg : 0 ≤ (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ) := by
      have ht0 := (DigitalInterior.thetaBase_bounds hb he heh).1
      positivity
    calc
      (((1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ))) ^ k
        ≤ ((b : ℝ) ^ (-(19 / 20 : ℝ))) ^ k := pow_le_pow_left₀ hbase_nonneg hs_decay k
      _ = (((b ^ k : ℕ) : ℝ)) ^ (-(19 / 20 : ℝ)) := by
          rw [← Real.rpow_mul_natCast hb0.le, mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
          push_cast; rfl
      _ ≤ (X : ℝ) ^ (-(19 / 20 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hXR (by exact_mod_cast hXbk) (by norm_num)
  have hyh := young_holder_interval_le hs1
    (Real.rpow_nonneg hXR.le (9 / 10 : ℝ))
    (Real.rpow_pos_of_pos hXR (1 + 1 / (40 * (s : ℝ))))
    hIK_pos hA_meas hS_cont hK_cont
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    hS_sup hS_L2 hK_moment
  have hIK_rpow : I_K ^ (1 / (2 * (s : ℝ))) = W * (X : ℝ) ^ (-(19 / (40 * (s : ℝ)))) := by
    dsimp [I_K]
    rw [Real.mul_rpow (pow_nonneg hW_pos.le _) (Real.rpow_nonneg hXR.le _),
      ← Real.rpow_natCast W (2 * s), ← Real.rpow_mul hW_pos.le, ← Real.rpow_mul hXR.le]
    push_cast
    have he1 : (2 : ℝ) * (s : ℝ) * (1 / (2 * (s : ℝ))) = 1 := by field_simp
    have he2 : -(19 / 20 : ℝ) * (1 / (2 * (s : ℝ))) = -(19 / (40 * (s : ℝ))) := by ring
    rw [he1, he2, Real.rpow_one]
  have hX_prod : ((X : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / (s : ℝ)) *
      ((X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) ^ (1 - 1 / (2 * (s : ℝ))) *
      (X : ℝ) ^ (-(19 / (40 * (s : ℝ)))) ≤ (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) := by
    rw [← Real.rpow_mul hXR.le, ← Real.rpow_mul hXR.le, ← Real.rpow_add hXR, ← Real.rpow_add hXR]
    apply Real.rpow_le_rpow_of_exponent_le hX1R
    have hsq_pos : 0 ≤ 1 / (80 * (s : ℝ) ^ 2) := by positivity
    have hid : (9 / 10 : ℝ) * (1 / (s : ℝ)) +
        (1 + 1 / (40 * (s : ℝ))) * (1 - 1 / (2 * (s : ℝ))) +
        -(19 / (40 * (s : ℝ))) =
        (1 - 1 / (20 * (s : ℝ))) - 1 / (80 * (s : ℝ) ^ 2) := by
      field_simp
      ring
    linarith only [hsq_pos, hid]
  have hcard_mul : (E.card : ℝ) * (c_maj * (X : ℝ)) ≤ W * (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) := by
    calc
      (E.card : ℝ) * (c_maj * (X : ℝ)) = ∑ _m ∈ E, c_maj * (X : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ E, ‖minorCoefficient X m‖ := Finset.sum_le_sum hterm_norm
      _ ≤ ∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => (S_fun t) ^ 2 * K_fun t) t := hsum_norm
      _ ≤ ((X : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / (s : ℝ)) *
            ((X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) ^ (1 - 1 / (2 * (s : ℝ))) *
            I_K ^ (1 / (2 * (s : ℝ))) := hyh
      _ = W * (((X : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / (s : ℝ)) *
            ((X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) ^ (1 - 1 / (2 * (s : ℝ))) *
            (X : ℝ) ^ (-(19 / (40 * (s : ℝ))))) := by rw [hIK_rpow]; ring
      _ ≤ W * (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hX_prod hW_pos.le
  rw [← le_div_iff₀ (mul_pos hc_maj hXR)] at hcard_mul
  refine hcard_mul.trans_eq ?_
  have hX_div : (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ) = (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := by
    have h1 : (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ) =
        (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_sub hXR]
    congr 1; ring
  dsimp [W]
  calc
    ((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ) * (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) /
        (c_maj * (X : ℝ))
      = (((k + 1 : ℕ) : ℝ) / c_maj) * ((weightSlice b k j).card : ℝ) *
          ((X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ)) := by ring
    _ = (((k + 1 : ℕ) : ℝ) / c_maj) * ((weightSlice b k j).card : ℝ) *
          (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := by rw [hX_div]

end CircleSlice
end DigitalInterior
end
end

section
open Finset
open Conjectures.Goldbach.DigitalSparseWeightSlices_aux

namespace DigitalInterior

theorem odd_slice_bound {b k j : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hj : Even j) (hjk : j ≤ k) :
    ((weightSlice b k j).filter fun n => ¬ Even n).card * k ≤ (weightSlice b k j).card * j := by
  classical
  let A := ((range k).erase 0).powersetCard j
  have hsub : A.image (evalDigits b) ⊆ (weightSlice b k j).filter Even := by
    intro n hn
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hn
    obtain ⟨hI, hcard⟩ := mem_powersetCard.mp hi
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [weightSlice_eq_image hb]
      exact mem_image.mpr ⟨I, mem_powersetCard.mpr ⟨hI.trans (erase_subset ..), hcard⟩, rfl⟩
    · by_cases hbe : Even b
      · exact even_sum _ fun i hi => hbe.pow_of_ne_zero (mem_erase.mp (hI hi)).1
      · have ho := Nat.not_even_iff_odd.mp hbe
        apply (even_sum_iff_even_card_odd (fun i => b ^ i)).2
        simpa only [Finset.filter_true_of_mem (fun i (_ : i ∈ I) => ho.pow), hcard] using hj
  have hcount := card_le_card hsub
  rw [Finset.card_image_of_injective _ (evalDigits_injective hb), show A.card = (k-1).choose j by
    rw [show A = ((range k).erase 0).powersetCard j from rfl, card_powersetCard,
      card_erase_of_mem (mem_range.mpr hk), card_range]] at hcount
  have hsplit := Finset.card_filter_add_card_filter_not (s := weightSlice b k j) Even
  have hmul := Nat.choose_mul_succ_eq (k-1) j
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hk)] at hmul
  rw [card_weightSlice hb] at hsplit ⊢
  have hscaled := Nat.mul_le_mul_right k hcount
  rw [hmul] at hscaled
  zify [hjk] at hscaled hsplit ⊢
  nlinarith only [hscaled, congrArg (fun a : ℤ => a*(k:ℤ)) hsplit]

end DigitalInterior
end

section
open Filter Topology

namespace DigitalInterior

/-- Choose a single family of even weights from eventual witnesses of all accuracies. -/
theorem diagonal {good : ℕ → ℕ → ℝ}
    (h : ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, ∃ j : ℕ, Even j ∧ m ≤ j ∧
      (j : ℝ) / k ≤ 1 / ((m : ℝ) + 1) ∧ |good k j - 1| ≤ 2 / ((m : ℝ) + 1)) :
    ∃ w : ℕ → ℕ, (∀ k, Even (w k)) ∧ Tendsto w atTop atTop ∧
      Tendsto (fun k : ℕ => (w k : ℝ) / k) atTop (𝓝 0) ∧
      Tendsto (fun k => good k (w k)) atTop (𝓝 1) := by
  classical
  choose T hT using fun m => eventually_atTop.1 (h m)
  let stage (k : ℕ) := Nat.findGreatest (fun m => T m ≤ k) k
  have hs : Tendsto stage atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (max m (T m))] with k hk
    exact Nat.le_findGreatest (le_trans (le_max_left ..) hk) (le_trans (le_max_right ..) hk)
  have ht (k : ℕ) (hk : T 0 ≤ k) : T (stage k) ≤ k :=
    Nat.findGreatest_spec (P := fun m => T m ≤ k) (Nat.zero_le k) hk
  let w (k : ℕ) := if hk : T 0 ≤ k then (hT (stage k) k (ht k hk)).choose else 0
  have hw (k : ℕ) (hk : T 0 ≤ k) :
      Even (w k) ∧ stage k ≤ w k ∧ (w k : ℝ) / k ≤ 1 / ((stage k : ℝ) + 1) ∧
        |good k (w k) - 1| ≤ 2 / ((stage k : ℝ) + 1) := by
    simpa only [w, dite_eq_left hk] using (hT (stage k) k (ht k hk)).choose_spec
  have hinv : Tendsto (fun k => (stage k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hs)
  refine ⟨w, fun k => ?_, ?_, ?_, ?_⟩
  · by_cases hk : T 0 ≤ k
    · exact (hw k hk).1
    · simpa only [w, dite_eq_right hk] using (Even.zero : Even (0 : ℕ))
  · exact tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (T 0)).mono fun k hk => (hw k hk).2.1) hs
  · exact squeeze_zero' (Eventually.of_forall fun k => by positivity)
      ((eventually_ge_atTop (T 0)).mono fun k hk => (hw k hk).2.2.1)
      (tendsto_const_nhds.div_atTop hinv)
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _)
      ((eventually_ge_atTop (T 0)).mono fun k hk => (hw k hk).2.2.2)
      (tendsto_const_nhds.div_atTop hinv)

end DigitalInterior

namespace DigitalInterior

open Conjectures.Goldbach.DigitalSparseWeightSlices_aux
open Finset

private theorem pow_saving {C δ ε : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, C * (1+s) ^ (1-δ) ≤ ε*s := by
  have htop : Tendsto (fun s : ℝ => 1+s) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hlim : Tendsto (fun s : ℝ => (2*C) * (1+s)^(-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := 2*C)).mul
      ((tendsto_rpow_neg_atTop hδ).comp htop)
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.eventually_le_const hε] with s hs he
  have hx : 0 < 1+s := by linarith
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  have hpos := Real.rpow_pos_of_pos hx (-δ)
  nlinarith only [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ s),
    mul_nonneg (by linarith : 0 ≤ s-1) (mul_nonneg hC.le hpos.le)]

private theorem stage_weight (m k : ℕ) (D : ℕ) (hD : D = 2*(m+2)) (hk : 2*D ≤ k) :
    let j := 2*(k/D)
    Even j ∧ (1/(D:ℝ))*(k:ℝ) ≤ (j:ℝ) ∧ (j:ℝ) ≤ (1/((m:ℝ)+2))*k ∧ j < k := by
  have hd : 0 < D := by omega
  have hq := Nat.div_mul_le_self k D
  have hm := Nat.mod_lt k hd
  have he := Nat.mod_add_div k D
  have hq1 : 1 ≤ k / D := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have lo : k ≤ (2*(k/D))*D := by nlinarith only [he, hm, Nat.mul_le_mul_left D hq1]
  have hi : (2*(k/D))*(m+2) ≤ k := by nlinarith only [hq,hD,congrArg (fun t => (k/D)*t) hD]
  have hdR : 0 < (D:ℝ) := by exact_mod_cast hd
  have hh : 0 < (m:ℝ)+2 := by positivity
  dsimp only
  refine ⟨even_two_mul _, ?_, ?_, ?_⟩
  · rw [one_div_mul_eq_div, div_le_iff₀ hdR]
    exact_mod_cast lo
  · rw [one_div_mul_eq_div, le_div_iff₀ hh]
    exact_mod_cast hi
  · nlinarith only [hi, Nat.zero_le m, Nat.mul_le_mul_right (2*(k/D)) (show 2 ≤ m+2 by omega),hq1]

private theorem good_error (s : Finset ℕ) (G : ℕ → Prop) [DecidablePred G]
    {j k : ℕ} {ε : ℝ} (hk : 0 < k) (hs : 0 < s.card)
    (ho : (s.filter fun n => ¬Even n).card*k ≤ s.card*j)
    (hj : (j:ℝ) / k ≤ ε)
    (hbad : ((s.filter fun n => Even n ∧ ¬ G n).card:ℝ) ≤ ε * s.card) :
    |((s.filter fun n => Even n ∧ G n).card:ℝ)/s.card - 1| ≤ 2*ε := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := s) Even
  have h2 := Finset.card_filter_add_card_filter_not (s := s.filter Even) G
  simp only [filter_filter] at h2
  have hor : (((s.filter fun n => ¬Even n).card:ℝ))*k ≤ (s.card:ℝ)*j := by exact_mod_cast ho
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hsR : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have ho' : ((s.filter fun n => ¬Even n).card:ℝ) ≤ ε*s.card := by
    apply (le_of_mul_le_mul_right _ hkR)
    calc
      _ ≤ (s.card:ℝ)*j := hor
      _ ≤ (s.card:ℝ)*(ε*k) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hkR).1 hj) hsR.le
      _ = _ := by ring
  have ht : (s.filter fun n => Even n ∧ G n).card ≤ s.card := card_filter_le _ _
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hsR).2 (by exact_mod_cast ht)))]
  zify at h1 h2
  have hh1 := congrArg (fun z : ℤ => (z:ℝ)) h1
  have hh2 := congrArg (fun z : ℤ => (z:ℝ)) h2
  push_cast at hh1 hh2
  rw [neg_sub]
  suffices hac : 1-2*ε ≤ ((s.filter fun n => Even n ∧ G n).card:ℝ)/s.card by linarith only [hac]
  rw [le_div_iff₀ hsR]
  linarith only [hh1,hh2,hbad,ho']

end DigitalInterior

namespace DigitalInterior

open Conjectures.Goldbach.DigitalSparseWeightSlices_aux

theorem sparse_of_interior {b : ℕ} (hb : 2 ≤ b) (G : ℕ → Prop) [DecidablePred G]
    (h : ∀ a c : ℝ, 0 < a → a ≤ c → c < 1 →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
        ∀ k j : ℕ, a*(k:ℝ) ≤ (j:ℝ) → (j:ℝ) ≤ c*(k:ℝ) →
          (((weightSlice b k j).filter fun n => Even n ∧ ¬G n).card:ℝ) ≤
            C*(1+((weightSlice b k j).card:ℝ))^(1-δ)) :
    ∃ w : ℕ → ℕ, (∀ k, Even (w k)) ∧ Tendsto w atTop atTop ∧
      Tendsto (fun k : ℕ => (w k : ℝ)/k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => (((weightSlice b k (w k)).filter fun n => Even n ∧ G n).card:ℝ)/
        (weightSlice b k (w k)).card) atTop (𝓝 1) := by
  classical
  apply diagonal (good := fun k j => (((weightSlice b k j).filter fun n => Even n ∧ G n).card:ℝ) / (weightSlice b k j).card)
  intro m
  let D := 2*(m+2)
  have hd : 0 < D := by dsimp only [D]; omega
  have hD : (D:ℝ) = 2*((m:ℝ)+2) := by exact_mod_cast (rfl : D=2*(m+2))
  let a := 1/(D:ℝ)
  let c := 1/((m:ℝ)+2)
  have ha : 0 < a := div_pos one_pos (by exact_mod_cast hd)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hac : a ≤ c := by
    apply one_div_le_one_div_of_le (by positivity : 0 < (m:ℝ)+2)
    linarith only [hD, Nat.cast_nonneg (α := ℝ) m]
  have hc1 : c < 1 := by
    apply (div_lt_one (by positivity : 0 < (m:ℝ)+2)).2
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨δ,C,hδ,_,hC,hbound⟩ := h a c ha hac hc1
  let j (k : ℕ) := 2*(k/D)
  have hjtop : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n*D)] with k hk
    have hnk := (Nat.le_div_iff_mul_le hd).2 hk
    dsimp only [j]
    omega
  have hsize : Tendsto (fun k => ((weightSlice b k (j k)).card:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono' atTop _ hjtop
    filter_upwards [eventually_ge_atTop (2*D)] with k hk
    obtain ⟨_,_,_,hlt⟩ := stage_weight m k D rfl hk
    rw [card_weightSlice hb]
    exact (Nat.le_succ _).trans (by simpa only [Nat.choose_succ_self_right] using
      (Nat.choose_le_choose (j k) (show j k + 1 ≤ k from hlt)))
  filter_upwards [eventually_ge_atTop (2*D), (tendsto_atTop.1 hjtop m),
    hsize.eventually (pow_saving hC hδ hc)] with k hk hm hsave
  obtain ⟨he,hlo,hhi,hlt⟩ := stage_weight m k D rfl hk
  have hk0 : 0 < k := by omega
  have hs0 : 0 < (weightSlice b k (j k)).card := by
    rw [card_weightSlice hb]
    exact Nat.choose_pos (Nat.le_of_lt hlt)
  have hr : (j k:ℝ) / k ≤ c :=
    (div_le_iff₀ (by exact_mod_cast hk0 : 0 < (k:ℝ))).2 hhi
  have hc' : c ≤ 1 / ((m:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity : 0 < (m:ℝ)+1)
    linarith
  refine ⟨j k,he,hm,hr.trans hc', ?_⟩
  have hh := good_error (weightSlice b k (j k)) G hk0 hs0
    (odd_slice_bound hb hk0 he (Nat.le_of_lt hlt)) hr ((hbound k (j k) hlo hhi).trans hsave)
  exact hh.trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2))

end DigitalInterior
end

section
/-!
Generalization of the asymptotic assembly of DigitalSparseWeightSlices by
ant39140 (goldbach-proofs, Apache-2.0), using the circle-method framework of
James Cumberbatch, arXiv:2402.07921v1 (CC BY 4.0).
-/
open scoped BigOperators Classical Topology
open Finset Filter MeasureTheory intervalIntegral
open Conjectures.Goldbach.DigitalSparseWeightSlices_aux
namespace DigitalInterior
lemma parameterized_slice_bound {e : ℝ} (he : 0 < e) (heh : e ≤ 1 / 2) (C_cut : GoldbachMajorCutoff)
    {b s H N_modes X₁ : ℕ} {L c_maj : ℝ}
    (hb : 2 ≤ b) (hs2 : 2 ≤ s)
    (hs_decay : (1 + ((b - 1 : ℕ) : ℝ) * (DigitalInterior.thetaBase e b) ^ s) / (b : ℝ) ≤ (b : ℝ) ^ (-(19 / 20 : ℝ)))
    (hH : 0 < H) (hc_maj : 0 < c_maj)
    (hX₁ : ∀ X : ℕ, X₁ ≤ X →
      (@GoldbachSignedPairs.cappedGlobalModes C_cut X L).card ≤ N_modes ∧
      (∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (GoldbachSignedPairs.classModulus (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
          GoldbachSignedPairs.globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) →
        c_maj * (X : ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C_cut X m).re) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        t ∉ GoldbachNarrowMajor.arcs (4 * X) (@GoldbachWeightedException.cutoff C_cut X) →
        ‖GoldbachWeightedException.primeSeries X t‖ ≤ (X : ℝ) ^ (9 / 10 : ℝ)) ∧
      (∫ t in (0 : ℝ)..1, ‖GoldbachWeightedException.primeSeries X t‖ ^ 2) ≤
        (X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, e * (k : ℝ) ≤ (j : ℝ) → (j : ℝ) ≤ (1-e) * (k : ℝ) →
      (((weightSlice b k j).filter (fun n : ℕ => Even n ∧ noGoldbachPair n)).card : ℝ) ≤
        C * (1 + ((weightSlice b k j).card : ℝ)) ^ (1 - δ) := by
  have hs1 : 1 ≤ s := by omega
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (0 : ℝ) < s := zero_lt_one.trans_le hs1R
  have hb1R : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0R : (0 : ℝ) < b := zero_lt_one.trans hb1R
  let X_base : ℕ := max 1 (max X₁ 100)
  let α₁ : ℝ := Real.log (b : ℝ) / (160 * (s : ℝ))
  have hremain : 0 < 1 - e := by linarith only [heh]
  have hlt : 1 - e < 1 := sub_lt_self _ he
  have hlog : 0 < -Real.log (1-e) := neg_pos.mpr (Real.log_neg hremain hlt)
  let α₂ : ℝ := (-Real.log (1-e)) / 48
  have hα₁ : 0 < α₁ := div_pos (Real.log_pos hb1R) (by positivity)
  have hα₂ : 0 < α₂ := div_pos hlog (by norm_num)
  let α : ℝ := min α₁ α₂
  have hα : 0 < α := lt_min hα₁ hα₂
  let δ : ℝ := min (1 / 2 : ℝ) (α / Real.log 4)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hα hlog4_pos)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδα : δ * Real.log 4 ≤ α :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog4_pos.le).trans_eq
      (div_mul_cancel₀ α hlog4_pos.ne')
  obtain ⟨K₀, hK₀24, hK₀_props⟩ := exists_asymptotic_threshold (H := H) (X_base := X_base) hb hα
  let C₁ : ℝ := 1 + 3 * (4 / c_maj + (2 : ℝ) ^ N_modes)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let C_final : ℝ := max C₁ (1 + (2 : ℝ) ^ K₀)
  have hC_pos : 0 < C_final := lt_max_of_lt_left hC₁_pos
  refine ⟨δ, C_final, hδ0, hδ1, hC_pos, ?_⟩
  intro k j hlo hhi
  let S := weightSlice b k j
  let E := S.filter (fun n : ℕ => Even n ∧ noGoldbachPair n)
  change (E.card : ℝ) ≤ C_final * (1 + (S.card : ℝ)) ^ (1 - δ)
  have h1S_pos : 0 < 1 + (S.card : ℝ) := by positivity
  have h1S_ge1 : (1 : ℝ) ≤ 1 + (S.card : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  by_cases hkK : k < K₀
  · have hE_le_S : E.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
    have hS_le_2K : S.card ≤ 2 ^ K₀ := by
      rw [show S = weightSlice b k j from rfl, card_weightSlice hb]
      exact (choose_le_two_pow k j).trans (Nat.pow_le_pow_right (by norm_num) hkK.le)
    have h1S_le : 1 + (S.card : ℝ) ≤ 1 + (2 : ℝ) ^ K₀ := by
      exact_mod_cast Nat.add_le_add_left hS_le_2K 1
    have hpow_split : 1 + (S.card : ℝ) =
        (1 + (S.card : ℝ)) ^ δ * (1 + (S.card : ℝ)) ^ (1 - δ) := by
      rw [← Real.rpow_add h1S_pos, add_sub_cancel, Real.rpow_one]
    have hδ_le_1 : (1 + (S.card : ℝ)) ^ δ ≤ 1 + (S.card : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1S_ge1 hδ1.le
    calc
      (E.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hE_le_S
      _ ≤ 1 + (S.card : ℝ) := le_add_of_nonneg_left zero_le_one
      _ = (1 + (S.card : ℝ)) ^ δ * (1 + (S.card : ℝ)) ^ (1 - δ) := hpow_split
      _ ≤ (1 + (2 : ℝ) ^ K₀) * (1 + (S.card : ℝ)) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (hδ_le_1.trans h1S_le) (Real.rpow_nonneg h1S_pos.le _)
      _ ≤ C_final * (1 + (S.card : ℝ)) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1S_pos.le _)
  · have hk_ge_K₀ : K₀ ≤ k := by omega
    have hk24 : 24 ≤ k := hK₀24.trans hk_ge_K₀
    have hk4 : 4 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    have hj1 : 1 ≤ j := by
      have hjpos : (0:ℝ) < j := lt_of_lt_of_le (mul_pos he (by exact_mod_cast (show 0 < k by omega))) hlo
      exact Nat.cast_pos.mp hjpos
    obtain ⟨hm₀_ge_M, hH_scale, hpoly_exp⟩ := hK₀_props k hk_ge_K₀
    let m₀ : ℕ := k - k / 2
    have h34_exp : (1-e) ^ (k / 12) ≤ Real.exp (-2 * α * (k : ℝ)) := by
      have hk12_ge : (k : ℝ) / 24 ≤ ((k / 12 : ℕ) : ℝ) := by
        have hdiv : k ≤ 12 * (k / 12) + 11 := by omega
        have hdivR : (k : ℝ) ≤ 12 * ((k / 12 : ℕ) : ℝ) + 11 := by exact_mod_cast hdiv
        have hk24R : (24 : ℝ) ≤ k := by exact_mod_cast hk24
        linarith only [hdivR, hk24R]
      have hα_le : α ≤ α₂ := min_le_right _ _
      calc
        (1-e) ^ (k / 12) = Real.exp (Real.log (1-e) * ((k / 12 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hremain]
        _ = Real.exp (-(-Real.log (1-e)) * ((k / 12 : ℕ) : ℝ)) := by rw [neg_neg]
        _ ≤ Real.exp (-(-Real.log (1-e)) * ((k : ℝ) / 24)) := by
          apply Real.exp_le_exp.mpr
          have hpos_l : 0 < (-Real.log (1-e)) := hlog
          have hm := mul_le_mul_of_nonneg_left hk12_ge hpos_l.le
          linarith only [hm]
        _ = Real.exp (-2 * α₂ * (k : ℝ)) := by dsimp [α₂]; congr 1; ring
        _ ≤ Real.exp (-2 * α * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg (α := ℝ) k)
          linarith only [hm]
    have hb_exp : (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ)))) ≤
        Real.exp (-2 * α * (k : ℝ)) := by
      have hm₀_ge : (k : ℝ) / 2 ≤ (m₀ : ℝ) := by
        have hm2 : k ≤ 2 * m₀ := by dsimp [m₀]; omega
        have hm2R : (k : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hm2
        linarith only [hm2R]
      have hα_le : α ≤ α₁ := min_le_left _ _
      calc
        (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ))))
          = (b : ℝ) ^ (-(m₀ : ℝ) / (20 * (s : ℝ))) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0R.le]
              congr 1; ring
        _ ≤ (b : ℝ) ^ (-(k : ℝ) / (80 * (s : ℝ))) := by
              apply Real.rpow_le_rpow_of_exponent_le hb1R.le
              have hk0R : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have h1 : (k : ℝ) / 4 ≤ (m₀ : ℝ) := by linarith only [hm₀_ge, hk0R]
              have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 20 * (s : ℝ))
              have h3 : (k : ℝ) / 4 / (20 * (s : ℝ)) = (k : ℝ) / (80 * (s : ℝ)) := by ring
              rw [neg_div, neg_div]
              linarith only [h2, h3]
        _ = Real.exp (-2 * α₁ * (k : ℝ)) := by
              rw [Real.rpow_def_of_pos hb0R]
              dsimp [α₁]; congr 1; field_simp; ring
        _ ≤ Real.exp (-2 * α * (k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hm := mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg (α := ℝ) k)
              linarith only [hm]
    have hwin_bound : ∀ X : ℕ, X_base ≤ X → X ≤ b ^ k →
        (((b ^ m₀ : ℕ) : ℝ) / 4) ≤ (X : ℝ) →
        (((E.filter (fun m => m ∈ GoldbachCenterWindows.centralWindow X)).card : ℝ)) ≤
          (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      intro X hXb hXbk hXm₀
      have hX1 : 1 ≤ X := (le_max_left _ _).trans hXb
      have hXX₁ : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXb
      obtain ⟨hModesX, hMajX, hSupX, hL2X⟩ := hX₁ X hXX₁
      let W_E := E.filter (fun m => m ∈ GoldbachCenterWindows.centralWindow X)
      let W_out := W_E.filter (fun m =>
        (GoldbachSignedPairs.classModulus (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
          GoldbachSignedPairs.globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ))
      let W_in := S.filter (fun m =>
        (X : ℝ) ^ (81 / 400 : ℝ) <
          (GoldbachSignedPairs.classModulus (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
            GoldbachSignedPairs.globalLevel H m : ℝ))
      have hW_sub : W_E ⊆ W_out ∪ W_in := by
        intro m hm
        obtain ⟨hmE, _⟩ := Finset.mem_filter.mp hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hmE).1
        by_cases hle : (GoldbachSignedPairs.classModulus
            (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
            GoldbachSignedPairs.globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmS, lt_of_not_ge hle⟩)
      have hW_card : (W_E.card : ℝ) ≤ (W_out.card : ℝ) + (W_in.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hW_sub).trans (Finset.card_union_le _ _)
      have hW_out_le : (W_out.card : ℝ) ≤
          (4 / c_maj) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
        have hsubS : W_out ⊆ weightSlice b k j := fun m hm =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
        have hfl : ∀ m ∈ W_out, noGoldbachPair m ∧
            c_maj * (X : ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C_cut X m).re := by
          intro m hm
          obtain ⟨hmWE, hle⟩ := Finset.mem_filter.mp hm
          obtain ⟨hmE, hmC⟩ := Finset.mem_filter.mp hmWE
          obtain ⟨_, hev, hno⟩ := Finset.mem_filter.mp hmE
          exact ⟨hno, hMajX m hmC hev hle⟩
        have hm_card := DigitalInterior.minor_slice_window_card_le C_cut hb hs2 hs_decay hk4 he heh hlo hhi hX1 hXbk hc_maj
          hSupX hL2X W_out hsubS hfl
        have hX_pow : (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) ≤ 4 * Real.exp (-2 * α * (k : ℝ)) := by
          have hm₀_pos : 0 < ((b ^ m₀ : ℕ) : ℝ) / 4 := by
            have hb_pos : 0 < b ^ m₀ := pow_pos (by omega) m₀
            positivity
          have h1 : (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) ≤
              (((b ^ m₀ : ℕ) : ℝ) / 4) ^ (-(1 / (20 * (s : ℝ)))) :=
            Real.rpow_le_rpow_of_nonpos hm₀_pos hXm₀ (neg_nonpos.mpr (by positivity))
          have h2 : (((b ^ m₀ : ℕ) : ℝ) / 4) ^ (-(1 / (20 * (s : ℝ)))) =
              (4 : ℝ) ^ (1 / (20 * (s : ℝ))) * (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ)))) := by
            have hb_pos : (0 : ℝ) < (b ^ m₀ : ℕ) := by exact_mod_cast pow_pos (by omega) m₀
            rw [div_eq_mul_inv, Real.mul_rpow hb_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
          have h4_le : (4 : ℝ) ^ (1 / (20 * (s : ℝ))) ≤ 4 := by
            have hexp_le : 1 / (20 * (s : ℝ)) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith only [hs1R])
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          calc
            (X : ℝ) ^ (-(1 / (20 * (s : ℝ))))
              ≤ (4 : ℝ) ^ (1 / (20 * (s : ℝ))) * (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ)))) :=
                h1.trans_eq h2
            _ ≤ 4 * Real.exp (-2 * α * (k : ℝ)) :=
                mul_le_mul h4_le hb_exp (by positivity) (by norm_num)
        have hk1_sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith only [hk1_ge1]
        calc
          (W_out.card : ℝ)
            ≤ (((k + 1 : ℕ) : ℝ) / c_maj) * (S.card : ℝ) * (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := hm_card
          _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 / c_maj) * (S.card : ℝ) * (4 * Real.exp (-2 * α * (k : ℝ))) := by
              refine mul_le_mul ?_ hX_pow (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hk1_sq hc_maj.le) (Nat.cast_nonneg _)
          _ = (4 / c_maj) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
      have hW_in_le : (W_in.card : ℝ) ≤
          (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
        have hScaleX : (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) :=
          hH_scale.trans (Real.rpow_le_rpow (by positivity) hXm₀ (by norm_num))
        refine (DigitalInterior.major_exc_slice_card_le C_cut hb hH hk4 he heh hlo hhi hX1 hModesX hScaleX).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h34_exp (by positivity)) (Nat.cast_nonneg _)
      calc
        (W_E.card : ℝ) ≤ (W_out.card : ℝ) + (W_in.card : ℝ) := hW_card
        _ ≤ (4 / c_maj) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
              (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
            (add_le_add hW_out_le hW_in_le)
        _ = (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
    have hdyadic_m : ∀ m ∈ Finset.Ico m₀ k,
        (((E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)).card : ℝ)) ≤
          3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      intro m hm
      obtain ⟨hmm₀, hmk⟩ := Finset.mem_Ico.mp hm
      let Z : ℕ := b ^ m
      have hZ_ge_bm₀ : b ^ m₀ ≤ Z := Nat.pow_le_pow_right (by omega) hmm₀
      have hZ_ge_M : max 100 (3 * X_base + 1) ≤ Z := hm₀_ge_M.trans hZ_ge_bm₀
      have hZ100 : 100 ≤ Z := (le_max_left _ _).trans hZ_ge_M
      have hZ_le_bk : Z ≤ b ^ k := Nat.pow_le_pow_right (by omega) hmk.le
      have hcov := GoldbachCenterWindows.centralWindows_cover Z hZ100
      let Em := E.filter (fun n => Z ≤ n ∧ n ≤ 2 * Z)
      have hEm_sub : Em ⊆
          E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (Z / 3)) ∪
          E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (4 * Z / 9)) ∪
          E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (16 * Z / 27)) := by
        intro n hn
        obtain ⟨hnE, hnlo, hnhi⟩ := Finset.mem_filter.mp hn
        have hc := hcov (Finset.mem_Icc.mpr ⟨hnlo, hnhi⟩)
        rcases Finset.mem_union.mp hc with hc12 | h3
        · rcases Finset.mem_union.mp hc12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnE, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnE, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnE, h3⟩)
      have hEm_card : (Em.card : ℝ) ≤
          ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (Z / 3))).card : ℝ) +
          ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (4 * Z / 9))).card : ℝ) +
          ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (16 * Z / 27))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hEm_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hZ3X : 3 * X_base + 1 ≤ Z := (le_max_right _ _).trans hZ_ge_M
      have hbm₀_le_Z : ((b ^ m₀ : ℕ) : ℝ) / 4 ≤ (Z : ℝ) / 4 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hZ_ge_bm₀) (by norm_num)
      have hb1 := hwin_bound (Z / 3) (by omega) (by omega)
        (hbm₀_le_Z.trans (by
          have h4 : Z ≤ 4 * (Z / 3) := by omega
          have h4R : (Z : ℝ) ≤ 4 * ((Z / 3 : ℕ) : ℝ) := by exact_mod_cast h4
          linarith only [h4R]))
      have hb2 := hwin_bound (4 * Z / 9) (by omega) (by omega)
        (hbm₀_le_Z.trans (by
          have h4 : Z ≤ 4 * (4 * Z / 9) := by omega
          have h4R : (Z : ℝ) ≤ 4 * ((4 * Z / 9 : ℕ) : ℝ) := by exact_mod_cast h4
          linarith only [h4R]))
      have hb3 := hwin_bound (16 * Z / 27) (by omega) (by omega)
        (hbm₀_le_Z.trans (by
          have h4 : Z ≤ 4 * (16 * Z / 27) := by omega
          have h4R : (Z : ℝ) ≤ 4 * ((16 * Z / 27 : ℕ) : ℝ) := by exact_mod_cast h4
          linarith only [h4R]))
      calc
        (Em.card : ℝ)
          ≤ ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (Z / 3))).card : ℝ) +
            ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (4 * Z / 9))).card : ℝ) +
            ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (16 * Z / 27))).card : ℝ) := hEm_card
        _ ≤ (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
            (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
            (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
          (add_le_add (add_le_add hb1 hb2) hb3)
        _ = 3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
    have hE_decomp : E ⊆ weightSlice b m₀ j ∪
        (Finset.Ico m₀ k).biUnion (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)) := by
      intro n hn
      obtain ⟨hnS, _⟩ := Finset.mem_filter.mp hn
      have hu := weightSlice_subset_low_union_dyadic (m₀ := m₀) hb hj1 hnS
      rcases Finset.mem_union.mp hu with hlow | hhigh
      · exact Finset.mem_union_left _ hlow
      · obtain ⟨m, hmI, hnm⟩ := Finset.mem_biUnion.mp hhigh
        obtain ⟨_, hnlo, hnhi⟩ := Finset.mem_filter.mp hnm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨m, hmI, Finset.mem_filter.mpr ⟨hn, hnlo, hnhi⟩⟩)
    have hlow_card : ((weightSlice b m₀ j).card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      rw [card_weightSlice hb]
      have hc := DigitalInterior.choose_sub_le hk4 he heh hlo hhi (Nat.div_le_self k 2) (Nat.zero_le _) (Nat.zero_le _)
      simp only [Nat.sub_zero] at hc
      have hpow_le : (1-e) ^ (k / 2) ≤ (1-e) ^ (k / 12) :=
        pow_le_pow_of_le_one hremain.le hlt.le (by omega)
      have hk1_cub : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
        have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hsq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hk1_ge1]
        nlinarith only [hk1_ge1, hsq]
      have hS_eq : (Nat.choose k j : ℝ) = (S.card : ℝ) := by
        rw [show S = weightSlice b k j from rfl, card_weightSlice hb]
      rw [hS_eq] at hc
      calc
        (Nat.choose m₀ j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (1-e) ^ (k / 2) * (S.card : ℝ) := hc
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul hk1_cub (hpow_le.trans h34_exp) (by positivity) (by positivity)
    have hhigh_card : (((Finset.Ico m₀ k).biUnion
          (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) ≤
        3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 3 *
          Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      have hbi : (((Finset.Ico m₀ k).biUnion
            (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) ≤
          ∑ m ∈ Finset.Ico m₀ k,
            (((E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)).card : ℝ)) := by
        exact_mod_cast Finset.card_biUnion_le
      have hIco_card : (((Finset.Ico m₀ k).card : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (Nat.sub_le k m₀).trans (Nat.le_succ k)
      calc
        (((Finset.Ico m₀ k).biUnion
            (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ)
          ≤ ∑ _m ∈ Finset.Ico m₀ k,
              3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
            hbi.trans (Finset.sum_le_sum hdyadic_m)
        _ = (((Finset.Ico m₀ k).card : ℕ) : ℝ) *
              (3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              (3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hIco_card (by positivity)
        _ = 3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
    have hE_tot : (E.card : ℝ) ≤
        C₁ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      have hu_card : (E.card : ℝ) ≤ ((weightSlice b m₀ j).card : ℝ) +
          (((Finset.Ico m₀ k).biUnion
            (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hE_decomp).trans (Finset.card_union_le _ _)
      calc
        (E.card : ℝ) ≤ ((weightSlice b m₀ j).card : ℝ) +
            (((Finset.Ico m₀ k).biUnion
              (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) := hu_card
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
            3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
          (add_le_add hlow_card hhigh_card)
        _ = C₁ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
          dsimp [C₁]; ring
    have hexp_split : Real.exp (-2 * α * (k : ℝ)) =
        Real.exp (-α * (k : ℝ)) * Real.exp (-α * (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hexp_rpow : Real.exp (-α * (k : ℝ)) * (S.card : ℝ) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) := by
      have hdel := one_add_slice_rpow_delta_le (j := j) hb hk1 hδ0.le hδα
      have hexp_inv : Real.exp (-α * (k : ℝ)) ≤ (1 + (S.card : ℝ)) ^ (-δ) := by
        rw [neg_mul, Real.exp_neg, Real.rpow_neg h1S_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1S_pos δ) hdel
      have hS_le : (S.card : ℝ) ≤ 1 + (S.card : ℝ) := le_add_of_nonneg_left zero_le_one
      calc
        Real.exp (-α * (k : ℝ)) * (S.card : ℝ)
          ≤ (1 + (S.card : ℝ)) ^ (-δ) * (1 + (S.card : ℝ)) :=
            mul_le_mul hexp_inv hS_le (Nat.cast_nonneg _) (Real.rpow_nonneg h1S_pos.le _)
        _ = (1 + (S.card : ℝ)) ^ (-δ) * (1 + (S.card : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (1 + (S.card : ℝ)) ^ (1 - δ) := by
            rw [← Real.rpow_add h1S_pos]
            congr 1; ring
    calc
      (E.card : ℝ)
        ≤ C₁ * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-α * (k : ℝ))) *
            (Real.exp (-α * (k : ℝ)) * (S.card : ℝ)) := by
          refine hE_tot.trans_eq ?_
          rw [hexp_split]; ring
      _ ≤ C₁ * 1 * (1 + (S.card : ℝ)) ^ (1 - δ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpoly_exp hC₁_pos.le) hexp_rpow
            (by positivity) (by positivity)
      _ ≤ C_final * (1 + (S.card : ℝ)) ^ (1 - δ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1S_pos.le _)

theorem interior (b : ℕ) (hb : 2 ≤ b) {e : ℝ} (he : 0 < e) (heh : e ≤ 1 / 2) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, e * (k : ℝ) ≤ (j : ℝ) → (j : ℝ) ≤ (1-e) * (k : ℝ) →
      (((weightSlice b k j).filter (fun n : ℕ => Even n ∧ noGoldbachPair n)).card : ℝ) ≤
        C * (1 + ((weightSlice b k j).card : ℝ)) ^ (1 - δ) := by
  obtain ⟨s, hs2, hs_decay⟩ := DigitalInterior.exists_good_moment_exponent hb he heh
  obtain ⟨C_cut, L, H, N_modes, c_maj, _, hH, hc_maj, hCardModes, hMajFloor⟩ :=
    major_floor_outside_classModulus
  have hs1 : 1 ≤ s := by omega
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hCardModes.and (hMajFloor.and
      ((primeSeries_minor_sup_eventually C_cut).and (primeSeries_L2_eventually C_cut hs1))))
  exact DigitalInterior.parameterized_slice_bound he heh C_cut hb hs2 hs_decay hH hc_maj hX₁


theorem arbitrary_interior (b : ℕ) (hb : 2 ≤ b) (a c : ℝ)
    (ha : 0 < a) (_hac : a ≤ c) (hc : c < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ,
      a * (k : ℝ) ≤ (j : ℝ) → (j : ℝ) ≤ c * (k : ℝ) →
      (((weightSlice b k j).filter (fun n : ℕ => Even n ∧ noGoldbachPair n)).card : ℝ) ≤
        C * (1 + ((weightSlice b k j).card : ℝ)) ^ (1 - δ) := by
  let e := min (1 / 2 : ℝ) (min a (1-c))
  have he : 0 < e := lt_min (by norm_num) (lt_min ha (sub_pos.mpr hc))
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := interior b hb he (min_le_left _ _)
  refine ⟨δ,C,hδ,hδ',hC,?_⟩
  intro k j hlo hhi
  have heA : e ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have heC : e ≤ 1-c := (min_le_right _ _).trans (min_le_right _ _)
  exact h k j ((mul_le_mul_of_nonneg_right heA (Nat.cast_nonneg _)).trans hlo)
    (hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [heC]) (Nat.cast_nonneg _)))

end DigitalInterior
end

theorem Conjectures.Goldbach.DigitalInteriorSparseLayers : (
by
  classical
  exact
    let S : ℕ → ℕ → ℕ → Finset ℕ := fun b k j =>
      (Finset.range (b ^ k)).filter fun n =>
        (∀ i < k, (n / b ^ i) % b ≤ 1) ∧
        ((Finset.range k).filter fun i => (n / b ^ i) % b = 1).card = j
    let G : ℕ → Prop := fun n => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
    ∀ b : ℕ, 2 ≤ b →
      (∀ a c : ℝ, 0 < a → a ≤ c → c < 1 →
        ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
          ∀ k j : ℕ, a * (k : ℝ) ≤ (j : ℝ) → (j : ℝ) ≤ c * (k : ℝ) →
            (((S b k j).filter fun n => Even n ∧ ¬ G n).card : ℝ) ≤
              C * (1 + ((S b k j).card : ℝ)) ^ (1 - δ)) ∧
      (∃ w : ℕ → ℕ, (∀ k, Even (w k)) ∧
        Filter.Tendsto w Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k : ℕ => (w k : ℝ) / (k : ℝ)) Filter.atTop (nhds (0 : ℝ)) ∧
        Filter.Tendsto (fun k : ℕ =>
          (((S b k (w k)).filter fun n => Even n ∧ G n).card : ℝ) /
            ((S b k (w k)).card : ℝ)) Filter.atTop (nhds (1 : ℝ)))
) := by
  classical
  intro S G b hb
  have first : ∀ a c : ℝ, 0 < a → a ≤ c → c < 1 →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ,
        a * (k : ℝ) ≤ (j : ℝ) → (j : ℝ) ≤ c * (k : ℝ) →
        (((S b k j).filter fun n => Even n ∧ ¬ G n).card : ℝ) ≤
          C * (1 + ((S b k j).card : ℝ)) ^ (1 - δ) := by
    intro a c ha hac hc
    obtain ⟨δ,C,hδ,hδ',hC,h⟩ := DigitalInterior.arbitrary_interior b hb a c ha hac hc
    refine ⟨δ,C,hδ,hδ',hC,?_⟩
    intro k j hlo hhi
    have hS : S b k j = Conjectures.Goldbach.DigitalSparseWeightSlices_aux.weightSlice b k j := by
      rfl
    have hE : (S b k j).filter (fun n => Even n ∧ ¬ G n) =
        (Conjectures.Goldbach.DigitalSparseWeightSlices_aux.weightSlice b k j).filter
          (fun n => Even n ∧ Conjectures.Goldbach.DigitalSparseWeightSlices_aux.noGoldbachPair n) := by
      rw [hS]
      exact Finset.filter_congr (fun _ _ => Iff.rfl)
    rw [hE,hS]
    exact h k j hlo hhi
  exact ⟨first, DigitalInterior.sparse_of_interior hb G first⟩
