import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-! Few Goldbach representations on the values of a positive quadratic. Portions adapted from Andrew D. Droll, Claude, Gemini and GPT, goldbach-frontier v0.1.0, Apache-2.0, Zenodo 24657047. -/


section

namespace Goldbach

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
def ModelL2Bound : Prop :=
  ∀ (Q0 N : ℕ) (Wm : ℝ), 1 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) →
    ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 ≤ (N : ℝ) * selbergG Q0 + 2 * ((Q0 : ℝ) * Wm) ^ 2

set_option maxHeartbeats 2500000 in
def SelbergGLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ C * (1 + Real.log Q0)

end Goldbach

end


section

namespace Goldbach

open Finset

namespace Fourier

set_option maxHeartbeats 2500000 in
lemma parseval_expSum (u : ℕ → ℂ) (N M : ℕ) (hNM : N < M) :
    ∑ k ∈ range M, ‖expSum u N ((k : ℝ) / M)‖ ^ 2 = (M : ℝ) * ∑ m ∈ Icc 1 N, ‖u m‖ ^ 2 := by
  have hM : 0 < M := by omega
  have h := parseval_gen M hM (Icc 1 N) u (fun m => (m : ℤ)) (by
    intro s hs t ht hdvd
    rw [mem_Icc] at hs ht
    have hdvd' : (M : ℤ) ∣ (s : ℤ) - (t : ℤ) := hdvd
    have h0 : (s : ℤ) - (t : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd'
      rw [abs_lt]
      constructor <;> omega
    omega)
  have hx : ∀ m k : ℕ, e ((m : ℝ) * ((k : ℝ) / M)) = e ((((m : ℤ)) : ℝ) * k / M) := by
    intro m k
    congr 1
    push_cast
    ring
  unfold expSum
  simp only [hx]
  exact h

set_option maxHeartbeats 2500000 in
lemma addCount_inversion (f : ℕ → ℂ) (N M n : ℕ) (hNM : 2 * N < M) (hn : n < M) :
    ∑ k ∈ range M, expSum f N ((k : ℝ) / M) ^ 2 * e (-((n : ℝ) * ((k : ℝ) / M))) =
      (M : ℂ) * addCount f f N n := by
  have hM : 0 < M := by omega
  have key := kernel_sum M hM (Icc 1 N) (Icc 1 N) f f
    (fun s k => e ((s : ℝ) * ((k : ℝ) / M))) (fun t k => e ((t : ℝ) * ((k : ℝ) / M)))
    (fun k => e (-((n : ℝ) * ((k : ℝ) / M)))) (fun s t => (s : ℤ) + (t : ℤ) - (n : ℤ)) (by
      intro s t k
      show e ((s : ℝ) * ((k : ℝ) / M)) * e ((t : ℝ) * ((k : ℝ) / M)) *
          e (-((n : ℝ) * ((k : ℝ) / M))) = e ((((s : ℤ) + (t : ℤ) - (n : ℤ) : ℤ) : ℝ) * k / M)
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring)
  calc ∑ k ∈ range M, expSum f N ((k : ℝ) / M) ^ 2 * e (-((n : ℝ) * ((k : ℝ) / M)))
      = ∑ k ∈ range M, (∑ s ∈ Icc 1 N, f s * e ((s : ℝ) * ((k : ℝ) / M))) *
          (∑ t ∈ Icc 1 N, f t * e ((t : ℝ) * ((k : ℝ) / M))) *
          e (-((n : ℝ) * ((k : ℝ) / M))) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sq]
        rfl
    _ = ∑ s ∈ Icc 1 N, ∑ t ∈ Icc 1 N, f s * f t *
          (if (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) then (M : ℂ) else 0) := key
    _ = ∑ s ∈ Icc 1 N, (if s < n ∧ n - s ≤ N then (M : ℂ) * (f s * f (n - s)) else 0) := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_Icc] at hs
        by_cases hc : s < n ∧ n - s ≤ N
        · rw [if_pos hc, sum_eq_single (n - s)]
          · have h0 : (s : ℤ) + ((n - s : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            rw [h0, if_pos (dvd_zero _)]
            ring
          · intro t ht hne
            rw [mem_Icc] at ht
            have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
              intro hdvd
              have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
                apply Int.eq_zero_of_abs_lt_dvd hdvd
                rw [abs_lt]
                constructor <;> omega
              omega
            rw [if_neg hnd, mul_zero]
          · intro hnot
            exact absurd (mem_Icc.mpr ⟨by omega, hc.2⟩) hnot
        · rw [if_neg hc]
          refine sum_eq_zero fun t ht => ?_
          rw [mem_Icc] at ht
          have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
            intro hdvd
            have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              constructor <;> omega
            omega
          rw [if_neg hnd, mul_zero]
    _ = (M : ℂ) * addCount f f N n := by
        unfold addCount
        rw [mul_sum, sum_filter]

end Fourier

end Goldbach

end


section

namespace Goldbach

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_card_dyadic_block (N : ℕ) : (Ico N (2 * N)).card = N := by
  rw [Nat.card_Ico]
  omega

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerW_nonneg (L : ℕ) (j : ℤ) : 0 ≤ fejerW L j :=
  le_max_left _ _

set_option maxHeartbeats 2500000 in
private noncomputable def fewLocal_WeightedRow_fejerSeries (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * θ)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerKernel_neg (L : ℕ) (θ : ℝ) :
    fejerKernel L (-θ) = fejerKernel L θ := by
  unfold fejerKernel
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, ← Fourier.conj_e, Complex.conj_re]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejer_difference_card (L : ℕ) (j : ℤ) (hj : j ∈ Icc (-(L : ℤ)) L) :
    (((range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)).card : ℝ) =
      (L : ℝ) - |(j : ℝ)| := by
  rw [mem_Icc] at hj
  let pairs := (range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)
  let seconds := Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))
  have hcard : pairs.card = seconds.card := by
    refine card_nbij' (fun p => (p.2 : ℤ)) (fun q => ((q + j).toNat, q.toNat)) ?_ ?_ ?_ ?_
    · intro p hp
      change p ∈ pairs at hp
      change (p.2 : ℤ) ∈ seconds
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff]
      omega
    · intro q hq
      change q ∈ seconds at hq
      change ((q + j).toNat, q.toNat) ∈ pairs
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      simp only [pairs, mem_filter, mem_product, mem_range]
      omega
    · intro p hp
      change p ∈ pairs at hp
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      exact Prod.ext (by dsimp; omega) (by simp)
    · intro q hq
      change q ∈ seconds at hq
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      change (q.toNat : ℤ) = q
      omega
  have hends : max 0 (-j) ≤ min (L : ℤ) ((L : ℤ) - j) := by
    simp only [le_min_iff, max_le_iff]
    omega
  have hcardInt : (pairs.card : ℤ) = (L : ℤ) - |j| := by
    rw [hcard]
    change ((Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))).card : ℤ) = (L : ℤ) - |j|
    rw [Int.card_Ico_of_le _ _ hends]
    by_cases h : 0 ≤ j
    · rw [abs_of_nonneg h, max_eq_left (by omega), min_eq_right (by omega)]
      omega
    · rw [abs_of_neg (by omega : j < 0), max_eq_right (by omega), min_eq_left (by omega)]
  change (pairs.card : ℝ) = (L : ℝ) - |(j : ℝ)|
  exact_mod_cast hcardInt

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerSeries_mul (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    (L : ℂ) * fewLocal_WeightedRow_fejerSeries L θ =
      ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ : ℝ) : ℂ) ^ 2 := by
  let difference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    (L : ℂ) * fewLocal_WeightedRow_fejerSeries L θ =
        ∑ j ∈ Icc (-(L : ℤ)) L, ∑ _ ∈ (range L ×ˢ range L).filter (fun p => difference p = j),
          e ((j : ℝ) * θ) := by
      rw [fewLocal_WeightedRow_fejerSeries, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hcount := fewLocal_WeightedRow_fejer_difference_card L j hj
      have hsub : 0 ≤ (L : ℝ) - |(j : ℝ)| := by rw [← hcount]; positivity
      have hratio : 1 - |(j : ℝ)| / L = ((L : ℝ) - |(j : ℝ)|) / L := by
        rw [sub_div, div_self hLr.ne']
      have hweight : (L : ℝ) * fejerW L j =
          (((range L ×ˢ range L).filter (fun p => difference p = j)).card : ℝ) := by
        rw [fejerW, hratio, max_eq_right (div_nonneg hsub hLr.le), hcount]
        field_simp
      exact_mod_cast hweight
    _ = ∑ p ∈ range L ×ˢ range L, e ((difference p : ℝ) * θ) := by
      refine sum_fiberwise_of_maps_to' (s := range L ×ˢ range L) (t := Icc (-(L : ℤ)) L)
        (g := difference) (fun p hp => ?_) (fun j => e ((j : ℝ) * θ))
      simp only [mem_product, mem_range] at hp
      rw [mem_Icc]
      dsimp [difference]
      omega
    _ = _ := by
      rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [Fourier.conj_e, ← Fourier.e_add]
      congr 1
      push_cast [difference]
      ring

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerSeries_eq_norm_sq_div (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fewLocal_WeightedRow_fejerSeries L θ = ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ ^ 2 / (L : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    eq_div_iff (Nat.cast_ne_zero.mpr hL.ne'), mul_comm]
  exact fewLocal_WeightedRow_fejerSeries_mul L hL θ

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerSeries_eq_ofReal (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fewLocal_WeightedRow_fejerSeries L θ = (fejerKernel L θ : ℂ) := by
  rw [fewLocal_WeightedRow_fejerSeries_eq_norm_sq_div L hL, fejerKernel_eq_norm_sq_div L hL]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejer_energy_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (L : ℕ) (hL : 0 < L) :
    ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∑ r ∈ S, c r * e ((j : ℝ) * x r)‖ ^ 2 ≤
      ∑ r ∈ S, ∑ s ∈ S, ‖c r‖ * ‖c s‖ * fejerKernel L (x r - x s) := by
  let energy : ℝ :=
    ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∑ r ∈ S, c r * e ((j : ℝ) * x r)‖ ^ 2
  have hexpand : (energy : ℂ) =
      ∑ r ∈ S, ∑ s ∈ S, c r * (starRingEnd ℂ) (c s) * (fejerKernel L (x r - x s) : ℂ) := by
    calc
      (energy : ℂ) =
          ∑ j ∈ Icc (-(L : ℤ)) L, ∑ r ∈ S, ∑ s ∈ S,
            (c r * (starRingEnd ℂ) (c s)) *
              ((fejerW L j : ℂ) * e ((j : ℝ) * (x r - x s))) := by
        simp only [energy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine sum_congr rfl fun j _ => ?_
        rw [← Complex.mul_conj', map_sum, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [map_mul, Fourier.conj_e]
        have hphase : e ((j : ℝ) * x r) * e (-((j : ℝ) * x s)) =
            e ((j : ℝ) * (x r - x s)) := by
          rw [← Fourier.e_add]
          congr 1
          ring
        rw [← hphase]
        ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum, ← fewLocal_WeightedRow_fejerSeries_eq_ofReal L hL]
        rfl
  calc
    energy = ‖(energy : ℂ)‖ :=
      (Complex.norm_of_nonneg (sum_nonneg fun j _ =>
        mul_nonneg (fewLocal_WeightedRow_fejerW_nonneg L j) (sq_nonneg _))).symm
    _ = ‖∑ r ∈ S, ∑ s ∈ S, c r * (starRingEnd ℂ) (c s) * (fejerKernel L (x r - x s) : ℂ)‖ := by
      rw [hexpand]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_)
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (fejerKernel_nonneg _ _)]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_block_energy_le_fejer (M : ℕ) (hM : 2 ≤ M) (f : ℤ → ℂ) :
    ∑ m ∈ Ico M (2 * M), ‖f (m : ℤ)‖ ^ 2 ≤
      4 * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * ‖f (j + ((3 * M / 2 : ℕ) : ℤ))‖ ^ 2 := by
  let center : ℕ := 3 * M / 2
  let shift (m : ℕ) : ℤ := (m : ℤ) - (center : ℤ)
  let g (j : ℤ) : ℝ := fejerW (2 * M) j * ‖f (j + (center : ℤ))‖ ^ 2
  have hshift (m : ℕ) (hm : m ∈ Ico M (2 * M)) : -(M : ℤ) ≤ shift m ∧ shift m ≤ (M : ℤ) := by
    rw [mem_Ico] at hm
    dsimp [shift, center]
    omega
  have hsubset : (Ico M (2 * M)).image shift ⊆
      Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    have := hshift m hm
    rw [mem_Icc]
    omega
  have hinj : Function.Injective shift := by
    intro m m' h
    dsimp [shift] at h
    omega
  have hweight (m : ℕ) (hm : m ∈ Ico M (2 * M)) : 1 ≤ 4 * fejerW (2 * M) (shift m) := by
    have h := hshift m hm
    have habs : |(shift m : ℝ)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hL : 0 < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    have hhalf : |(shift m : ℝ)| / ((2 * M : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hL]
      push_cast
      linarith
    have hmax := le_max_right (0 : ℝ) (1 - |(shift m : ℝ)| / ((2 * M : ℕ) : ℝ))
    unfold fejerW
    linarith
  calc
    _ ≤ ∑ m ∈ Ico M (2 * M), 4 * g (shift m) := by
      refine sum_le_sum fun m hm => ?_
      dsimp [g]
      rw [show shift m + (center : ℤ) = (m : ℤ) by exact sub_add_cancel _ _, ← mul_assoc]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hweight m hm) (sq_nonneg ‖f (m : ℤ)‖)
    _ = 4 * ∑ j ∈ (Ico M (2 * M)).image shift, g j := by
      rw [mul_sum, sum_image hinj.injOn]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ =>
          mul_nonneg (fewLocal_WeightedRow_fejerW_nonneg (2 * M) j) (sq_nonneg _))) (by norm_num)

set_option maxHeartbeats 2500000 in
private noncomputable def fewLocal_WeightedRow_fejerRowKernel (M N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    fejerKernel (2 * M) ((n : ℝ) * x - (n' : ℝ) * y)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerRowKernel_nonneg (M N : ℕ) (x y : ℝ) : 0 ≤ fewLocal_WeightedRow_fejerRowKernel M N x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg _ _

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejerRowKernel_symm (M N : ℕ) (x y : ℝ) :
    fewLocal_WeightedRow_fejerRowKernel M N x y = fewLocal_WeightedRow_fejerRowKernel M N y x := by
  unfold fewLocal_WeightedRow_fejerRowKernel
  rw [sum_comm]
  refine sum_congr rfl fun n' _ => sum_congr rfl fun n _ => ?_
  simpa only [neg_sub] using
    (fewLocal_WeightedRow_fejerKernel_neg (2 * M) ((n : ℝ) * x - (n' : ℝ) * y)).symm

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejer_schur {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (w : ι → ℝ)
    (hK : ∀ r s, 0 ≤ K r s) (hSymm : ∀ r s, K r s = K s r)
    (B : ℝ) (hB : ∀ r, ∑ s, K r s ≤ B) :
    ∑ r, ∑ s, w r * w s * K r s ≤ B * ∑ r, w r ^ 2 := by
  have hswap : (∑ r, ∑ s, w s ^ 2 * K r s) = ∑ r, ∑ s, w r ^ 2 * K r s := by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hSymm r s]
  calc
    _ ≤ ∑ r, ∑ s, (w r ^ 2 + w s ^ 2) / 2 * K r s := by
      refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w r - w s)]) (hK r s)
    _ = ((∑ r, ∑ s, w r ^ 2 * K r s) + (∑ r, ∑ s, w s ^ 2 * K r s)) / 2 := by
      simp_rw [div_mul_eq_mul_div₀, add_mul, ← sum_div, sum_add_distrib]
    _ = ∑ r, w r ^ 2 * ∑ s, K r s := by
      rw [hswap]
      simp only [mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB r) (sq_nonneg _)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_WeightedRow_fejer_dual_energy_le {ι : Type*} [Fintype ι] (b : ℕ → ℂ) (M N : ℕ) (hM : 2 ≤ M)
    (Bb : ℝ) (hb : ∀ n, ‖b n‖ ≤ Bb) (α : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (hB : ∀ r, ∑ s, fewLocal_WeightedRow_fejerRowKernel M N (α r) (α s) ≤ B) :
    ∑ m ∈ Ico M (2 * M),
      ‖∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r))‖ ^ 2 ≤
      4 * Bb ^ 2 * (B * ∑ r, ‖c r‖ ^ 2) := by
  let S : Finset (ι × ℕ) := univ ×ˢ Ico N (2 * N)
  let x (p : ι × ℕ) : ℝ := (p.2 : ℝ) * α p.1
  let u (m : ℤ) : ℂ := ∑ p ∈ S, (c p.1 * b p.2) * e ((m : ℝ) * x p)
  let center : ℕ := 3 * M / 2
  let cShift (p : ι × ℕ) : ℂ := (c p.1 * b p.2) * e ((center : ℝ) * x p)
  have hL : 0 < 2 * M := by omega
  have hBb : 0 ≤ Bb := (norm_nonneg _).trans (hb 0)
  have huNat (m : ℕ) :
      u (m : ℤ) = ∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r)) := by
    simp only [u, S, x, sum_product, Int.cast_natCast, mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← mul_assoc (m : ℝ) (n : ℝ)]
  have huShift (j : ℤ) :
      u (j + (center : ℤ)) = ∑ p ∈ S, cShift p * e ((j : ℝ) * x p) := by
    unfold u cShift
    refine sum_congr rfl fun p _ => ?_
    simp only [Int.cast_add, Int.cast_natCast, add_mul, Fourier.e_add]
    ring
  have hcShift (p : ι × ℕ) : ‖cShift p‖ = ‖c p.1‖ * ‖b p.2‖ := by
    simp [cShift, fewLocal_WeightedRow_norm_e]
  let K (r s : ι) := fewLocal_WeightedRow_fejerRowKernel M N (α r) (α s)
  have hgroup :
      (∑ p ∈ S, ∑ q ∈ S, ‖c p.1‖ * ‖c q.1‖ * fejerKernel (2 * M) (x p - x q)) =
        ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * K r s := by
    simp only [S, x, sum_product]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [K, fewLocal_WeightedRow_fejerRowKernel, mul_sum]
  simp_rw [← huNat]
  calc
    _ ≤ 4 * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * ‖u (j + (center : ℤ))‖ ^ 2 :=
      fewLocal_WeightedRow_block_energy_le_fejer M hM u
    _ ≤ 4 * ∑ p ∈ S, ∑ q ∈ S, ‖cShift p‖ * ‖cShift q‖ * fejerKernel (2 * M) (x p - x q) := by
      simp_rw [huShift]
      exact mul_le_mul_of_nonneg_left (fewLocal_WeightedRow_fejer_energy_le S cShift x (2 * M) hL) (by norm_num)
    _ ≤ 4 * (Bb ^ 2 *
        ∑ p ∈ S, ∑ q ∈ S, ‖c p.1‖ * ‖c q.1‖ * fejerKernel (2 * M) (x p - x q)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [mul_sum]
      refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      rw [hcShift, hcShift, pow_two, mul_mul_mul_comm, mul_right_comm _ (‖b p.2‖ * ‖b q.2‖)]
      rw [mul_comm (Bb * Bb)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (norm_nonneg _) hBb)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fejerKernel_nonneg _ _))
    _ = 4 * Bb ^ 2 * (∑ r, ∑ s, ‖c r‖ * ‖c s‖ * K r s) := by rw [hgroup]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fewLocal_WeightedRow_fejer_schur K (fun r => ‖c r‖) (fun r s => fewLocal_WeightedRow_fejerRowKernel_nonneg M N (α r) (α s))
        (fun r s => fewLocal_WeightedRow_fejerRowKernel_symm M N (α r) (α s)) B hB) (by positivity)

set_option maxHeartbeats 2500000 in
theorem fejer_bilinear_sieve {ι : Type*} [Fintype ι] (a b : ℕ → ℂ) (M N : ℕ)
    (hM : 2 ≤ M) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb)
    (α : ι → ℝ) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ r, ∑ s, ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
      fejerKernel (2 * M) ((n : ℝ) * α r - (n' : ℝ) * α s) ≤ B) :
    ∑ r, ‖bilinSum a b M N (α r)‖ ^ 2 ≤ 4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * B := by
  let T (r : ι) : ℂ := bilinSum a b M N (α r)
  let c (r : ι) : ℂ := (starRingEnd ℂ) (T r)
  let u (m : ℕ) : ℂ := ∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r))
  let total : ℝ := ∑ r, ‖T r‖ ^ 2
  have htotal : 0 ≤ total := sum_nonneg fun _ _ => sq_nonneg _
  have hdual : (total : ℂ) = ∑ m ∈ Ico M (2 * M), a m * u m := by
    calc
      (total : ℂ) = ∑ r, c r * T r := by
        simp only [total, Complex.ofReal_sum, Complex.ofReal_pow, c, Complex.conj_mul']
      _ = _ := by
        simp only [T, bilinSum, u, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
        ring
  have hcoeff : ∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2 ≤ (M : ℝ) * Ba ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ Ico M (2 * M), Ba ^ 2 :=
        sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, fewLocal_WeightedRow_card_dyadic_block]
  have henergy : ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 ≤ 4 * Bb ^ 2 * (B * total) := by
    simpa only [u, c, Complex.norm_conj, total] using
      fewLocal_WeightedRow_fejer_dual_energy_le b M N hM Bb hb α c B hB
  have htotalSq : total ^ 2 ≤ (4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * B) * total := by
    calc
      total ^ 2 = ‖∑ m ∈ Ico M (2 * M), a m * u m‖ ^ 2 := by
        rw [← hdual, Complex.norm_of_nonneg htotal]
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ * ‖u m‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [norm_mul] using norm_sum_le (Ico M (2 * M)) (fun m => a m * u m)) 2
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2) * ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (M : ℝ) * Ba ^ 2 * (4 * Bb ^ 2 * (B * total)) :=
        mul_le_mul hcoeff henergy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  change total ≤ _
  by_cases ht : total = 0
  · rw [ht]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htotalSq)
      (lt_of_le_of_ne htotal (Ne.symm ht))

end Goldbach

end


section

namespace Goldbach

open Finset

open scoped Classical

namespace EnergyK

variable {ι : Type*}

set_option maxHeartbeats 2500000 in
noncomputable def gridFourierMap (S : Finset ι) (σ : ι → ℤ) (P k : ℕ) : ℂ :=
  ∑ i ∈ S, e ((σ i : ℝ) * k / P)

set_option maxHeartbeats 2500000 in
def diffCountMap (S : Finset ι) (σ : ι → ℤ) (h : ℤ) : ℕ :=
  ((S ×ˢ S).filter (fun q => σ q.1 - σ q.2 = h)).card

set_option maxHeartbeats 2500000 in
noncomputable def weightedRowMap (S : Finset ι) (σ : ι → ℤ) (M N : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      fejerW (2 * M) j * (diffCountMap S σ (j * n') : ℝ) * (e ((j : ℝ) * n * α)).re

set_option maxHeartbeats 2500000 in
def tripleSetMap (S : Finset ι) (σ : ι → ℤ) (N : ℕ) : Finset ((ι × ι) × ℕ) :=
  ((S ×ˢ S) ×ˢ Ico N (2 * N)).filter
    (fun t => σ t.1.1 ≠ σ t.1.2 ∧ (t.2 : ℤ) ∣ σ t.1.1 - σ t.1.2)

set_option maxHeartbeats 2500000 in
def quotMap (σ : ι → ℤ) (t : (ι × ι) × ℕ) : ℤ := (σ t.1.1 - σ t.1.2) / (t.2 : ℤ)

set_option maxHeartbeats 2500000 in
noncomputable def fineTriplesMap (S : Finset ι) (σ : ι → ℤ) (N : ℕ) (α w : ℝ) :
    Finset ((ι × ι) × ℕ) :=
  (tripleSetMap S σ N).filter (fun t =>
    let θ := (((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
    |θ - round θ| ≤ w)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_card_dyadic_block (N : ℕ) : (Ico N (2 * N)).card = N := by
  rw [Nat.card_Ico]
  omega

set_option maxHeartbeats 2500000 in
lemma e_zero : e 0 = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨0, by simp⟩

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_fejerW_nonneg (L : ℕ) (j : ℤ) : 0 ≤ fejerW L j :=
  le_max_left _ _

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_fejerW_le_one (L : ℕ) (j : ℤ) : fejerW L j ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

set_option maxHeartbeats 2500000 in
private noncomputable def fewLocal_EnergyKRow_fejerSeriesK (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * θ)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_fejerSeriesK_re (L : ℕ) (θ : ℝ) : (fewLocal_EnergyKRow_fejerSeriesK L θ).re = fejerKernel L θ := by
  simp [fewLocal_EnergyKRow_fejerSeriesK, fejerKernel, Complex.re_sum, Complex.mul_re]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_grid_correlation_map (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (h : ℤ) (hsize : D + |h| < (P : ℤ)) :
    ∑ k ∈ range P, ((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) * e (-((h : ℝ) * k / P)) =
      (P : ℂ) * (diffCountMap S σ h : ℂ) := by
  by_cases hP : 0 < P
  · have horth := Fourier.kernel_sum P hP S S (fun _ => 1) (fun _ => 1)
      (fun x k => e ((σ x : ℝ) * k / P))
      (fun y k => (starRingEnd ℂ) (e ((σ y : ℝ) * k / P)))
      (fun k => e (-((h : ℝ) * k / P))) (fun x y => σ x - σ y - h) (by
        intro x y k
        rw [Fourier.conj_e, ← Fourier.e_add, ← Fourier.e_add]
        congr 1
        push_cast
        ring)
    calc
      _ = ∑ k ∈ range P, (∑ x ∈ S, e ((σ x : ℝ) * k / P)) *
          (∑ y ∈ S, (starRingEnd ℂ) (e ((σ y : ℝ) * k / P))) * e (-((h : ℝ) * k / P)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← map_sum, Complex.ofReal_pow, ← Complex.mul_conj', gridFourierMap]
      _ = ∑ x ∈ S, ∑ y ∈ S, if (P : ℤ) ∣ σ x - σ y - h then (P : ℂ) else 0 := by
        simpa only [one_mul] using horth
      _ = ∑ q ∈ S ×ˢ S, if σ q.1 - σ q.2 = h then (P : ℂ) else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have hx' := mem_Icc.mp (hS x hx)
        have hy' := mem_Icc.mp (hS y hy)
        have hwrap : (P : ℤ) ∣ σ x - σ y - h ↔ σ x - σ y = h := by
          constructor
          · intro hdvd
            have hz : σ x - σ y - h = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              have hh₁ := le_abs_self h
              have hh₂ := neg_le_abs h
              omega
            omega
          · intro hh
            rw [hh, sub_self]
            exact dvd_zero _
        simp only [hwrap]
      _ = _ := by
        rw [← sum_filter]
        simp [diffCountMap, nsmul_eq_mul, mul_comm]
  · have hzero : P = 0 := by omega
    simp [hzero]

set_option maxHeartbeats 2500000 in
theorem weightedRowMap_identity (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P M N : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N)
    (γ : ℝ) (n' : ℕ) (hn' : n' ∈ Ico N (2 * N)) :
    ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 *
        fejerKernel (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
      (P : ℝ) * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * (diffCountMap S σ (j * n') : ℝ) * (e ((j : ℝ) * γ)).re := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  have hprod (j : ℤ) (hj : j ∈ J) : |j * (n' : ℤ)| ≤ 4 * (M : ℤ) * (N : ℤ) := by
    have hj' := abs_le.mpr (mem_Icc.mp hj)
    have hn'pos : 0 < (n' : ℤ) := by
      have := (mem_Ico.mp hn').1
      omega
    have hn'le : (n' : ℤ) ≤ ((2 * N : ℕ) : ℤ) := by exact_mod_cast (mem_Ico.mp hn').2.le
    rw [abs_mul, abs_of_pos hn'pos]
    calc
      _ ≤ ((2 * M : ℕ) : ℤ) * ((2 * N : ℕ) : ℤ) :=
        mul_le_mul hj' hn'le hn'pos.le (by positivity)
      _ = _ := by push_cast; ring
  have hcomplex :
      ∑ k ∈ range P, ((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) *
          fewLocal_EnergyKRow_fejerSeriesK (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
        (P : ℂ) * ∑ j ∈ J, (fejerW (2 * M) j : ℂ) *
          (diffCountMap S σ (j * n') : ℂ) * e ((j : ℝ) * γ) := by
    calc
      _ = ∑ k ∈ range P, ∑ j ∈ J, ((fejerW (2 * M) j : ℂ) * e ((j : ℝ) * γ)) *
          (((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) *
            e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P))) := by
        simp only [fewLocal_EnergyKRow_fejerSeriesK, mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        have hphase : e ((j : ℝ) * (γ - (n' : ℝ) * ((k : ℝ) / P))) =
            e ((j : ℝ) * γ) * e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P)) := by
          rw [← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [hphase]
        ring
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, fewLocal_EnergyKRow_grid_correlation_map S σ D P hS _ (by linarith only [hprod j hj, hP])]
        ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, zero_add, sub_zero,
    fewLocal_EnergyKRow_fejerSeriesK_re] using congrArg Complex.re hcomplex

set_option maxHeartbeats 2500000 in
theorem weightedRowMap_grid_identity (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P M N : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N)
    (α : ℝ) :
    ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 *
        (∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
          fejerKernel (2 * M) ((n : ℝ) * α - (n' : ℝ) * ((k : ℝ) / P))) =
      (P : ℝ) * weightedRowMap S σ M N α := by
  simp only [weightedRowMap, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n' hn' => ?_
  simpa only [mul_assoc, mul_sum] using
    weightedRowMap_identity S σ D P M N hS hP hN ((n : ℝ) * α) n' hn'

set_option maxHeartbeats 2500000 in
theorem weighted_schur_map (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P M N : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ))
    (hM : 2 ≤ M) (hN : 1 ≤ N) (E : Finset ℕ) (hE : E ⊆ range P)
    (c₀ W : ℝ) (hc₀ : 0 < c₀) (hW : 0 ≤ W)
    (hSpec : ∀ k ∈ E, c₀ ≤ ‖gridFourierMap S σ P k‖)
    (hRow : ∀ k ∈ E, weightedRowMap S σ M N ((k : ℝ) / P) ≤ W)
    (a b : ℕ → ℂ) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb) :
    ∑ k ∈ E, ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2 ≤
      4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * (P : ℝ) * W / c₀ ^ 2 := by
  let α (k : E) : ℝ := ((k : ℕ) : ℝ) / P
  let C : ℝ := c₀ ^ 2
  have hC : 0 < C := by positivity
  let K (y z : ℝ) : ℝ := ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    fejerKernel (2 * M) ((n : ℝ) * y - (n' : ℝ) * z)
  have hK (y z : ℝ) : 0 ≤ K y z :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg _ _
  have hrows (r : E) : ∑ s : E, K (α r) (α s) ≤ (P : ℝ) * W / C := by
    rw [le_div_iff₀ hC]
    calc
      _ = ∑ k ∈ E, C * K (α r) ((k : ℝ) / P) := by
        rw [mul_comm, mul_sum]
        exact E.sum_coe_sort (fun k => C * K (α r) ((k : ℝ) / P))
      _ ≤ ∑ k ∈ E, ‖gridFourierMap S σ P k‖ ^ 2 * K (α r) ((k : ℝ) / P) := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hK _ _)
        exact pow_le_pow_left₀ hc₀.le (hSpec k hk) 2
      _ ≤ ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 * K (α r) ((k : ℝ) / P) :=
        sum_le_sum_of_subset_of_nonneg hE (fun k _ _ => mul_nonneg (sq_nonneg _) (hK _ _))
      _ = (P : ℝ) * weightedRowMap S σ M N (α r) :=
        weightedRowMap_grid_identity S σ D P M N hS hP hN (α r)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRow r r.property) (Nat.cast_nonneg P)
  have hB : 0 ≤ (P : ℝ) * W / C := by positivity
  have hsieve := fejer_bilinear_sieve a b M N hM Ba Bb ha hb α _ hB hrows
  change (∑ r : E, (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2) r) ≤ _ at hsieve
  rw [E.sum_coe_sort (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2)] at hsieve
  simpa only [C, div_eq_mul_inv, mul_assoc] using hsieve

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_dirBlock_zero (N : ℕ) : dirBlock N 0 = (N : ℂ) := by
  simp only [dirBlock, mul_zero, e_zero, sum_const, nsmul_eq_mul, mul_one, fewLocal_EnergyKRow_card_dyadic_block]

set_option maxHeartbeats 2500000 in
private def fewLocal_EnergyKRow_dividingPairsMap (S : Finset ι) (σ : ι → ℤ) (n : ℕ) : Finset (ι × ι) :=
  (S ×ˢ S).filter (fun q => σ q.1 ≠ σ q.2 ∧ (n : ℤ) ∣ σ q.1 - σ q.2)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_sum_tripleSetMap {R : Type*} [AddCommMonoid R] (S : Finset ι) (σ : ι → ℤ)
    (N : ℕ) (f : (ι × ι) × ℕ → R) :
    ∑ t ∈ tripleSetMap S σ N, f t =
      ∑ n ∈ Ico N (2 * N), ∑ q ∈ fewLocal_EnergyKRow_dividingPairsMap S σ n, f (q, n) := by
  simp only [tripleSetMap, fewLocal_EnergyKRow_dividingPairsMap, sum_filter, sum_product_right]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_quotient_fiber_map (S : Finset ι) (σ : ι → ℤ) (n : ℕ) (hn : 0 < n) (j : ℤ)
    (hj : j ≠ 0) :
    (fewLocal_EnergyKRow_dividingPairsMap S σ n).filter (fun q => (σ q.1 - σ q.2) / (n : ℤ) = j) =
      (S ×ˢ S).filter (fun q => σ q.1 - σ q.2 = j * n) := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  ext q
  simp only [fewLocal_EnergyKRow_dividingPairsMap, mem_filter]
  constructor
  · rintro ⟨⟨hq, _, hdvd⟩, hquot⟩
    refine ⟨hq, ?_⟩
    rw [← hquot, Int.ediv_mul_cancel hdvd]
  · rintro ⟨hq, hdiff⟩
    have hne : σ q.1 ≠ σ q.2 := by
      intro he
      rw [he, sub_self] at hdiff
      exact (mul_ne_zero hj hnz) hdiff.symm
    refine ⟨⟨hq, hne, ⟨j, ?_⟩⟩, ?_⟩
    · rw [hdiff, mul_comm]
    · rw [hdiff, Int.mul_ediv_cancel _ hnz]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_sum_nonzero_differences_le_map (S : Finset ι) (σ : ι → ℤ) (n : ℕ) (hn : 0 < n)
    (J : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ J.erase 0, (diffCountMap S σ (j * n) : ℝ) * f j ≤
      ∑ q ∈ fewLocal_EnergyKRow_dividingPairsMap S σ n, f ((σ q.1 - σ q.2) / (n : ℤ)) := by
  let quotient (q : ι × ι) := (σ q.1 - σ q.2) / (n : ℤ)
  calc
    _ = ∑ j ∈ J.erase 0,
        ∑ _ ∈ (fewLocal_EnergyKRow_dividingPairsMap S σ n).filter (fun q => quotient q = j), f j := by
      refine sum_congr rfl fun j hj => ?_
      change _ = ∑ _ ∈ (fewLocal_EnergyKRow_dividingPairsMap S σ n).filter
        (fun q => (σ q.1 - σ q.2) / (n : ℤ) = j), f j
      rw [fewLocal_EnergyKRow_quotient_fiber_map S σ n hn j (mem_erase.mp hj).1, sum_const, nsmul_eq_mul,
        diffCountMap]
    _ = ∑ q ∈ (fewLocal_EnergyKRow_dividingPairsMap S σ n).filter (fun q => quotient q ∈ J.erase 0),
        f (quotient q) :=
      sum_fiberwise_eq_sum_filter' (fewLocal_EnergyKRow_dividingPairsMap S σ n) (J.erase 0) quotient f
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hf (quotient q))

set_option maxHeartbeats 2500000 in
private lemma fewLocal_EnergyKRow_weightedRowMap_le_blockNorms (S : Finset ι) (σ : ι → ℤ) (M N : ℕ) (hN : 1 ≤ N)
    (α : ℝ) :
    weightedRowMap S σ M N α ≤ (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ)) +
      ∑ t ∈ tripleSetMap S σ N,
        ‖dirBlock N ((((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α)‖ := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  let U (j : ℤ) := dirBlock N ((j : ℝ) * α)
  have hrow : weightedRowMap S σ M N α =
      ∑ n ∈ Ico N (2 * N), ∑ j ∈ J,
        fejerW (2 * M) j * (diffCountMap S σ (j * n) : ℝ) * (U j).re := by
    unfold weightedRowMap
    rw [sum_comm]
    refine sum_congr rfl fun n' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [U, dirBlock, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) * ((j : ℝ) * α) = (j : ℝ) * n * α by ring]
  have hJ0 : (0 : ℤ) ∈ J := by
    change (0 : ℤ) ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
    rw [mem_Icc]
    omega
  have hdiag (n : ℕ) : fejerW (2 * M) 0 * (diffCountMap S σ (0 * n) : ℝ) * (U 0).re =
      (N : ℝ) * (diffCountMap S σ 0 : ℝ) := by
    simp [U, fejerW, fewLocal_EnergyKRow_dirBlock_zero, mul_comm]
  rw [hrow, fewLocal_EnergyKRow_sum_tripleSetMap]
  calc
    _ ≤ ∑ n ∈ Ico N (2 * N), ((N : ℝ) * (diffCountMap S σ 0 : ℝ) +
        ∑ q ∈ fewLocal_EnergyKRow_dividingPairsMap S σ n, ‖U ((σ q.1 - σ q.2) / (n : ℤ))‖) := by
      refine sum_le_sum fun n hn => ?_
      have hnpos : 0 < n := hN.trans (mem_Ico.mp hn).1
      rw [← add_sum_erase _ _ hJ0, hdiag]
      refine add_le_add le_rfl ((sum_le_sum fun j _ => ?_).trans
        (fewLocal_EnergyKRow_sum_nonzero_differences_le_map S σ n hnpos J (fun j => ‖U j‖)
          (fun _ => norm_nonneg _)))
      have hW : fejerW (2 * M) j * (U j).re ≤ ‖U j‖ :=
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (fewLocal_EnergyKRow_fejerW_nonneg _ _)).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (fewLocal_EnergyKRow_fejerW_le_one (2 * M) j) (norm_nonneg (U j)))
      calc
        _ = (diffCountMap S σ (j * n) : ℝ) * (fejerW (2 * M) j * (U j).re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, fewLocal_EnergyKRow_card_dyadic_block]

set_option maxHeartbeats 2500000 in
theorem weightedRowMap_bound (S : Finset ι) (σ : ι → ℤ) (M N : ℕ) (hN : 1 ≤ N) (Λ : ℝ)
    (hΛ : 0 < Λ) (α : ℝ) :
    weightedRowMap S σ M N α ≤
      (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ) +
        (fineTriplesMap S σ N α (Λ / (N : ℝ))).card +
        ((tripleSetMap S σ N).card : ℝ) / (2 * Λ)) := by
  let θ (t : (ι × ι) × ℕ) := (((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
  let close (t : (ι × ι) × ℕ) : Prop := |θ t - round (θ t)| ≤ Λ / (N : ℝ)
  have hFine : (tripleSetMap S σ N).filter close = fineTriplesMap S σ N α (Λ / (N : ℝ)) := by
    ext t
    simp only [fineTriplesMap, mem_filter, close, θ]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcut : 0 < Λ / (N : ℝ) := div_pos hΛ hNr
  have hfar (t : (ι × ι) × ℕ) (ht : ¬ close t) :
      ‖dirBlock N (θ t)‖ ≤ (N : ℝ) / (2 * Λ) := by
    have hdist : Λ / (N : ℝ) < |θ t - round (θ t)| := lt_of_not_ge ht
    have hne : θ t - round (θ t) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hdist
      exact (not_lt_of_ge hcut.le) hdist
    calc
      _ ≤ 1 / (2 * |θ t - round (θ t)|) := dirBlock_norm_le_inv N (θ t) hne
      _ ≤ 1 / (2 * (Λ / (N : ℝ))) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hdist.le (by norm_num))
      _ = _ := by field_simp
  have hnorms : ∑ t ∈ tripleSetMap S σ N, ‖dirBlock N (θ t)‖ ≤
      (N : ℝ) * (fineTriplesMap S σ N α (Λ / (N : ℝ))).card +
        ((N : ℝ) / (2 * Λ)) * (tripleSetMap S σ N).card := by
    rw [← sum_filter_add_sum_filter_not (tripleSetMap S σ N) close]
    refine add_le_add ?_ ?_
    · calc
        _ ≤ ∑ _ ∈ (tripleSetMap S σ N).filter close, (N : ℝ) :=
          sum_le_sum fun t _ => dirBlock_norm_le N (θ t)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm, hFine]
    · calc
        _ ≤ ∑ _ ∈ (tripleSetMap S σ N).filter (fun t => ¬ close t), (N : ℝ) / (2 * Λ) :=
          sum_le_sum fun t ht => hfar t (mem_filter.mp ht).2
        _ = ((N : ℝ) / (2 * Λ)) *
            ((tripleSetMap S σ N).filter (fun t => ¬ close t)).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
  calc
    _ ≤ (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ)) +
        ∑ t ∈ tripleSetMap S σ N, ‖dirBlock N (θ t)‖ :=
      fewLocal_EnergyKRow_weightedRowMap_le_blockNorms S σ M N hN α
    _ ≤ (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ)) +
        ((N : ℝ) * (fineTriplesMap S σ N α (Λ / (N : ℝ))).card +
          ((N : ℝ) / (2 * Λ)) * (tripleSetMap S σ N).card) := add_le_add le_rfl hnorms
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem tripleSetMap_card_le (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (N Dv : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D)
    (hDv : ∀ h : ℤ, 1 ≤ |h| → |h| ≤ D →
      ((Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ h)).card ≤ Dv) :
    (tripleSetMap S σ N).card ≤ Dv * S.card ^ 2 := by
  calc
    _ = ∑ q ∈ S ×ˢ S,
        ((Ico N (2 * N)).filter (fun n : ℕ => σ q.1 ≠ σ q.2 ∧ (n : ℤ) ∣ σ q.1 - σ q.2)).card := by
      simp only [tripleSetMap, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ S ×ˢ S, Dv := by
      refine sum_le_sum fun q hq => ?_
      by_cases he : σ q.1 = σ q.2
      · simp [he]
      · have hsub :
            (Ico N (2 * N)).filter (fun n : ℕ => σ q.1 ≠ σ q.2 ∧ (n : ℤ) ∣ σ q.1 - σ q.2) ⊆
              (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ σ q.1 - σ q.2) := by
          intro n hn
          obtain ⟨hn', _, hdvd⟩ := mem_filter.mp hn
          exact mem_filter.mpr ⟨hn', hdvd⟩
        have hx := mem_Icc.mp (hS q.1 (mem_product.mp hq).1)
        have hy := mem_Icc.mp (hS q.2 (mem_product.mp hq).2)
        refine (card_le_card hsub).trans (hDv (σ q.1 - σ q.2) ?_ ?_)
        · have hpos := abs_pos.mpr (sub_ne_zero.mpr he)
          omega
        · rw [abs_le]
          omega
    _ = _ := by simp [sum_const, card_product, pow_two, mul_comm]

end EnergyK

end Goldbach

end


section

namespace Goldbach.Exc

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
theorem norm_vM (m : ℕ) : ‖vM m‖ = ArithmeticFunction.vonMangoldt m := by
  unfold vM
  exact Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg

set_option maxHeartbeats 2500000 in
theorem sum_vM_sq_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hpsi : ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc]
  have hpsile : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2
      ≤ ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m * Real.log N := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [mem_Icc] at hm
        rw [norm_vM, sq]
        have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.2))
        exact mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi N * Real.log N := by rw [← Finset.sum_mul, hpsi]
    _ ≤ (Real.log 4 + 4) * N * Real.log N := mul_le_mul_of_nonneg_right hpsile hlogN

end Goldbach.Exc

end


section

namespace Goldbach

open Finset

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
def fineWidth (X N : ℕ) (p : PSExponents := fixedExponents) : ℝ := Λ X p / (N : ℝ)

set_option maxHeartbeats 2500000 in
def chosenArc (X k : ℕ) : {d : ArcData // 3 ≤ X → Arc (Q X) (α_k X k) d} :=
  Classical.choice <| by
    by_cases hX : 3 ≤ X
    · have hQ : 0 < Q X := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr
        (show 1 ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)))
      obtain ⟨q, n, β, i, hq, hqQ, hn, hβ, hα⟩ := Exc.exists_approx (α_k X k) hQ
      exact ⟨⟨⟨q, n, β, i⟩, fun _ => ⟨hq, hqQ, hn, hβ, hα⟩⟩⟩
    · exact ⟨⟨⟨1, 0, 0, 0⟩, fun h => (hX h).elim⟩⟩

set_option maxHeartbeats 2500000 in
def B_k (X k : ℕ) : ℝ := B X (chosenArc X k).val

set_option maxHeartbeats 2500000 in
def Spec (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (grid (P X)).filter fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖

set_option maxHeartbeats 2500000 in
def Admissible (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : Prop :=
  2 ≤ T.M ∧ 1 ≤ T.N ∧ T.M * T.N ≤ Y X ∧
    x X ^ r p ≤ (T.N : ℝ) ∧ (T.N : ℝ) ≤ m A * x X ^ (-p.s) ∧
    (∀ h i : ℕ, ‖T.a h i‖ ≤ Bcoef X p ∧ ‖T.b h i‖ ≤ Bcoef X p) ∧
    (∑ h ∈ range (U_N T.N), modeWeight T.N h) ≤ Bcoef X p

set_option maxHeartbeats 2500000 in
def witnessCount (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) : ℕ :=
  (Θ.filter fun k => torusDist ((h : ℝ) * gridPoint modulus k) ≤ width).card

set_option maxHeartbeats 2500000 in
def goodCountLower (X : ℕ) (p : PSExponents := fixedExponents) : ℝ :=
  (P X : ℝ) * x X ^ (-1 / 2 - 3 * ξ p) / 16

set_option maxHeartbeats 2500000 in
def ps_grid_norm : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    gridMean (P X) (grid (P X)) (F X) ≤ x X ^ (1 + ξ p / 2)

set_option maxHeartbeats 2500000 in
def ps_box_discard : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (box : Box X) (k : ℕ), box.U ≤ Y X → k < P X → B₀ X p ≤ B_k X k →
      ((box.U : ℝ) ≤ x X ^ u p ∨
        ∃ i : Fin (box.j + box.j), box.j ≤ i.val ∧ x X ^ b p ≤ (box.D i : ℝ)) →
      ‖box.val (α_k X k)‖ ≤ V X p

set_option maxHeartbeats 2500000 in
def ps_group_lengths : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (l : ℕ) (length : Fin l → ℕ), 1 ≤ l → l ≤ 8 →
      (∀ i, 1 ≤ length i ∧ (length i : ℝ) ≤ x X ^ b p) →
      x X ^ u p < ∏ i, (length i : ℝ) →
      ∃ I : Finset (Fin l), I.Nonempty ∧ Iᶜ.Nonempty ∧
        x X ^ r p ≤ (∏ i ∈ I, (length i : ℝ)) ∧
        (∏ i ∈ I, (length i : ℝ)) ≤ x X ^ u p ∧ 2 ≤ ∏ i ∈ Iᶜ, length i

set_option maxHeartbeats 2500000 in
def rankSlack (c : ℝ) : ℝ := rangeGap c / 20

set_option maxHeartbeats 2500000 in
def ps_unit_on_shell : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k d : ℕ, k < P X → B₀ X p ≤ B_k X k → 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + 2 * ξ p)

end

end Goldbach

end


section

namespace Goldbach.FewPortElementary

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
lemma one_le_x {X : ℕ} (hX : 1 ≤ X) : 1 ≤ x X := by
  change (1 : ℝ) ≤ (X : ℝ)
  exact_mod_cast hX

set_option maxHeartbeats 2500000 in
lemma xi_pos (p : PSExponents) : 0 < ξ p := by
  unfold ξ s
  exact div_pos p.s_pos (by norm_num)

set_option maxHeartbeats 2500000 in
lemma one_add_log_le_L {X t : ℕ} (ht : 0 < t) (htX : (t : ℝ) ≤ 2 * x X) :
    1 + Real.log t ≤ L X :=
  by exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr ht) htX) 1

set_option maxHeartbeats 2500000 in
lemma cutoff_le (X : ℕ) : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)

set_option maxHeartbeats 2500000 in
lemma cutoff_pos {X : ℕ} (hX : 1 ≤ X) : 0 < Q₀ X :=
  Nat.floor_pos.mpr (Real.one_le_rpow (one_le_x hX) (by norm_num))

set_option maxHeartbeats 2500000 in
lemma cutoff_le_sqrt {X : ℕ} (hX : 1 ≤ X) : (Q₀ X : ℝ) ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact (cutoff_le X).trans (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) (by norm_num))

set_option maxHeartbeats 2500000 in
lemma weight_le {X : ℕ} (hX : 1 ≤ X) : W X ≤ 3 * L X ^ 2 := by
  have ht : (Q₀ X : ℝ) ≤ 2 * x X :=
    (cutoff_le_sqrt hX).trans ((Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX))).trans (by
      linarith only [one_le_x hX]))
  have hlog := one_add_log_le_L (cutoff_pos hX) ht
  have hnonneg := Real.log_natCast_nonneg (Q₀ X)
  unfold W weightBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hnonneg]) hlog 2)
    (by norm_num)

end Goldbach.FewPortElementary

end


section

namespace Goldbach

open Finset

set_option maxHeartbeats 2500000 in
def primePairs (n : ℕ) : ℕ := ((Icc 1 n).filter fun p => p.Prime ∧ (n - p).Prime).card

namespace GeneralTargets

noncomputable section

set_option maxHeartbeats 2500000 in
def BoxRectangles : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (box : Box X), x X ^ a p ≤ m A →
      x X ^ u p < (box.U : ℝ) → box.U ≤ Y X → (∀ i, (box.D i : ℝ) ≤ x X ^ b p) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, box.val α = ∑ i, (T i).val α

end

end GeneralTargets

end Goldbach

end


section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 2500000 in
lemma gterm_nonneg (d1 d2 a : ℕ) : 0 ≤ gterm d1 d2 a := by
  unfold gterm
  split_ifs <;> positivity

set_option maxHeartbeats 2500000 in
lemma gterm_le_one (d1 d2 a : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) : gterm d1 d2 a ≤ 1 := by
  unfold gterm
  have hpos : (0 : ℝ) < (d1 : ℝ) * d2 := by positivity
  rw [div_le_one hpos]
  split_ifs
  · have : Nat.gcd d1 d2 ≤ d1 * d2 :=
      (Nat.gcd_le_left d2 h1).trans (Nat.le_mul_of_pos_right d1 h2)
    exact_mod_cast this
  · exact hpos.le

set_option maxHeartbeats 2500000 in
lemma l2_count_bound (N d1 d2 : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ)
      - (N : ℝ) * gterm d1 d2 0| ≤ 1 := by
  have hset : (Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)
      = {x ∈ Ioc 0 N | x ≡ 0 [MOD d1] ∧ x ≡ 0 [MOD d2]} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
    · rintro ⟨⟨hm0, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
  rw [hset]
  have hb := card_pair_bound 0 N d1 d2 0 h1 h2 (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at hb
  exact hb

set_option maxHeartbeats 2500000 in
lemma model_norm_sq (Q0 m : ℕ) : ‖model Q0 m‖ ^ 2 = modelR Q0 m * modelR Q0 m := by
  unfold model
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

set_option maxHeartbeats 2500000 in
theorem model_l2_approx (Q0 N : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    |∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 - (N : ℝ) * sing Q0 0| ≤ 1 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m _ => model_norm_sq Q0 m]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => m) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 0) (N : ℝ) 1 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact l2_count_bound N d1 d2 (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

end Goldbach.ModelCount

end


section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 2500000 in
lemma step_ineq_odd (x : ℝ) (hx : 0 ≤ x) :
    3 / 2 * ((4 * x + 5) / (4 * x + 6)) * (1 + (4 * (x + 2) ^ 2)⁻¹)
      ≤ 3 / 2 * ((4 * (x + 1) + 5) / (4 * (x + 1) + 6)) := by
  have h1 : (4 * x + 6) ≠ 0 := by positivity
  have h2 : (4 * (x + 1) + 6) ≠ 0 := by positivity
  have h3 : (x + 2) ≠ 0 := by positivity
  have e : 3 / 2 * ((4 * (x + 1) + 5) / (4 * (x + 1) + 6))
      - 3 / 2 * ((4 * x + 5) / (4 * x + 6)) * (1 + (4 * (x + 2) ^ 2)⁻¹)
      = 3 / 2 * (4 * x + 14) / ((4 * (x + 1) + 6) * (4 * x + 6) * (4 * (x + 2) ^ 2)) := by
    field_simp
    ring
  have hnn : 0 ≤ 3 / 2 * (4 * x + 14) /
      ((4 * (x + 1) + 6) * (4 * x + 6) * (4 * (x + 2) ^ 2)) := by positivity
  linarith

set_option maxHeartbeats 2500000 in
lemma prod_one_add_inv_four_sq_le (K : ℕ) :
    ∏ k ∈ Icc 1 K, (1 + (4 * (k : ℝ) ^ 2)⁻¹) ≤ 3 / 2 := by
  have key : ∀ n : ℕ, ∏ k ∈ Icc 1 (n + 1), (1 + (4 * (k : ℝ) ^ 2)⁻¹)
      ≤ 3 / 2 * ((4 * (n : ℝ) + 5) / (4 * (n : ℝ) + 6)) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
      have hc : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hc, hc2]
      have hpos : (0 : ℝ) ≤ 1 + (4 * ((n : ℝ) + 2) ^ 2)⁻¹ := by positivity
      exact (mul_le_mul_of_nonneg_right ih hpos).trans (step_ineq_odd n (Nat.cast_nonneg n))
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    refine (key n).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (4 * (n : ℝ) + 5) / (4 * (n : ℝ) + 6) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

set_option maxHeartbeats 2500000 in
theorem sum_inv_totient_sq_odd_le (y : ℕ) :
    ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 := by
  have hterm : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ = ∏ p ∈ r.primeFactors, ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro r hr
    have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.1
    rw [totient_eq_prod_of_squarefree r hsq, Nat.cast_prod, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib]
  have hsub : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      r.primeFactors ⊆ (Icc 3 y).filter (fun p => ¬ 2 ∣ p) := by
    intro r hr p hp
    have hr' := Finset.mem_filter.mp hr
    have hr1 := Finset.mem_Icc.mp hr'.1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ r := Nat.le_of_dvd (by omega) hpd
    have hp2 : ¬ 2 ∣ p := fun h => hr'.2.2 (h.trans hpd)
    have hp2' := hpp.two_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple.trans hr1.2⟩, hp2⟩
  have h1 : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
        (((Nat.totient r : ℝ)) ^ 2)⁻¹
      ≤ ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹) := by
    rw [Finset.sum_congr rfl hterm]
    exact sum_prod_primeFactors_le _ _ (fun p => ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      (fun r hr => (Finset.mem_filter.mp hr).2.1) hsub (fun p _ => by positivity)
  have h2 : ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      ≤ ∏ k ∈ Icc 1 y, (1 + (4 * (k : ℝ) ^ 2)⁻¹) := by
    have hfp : ∀ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p),
        1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ = 1 + (4 * ((p / 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp3 := (Finset.mem_Icc.mp hp'.1).1
      have hp2 := hp'.2
      have hnat : p - 1 = 2 * (p / 2) := by omega
      have hcast : (((p - 1 : ℕ) : ℝ)) ^ 2 = 4 * ((p / 2 : ℕ) : ℝ) ^ 2 := by
        rw [hnat, Nat.cast_mul, mul_pow]
        norm_num
      rw [hcast]
    have hinj : Set.InjOn (fun p : ℕ => p / 2)
        (((Icc 3 y).filter (fun p => ¬ 2 ∣ p) : Finset ℕ) : Set ℕ) := by
      intro p hp p' hp' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
      have h' : p / 2 = p' / 2 := h
      omega
    calc ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
        = ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + (4 * ((p / 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
          Finset.prod_congr rfl hfp
      _ = ∏ k ∈ ((Icc 3 y).filter (fun p => ¬ 2 ∣ p)).image (fun p : ℕ => p / 2),
            (1 + (4 * (k : ℝ) ^ 2)⁻¹) :=
          (Finset.prod_image (f := fun k : ℕ => (1 + (4 * (k : ℝ) ^ 2)⁻¹)) hinj).symm
      _ ≤ ∏ k ∈ Icc 1 y, (1 + (4 * (k : ℝ) ^ 2)⁻¹) := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ (fun k _ => by positivity)
            (fun k _ _ => ?_)
          · intro k hk
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
            have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have : (0 : ℝ) ≤ (4 * (k : ℝ) ^ 2)⁻¹ := by positivity
            linarith
  exact h1.trans (h2.trans (prod_one_add_inv_four_sq_le y))

end Goldbach.ModelCount

end


section

namespace Goldbach.ModelCount

open Finset

set_option maxHeartbeats 2500000 in
lemma mul_mem_facts (n d r : ℕ) (hdn : d ∣ n) (hd : Squarefree d) (hr : Squarefree r)
    (hrn : Nat.Coprime r n) :
    Squarefree (d * r) ∧ Nat.gcd (d * r) n = d :=
  ⟨Nat.squarefree_mul_iff.mpr ⟨(Nat.Coprime.coprime_dvd_right hdn hrn).symm, hd, hr⟩,
    (Nat.Coprime.gcd_mul_right_cancel d hrn).trans (Nat.gcd_eq_left hdn)⟩

set_option maxHeartbeats 2500000 in
lemma sum_sqfree_regroup (Q0 n : ℕ) (hn1 : 1 ≤ n) :
    ∑ q ∈ (Icc 1 Q0).filter (fun q => Squarefree q),
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n
      = ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
          ((Nat.totient d : ℝ))⁻¹ *
            ∑ r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
  have hRHS : ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
          ((Nat.totient d : ℝ))⁻¹ *
            ∑ r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹
      = ∑ x ∈ ((Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d)).sigma
            (fun d => (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n)),
          ((Nat.totient x.1 : ℝ))⁻¹ *
            (((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * (((Nat.totient x.2 : ℝ)) ^ 2)⁻¹) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_sigma' _ _ (fun d r => ((Nat.totient d : ℝ))⁻¹ *
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹))
  rw [hRHS]
  refine Finset.sum_nbij' (fun q => (⟨Nat.gcd q n, q / Nat.gcd q n⟩ : (_ : ℕ) × ℕ))
    (fun x => x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqI := Finset.mem_Icc.mp hq'.1
    have hsq : Squarefree q := hq'.2
    have hg0 : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hqI.1
    have hgle : Nat.gcd q n ≤ q := Nat.gcd_le_left n hqI.1
    have h1 : Nat.gcd q n ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg0, hgle.trans hqI.2⟩,
        Nat.gcd_dvd_right q n, Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left q n) hsq⟩
    have h2 : q / Nat.gcd q n ∈ (Icc 1 (Q0 / Nat.gcd q n)).filter
        (fun r => Squarefree r ∧ Nat.Coprime r n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.div_pos hgle hg0, Nat.div_le_div_right hqI.2⟩,
        Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q n)) hsq,
        Nat.coprime_div_gcd_of_squarefree hsq⟩
    exact Finset.mem_sigma.mpr ⟨h1, h2⟩
  · rintro ⟨d, r⟩ hx
    obtain ⟨hxd, hxr⟩ := Finset.mem_sigma.mp hx
    have hd : d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) := hxd
    have hr : r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n) := hxr
    have hd' := Finset.mem_filter.mp hd
    have hr' := Finset.mem_filter.mp hr
    have hdI := Finset.mem_Icc.mp hd'.1
    have hrI := Finset.mem_Icc.mp hr'.1
    have hfacts := mul_mem_facts n d r hd'.2.1 hd'.2.2 hr'.2.1 hr'.2.2
    show d * r ∈ (Icc 1 Q0).filter (fun q => Squarefree q)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdI.1 hrI.1,
      (Nat.mul_le_mul_left d hrI.2).trans (Nat.mul_div_le Q0 d)⟩, hfacts.1⟩
  · intro q _
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  · rintro ⟨d, r⟩ hx
    obtain ⟨hxd, hxr⟩ := Finset.mem_sigma.mp hx
    have hd : d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) := hxd
    have hr : r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n) := hxr
    have hd' := Finset.mem_filter.mp hd
    have hr' := Finset.mem_filter.mp hr
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd'.1).1
    have hg : Nat.gcd (d * r) n = d := (mul_mem_facts n d r hd'.2.1 hd'.2.2 hr'.2.1 hr'.2.2).2
    show (⟨Nat.gcd (d * r) n, d * r / Nat.gcd (d * r) n⟩ : (_ : ℕ) × ℕ) = ⟨d, r⟩
    rw [hg, Nat.mul_div_cancel_left r hd0]
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hsq : Squarefree q := hq'.2
    have hqdr : Nat.gcd q n * (q / Nat.gcd q n) = q :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
    have hsq' : Squarefree (Nat.gcd q n * (q / Nat.gcd q n)) := by rw [hqdr]; exact hsq
    have hg' : Nat.gcd (Nat.gcd q n * (q / Nat.gcd q n)) n = Nat.gcd q n := by rw [hqdr]
    have key := term_mul (Nat.gcd q n) (q / Nat.gcd q n) n hsq' hg'
    rw [hqdr] at key
    exact key

set_option maxHeartbeats 2500000 in
lemma inner_sum_ge_half (n y : ℕ) (hn : 2 ∣ n) (hy : 1 ≤ y) :
    (1 : ℝ) / 2 ≤ ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
  have h1mem : 1 ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hy⟩, squarefree_one,
      Nat.coprime_one_left n⟩
  have hnn : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      0 ≤ (((ArithmeticFunction.moebius r : ℤ) : ℝ) + 1) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
    intro r _
    have hμ : (-1 : ℝ) ≤ ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
      have h' : (-1 : ℤ) ≤ ArithmeticFunction.moebius r :=
        (abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := r))).1
      exact_mod_cast h'
    have h2 : (0 : ℝ) ≤ (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by positivity
    exact mul_nonneg (by linarith) h2
  have h1val : (((ArithmeticFunction.moebius 1 : ℤ) : ℝ) + 1) * (((Nat.totient 1 : ℝ)) ^ 2)⁻¹
      = 2 := by
    rw [ArithmeticFunction.moebius_apply_one, Nat.totient_one]
    norm_num
  have ha : (2 : ℝ) ≤ ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) + 1) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ :=
    le_of_eq_of_le h1val.symm (Finset.single_le_sum hnn h1mem)
  have hb : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => by positivity))
      (sum_inv_totient_sq_odd_le y)
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hr'.1, hr'.2.1, ?_⟩
    intro h2
    have h3 : 2 ∣ Nat.gcd r n := Nat.dvd_gcd h2 hn
    rw [Nat.Coprime.gcd_eq_one hr'.2.2] at h3
    omega
  have hsplit : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹
      = ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) + 1) * (((Nat.totient r : ℝ)) ^ 2)⁻¹
        - ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
          (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsplit]
  linarith

set_option maxHeartbeats 2500000 in
theorem singSeries_ge_one (Q0 n : ℕ) (hQ : 2 ≤ Q0) (hn1 : 1 ≤ n) (hn : 2 ∣ n) :
    (1 : ℝ) ≤ ∑ q ∈ Icc 1 Q0,
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n := by
  have hstep1 : ∑ q ∈ Icc 1 Q0,
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n
      = ∑ q ∈ (Icc 1 Q0).filter (fun q => Squarefree q),
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n := by
    refine (Finset.sum_filter_of_ne fun q _ hne => ?_).symm
    by_contra hsq
    apply hne
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp
  rw [hstep1, sum_sqfree_regroup Q0 n hn1]
  have hA : ∀ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
      ((Nat.totient d : ℝ))⁻¹ * (1 / 2) ≤ ((Nat.totient d : ℝ))⁻¹ *
        ∑ r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
    intro d hd
    have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hy : 1 ≤ Q0 / d := Nat.div_pos hd'.2 hd'.1
    exact mul_le_mul_of_nonneg_left (inner_sum_ge_half n (Q0 / d) hn hy) (by positivity)
  have hsub : ({1, 2} : Finset ℕ) ⊆ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, one_dvd n,
        squarefree_one⟩
    · have hd2 : d = 2 := Finset.mem_singleton.mp hd
      subst hd2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hQ⟩, hn,
        Nat.prime_two.squarefree⟩
  calc (1 : ℝ) = ∑ d ∈ ({1, 2} : Finset ℕ), ((Nat.totient d : ℝ))⁻¹ * (1 / 2) := by
        rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), Nat.totient_one, Nat.totient_two]
        norm_num
    _ ≤ ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
          ((Nat.totient d : ℝ))⁻¹ * (1 / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ ≤ _ := Finset.sum_le_sum hA

end Goldbach.ModelCount

end


section

namespace Goldbach

set_option maxHeartbeats 2500000 in
theorem modelL2Bound : ModelL2Bound := by
  intro Q0 N Wm _ hW
  have happ := ModelCount.model_l2_approx Q0 N Wm hW
  rw [ModelCount.sing_zero] at happ
  have h1 := (abs_le.mp happ).2
  have h2 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

set_option maxHeartbeats 2500000 in
theorem selbergGLog : SelbergGLog :=
  ⟨3, by norm_num, fun Q0 hQ => ModelCount.selbergG_le Q0 hQ⟩

end Goldbach

end


section

namespace Goldbach.PowerSavingShell

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
private lemma fewLocal_PowerSavingShellAuxFourier_P_pos (X : ℕ) : 0 < (P X : ℝ) :=
  Nat.cast_pos.mpr ((Nat.zero_le (2 * Y X)).trans_lt (twice_Y_lt_P X))

set_option maxHeartbeats 2500000 in
lemma full_grid_mean (X : ℕ) :
    gridMean (P X) (grid (P X)) (F X) = ∑ n ∈ Icc 1 (Y X), ‖f X n‖ ^ 2 := by
  have hY : Y X < P X := by have := twice_Y_lt_P X; omega
  unfold gridMean grid gridPoint F
  rw [Fourier.parseval_expSum _ _ _ hY, mul_div_cancel_left₀ _ (fewLocal_PowerSavingShellAuxFourier_P_pos X).ne']

set_option maxHeartbeats 2500000 in
lemma gridMean_filter_add (M : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    gridMean M (E.filter pred) Z + gridMean M (E.filter (fun k => ¬pred k)) Z =
      gridMean M E Z := by
  unfold gridMean
  rw [← add_div, sum_filter_add_sum_filter_not]

end Goldbach.PowerSavingShell

end


section

namespace Goldbach

open Finset PowerSavingShell

open scoped Classical

set_option maxHeartbeats 2500000 in
theorem ps_grid_norm_of (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_grid_norm := by
  intro p
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let E := 4 * (Real.log 4 + 4) + 4 * C + 36
  have hlog4 := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  have hE : 0 < E := by dsimp [E]; positivity
  have hξ : 0 < ξ p / 2 := div_pos (xi_pos p) (by norm_num)
  obtain ⟨X₁, hX₁, hBudget⟩ := hLog E (ξ p / 2) 4 hξ
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hL : L X ≤ L X ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 4)
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hR := cutoff_pos hX1
  have hRle := cutoff_le_sqrt hX1
  have hRlog : 1 + Real.log (Q₀ X : ℝ) ≤ L X :=
    one_add_log_le_L hR (hRle.trans ((Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX1))).trans (by
      linarith only [hx])))
  have hR2 : (Q₀ X : ℝ) ^ 2 ≤ x X :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2).trans_eq (Real.sq_sqrt hx.le)
  have hW2 : W X ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold W weightBound; positivity) (weight_le hX1) 2).trans_eq (by ring)
  have hError : 2 * ((Q₀ X : ℝ) * W X) ^ 2 ≤ 18 * x X * L X ^ 4 := by
    rw [mul_pow]
    calc
      _ ≤ 2 * (x X * (9 * L X ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) hx.le) (by norm_num)
      _ = _ := by ring
  have hPrime : ∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2 ≤ 2 * (Real.log 4 + 4) * x X * L X ^ 4 := by
    have hlog : Real.log (Y X : ℝ) ≤ L X ^ 4 := by
      rw [hY]
      exact (show Real.log (2 * x X) ≤ L X by unfold L; linarith).trans hL
    calc
      _ ≤ (Real.log 4 + 4) * (Y X : ℝ) * Real.log (Y X) := Exc.sum_vM_sq_le _
      _ ≤ (Real.log 4 + 4) * (Y X : ℝ) * L X ^ 4 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [hY]; ring
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖g X n‖ ^ 2 ≤ (2 * C + 18) * x X * L X ^ 4 := by
    have hG : selbergG (Q₀ X) ≤ C * L X ^ 4 :=
      (hSelberg _ hR).trans (mul_le_mul_of_nonneg_left (hRlog.trans hL) hC.le)
    calc
      _ ≤ (Y X : ℝ) * selbergG (Q₀ X) + 2 * ((Q₀ X : ℝ) * W X) ^ 2 :=
        modelL2Bound (Q₀ X) (Y X) (W X) hR (hWeights _ hR).1
      _ ≤ (Y X : ℝ) * (C * L X ^ 4) + 18 * x X * L X ^ 4 :=
        by exact add_le_add (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) hError
      _ = _ := by rw [hY]; ring
  have hLoss : E * L X ^ 4 ≤ x X ^ (ξ p / 2) := by
    simpa only [abs_of_pos hE] using hBudget X hX
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖f X n‖ ^ 2 := full_grid_mean X
    _ ≤ ∑ n ∈ Icc 1 (Y X), 2 * (‖vM n‖ ^ 2 + ‖g X n‖ ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      simpa only [f, sub_eq_add_neg, norm_neg] using Fourier.norm_add_sq_le_two (vM n) (-g X n)
    _ = 2 * ((∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2) + ∑ n ∈ Icc 1 (Y X), ‖g X n‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * (2 * (Real.log 4 + 4) * x X * L X ^ 4 + (2 * C + 18) * x X * L X ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hPrime hModel) (by norm_num)
    _ = (E * L X ^ 4) * x X := by dsimp only [E]; ring
    _ ≤ x X ^ (ξ p / 2) * x X := mul_le_mul_of_nonneg_right hLoss hx.le
    _ = _ := by rw [← Real.rpow_add_one hx.ne', add_comm]

end Goldbach

end


section

namespace Goldbach.GeneralTargets

open Finset PowerSavingShell

open scoped Classical

set_option maxHeartbeats 2500000 in
lemma gridMean_le_card_mul {X : ℕ} {E : Finset ℕ} {Z : ℝ → ℂ} {C : ℝ}
    (h : ∀ k ∈ E, ‖Z (α_k X k)‖ ^ 2 ≤ C) :
    gridMean (P X) E Z ≤ (E.card : ℝ) / P X * C := by
  unfold gridMean
  calc
    _ ≤ (∑ _ ∈ E, C) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

end Goldbach.GeneralTargets

end


section

namespace Goldbach.PowerSavingRankRange

open Finset

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
lemma torusDist_neg (y : ℝ) : torusDist (-y) = torusDist y := by
  have h (z : ℝ) : torusDist (-z) ≤ torusDist z := calc
    _ ≤ |-z - ((-round z : ℤ) : ℝ)| := round_le (-z) (-round z)
    _ = _ := by
      rw [Int.cast_neg, show -z - -(round z : ℝ) = -(z - (round z : ℝ)) by ring, abs_neg]
      rfl
  exact le_antisymm (h y) (by simpa only [neg_neg] using h (-y))

end

end Goldbach.PowerSavingRankRange

end


section

namespace Goldbach.TypeI

open Finset

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
theorem shell_exponent_pos (p : PSExponents) : 0 < a p - p.s := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold a c
  linarith [p.c_lt]

end

end Goldbach.TypeI

end


section

namespace Goldbach

open Finset

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
theorem ps_second_arc_of : ps_second_arc := TypeI.second_arc

set_option maxHeartbeats 2500000 in
private theorem fewLocal_PowerSavingTypeI_short_margin (p : PSExponents) : 0 < dStar p - u p := by
  simp only [dStar, w, u, a, c]
  linarith [p.c_pos, p.s_pos]

set_option maxHeartbeats 2500000 in
private theorem fewLocal_PowerSavingTypeI_long_margin (p : PSExponents) :
    max (1 - b p) (1 - (a p - p.s)) + ξ p ≤ dStar p := by
  have hm := p.margin
  rw [rangeGap] at hm
  rw [← le_sub_iff_add_le]
  apply max_le <;> simp only [b, a, c, ξ, s, dStar, w] <;> linarith [p.s_pos]

set_option maxHeartbeats 2500000 in
private theorem fewLocal_PowerSavingTypeI_multiplier_terms_le {X : ℕ} (p : PSExponents) (hX : 3 ≤ X)
    {t D : ℕ} (ht : 2 ≤ t) (hD : 0 < D) (hDlarge : x X ^ b p ≤ (D : ℝ))
    (hB : 1 ≤ B₀ X p) (htLower : 3 * B₀ X p / 4 ≤ (t : ℝ))
    (htUpper : (t : ℝ) ≤ 5 * x X / B₀ X p) :
    (t : ℝ) * (1 + Real.log t) + ((Y X / D : ℕ) : ℝ) * (1 + Real.log t) +
      ((Y X / D : ℕ) : ℝ) * D / t ≤
      30 * L X * x X ^ max (1 - b p) (1 - (a p - p.s)) := by
  let N := Y X / D
  let H := 1 + Real.log (t : ℝ)
  let M := x X ^ max (1 - b p) (1 - (a p - p.s))
  have hx3 : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 ≤ x X := by linarith only [hx3]
  have hx0 : 0 < x X := by linarith only [hx3]
  have hBpos : 0 < B₀ X p := zero_lt_one.trans_le hB
  have hDt : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
  have hXB : x X / B₀ X p ≤ M := by
    calc
      _ = x X ^ (1 - (a p - p.s)) := by
        rw [Real.rpow_sub hx0 (1 : ℝ) (a p - p.s), Real.rpow_one, B₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have hXD : x X / D ≤ M := by
    calc
      _ ≤ x X / x X ^ b p :=
        div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hx0 _) hDlarge
      _ = x X ^ (1 - b p) := by rw [Real.rpow_sub hx0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have htM : (t : ℝ) ≤ 5 * M := by
    rw [mul_div_assoc] at htUpper
    exact htUpper.trans (mul_le_mul_of_nonneg_left hXB (by norm_num))
  have hND : (N : ℝ) * (D : ℝ) ≤ 2 * x X := by
    have hn : N * D ≤ Y X := Nat.div_mul_le_self _ _
    unfold x Y at *
    exact_mod_cast hn
  have hNM : (N : ℝ) ≤ 2 * M := by
    have hh := (le_div_iff₀ hDt).mpr hND
    rw [mul_div_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hXD (by norm_num))
  have hNT : (N : ℝ) * D / t ≤ 3 * M := by
    calc
      _ ≤ 2 * x X / t := div_le_div_of_nonneg_right hND htpos.le
      _ ≤ 3 * (x X / B₀ X p) := by
        rw [← mul_div_assoc, div_le_div_iff₀ htpos hBpos]
        have hh : B₀ X p ≤ (3 : ℝ) / 2 * t := by linarith only [htLower, htpos]
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * x X by positivity)
        linarith only [hh']
      _ ≤ _ := mul_le_mul_of_nonneg_left hXB (by norm_num)
  have htX : (t : ℝ) ≤ 5 * x X := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 5 * x X by positivity)
      (show 0 < (1 : ℝ) by norm_num) hB
    exact htUpper.trans (by simpa using hh)
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith only [Real.log_natCast_nonneg t]
  have hHL : H ≤ 3 * L X := by
    have hsq : (t : ℝ) ≤ (2 * x X) ^ 2 := by nlinarith only [htX, hx3, sq_nonneg (x X - 3)]
    have hl := Real.log_le_log htpos hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hlog := Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [hx3])
    dsimp [H, L]
    linarith only [hl, hlog]
  have htH := mul_le_mul_of_nonneg_right htM (zero_le_one.trans hH)
  have hNH := mul_le_mul_of_nonneg_right hNM (zero_le_one.trans hH)
  have hNTH := hNT.trans (show 3 * M ≤ 3 * M * H by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 3 * M))
  change (t : ℝ) * H + (N : ℝ) * H + (N : ℝ) * D / t ≤ 30 * L X * M
  calc
    _ ≤ (10 * M) * H := by linarith only [htH, hNH, hNTH]
    _ ≤ (10 * M) * (3 * L X) := mul_le_mul_of_nonneg_left hHL (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem ps_box_discard_of (hlog : ps_log_budget) (hdiv : ps_divisor_budget)
    (hgeom : ps_interval_geom) : ps_box_discard := by
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  intro p
  have hξ : 0 < ξ p := div_pos p.s_pos (by norm_num)
  obtain ⟨Xshort, hXshort, hshort⟩ := hlog 16 (dStar p - u p) 8 (fewLocal_PowerSavingTypeI_short_margin p)
  obtain ⟨Xlong, hXlong, hlong⟩ := hlog (960 * C) (ξ p / 2) 9 (half_pos hξ)
  obtain ⟨Xbase, hXbase, hbase⟩ := hlog 4 (a p - p.s) 0 (TypeI.shell_exponent_pos p)
  obtain ⟨Xdiv, hXdiv, hdiv'⟩ := hdiv p
  obtain ⟨Xarc, hXarc, harc⟩ := ps_second_arc_of p
  refine ⟨max (max Xshort Xlong) (max Xbase (max Xdiv Xarc)), by omega, ?_⟩
  intro X hX box k _ _ hshell hcase
  have hX3 : 3 ≤ X := by omega
  have hx1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  rcases hcase with hU | ⟨i, hi, hiD⟩
  · have hbudget : 16 * L X ^ 8 ≤ x X ^ (dStar p - u p) := by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] using hshort X (by omega)
    calc
      _ ≤ 16 * L X ^ 8 * (box.U : ℝ) := TypeI.short_box_bound box _
      _ ≤ x X ^ (dStar p - u p) * x X ^ u p :=
        mul_le_mul hbudget hU (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = V X p := by rw [← Real.rpow_add hx0, sub_add_cancel, V]
  · let D := box.D i
    let N := Y X / D
    let α := α_k X k
    let exponent := max (1 - b p) (1 - (a p - p.s))
    let M := x X ^ exponent
    have hD : 0 < D := TypeI.box_D_pos box i
    have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
    have hsize : 1 ≤ box.j + box.level.val ∧ box.j + box.level.val ≤ 8 := by
      have h := box.level.isLt
      change box.level.val < 4 at h
      change 1 ≤ box.level.val + 1 + box.level.val ∧ box.level.val + 1 + box.level.val ≤ 8
      omega
    have hfactor (n : ℕ) (hn : n ∈ Icc 1 N) :
        ((orderedFactorizations (box.j + box.level.val) n).card : ℝ) ≤ x X ^ (ξ p / 2) := by
      have hny := (mem_Icc.mp hn).2.trans (Nat.div_le_self (Y X) D)
      have h4 : n ≤ 4 * X := by unfold Y at hny; omega
      exact (hdiv' X (by omega) n (mem_Icc.mp hn).1 h4).2 _ hsize.1 hsize.2
    have hB : 4 ≤ B₀ X p := by
      simpa only [B₀, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), pow_zero, mul_one] using
        hbase X (by omega)
    obtain ⟨d', hd', htLower, htUpper, htβ⟩ := harc X (by omega) α (chosenArc X k).val
      ((chosenArc X k).property hX3) hshell
    have ht : 2 ≤ d'.q := by
      have ht' : (2 : ℝ) ≤ d'.q := by linarith only [hB, htLower]
      exact_mod_cast ht'
    obtain ⟨_, _, hcop, _, he⟩ := hd'
    have hphase : α = (d'.num : ℝ) / d'.q + d'.shift + d'.β := by rw [he]; ring
    have hsum : (∑ n ∈ Icc 1 N, geomMajorant D ((n : ℝ) * α)) ≤
        C * ((d'.q : ℝ) * (1 + Real.log d'.q) + (N : ℝ) * (1 + Real.log d'.q) +
          (N : ℝ) * D / d'.q) := by
      rw [hphase]
      exact hblocks d'.q D N d'.num d'.shift d'.β ht hD hcop htβ
    have hterms := fewLocal_PowerSavingTypeI_multiplier_terms_le p hX3 ht hD hiD (by linarith only [hB]) htLower htUpper
    have hbudget : (960 * C) * L X ^ 9 ≤ x X ^ (ξ p / 2) := by
      simpa only [abs_of_pos (by positivity : 0 < 960 * C)] using hlong X (by omega)
    have hcoef : 0 ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) := by positivity
    calc
      _ ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) *
          ∑ n ∈ Icc 1 N, geomMajorant D ((n : ℝ) * α) :=
        TypeI.long_box_bound hgeom box i hi α _ hfactor
      _ ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) * (C * (30 * L X * M)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hterms hC.le)) hcoef
      _ = (960 * C * L X ^ 9) * x X ^ (ξ p / 2) * M := by ring
      _ ≤ x X ^ (ξ p / 2) * x X ^ (ξ p / 2) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx0.le _)) hM.le
      _ = x X ^ (exponent + ξ p) := by
        dsimp [M]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ V X p := Real.rpow_le_rpow_of_exponent_le hx1 (fewLocal_PowerSavingTypeI_long_margin p)

end

end Goldbach

end


section

namespace Goldbach

open Finset

open scoped Classical

noncomputable section

namespace Boxes

set_option maxHeartbeats 2500000 in
private lemma fewLocal_PowerSavingBoxesAuxModes_crossing {ι : Type*} [DecidableEq ι] (D : ι → ℝ) {R : ℝ} (hR : 1 < R)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ R) (s : Finset ι) (hs : R ≤ ∏ i ∈ s, D i) :
    ∃ t ⊆ s, R ≤ ∏ i ∈ t, D i ∧ (∏ i ∈ t, D i) ≤ R * R := by
  induction s using Finset.induction_on with
  | empty => simp at hs; linarith
  | @insert a s ha ih =>
    by_cases h : R ≤ ∏ i ∈ s, D i
    · obtain ⟨t, ht, hlo, hhi⟩ := ih h
      exact ⟨t, ht.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨_, Subset.rfl, hs, ?_⟩
      rw [prod_insert ha]
      exact mul_le_mul (hD a).2 (le_of_not_ge h) (prod_nonneg fun i _ => (hD i).1)
        (by linarith)

set_option maxHeartbeats 2500000 in
theorem group_lengths : ps_group_lengths := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX l D _ _ hD hfull
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hmargin := p.margin
  unfold rangeGap at hmargin
  have hbu : b p < u p := by unfold b u a c; linarith [p.s_pos]
  have hr : 0 < r p := by unfold r u a c; linarith [p.c_lt, p.s_pos]
  have hR := Real.one_lt_rpow hx hr
  have hru : r p ≤ u p := by unfold r at *; linarith
  have hprod : ∃ I : Finset (Fin l), x X ^ r p ≤ ∏ i ∈ I, (D i : ℝ) ∧
      (∏ i ∈ I, (D i : ℝ)) ≤ x X ^ u p := by
    by_cases hl : ∃ i, x X ^ r p ≤ (D i : ℝ)
    · obtain ⟨i, hi⟩ := hl
      refine ⟨{i}, by simpa using hi, ?_⟩
      simpa using (hD i).2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hbu.le)
    · push Not at hl
      obtain ⟨I, _, hlo, hhi⟩ := fewLocal_PowerSavingBoxesAuxModes_crossing (fun i => (D i : ℝ)) hR
        (fun i => ⟨Nat.cast_nonneg _, (hl i).le⟩) univ
        ((Real.rpow_le_rpow_of_exponent_le hx.le hru).trans hfull.le)
      refine ⟨I, hlo, hhi.trans_eq ?_⟩
      rw [← Real.rpow_add (by linarith : 0 < x X)]
      congr 1
      unfold r
      ring
  obtain ⟨I, hlo, hhi⟩ := hprod
  have hp : 1 < ∏ i ∈ Iᶜ, (D i : ℝ) := by
    rw [← prod_mul_prod_compl I] at hfull
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (prod_nonneg fun (i : Fin l) (_ : i ∈ I) => Nat.cast_nonneg (D i))
    linarith
  refine ⟨I, ?_, ?_, hlo, hhi, ?_⟩
  · by_contra! h
    simp [h] at hlo
    linarith
  · by_contra! h
    simp [h] at hp
  · exact_mod_cast hp

end Boxes

end

end Goldbach

end


section

namespace Goldbach.Boxes

open Finset

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
theorem model_le_V (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    x X ^ (1 - a p + p.s + ξ p) ≤ V X p := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := p.margin
  unfold rangeGap at h
  unfold dStar w a c ξ s
  linarith [p.s_pos]

end

end Goldbach.Boxes

end


section

namespace Goldbach.Rows

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
theorem gridMean_mono (modulus : ℕ) {E G : Finset ℕ} (hEG : E ⊆ G) (Z : ℝ → ℂ) :
    gridMean modulus E Z ≤ gridMean modulus G Z :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hEG fun _ _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

set_option maxHeartbeats 2500000 in
theorem gridMean_sdiff_add (modulus : ℕ) {E G : Finset ℕ} (hGE : G ⊆ E) (Z : ℝ → ℂ) :
    gridMean modulus (E \ G) Z + gridMean modulus G Z = gridMean modulus E Z := by
  rw [gridMean, gridMean, gridMean, ← add_div, sum_sdiff hGE]

set_option maxHeartbeats 2500000 in
theorem gridMean_add_le (modulus : ℕ) (E : Finset ℕ) (Z U : ℝ → ℂ) :
    gridMean modulus E (fun α => Z α + U α) ≤
      2 * gridMean modulus E Z + 2 * gridMean modulus E U := by
  unfold gridMean
  calc
    _ ≤ (∑ k ∈ E, (2 * ‖Z (gridPoint modulus k)‖ ^ 2 +
        2 * ‖U (gridPoint modulus k)‖ ^ 2)) / (modulus : ℝ) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith only [sq_nonneg (‖Z (gridPoint modulus k)‖ - ‖U (gridPoint modulus k)‖)]
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_PowerSavingRowsAuxMean_weighted_norm_sum_sq_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ‖∑ i ∈ I, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * ‖z i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ I, (w i : ℂ) * z i‖ ≤ ∑ i ∈ I, w i * ‖z i‖ :=
    norm_sum_le_of_le _ fun i hi => by rw [norm_mul, Complex.norm_of_nonneg (hw i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

set_option maxHeartbeats 2500000 in
theorem gridMean_weighted_sum_le {ι : Type*} (modulus : ℕ) (E : Finset ℕ) (I : Finset ι)
    (w : ι → ℝ) (Z : ι → ℝ → ℂ) (B : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hZ : ∀ i ∈ I, gridMean modulus E (Z i) ≤ B) :
    gridMean modulus E (fun α => ∑ i ∈ I, (w i : ℂ) * Z i α) ≤ (∑ i ∈ I, w i) ^ 2 * B := by
  calc
    _ ≤ (∑ k ∈ E, (∑ i ∈ I, w i) * ∑ i ∈ I, w i * ‖Z i (gridPoint modulus k)‖ ^ 2) /
        (modulus : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun k _ =>
        fewLocal_PowerSavingRowsAuxMean_weighted_norm_sum_sq_le I w (fun i => Z i (gridPoint modulus k)) hw) (Nat.cast_nonneg _)
    _ = ((∑ i ∈ I, w i) * ∑ i ∈ I, w i * ∑ k ∈ E, ‖Z i (gridPoint modulus k)‖ ^ 2) /
        (modulus : ℝ) := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (∑ i ∈ I, w i) * ∑ i ∈ I, w i * gridMean modulus E (Z i) := by
      simp only [gridMean, mul_div_assoc, sum_div]
    _ ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hZ i hi) (hw i hi))
        (sum_nonneg hw)
    _ = _ := by rw [← sum_mul]; ring

end Goldbach.Rows

end


section

namespace Goldbach

open Finset

open scoped Classical

noncomputable section

namespace PowerSavingProgressions

set_option maxHeartbeats 2500000 in
lemma eventually_rpow_gt (C exponent : ℝ) (hC : 0 ≤ C) (he : 0 < exponent) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C < x X ^ exponent := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ exponent⁻¹)
  refine ⟨max 3 n, le_max_left _ _, fun X hX => ?_⟩
  have hle : (n : ℝ) ≤ x X := Nat.cast_le.mpr ((le_max_right 3 n).trans hX)
  exact (Real.rpow_inv_lt_iff_of_pos hC (Nat.cast_nonneg X) he).mp (hn.trans_le hle)

end PowerSavingProgressions

open PowerSavingProgressions

end

end Goldbach

end


section

namespace Goldbach

open Finset PowerSavingRankRange

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
theorem ps_unit_on_shell_of : ps_unit_on_shell := by
  intro p
  obtain ⟨Xa, hXa, harc⟩ := ps_second_arc_of p
  obtain ⟨Xd, _, hdiv⟩ := ps_divisor_budget_of p
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 18 (ξ p) 1 (PowerSavingShell.xi_pos p)
  refine ⟨max Xa (max Xd Xl), le_trans hXa (le_max_left _ _), ?_⟩
  intro X hX k d _ hshell hd hdX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hB : 0 < B₀ X p := Real.rpow_pos_of_pos hx _
  have hL : 0 ≤ L X := by linarith only [PowerSavingGap.one_le_L X]
  obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc X (by omega) _ _ ((chosenArc X k).property (by omega)) hshell
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    have hdx : (d : ℝ) ≤ x X := Nat.cast_le.mpr hdX
    have hd2x : (d : ℝ) ≤ 2 * x X := by linarith only [hdx, hx]
    exact (Progression.rowScale_le d hd).trans
      (mul_le_mul_of_nonneg_left (PowerSavingShell.one_add_log_le_L hd hd2x) (by norm_num))
  have hdivisors : (d.divisors.card : ℝ) ≤ x X ^ ξ p := (hdiv X (by omega) d hd (by omega)).1
  have hbudget : 18 * L X ≤ x X ^ ξ p := by simpa using hlog X (by omega)
  have hden : max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) ≤ 6 * x X / B₀ X p := by
    apply max_le
    · exact hhi.trans (div_le_div_of_nonneg_right (by linarith only [hx]) hB.le)
    · calc
        _ ≤ 2 * (Y X : ℝ) / (3 * B₀ X p / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (16 / 3) * x X / B₀ X p := by rw [PowerSavingGap.cast_Y]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hx]) hB.le
  have hquot : x X / B₀ X p = x X ^ (1 - a p + p.s) := calc
    _ = x X ^ (1 : ℝ) / x X ^ (a p - p.s) := by rw [Real.rpow_one, B₀]
    _ = _ := by rw [← Real.rpow_sub hx]; congr 1; ring
  calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) * max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) :=
      unit_expSum_le ps_interval_geom_of hd (Y X) arc ha hβ
    _ ≤ (3 * L X * x X ^ ξ p) * (6 * x X / B₀ X p) := by gcongr
    _ = (18 * L X) * x X ^ ξ p * (x X / B₀ X p) := by ring
    _ ≤ x X ^ ξ p * x X ^ ξ p * (x X / B₀ X p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget (by positivity)) (by positivity)
    _ = _ := by rw [hquot, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring

end

end Goldbach

end


section

namespace Goldbach.GeneralTargets

open Finset PowerSavingRankRange

open scoped Classical

set_option maxHeartbeats 2500000 in
theorem rank_occupancy (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (p : PSExponents) (E₀ : Finset ℕ) (d : ℕ) (t : ℝ),
      3 ≤ X → E₀ ⊆ grid (P X) → 1 ≤ d → d ≤ X →
      (∀ k ∈ E₀, V X p ≤ ‖stepError X d (α_k X k)‖) →
      (witnessCount (P X) E₀ (d : ℤ) t : ℝ) ≤
        C * (P X : ℝ) * x X * L X ^ 4 * max t ((d : ℝ) / x X) / V X p ^ 2 := by
  obtain ⟨C, hC, hstep⟩ := ps_step_window_of H
  refine ⟨64 * C, by positivity, ?_⟩
  intro X p E₀ d t hX hE₀ hd hdX hVAt
  let E := E₀.filter (fun k => torusDist (((d : ℤ) : ℝ) * gridPoint (P X) k) ≤ t)
  let length := rankWindowLength X d t
  let z := max t ((d : ℝ) / x X)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hV : 0 < V X p := Real.rpow_pos_of_pos hx _
  obtain ⟨hlen, hspan, hinv, hcap⟩ := rankWindowLength_bounds (by omega) hd hdX t
  have hl : 0 < (length : ℝ) := Nat.cast_pos.mpr hlen
  have hgrid : E ⊆ grid (P X) := (filter_subset _ _).trans hE₀
  let weight (k : ℕ) := ‖stepError X d (α_k X k) * negativeBlock length ((d : ℝ) * α_k X k)‖ ^ 2
  have hpoint (k : ℕ) (hk : k ∈ E) : (V X p * (length : ℝ) / 2) ^ 2 ≤ weight k := by
    obtain ⟨hkH, hknear⟩ := mem_filter.mp hk
    have ht : torusDist ((d : ℝ) * α_k X k) ≤ t := by simpa only [Int.cast_natCast, α_k] using hknear
    have hwindow := negativeBlock_norm_lower length ((d : ℝ) * α_k X k) (by
      by_cases h : length = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left ht hl.le).trans (hcap (by omega))))
    have hlarge := hVAt k hkH
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hlarge hwindow (by positivity) (norm_nonneg _)
  have hsum : (E.card : ℝ) * (V X p * (length : ℝ) / 2) ^ 2 ≤
      (C * x X * (length : ℝ) * L X ^ 4) * (P X : ℝ) := calc
    _ = ∑ _k ∈ E, (V X p * (length : ℝ) / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ E, weight k := sum_le_sum hpoint
    _ ≤ ∑ k ∈ grid (P X), weight k := sum_le_sum_of_subset_of_nonneg hgrid (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (div_le_iff₀ hP).mp (hstep X d length (by omega) hd hlen hspan)
  have hcancel : (E.card : ℝ) * V X p ^ 2 * (length : ℝ) ≤ 4 * C * (P X : ℝ) * x X * L X ^ 4 := by
    apply le_of_mul_le_mul_right _ hl
    nlinarith only [hsum]
  change (E.card : ℝ) ≤ (64 * C) * (P X : ℝ) * x X * L X ^ 4 * z / V X p ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hV)).mpr
  calc
    _ ≤ ((E.card : ℝ) * V X p ^ 2) * (16 * z * (length : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hinv
    _ = ((E.card : ℝ) * V X p ^ 2 * (length : ℝ)) * (16 * z) := by ring
    _ ≤ (4 * C * (P X : ℝ) * x X * L X ^ 4) * (16 * z) :=
      mul_le_mul_of_nonneg_right hcancel (by positivity)
    _ = _ := by ring

end Goldbach.GeneralTargets

end


section

namespace Goldbach.GeneralTargets

open Finset Boxes

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralBoxes_clipped_bound {X : ℕ} (hX : 1 ≤ X) (B : Box X) (I : Finset (Fin (B.j+B.j)))
    (hi : I.Nonempty) (p : PSExponents) (d : ℂ) (hd : ‖d‖ ≤ 16)
    (hlog : 16 * L X ^ 8 ≤ x X ^ (ξ p / 2))
    (hdiv : ∀ q, 1 ≤ q → q ≤ 4*X → ∀ j, 1 ≤ j → j ≤ 8 →
      ((orderedFactorizations j q).card : ℝ) ≤ x X ^ (ξ p / 2)) (t : ℕ) :
    ‖clip (Y X) d (∏ i ∈ I, slot B i) t‖ ≤ Bcoef X p := by
  have hx : 0 < x X := by unfold x; exact_mod_cast hX
  unfold clip Bcoef
  split_ifs with ht
  · obtain ⟨ht1,htY⟩ := mem_Icc.mp ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := group_bound B I hi p hX t htY (hdiv t ht1 (by unfold Y at htY; omega))
    calc
      _ ≤ 16 * (x X ^ (ξ p / 2) * L X ^ 8) :=
        mul_le_mul hd hb (abs_nonneg _) (by norm_num)
      _ = (16 * L X ^ 8) * x X ^ (ξ p / 2) := by ring
      _ ≤ x X ^ (ξ p / 2) * x X ^ (ξ p / 2) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  · rw [norm_zero]; exact Real.rpow_nonneg hx.le _

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralBoxes_mode_log_bound {X N : ℕ} (hX : 3 ≤ X) (hN : N ≤ Y X) :
    6 * (1 + Real.log (U_N N)) ≤ 16 * L X ^ 8 := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hn : (N : ℝ) ≤ 2*x X := by unfold x; unfold Y at hN; exact_mod_cast hN
  have hy : ((U_N N : ℕ) : ℝ) ≤ (2*x X)^2 := by
    unfold U_N
    push_cast
    nlinarith [sq_nonneg (x X - 1)]
  have hlog := Real.log_le_log (show (0:ℝ) < U_N N by unfold U_N; positivity) hy
  rw [Real.log_pow] at hlog
  have hL := L_one (show 1 ≤ X by omega)
  have hpow : L X ≤ L X ^ 8 := by
    simpa using pow_le_pow_right₀ hL (show 1 ≤ 8 by decide)
  calc
    _ ≤ 16 * L X := by
      unfold L at hL ⊢
      norm_num1 at hlog
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

set_option maxHeartbeats 2500000 in
theorem box_rectangles (logs : ps_log_budget) (divs : ps_divisor_budget) (geom : ps_interval_geom) :
    BoxRectangles := by
  intro p
  obtain ⟨Xg, hg3, hg⟩ := group_lengths p
  obtain ⟨Xd, _, hd⟩ := divs p
  obtain ⟨Xl, _, hl⟩ := logs 16 (ξ p / 2) 8 (half_pos (xi_pos p))
  obtain ⟨Xs, _, hs⟩ := logs 256 p.s 0 p.s_pos
  refine ⟨max (max Xg Xd) (max Xl Xs), by omega, ?_⟩
  intro X hX A B hA hlarge _ hsmall
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : 0 < x X := by linarith
  have hbudget : 16 * L X^8 ≤ x X ^ (ξ p/2) := by simpa using hl X (by omega)
  have hscale : (256:ℝ) ≤ x X ^ p.s := by simpa using hs X (by omega)
  have hlen := (hg X (by omega) (B.j+B.j) B.D (by dsimp [Box.j]; omega) (slot_count B)
    (fun i => ⟨side_pos B i, hsmall i⟩) (by exact_mod_cast hlarge))
  obtain ⟨I, hi, hc, hmin, hmax, hcomp⟩ := hlen
  let M := base B Iᶜ
  let N := base B I
  have hM : 2 ≤ M := hcomp
  have hN : 0 < N := base_pos B _
  have hlo : x X ^ r p ≤ (N:ℝ) := by simpa [N,base] using hmin
  have hhi : (N:ℝ) ≤ x X ^ u p := by simpa [N,base] using hmax
  let E := rectangleSet (Y X) M N
  let mlen := fun j : ℕ × ℕ => 2^j.1*M
  let nlen := fun j : ℕ × ℕ => 2^j.2*N
  have hm (j) : 2 ≤ mlen j := hM.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn (j) : N ≤ nlen j := Nat.le_mul_of_pos_left _ (by positivity)
  let f := clip (Y X) (signedBinom B) (∏ i ∈ Iᶜ, slot B i)
  let g := clip (Y X) 1 (∏ i ∈ I, slot B i)
  have hdiv := fun q hq h4 => (hd X (by omega) q hq h4).2
  have hf := fewLocal_GeneralBoxes_clipped_bound hX1 B Iᶜ hc p _ (signedBinom_bound B) hbudget hdiv
  have hb := fewLocal_GeneralBoxes_clipped_bound hX1 B I hi p (1:ℂ) (by norm_num) hbudget hdiv
  choose co hnorm hcut hsum using fun j => cutoff_modes geom (Y X) (nlen j) (hN.trans_le (hn j))
  let T := fun j => makePiece (mlen j) (nlen j) f g (co j)
  have had (j : ℕ × ℕ) (hj : j ∈ E) : Admissible X A (T j) p := by
    obtain ⟨hab, hprod⟩ := mem_filter.mp hj
    have hj8 : j.2 < 8 := mem_range.mp (mem_product.mp hab).2
    have hmn : mlen j * nlen j ≤ Y X := hprod
    have hnY : nlen j ≤ Y X :=
      (Nat.le_mul_of_pos_left _ (by have := hm j; omega)).trans hmn
    refine ⟨hm j, hN.trans_le (hn j), hmn, hlo.trans (by exact_mod_cast hn j), ?_,
      makePiece_bounds _ _ f g _ _ hf hb (hnorm j), ?_⟩
    · have hfac : (2:ℝ)^j.2 ≤ 256 := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj8.le : 2^j.2 ≤ 2^8)
      calc
        ((nlen j : ℕ) : ℝ) = (2:ℝ)^j.2 * N := by simp [nlen]
        _ ≤ 256 * x X ^ u p := mul_le_mul hfac hhi (Nat.cast_nonneg _) (by norm_num)
        _ ≤ x X ^ p.s * x X ^ u p := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hx0.le _)
        _ = x X ^ a p * x X ^ (-p.s) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          unfold u
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx0.le _)
    · exact (hsum j).trans ((fewLocal_GeneralBoxes_mode_log_bound hX3 hnY).trans (hbudget.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith [xi_pos p]))))
  let en : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  refine ⟨E.card, fun i => T (en i), rectangle_count _ _ _, fun i => had _ (en i).property, ?_⟩
  intro α
  rw [val_convolution B I α, convolution_grid (Y X) (signedBinom B) _ _
    (Ico M (2^8*M)) (Ico N (2^8*N)) (fun _ => group_support B Iᶜ hc)
    (fun _ => group_support B I hi) (fun m hm' => (by omega : 0 < M).trans_le (mem_Ico.mp hm').1)
    (fun n hn' => hN.trans_le (mem_Ico.mp hn').1), rect_sum]
  calc
    _ = ∑ j ∈ E, (T j).val α := sum_congr rfl fun j _ =>
      (makePiece_val _ _ _ f g (co j) (by have := hm j; omega) (hcut j) α).symm
    _ = ∑ j : E, (T j).val α := sum_subtype E (fun _ => Iff.rfl) _
    _ = _ := (Fintype.sum_equiv en _ _ fun _ => rfl).symm

end

end Goldbach.GeneralTargets

end


section

namespace Goldbach

open Finset

open scoped Classical

noncomputable section

namespace GeneralTargets

set_option maxHeartbeats 2500000 in
def exponentsFor (θ : ℝ) (hθ : 1 / 3 < θ) : PSExponents where
  c := 1 / 2 - min θ (5 / 12)
  s := rankSlack (1 / 2 - min θ (5 / 12))
  c_pos := by linarith only [min_le_right θ (5 / 12)]
  c_lt := by linarith only [lt_min hθ (by norm_num : (1 / 3 : ℝ) < 5 / 12)]
  s_pos := by
    unfold rankSlack rangeGap
    linarith only [lt_min hθ (by norm_num : (1 / 3 : ℝ) < 5 / 12)]
  margin := by unfold rankSlack; linarith

end GeneralTargets

end

end Goldbach

end


section

namespace Goldbach

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
def energy (k : ℕ) (A : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card

namespace EnergyK

noncomputable section

set_option maxHeartbeats 2500000 in
def tuples (A : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => A

set_option maxHeartbeats 2500000 in
def tupleSum {k : ℕ} (t : Fin k → ℕ) : ℤ := ∑ i, (t i : ℤ)

set_option maxHeartbeats 2500000 in
def specExp (p : PSExponents) (k : ℕ) : PSExponents where
  c := p.c
  s := p.s / (k + 1)
  c_pos := p.c_pos
  c_lt := p.c_lt
  s_pos := div_pos p.s_pos (by positivity)
  margin := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have h1 : p.s / ((k : ℝ) + 1) ≤ p.s := div_le_self p.s_pos.le hk
    have h2 := p.margin
    linarith

set_option maxHeartbeats 2500000 in
def SpecK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  Spec X A (specExp p k)

set_option maxHeartbeats 2500000 in
def ℋK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  (SpecK X A p k).filter fun j => B₀ X p ≤ B_k X j

set_option maxHeartbeats 2500000 in
def highShellK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  (ℋK X A p k).filter fun j => 2 * V X p ≤ ‖F X (α_k X j)‖

set_option maxHeartbeats 2500000 in
def refA (X : ℕ) (p : PSExponents) : Finset ℕ := range ⌈x X ^ a p⌉₊

set_option maxHeartbeats 2500000 in
def ShellBoundsK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Prop :=
  ((SpecK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) ∧
  ∀ j ∈ ℋK X A p k, ‖Sg X (α_k X j)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

set_option maxHeartbeats 2500000 in
def pieceRowK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (j : ℕ) : ℝ :=
  weightedRowMap (tuples A k) tupleSum T.M T.N (α_k X j)

set_option maxHeartbeats 2500000 in
def W_TK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (p : PSExponents) : ℝ :=
  v X p * (T.N : ℝ) * m A ^ (2 * k)

set_option maxHeartbeats 2500000 in
def 𝒢_TK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (E : Finset ℕ) (p : PSExponents) :
    Finset ℕ :=
  E.filter fun j => W_TK X A k T p ≤ pieceRowK X A k T j

set_option maxHeartbeats 2500000 in
def commonTriplesK (X : ℕ) (A : Finset ℕ) (k N : ℕ) (Θ : Finset ℕ) (p : PSExponents) :
    Finset (((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) :=
  (tripleSetMap (tuples A k) tupleSum N).filter fun t =>
    ω X p * Θ.card ≤ (witnessCount (P X) Θ (quotMap tupleSum t) (fineWidth X N p) : ℝ)

set_option maxHeartbeats 2500000 in
lemma xi_specExp (p : PSExponents) (k : ℕ) : ξ (specExp p k) = ξ p / (k + 1) := by
  change p.s / ((k : ℝ) + 1) / 10000 = p.s / 10000 / ((k : ℝ) + 1)
  ring

set_option maxHeartbeats 2500000 in
lemma eta_pow_lower {X : ℕ} (hx : 1 ≤ x X) (p : PSExponents) (k : ℕ) :
    x X ^ (-(2 * ξ p)) ≤ η X (specExp p k) ^ (2 * k) := by
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  unfold η
  rw [← Real.rpow_mul_natCast hx0.le, xi_specExp]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hξ := FewPortElementary.xi_pos p
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hk]
  nlinarith

set_option maxHeartbeats 2500000 in
lemma refA_card_lower (X : ℕ) (p : PSExponents) : x X ^ a p ≤ m (refA X p) := by
  unfold m refA
  rw [card_range]
  exact Nat.le_ceil _

set_option maxHeartbeats 2500000 in
lemma refA_card_upper {X : ℕ} (hX : 1 ≤ X) (p : PSExponents) (ha : 0 ≤ a p) :
    m (refA X p) ≤ 2 * x X ^ a p := by
  have hx : 1 ≤ x X := FewPortElementary.one_le_x hX
  have hone : 1 ≤ x X ^ a p := Real.one_le_rpow hx ha
  unfold m refA
  rw [card_range]
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hx) (a p))
  linarith

end

end EnergyK

end Goldbach

end


section

namespace Goldbach

open Finset

open scoped Classical

namespace GeneralTargets

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralModel_singularTrunc_abs_le (R n : ℕ) : |singularTrunc R n| ≤ weightTotal R ^ 2 := by
  have h := ModelCount.quad_error (Icc 1 R) (modelWeight R) (fun _ _ => 0)
    (fun d₁ d₂ => ModelCount.gterm d₁ d₂ n) 1 1 (by
      intro d₁ hd₁ d₂ hd₂
      simpa only [one_mul, zero_sub, abs_neg, abs_of_nonneg (ModelCount.gterm_nonneg d₁ d₂ n)] using
        ModelCount.gterm_le_one d₁ d₂ n (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1)
  rw [← sing_eq_singularTrunc, ModelCount.sing, weightTotal]
  simpa only [mul_zero, sum_const_zero, one_mul, zero_sub, abs_neg] using h

set_option maxHeartbeats 2500000 in
theorem model_count_approx {R N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model R) (model R) N n).re - (n : ℝ) * singularTrunc R n| ≤
      2 * weightTotal R ^ 2 := by
  calc
    _ = |((addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n) +
        (-singularTrunc R n)| := by congr 1; ring
    _ ≤ |(addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n| +
        |singularTrunc R n| := by
      rw [← abs_neg (singularTrunc R n)]
      exact abs_add_le _ _
    _ ≤ _ := by linarith only [model_count_approx_sub_one (R := R) hn1 hnN, fewLocal_GeneralModel_singularTrunc_abs_le R n]

end GeneralTargets

set_option maxHeartbeats 2500000 in
theorem singularTrunc_ge_one {R n : ℕ} (hR : 2 ≤ R) (hn : Even n) (hn0 : 0 < n) :
    1 ≤ singularTrunc R n := by
  rw [← GeneralTargets.sing_eq_singularTrunc, ModelCount.sing_eq]
  exact ModelCount.singSeries_ge_one R n hR hn0 (even_iff_two_dvd.mp hn)

end Goldbach

end


section

namespace Goldbach.GeneralTargets

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralWeighted_addCount_swap {N n : ℕ} (hn : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = addCount b a N n := by
  simp only [addCount, addCount_filter_eq_Icc hn]
  refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj k hk heq
    rw [mem_Icc] at hj hk
    omega
  · intro j hj
    refine ⟨n - j, ?_, ?_⟩
    · rw [mem_Icc] at hj ⊢
      omega
    · rw [mem_Icc] at hj
      omega
  · intro j hj
    have hj' := (mem_Icc.mp hj).2
    have hsub : n - (n - j) = j := by omega
    rw [hsub, mul_comm]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralWeighted_weighted_count_eq {N n : ℕ} (hn : n ≤ N) :
    (addCount vM vM N n).re = goldbachR n := by
  rw [addCount, addCount_filter_eq_Icc hn, goldbachR]
  exact Exc.re_sum_vM_mul _ (fun j => n - j)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralWeighted_centered_count_re (X n : ℕ) (hn : n ≤ Y X) :
    (addCount (f X) (f X) (Y X) n).re =
      goldbachR n - (addCount (g X) (g X) (Y X) n).re -
        2 * (addCount (f X) (g X) (Y X) n).re := by
  have hsplit : addCount vM vM (Y X) n =
      addCount (f X) (f X) (Y X) n + addCount (g X) (g X) (Y X) n +
        addCount (f X) (g X) (Y X) n + addCount (g X) (f X) (Y X) n := by
    simp only [addCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    ring
  rw [fewLocal_GeneralWeighted_addCount_swap hn (g X) (f X)] at hsplit
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re, fewLocal_GeneralWeighted_weighted_count_eq hn] at hre
  linarith only [hre]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_GeneralWeighted_weightTotal_le {X : ℕ} (hX : 1 ≤ X) : W₁ X ≤ 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by
  have hR := FewPortElementary.cutoff_pos hX
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  calc
    _ ≤ (Q₀ X : ℝ) * W X := (ps_model_weights_of _ hR).2
    _ ≤ x X ^ (1 / 3 : ℝ) * (3 * L X ^ 2) :=
      mul_le_mul (FewPortElementary.cutoff_le X) (FewPortElementary.weight_le hX)
        (by unfold W weightBound; positivity) (Real.rpow_nonneg hx.le _)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem weighted_error (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ Y X →
      |goldbachR n - (n : ℝ) * singularTrunc (Q₀ X) n - (addCount (f X) (f X) (Y X) n).re| ≤
        K * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
  obtain ⟨C, hC, hCbound⟩ := ps_mixed_coefficient_of H
  refine ⟨36 + 6 * C, by positivity, ?_⟩
  intro X n hX hn0 hn
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  have hw := fewLocal_GeneralWeighted_weightTotal_le (show 1 ≤ X by omega)
  have hw0 : 0 ≤ W₁ X := by unfold W₁ weightTotal; positivity
  have hpow : x X ^ (2 / 3 : ℝ) ≤ x X ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hsq : W₁ X ^ 2 ≤ 9 * x X ^ (5 / 6 : ℝ) * L X ^ 4 := calc
    _ ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) ^ 2 := pow_le_pow_left₀ hw0 hw 2
    _ = 9 * (x X ^ (1 / 3 : ℝ)) ^ 2 * L X ^ 4 := by ring
    _ = 9 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    _ ≤ _ := by gcongr
  have hroot : x X ^ (1 / 3 : ℝ) * Real.sqrt (x X) = x X ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hmix : W₁ X * (C * Real.sqrt (x X) * L X ^ 2) ≤ (3 * C) * x X ^ (5 / 6 : ℝ) * L X ^ 4 := calc
    _ ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) * (C * Real.sqrt (x X) * L X ^ 2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (3 * C) * (x X ^ (1 / 3 : ℝ) * Real.sqrt (x X)) * L X ^ 4 := by ring
    _ = _ := by rw [hroot]
  have hmodel : |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n| ≤
      2 * W₁ X ^ 2 := model_count_approx (R := Q₀ X) hn0 hn
  have hmixed := (Complex.abs_re_le_norm (addCount (f X) (g X) (Y X) n)).trans (hCbound X n hX hn0 hn)
  calc
    _ = |((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n) +
        2 * (addCount (f X) (g X) (Y X) n).re| := by
      congr 1
      rw [fewLocal_GeneralWeighted_centered_count_re X n hn]
      ring
    _ ≤ |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n| +
        2 * |(addCount (f X) (g X) (Y X) n).re| := by
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using abs_add_le
        ((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n)
        (2 * (addCount (f X) (g X) (Y X) n).re)
    _ ≤ 2 * W₁ X ^ 2 + 2 * (W₁ X * (C * Real.sqrt (x X) * L X ^ 2 + W₁ X)) :=
      by exact add_le_add hmodel (mul_le_mul_of_nonneg_left hmixed (by norm_num))
    _ = 4 * W₁ X ^ 2 + 2 * (W₁ X * (C * Real.sqrt (x X) * L X ^ 2)) := by ring
    _ ≤ 4 * (9 * x X ^ (5 / 6 : ℝ) * L X ^ 4) + 2 * ((3 * C) * x X ^ (5 / 6 : ℝ) * L X ^ 4) := by
      gcongr
    _ = _ := by ring

end Goldbach.GeneralTargets

end


section

namespace Goldbach.FewEnergy

set_option maxHeartbeats 2500000 in
theorem signed_coefficient_of_few
    (X n r logn tail R s K U L coeff : ℝ)
    (hcount : r * (4 * logn ^ 2) < n)
    (htail : tail ≤ X / 8)
    (hR : R ≤ r * logn ^ 2 + tail)
    (hsing : n * 1 ≤ n * s)
    (hxn : X ≤ n)
    (hscale : (8 * K * L ^ 4) * U ≤ X)
    (herror : -(K * U * L ^ 4) ≤ R - n * s - coeff) :
    coeff ≤ -X / 2 := by
  nlinarith only [hcount, htail, hR, hsing, hxn, hscale, herror]

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
noncomputable def fewSet (pairs : ℕ → ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc X (2 * X)).filter fun n =>
    Even n ∧ (pairs n : ℝ) < (n : ℝ) / (4 * Real.log n ^ 2)

set_option maxHeartbeats 2500000 in
lemma fewSet_support {pairs : ℕ → ℕ} {n X : ℕ} (hn : n ∈ fewSet pairs X) :
    X ≤ n ∧ n ≤ 2 * X := by
  unfold fewSet at hn
  exact mem_Icc.mp (mem_filter.mp hn).1

set_option maxHeartbeats 2500000 in
theorem dyadic_signed_gap
    (pairs : ℕ → ℕ) (R L : ℕ → ℝ) (sing coeff : ℕ → ℕ → ℝ)
    (hcount : ∀ n : ℕ, 1 ≤ n →
      R n ≤ (pairs n : ℝ) * Real.log n ^ 2 + 4 * Real.sqrt n * Real.log n ^ 2)
    (hsing : ∀ X n : ℕ, 8 ≤ X → 0 < n → Even n → 1 ≤ sing X n)
    (htail : ∀ X n : ℕ, 3 ≤ X → 0 < n → n ≤ 2 * X →
      64 * L X ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) →
      4 * Real.sqrt n * Real.log n ^ 2 ≤ (X : ℝ) / 8)
    (hlog : ∀ (C h : ℝ) (k : ℕ), 0 < h →
      ∃ B : ℕ, 3 ≤ B ∧ ∀ X ≥ B, |C| * L X ^ k ≤ (X : ℝ) ^ h)
    (herr : ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ 2 * X →
      |R n - (n : ℝ) * sing X n - coeff X n| ≤ K * (X : ℝ) ^ (5 / 6 : ℝ) * L X ^ 4) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ X ≥ B,
      ∀ n ∈ fewSet pairs X, coeff X n ≤ -(X : ℝ) / 2 := by
  obtain ⟨K, hK, herror⟩ := herr
  obtain ⟨Xa, _, ha⟩ := hlog (8 * K) (1 / 6) 4 (by norm_num)
  obtain ⟨Xb, _, hb⟩ := hlog 64 (1 / 2) 2 (by norm_num)
  refine ⟨max 8 (max Xa Xb), by omega, ?_⟩
  intro X hX n hn
  unfold fewSet at hn
  obtain ⟨hrange, heven, hfew⟩ := mem_filter.mp hn
  obtain ⟨hXn, hn₂⟩ := mem_Icc.mp hrange
  have hX₈ : 8 ≤ X := by omega
  have hX₃ : 3 ≤ X := by omega
  have hn₀ : 0 < n := by omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hprime := (lt_div_iff₀ (show 0 < 4 * Real.log (n : ℝ) ^ 2 by positivity)).mp hfew
  have hsmall := ha X (show Xa ≤ X by omega)
  rw [abs_of_pos (mul_pos (by norm_num) hK)] at hsmall
  let U := (X : ℝ) ^ (5 / 6 : ℝ)
  have hU : 0 ≤ U := Real.rpow_nonneg hx.le _
  have hcancel : (X : ℝ) ^ (1 / 6 : ℝ) * U = X := by
    dsimp [U]
    rw [← Real.rpow_add hx]
    norm_num
  have hscaled := mul_le_mul_of_nonneg_right hsmall hU
  rw [hcancel] at hscaled
  exact signed_coefficient_of_few _ _ _ _ _ _ _ _ _ _ _
    hprime (htail X n hX₃ hn₀ hn₂ (by simpa using hb X (by omega))) (hcount n hn₀)
    (mul_le_mul_of_nonneg_left (hsing X n hX₈ hn₀ heven) (Nat.cast_nonneg n))
    (Nat.cast_le.mpr hXn) hscaled (abs_le.mp (herror X n hX₃ hn₀ hn₂)).1

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
noncomputable def mangoldtR (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n - 1), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)

set_option maxHeartbeats 2500000 in
def orderedPairs (n : ℕ) : ℕ := ((Icc 1 n).filter fun p => p.Prime ∧ (n - p).Prime).card

set_option maxHeartbeats 2500000 in
noncomputable def npL (m : ℕ) : ℝ :=
  if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0

set_option maxHeartbeats 2500000 in
theorem npL_nonneg (m : ℕ) : 0 ≤ npL m := by
  unfold npL
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

set_option maxHeartbeats 2500000 in
theorem npL_of_not_prime {m : ℕ} (h : ¬ m.Prime) : npL m = ArithmeticFunction.vonMangoldt m := by
  unfold npL
  rw [if_pos h]

set_option maxHeartbeats 2500000 in
theorem sum_npL_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Ioc 0 N, npL m ≤ 2 * Real.sqrt N * Real.log N := by
  have h1 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)
  have h2 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  rw [Finset.sum_filter, Nat.floor_natCast] at h2
  have h3 : ∑ m ∈ Ioc 0 N, npL m = Chebyshev.psi N - Chebyshev.theta N := by
    rw [h2]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold npL
    split_ifs <;> rfl
  rw [h3]
  exact h1

set_option maxHeartbeats 2500000 in
theorem pair_sum_le {N : ℕ} (hN : 1 ≤ N) (s : Finset ℕ) (φ : ℕ → ℕ)
    (hs : ∀ m ∈ s, 0 < m ∧ m ≤ N) (hφ : ∀ m ∈ s, 0 < φ m ∧ φ m ≤ N)
    (hinj : Set.InjOn φ (s : Set ℕ)) (hnp : ∀ m ∈ s, ¬ (m.Prime ∧ (φ m).Prime)) :
    ∑ m ∈ s, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m) ≤
      4 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hΛle : ∀ m : ℕ, 0 < m → m ≤ N → ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
    fun m h0 hm => ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr h0) (Nat.cast_le.mpr hm))
  have hT := sum_npL_le hN
  have hA : ∑ m ∈ s, npL m ≤ ∑ m ∈ Ioc 0 N, npL m :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_Ioc.mpr (hs m hm))
      (fun m _ _ => npL_nonneg m)
  have hB : ∑ m ∈ s, npL (φ m) ≤ ∑ m ∈ Ioc 0 N, npL m := by
    rw [← Finset.sum_image (f := npL) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun m _ _ => npL_nonneg m)
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ioc.mpr (hφ m hm)
  have hterm : ∀ m ∈ s,
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m) ≤
        (npL m + npL (φ m)) * Real.log N := by
    intro m hm
    have h1 := hΛle m (hs m hm).1 (hs m hm).2
    have h2 := hΛle (φ m) (hφ m hm).1 (hφ m hm).2
    have n1 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have n2 : 0 ≤ ArithmeticFunction.vonMangoldt (φ m) :=
      ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : m.Prime
    · have hq : ¬ (φ m).Prime := fun hq => hnp m hm ⟨hp, hq⟩
      rw [npL_of_not_prime hq]
      have a1 := mul_le_mul_of_nonneg_right h1 n2
      have a2 := mul_nonneg (npL_nonneg m) hlogN
      nlinarith
    · rw [npL_of_not_prime hp]
      have a1 := mul_le_mul_of_nonneg_left h2 n1
      have a2 := mul_nonneg (npL_nonneg (φ m)) hlogN
      nlinarith
  calc ∑ m ∈ s, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m)
      ≤ ∑ m ∈ s, (npL m + npL (φ m)) * Real.log N := Finset.sum_le_sum hterm
    _ = (∑ m ∈ s, npL m + ∑ m ∈ s, npL (φ m)) * Real.log N := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ (2 * Real.sqrt N * Real.log N + 2 * Real.sqrt N * Real.log N) * Real.log N :=
        mul_le_mul_of_nonneg_right (add_le_add (hA.trans hT) (hB.trans hT)) hlogN
    _ = 4 * Real.sqrt N * (Real.log N) ^ 2 := by ring

set_option maxHeartbeats 2500000 in
theorem mangoldt_le_ordered {n : ℕ} (hn : 1 ≤ n) :
    mangoldtR n ≤ (orderedPairs n : ℝ) * Real.log n ^ 2 + 4 * Real.sqrt n * Real.log n ^ 2 := by
  let I := Icc 1 (n - 1)
  let both (j : ℕ) : Prop := j.Prime ∧ (n - j).Prime
  let weight (j : ℕ) : ℝ :=
    ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j)
  have hlog := Real.log_natCast_nonneg n
  have hΛ (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : ArithmeticFunction.vonMangoldt j ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hj) (Nat.cast_le.mpr hjn))
  have hsubset : I.filter both ⊆ (Icc 1 n).filter both := by
    apply filter_subset_filter
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨h₁, by omega⟩
  have hprime : ∑ j ∈ I.filter both, weight j ≤ (orderedPairs n : ℝ) * Real.log n ^ 2 := calc
    _ ≤ ∑ _j ∈ I.filter both, Real.log n ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      rw [pow_two]
      exact mul_le_mul (hΛ j (by omega) (by omega)) (hΛ (n - j) (by omega) (by omega))
        ArithmeticFunction.vonMangoldt_nonneg hlog
    _ = ((I.filter both).card : ℝ) * Real.log n ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsubset)) (sq_nonneg _)
  have hnonprime : ∑ j ∈ I.filter (fun j => ¬both j), weight j ≤ 4 * Real.sqrt n * Real.log n ^ 2 := by
    apply pair_sum_le hn (I.filter (fun j => ¬both j)) (fun j => n - j)
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      omega
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      omega
    · intro j hj k hk hjk
      have hj' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hj)).1).2
      have hk' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hk)).1).2
      change n - j = n - k at hjk
      omega
    · exact fun j hj => (mem_filter.mp hj).2
  calc
    mangoldtR n = (∑ j ∈ I.filter both, weight j) + ∑ j ∈ I.filter (fun j => ¬both j), weight j :=
      (sum_filter_add_sum_filter_not I both weight).symm
    _ ≤ _ := add_le_add hprime hnonprime

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy.Arithmetic

open Filter

set_option maxHeartbeats 2500000 in
def x (X : ℕ) : ℝ := X

set_option maxHeartbeats 2500000 in
def Y (X : ℕ) : ℕ := 2 * X

set_option maxHeartbeats 2500000 in
noncomputable def L (X : ℕ) : ℝ := 1 + Real.log (2 * x X)

set_option maxHeartbeats 2500000 in
def logBudget : Prop :=
  ∀ (C h : ℝ) (n : ℕ), 0 < h →
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → |C| * L X ^ n ≤ x X ^ h

set_option maxHeartbeats 2500000 in
theorem prove_logBudget : logBudget := by
  intro C h n hh
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) hh).const_mul_left
    (|C| * (3 : ℝ) ^ n)).bound (show (0 : ℝ) < 1 by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hsmall.natCast_atTop.and hlog.natCast_atTop)
  refine ⟨max 3 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hsmallX, hlogX⟩ := hX₀ X ((le_max_right _ _).trans hX)
  change 1 ≤ Real.log (x X) at hlogX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hlog0 : 0 ≤ Real.log (x X) := zero_le_one.trans hlogX
  have hL0 : 0 ≤ L X := by
    unfold L
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx1]))
  have hL : L X ≤ 3 * Real.log (x X) := by
    rw [L, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    linarith only [hlogX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  change ‖(|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ (n : ℝ)‖ ≤ 1 * ‖x X ^ h‖ at hsmallX
  rw [Real.rpow_natCast, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg C) (by positivity)) (pow_nonneg hlog0 n)),
    one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le h)] at hsmallX
  calc
    |C| * L X ^ n ≤ |C| * (3 * Real.log (x X)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL n) (abs_nonneg C)
    _ = (|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ x X ^ h := hsmallX

set_option maxHeartbeats 2500000 in
lemma cast_Y (X : ℕ) : (Y X : ℝ) = 2 * x X := by
  simp [Y, x]

set_option maxHeartbeats 2500000 in
lemma sqrt_Y_le (X : ℕ) : Real.sqrt (Y X : ℝ) ≤ 2 * Real.sqrt (x X) := by
  rw [cast_Y, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 2500000 in
lemma one_add_log_le_L {X t : ℕ} (ht : 0 < t) (htX : (t : ℝ) ≤ 2 * x X) :
    1 + Real.log t ≤ L X :=
  by exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr ht) htX) 1

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_Arithmetic_few_scaled_rpow_le {X : ℕ} {C lo hi : ℝ} (hx : 0 < x X) (hC : C ≤ x X ^ (hi - lo)) :
    C * x X ^ lo ≤ x X ^ hi := by
  calc
    _ ≤ x X ^ (hi - lo) * x X ^ lo := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_Arithmetic_few_prime_power_tail {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) (hnY : n ≤ Y X)
    (hbudget : 64 * L X ^ 2 ≤ x X ^ (1 / 2 : ℝ)) :
    4 * Real.sqrt n * Real.log n ^ 2 ≤ x X / 8 := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hroot : Real.sqrt n ≤ 2 * Real.sqrt (x X) :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hnY)).trans (sqrt_Y_le X)
  have hn₂ : (n : ℝ) ≤ 2 * x X := by rw [← cast_Y]; exact_mod_cast hnY
  have hlog : Real.log n ≤ L X := by
    have h := one_add_log_le_L hn hn₂
    linarith only [h]
  have hprod : (64 * L X ^ 2) * Real.sqrt (x X) ≤ x X := calc
    _ = (64 * L X ^ 2) * x X ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ ≤ x X ^ (1 : ℝ) := fewLocal_local_Arithmetic_few_scaled_rpow_le hx (by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact hbudget)
    _ = _ := Real.rpow_one _
  calc
    _ ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by gcongr
    _ ≤ _ := by nlinarith only [hprod]

set_option maxHeartbeats 2500000 in
theorem actual_signed_gap
    (sing coeff : ℕ → ℕ → ℝ)
    (hsing : ∀ X n : ℕ, 8 ≤ X → 0 < n → Even n → 1 ≤ sing X n)
    (herr : ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ 2 * X →
      |mangoldtR n - (n : ℝ) * sing X n - coeff X n| ≤
        K * (X : ℝ) ^ (5 / 6 : ℝ) * L X ^ 4) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ X ≥ B, ∀ n ∈ fewSet orderedPairs X, coeff X n ≤ -(X : ℝ) / 2 :=
  dyadic_signed_gap orderedPairs mangoldtR L sing coeff (fun _ hn => mangoldt_le_ordered hn)
    hsing (fun _ _ hX hn hnY hb => fewLocal_local_Arithmetic_few_prime_power_tail hX hn hnY hb) prove_logBudget herr

end Goldbach.FewEnergy.Arithmetic

end


section

namespace Goldbach.FewEnergy

set_option maxHeartbeats 2500000 in
noncomputable abbrev fewX := fewSet primePairs

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Finset GeneralTargets

open scoped Classical

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_FewGap_few_two_le_cutoff {X : ℕ} (hX : 8 ≤ X) : 2 ≤ Q₀ X := by
  have hroot : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply Nat.le_floor
  change (2 : ℝ) ≤ x X ^ (1 / 3 : ℝ)
  rw [← hroot]
  have h : (8 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  exact Real.rpow_le_rpow (by norm_num) h (by norm_num)

set_option maxHeartbeats 2500000 in
theorem few_signed_gap (H : DirichletLZerosOnLine) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      ∀ n ∈ fewX X, (addCount (f X) (f X) (Y X) n).re ≤ -x X / 2 := by
  refine Arithmetic.actual_signed_gap
    (fun X n => singularTrunc (Q₀ X) n)
    (fun X n => (addCount (f X) (f X) (Y X) n).re)
    ?_ (weighted_error H)
  intro X n hX hn heven
  exact singularTrunc_ge_one (fewLocal_local_FewGap_few_two_le_cutoff hX) heven hn

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewGrid

open Finset

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
def x (X : ℕ) : ℝ := X

set_option maxHeartbeats 2500000 in
def Y (X : ℕ) : ℕ := 2 * X

set_option maxHeartbeats 2500000 in
def m (A : Finset ℕ) : ℝ := A.card

set_option maxHeartbeats 2500000 in
def P (X : ℕ) : ℕ := 16 * X ^ 2 + 1

set_option maxHeartbeats 2500000 in
def Aℤ (A : Finset ℕ) : Finset ℤ := A.map ⟨Int.ofNat, Int.ofNat_injective⟩

set_option maxHeartbeats 2500000 in
def grid (modulus : ℕ) : Finset ℕ := range modulus

set_option maxHeartbeats 2500000 in
def gridPoint (modulus k : ℕ) : ℝ := (k : ℝ) / modulus

set_option maxHeartbeats 2500000 in
def α_k (X k : ℕ) : ℝ := gridPoint (P X) k

set_option maxHeartbeats 2500000 in
def gridMean (modulus : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) : ℝ :=
  (∑ k ∈ E, ‖Z (gridPoint modulus k)‖ ^ 2) / (modulus : ℝ)

set_option maxHeartbeats 2500000 in
noncomputable def gridFourier (A : Finset ℤ) (P k : ℕ) : ℂ :=
  ∑ x ∈ A, e ((x : ℝ) * k / P)

set_option maxHeartbeats 2500000 in
def wave (w : ℕ → ℕ → ℂ) (X : ℕ) : ℝ → ℂ := expSum (w X) (Y X)

set_option maxHeartbeats 2500000 in
def Spec (X : ℕ) (A : Finset ℕ) (τ : ℝ) : Finset ℕ :=
  (grid (P X)).filter fun k => τ * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖

set_option maxHeartbeats 2500000 in
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold e
  rw [h, Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 2500000 in
lemma twice_Y_lt_P (X : ℕ) : 2 * Y X < P X := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) X
  unfold Y P
  omega

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_Grid_P_pos (X : ℕ) : 0 < (P X : ℝ) :=
  Nat.cast_pos.mpr ((Nat.zero_le (2 * Y X)).trans_lt (twice_Y_lt_P X))

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_Grid_target_lt_grid {X n : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) (hn : n ∈ A) :
    n < P X := by
  have h := (hA n hn).2
  have hP := twice_Y_lt_P X
  unfold Y at hP
  omega

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_Grid_target_fourier_eq (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    gridFourier (Aℤ A) (P X) k = ∑ n ∈ A, e ((n : ℝ) * α_k X k) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk,
    α_k, gridPoint, mul_div_assoc]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * _) = _
  rw [Int.cast_natCast]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_Grid_target_fourier_le (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    ‖gridFourier (Aℤ A) (P X) k‖ ≤ m A := by
  rw [fewLocal_local_Grid_target_fourier_eq]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_e, m, nsmul_eq_mul])

set_option maxHeartbeats 2500000 in
lemma few_spec_test_mass {X : ℕ} {A : Finset ℕ} {τ : ℝ} (w : ℕ → ℕ → ℂ) (hτ : 0 ≤ τ)
    (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) (hx : 0 < x X) (hm : 0 < m A)
    (hgap : ∀ n ∈ A, (addCount (w X) (w X) (Y X) n).re ≤ -x X / 2) :
    x X / 2 ≤ gridMean (P X) (Spec X A τ) (wave w X) +
      τ * gridMean (P X) (grid (P X)) (wave w X) := by
  let energy (k : ℕ) := ‖wave w X (α_k X k)‖ ^ 2
  let test (k : ℕ) := energy k * ‖gridFourier (Aℤ A) (P X) k‖
  let Z (k : ℕ) := wave w X (α_k X k) ^ 2 * (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hZ : ∑ k ∈ grid (P X), Z k = (P X : ℂ) * ∑ n ∈ A, addCount (w X) (w X) (Y X) n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, wave w X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [Z, fewLocal_local_Grid_target_fourier_eq, map_sum, Fourier.conj_e, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), wave w X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) :=
        sum_comm
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun n hn =>
          Fourier.addCount_inversion (w X) (Y X) (P X) n (twice_Y_lt_P X) (fewLocal_local_Grid_target_lt_grid hA hn)
  have hCoeffs : (∑ n ∈ A, addCount (w X) (w X) (Y X) n).re ≤ m A * (-x X / 2) := by
    rw [Complex.re_sum]
    exact (sum_le_sum hgap).trans_eq (by simp [m, nsmul_eq_mul])
  have hLower : (P X : ℝ) * m A * (x X / 2) ≤ ∑ k ∈ grid (P X), test k := calc
    _ ≤ -(∑ k ∈ grid (P X), Z k).re := by
      rw [hZ, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left hCoeffs (fewLocal_local_Grid_P_pos X).le]
    _ = ∑ k ∈ grid (P X), -(Z k).re := by rw [Complex.re_sum, sum_neg_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      simpa only [test, energy, Z, norm_mul, norm_pow, Complex.norm_conj] using
        (neg_le_abs (Z k).re).trans (Complex.abs_re_le_norm (Z k))
  have hWeighted (E : Finset ℕ) (C : ℝ)
      (h : ∀ k ∈ E, ‖gridFourier (Aℤ A) (P X) k‖ ≤ C) :
      ∑ k ∈ E, test k ≤ C * ∑ k ∈ E, energy k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (h k hk) (sq_nonneg _)
  let outside := (grid (P X)).filter fun k => ¬τ * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  have hOutside : ∑ k ∈ outside, test k ≤ (τ * m A) * ∑ k ∈ grid (P X), energy k := by
    refine (hWeighted outside _ (fun k hk => (lt_of_not_ge (mem_filter.mp hk).2).le)).trans ?_
    apply mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    exact mul_nonneg hτ hm.le
  have hUpper : ∑ k ∈ grid (P X), test k ≤
      m A * (∑ k ∈ Spec X A τ, energy k) +
        τ * m A * (∑ k ∈ grid (P X), energy k) := calc
    _ = (∑ k ∈ Spec X A τ, test k) + ∑ k ∈ outside, test k :=
      (sum_filter_add_sum_filter_not (grid (P X))
        (fun k => τ * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖) test).symm
    _ ≤ _ := add_le_add (hWeighted _ _ fun k _ => fewLocal_local_Grid_target_fourier_le X A k) hOutside
  apply (mul_le_mul_iff_right₀ (mul_pos (fewLocal_local_Grid_P_pos X) hm)).mp
  calc
    _ = (P X : ℝ) * m A * (x X / 2) := by ring
    _ ≤ _ := hLower.trans hUpper
    _ = _ := by
      simp only [energy, α_k, gridMean]
      field_simp [(fewLocal_local_Grid_P_pos X).ne']

end

end Goldbach.FewGrid

end


section

namespace Goldbach.FewGrid

open Finset

open scoped Classical

variable {ι : Type*}

set_option maxHeartbeats 2500000 in
def energy (k : ℕ) (A : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card

set_option maxHeartbeats 2500000 in
def tuples (A : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => A

set_option maxHeartbeats 2500000 in
def tupleSum {k : ℕ} (t : Fin k → ℕ) : ℤ := ∑ i, (t i : ℤ)

set_option maxHeartbeats 2500000 in
noncomputable def gridFourierMap (S : Finset ι) (σ : ι → ℤ) (P k : ℕ) : ℂ :=
  ∑ i ∈ S, e ((σ i : ℝ) * k / P)

set_option maxHeartbeats 2500000 in
def diffCountMap (S : Finset ι) (σ : ι → ℤ) (h : ℤ) : ℕ :=
  ((S ×ˢ S).filter (fun q => σ q.1 - σ q.2 = h)).card

set_option maxHeartbeats 2500000 in
lemma e_zero : e 0 = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨0, by simp⟩

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_GridMoment_grid_correlation_map (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (h : ℤ) (hsize : D + |h| < (P : ℤ)) :
    ∑ k ∈ range P, ((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) * e (-((h : ℝ) * k / P)) =
      (P : ℂ) * (diffCountMap S σ h : ℂ) := by
  by_cases hP : 0 < P
  · have horth := Fourier.kernel_sum P hP S S (fun _ => 1) (fun _ => 1)
      (fun x k => e ((σ x : ℝ) * k / P))
      (fun y k => (starRingEnd ℂ) (e ((σ y : ℝ) * k / P)))
      (fun k => e (-((h : ℝ) * k / P))) (fun x y => σ x - σ y - h) (by
        intro x y k
        rw [Fourier.conj_e, ← Fourier.e_add, ← Fourier.e_add]
        congr 1
        push_cast
        ring)
    calc
      _ = ∑ k ∈ range P, (∑ x ∈ S, e ((σ x : ℝ) * k / P)) *
          (∑ y ∈ S, (starRingEnd ℂ) (e ((σ y : ℝ) * k / P))) * e (-((h : ℝ) * k / P)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← map_sum, Complex.ofReal_pow, ← Complex.mul_conj', gridFourierMap]
      _ = ∑ x ∈ S, ∑ y ∈ S, if (P : ℤ) ∣ σ x - σ y - h then (P : ℂ) else 0 := by
        simpa only [one_mul] using horth
      _ = ∑ q ∈ S ×ˢ S, if σ q.1 - σ q.2 = h then (P : ℂ) else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have hx' := mem_Icc.mp (hS x hx)
        have hy' := mem_Icc.mp (hS y hy)
        have hwrap : (P : ℤ) ∣ σ x - σ y - h ↔ σ x - σ y = h := by
          constructor
          · intro hdvd
            have hz : σ x - σ y - h = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              have hh₁ := le_abs_self h
              have hh₂ := neg_le_abs h
              omega
            omega
          · intro hh
            rw [hh, sub_self]
            exact dvd_zero _
        simp only [hwrap]
      _ = _ := by
        rw [← sum_filter]
        simp [diffCountMap, nsmul_eq_mul, mul_comm]
  · have hzero : P = 0 := by omega
    simp [hzero]

set_option maxHeartbeats 2500000 in
theorem gridFourierMap_parseval (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hD : D < (P : ℤ)) :
    ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 = (P : ℝ) * (diffCountMap S σ 0 : ℝ) := by
  have h := fewLocal_local_GridMoment_grid_correlation_map S σ D P hS 0 (by simpa using hD)
  simp only [Int.cast_zero, zero_mul, zero_div, neg_zero, e_zero, mul_one] at h
  have h' : ((∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) =
      (((P : ℝ) * (diffCountMap S σ 0 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact h
  exact Complex.ofReal_injective h'

set_option maxHeartbeats 2500000 in
lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

set_option maxHeartbeats 2500000 in
lemma gridFourier_eq_sum (A : Finset ℕ) (P j : ℕ) :
    gridFourier (Aℤ A) P j = ∑ n ∈ A, e ((n : ℝ) * j / P) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * j / P) = _
  rw [Int.cast_natCast]

set_option maxHeartbeats 2500000 in
theorem gridFourierMap_tuples (A : Finset ℕ) (k P j : ℕ) :
    gridFourierMap (tuples A k) tupleSum P j = gridFourier (Aℤ A) P j ^ k := by
  rw [gridFourier_eq_sum, gridFourierMap, tuples]
  calc
    _ = ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i, e ((t i : ℝ) * j / P) := by
      refine sum_congr rfl fun t _ => ?_
      rw [← e_sum]
      congr 1
      simp only [tupleSum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
    _ = ∏ _i : Fin k, ∑ n ∈ A, e ((n : ℝ) * j / P) :=
      Finset.sum_prod_piFinset A (fun _ n => e ((n : ℝ) * j / P))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

set_option maxHeartbeats 2500000 in
theorem diffCountMap_tuples_zero (A : Finset ℕ) (k : ℕ) :
    diffCountMap (tuples A k) tupleSum 0 = energy k A := by
  unfold diffCountMap energy tuples
  congr 1
  refine filter_congr fun q _ => ?_
  rw [sub_eq_zero]
  unfold tupleSum
  rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj]

set_option maxHeartbeats 2500000 in
lemma card_tuples (A : Finset ℕ) (k : ℕ) : (tuples A k).card = A.card ^ k :=
  Fintype.card_piFinset_const A k

set_option maxHeartbeats 2500000 in
lemma tupleSum_bounds {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : Fin k → ℕ} (ht : t ∈ tuples A k) :
    (k : ℤ) * X ≤ tupleSum t ∧ tupleSum t ≤ (k : ℤ) * (2 * X) := by
  have hmem : ∀ i, t i ∈ A := Fintype.mem_piFinset.mp ht
  constructor
  · calc
      (k : ℤ) * X = ∑ _i : Fin k, (X : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast (hA _ (hmem i)).1
  · calc
      tupleSum t ≤ ∑ _i : Fin k, ((2 * X : ℕ) : ℤ) :=
        sum_le_sum fun i _ => by exact_mod_cast (hA _ (hmem i)).2
      _ = _ := by simp

set_option maxHeartbeats 2500000 in
lemma tupleSum_mem {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : Fin k → ℕ} (ht : t ∈ tuples A k) :
    tupleSum t ∈ Icc (0 : ℤ) ((k * (2 * X) : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := tupleSum_bounds hA ht
  have h0 : (0 : ℤ) ≤ (k : ℤ) * X := by positivity
  refine mem_Icc.mpr ⟨h0.trans h1, ?_⟩
  push_cast
  exact h2

set_option maxHeartbeats 2500000 in
lemma tuple_support_lt_P {X k : ℕ} (hkX : k ≤ X) : ((k * (2 * X) : ℕ) : ℤ) < (P X : ℤ) := by
  have h1 : k * (2 * X) ≤ X * (2 * X) := Nat.mul_le_mul_right _ hkX
  have h2 : X * (2 * X) ≤ 16 * X ^ 2 := by nlinarith
  have h3 : k * (2 * X) < P X := by
    change k * (2 * X) < 16 * X ^ 2 + 1
    exact lt_of_le_of_lt (h1.trans h2) (Nat.lt_succ_self _)
  exact_mod_cast h3

set_option maxHeartbeats 2500000 in
theorem moment_parseval {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    (hkX : k ≤ X) :
    ∑ j ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) = (P X : ℝ) * energy k A := by
  have h := gridFourierMap_parseval (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) (P X)
    (fun t ht => tupleSum_mem hA ht) (tuple_support_lt_P hkX)
  rw [diffCountMap_tuples_zero] at h
  rw [← h, grid]
  refine sum_congr rfl fun j _ => ?_
  rw [gridFourierMap_tuples, norm_pow, ← pow_mul, mul_comm k 2]

set_option maxHeartbeats 2500000 in
theorem threshold_count {X k : ℕ} {A : Finset ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) (hk : k ≤ X) :
    ((Spec X A τ).card : ℝ) * (τ * m A) ^ (2 * k) ≤ (P X : ℝ) * energy k A := by
  calc
    _ = ∑ _j ∈ Spec X A τ, (τ * m A) ^ (2 * k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Spec X A τ, ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) :=
      sum_le_sum fun j hj => pow_le_pow_left₀ (mul_nonneg hτ (Nat.cast_nonneg _)) (mem_filter.mp hj).2 _
    _ ≤ ∑ j ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := moment_parseval hA hk

end Goldbach.FewGrid

end


section

namespace Goldbach.FewEnergy

set_option maxHeartbeats 2500000 in
def FewTargets (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Prop :=
  A ⊆ fewX X ∧ A.Nonempty ∧ x X ^ a p * (Goldbach.energy k A : ℝ) ≤ m A ^ (2 * k)

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Finset

set_option maxHeartbeats 2500000 in
theorem few_spec_test_mass {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : A ⊆ fewX X) (hx : 0 < x X) (hm : 0 < m A)
    (hgap : ∀ n ∈ A, (addCount (f X) (f X) (Y X) n).re ≤ -x X / 2) :
    x X / 2 ≤ gridMean (P X) (Spec X A p) (F X) +
      η X p * gridMean (P X) (grid (P X)) (F X) :=
  FewGrid.few_spec_test_mass f (Real.rpow_nonneg hx.le _)
    (fun _ hn => fewSet_support (hA hn)) hx hm hgap

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

set_option maxHeartbeats 2500000 in
lemma gridFourier_eq_sum (A : Finset ℕ) (P j : ℕ) :
    gridFourier (Aℤ A) P j = ∑ n ∈ A, e ((n : ℝ) * j / P) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * j / P) = _
  rw [Int.cast_natCast]

set_option maxHeartbeats 2500000 in
theorem gridFourierMap_tuples (A : Finset ℕ) (k P j : ℕ) :
    gridFourierMap (tuples A k) tupleSum P j = gridFourier (Aℤ A) P j ^ k := by
  rw [gridFourier_eq_sum, gridFourierMap, tuples]
  calc
    _ = ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i, e ((t i : ℝ) * j / P) := by
      refine sum_congr rfl fun t _ => ?_
      rw [← e_sum]
      congr 1
      simp only [tupleSum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
    _ = ∏ _i : Fin k, ∑ n ∈ A, e ((n : ℝ) * j / P) :=
      Finset.sum_prod_piFinset A (fun _ n => e ((n : ℝ) * j / P))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

set_option maxHeartbeats 2500000 in
theorem diffCountMap_tuples_zero (A : Finset ℕ) (k : ℕ) :
    diffCountMap (tuples A k) tupleSum 0 = energy k A := by
  unfold diffCountMap energy tuples
  congr 1
  refine filter_congr fun q _ => ?_
  rw [sub_eq_zero]
  unfold tupleSum
  rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj]

set_option maxHeartbeats 2500000 in
lemma card_tuples (A : Finset ℕ) (k : ℕ) : (tuples A k).card = A.card ^ k :=
  Fintype.card_piFinset_const A k

set_option maxHeartbeats 2500000 in
lemma tupleSum_bounds {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : Fin k → ℕ} (ht : t ∈ tuples A k) :
    (k : ℤ) * X ≤ tupleSum t ∧ tupleSum t ≤ (k : ℤ) * (2 * X) := by
  have hmem : ∀ i, t i ∈ A := Fintype.mem_piFinset.mp ht
  constructor
  · calc
      (k : ℤ) * X = ∑ _i : Fin k, (X : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast (hA _ (hmem i)).1
  · calc
      tupleSum t ≤ ∑ _i : Fin k, ((2 * X : ℕ) : ℤ) :=
        sum_le_sum fun i _ => by exact_mod_cast (hA _ (hmem i)).2
      _ = _ := by simp

set_option maxHeartbeats 2500000 in
lemma tupleSum_mem {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : Fin k → ℕ} (ht : t ∈ tuples A k) :
    tupleSum t ∈ Icc (0 : ℤ) ((k * (2 * X) : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := tupleSum_bounds hA ht
  have h0 : (0 : ℤ) ≤ (k : ℤ) * X := by positivity
  refine mem_Icc.mpr ⟨h0.trans h1, ?_⟩
  push_cast
  exact h2

set_option maxHeartbeats 2500000 in
lemma support_of_few {X : ℕ} {A : Finset ℕ} (hA : A ⊆ fewX X) :
    ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X :=
  fun _ hn => fewSet_support (hA hn)

set_option maxHeartbeats 2500000 in
lemma tuple_support_lt_P {X k : ℕ} (hkX : k ≤ X) : ((k * (2 * X) : ℕ) : ℤ) < (P X : ℤ) := by
  have h1 : k * (2 * X) ≤ X * (2 * X) := Nat.mul_le_mul_right _ hkX
  have h2 : X * (2 * X) ≤ 16 * X ^ 2 := by nlinarith
  have h3 : k * (2 * X) < P X := by
    change k * (2 * X) < 16 * X ^ 2 + 1
    exact lt_of_le_of_lt (h1.trans h2) (Nat.lt_succ_self _)
  exact_mod_cast h3

set_option maxHeartbeats 2500000 in
theorem moment_parseval {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    (hkX : k ≤ X) :
    ∑ j ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) = (P X : ℝ) * energy k A := by
  exact FewGrid.moment_parseval hA hkX

set_option maxHeartbeats 2500000 in
theorem specK_card_mul_le {X : ℕ} {A : Finset ℕ} (p : PSExponents) (k : ℕ) (hX : 1 ≤ X)
    (hkX : k ≤ X) (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) :
    ((SpecK X A p k).card : ℝ) * m A ^ (2 * k) ≤
      (P X : ℝ) * x X ^ (2 * ξ p) * energy k A := by
  have hx : 1 ≤ x X := FewPortElementary.one_le_x hX
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  have hη := eta_pow_lower hx p k
  have hη0 : 0 < η X (specExp p k) := Real.rpow_pos_of_pos hx0 _
  have hsum : ((SpecK X A p k).card : ℝ) * (η X (specExp p k) * m A) ^ (2 * k) ≤
      (P X : ℝ) * energy k A := by
    exact FewGrid.threshold_count hη0.le hA hkX
  have hlow : x X ^ (-(2 * ξ p)) * m A ^ (2 * k) ≤ (η X (specExp p k) * m A) ^ (2 * k) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hη (pow_nonneg (Nat.cast_nonneg _) _)
  have h3 : ((SpecK X A p k).card : ℝ) * (x X ^ (-(2 * ξ p)) * m A ^ (2 * k)) ≤
      (P X : ℝ) * energy k A :=
    (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)).trans hsum
  have hxx : x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p)) = 1 := by
    rw [← Real.rpow_add hx0]
    simp
  calc
    _ = (x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p))) * (((SpecK X A p k).card : ℝ) * m A ^ (2 * k)) := by
      rw [hxx, one_mul]
    _ = x X ^ (2 * ξ p) * (((SpecK X A p k).card : ℝ) * (x X ^ (-(2 * ξ p)) * m A ^ (2 * k))) := by
      ring
    _ ≤ x X ^ (2 * ξ p) * ((P X : ℝ) * energy k A) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx0.le _)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
lemma m_pos_of_targets {X : ℕ} {A : Finset ℕ} {p : PSExponents} {k : ℕ}
    (hA : FewTargets X A p k) : 0 < m A := by
  unfold m
  exact_mod_cast card_pos.mpr hA.2.1

set_option maxHeartbeats 2500000 in
theorem specK_card_le {X : ℕ} {A : Finset ℕ} {p : PSExponents} {k : ℕ} (hX : 1 ≤ X)
    (hkX : k ≤ X) (hA : FewTargets X A p k) :
    ((SpecK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) := by
  have hx : 1 ≤ x X := FewPortElementary.one_le_x hX
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hm := m_pos_of_targets hA
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hxa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx0 _
  have h := specK_card_mul_le p k hX hkX (support_of_few hA.1)
  have hE : (energy k A : ℝ) ≤ m A ^ (2 * k) / x X ^ a p := by
    rw [le_div_iff₀ hxa]
    linarith [hA.2.2]
  have h2 : ((SpecK X A p k).card : ℝ) * m A ^ (2 * k) ≤
      ((P X : ℝ) * (x X ^ (2 * ξ p) / x X ^ a p)) * m A ^ (2 * k) := by
    calc
      _ ≤ (P X : ℝ) * x X ^ (2 * ξ p) * energy k A := h
      _ ≤ (P X : ℝ) * x X ^ (2 * ξ p) * (m A ^ (2 * k) / x X ^ a p) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 hmk
  rw [div_le_iff₀ hP, Real.rpow_sub hx0]
  linarith [h3]

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset PowerSavingShell

open scoped Classical

set_option maxHeartbeats 2500000 in
lemma shellK_subset_specK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    ℋK X A p k ⊆ SpecK X A p k := filter_subset _ _

set_option maxHeartbeats 2500000 in
lemma specK_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    SpecK X A p k ⊆ grid (P X) := filter_subset _ _

set_option maxHeartbeats 2500000 in
lemma shellK_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    ℋK X A p k ⊆ grid (P X) :=
  (shellK_subset_specK X A p k).trans (specK_subset_grid X A p k)

set_option maxHeartbeats 2500000 in
lemma highShellK_subset_shellK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    highShellK X A p k ⊆ ℋK X A p k := filter_subset _ _

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKShell_low_arc_power_k {X : ℕ} {p : PSExponents} (hx : 0 < x X) :
    x X ^ (2 * ξ p - a p) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) =
      x X ^ (1 - (p.s - 4 * ξ p)) := by
  calc
    _ = x X ^ (2 * ξ p - a p) *
        (x X ^ (ξ p * ((2 : ℕ) : ℝ)) * (x X ^ (1 : ℝ) * x X ^ (a p - p.s))) := by
      rw [Real.rpow_mul_natCast hx.le, Real.rpow_one, B₀]
    _ = x X ^ (2 * ξ p - a p + (ξ p * ((2 : ℕ) : ℝ) + (1 + (a p - p.s)))) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
    _ = _ := by
      congr 1
      push_cast
      ring

set_option maxHeartbeats 2500000 in
theorem shell_mass_k (H : DirichletLZerosOnLine) (p : PSExponents) (k : ℕ) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, FewTargets X A p k →
      ShellBoundsK X A p k ∧ x X / 4 ≤ gridMean (P X) (ℋK X A p k) (F X) := by
  obtain ⟨Xg, hXg, hGapAt⟩ := few_signed_gap H
  obtain ⟨Xa, _, hArcAt⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of H p
  obtain ⟨Xn, _, hNormAt⟩ := ps_grid_norm_of ps_log_budget_of ps_model_weights_of (specExp p k)
  have hξ : 0 < ξ (specExp p k) / 2 := div_pos (xi_pos _) (by norm_num)
  have hs : 0 < p.s - 4 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨Xo, _, hOutsideAt⟩ := ps_log_budget_of 8 (ξ (specExp p k) / 2) 0 hξ
  obtain ⟨Xt, _, hLowAt⟩ := ps_log_budget_of 8 (p.s - 4 * ξ p) 0 hs
  let X₁ := max Xg (max Xa (max Xn (max Xo (max Xt k))))
  refine ⟨X₁, hXg.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [X₁, max_le_iff] at hX
  obtain ⟨hXg', hXa', hXn', hXo', hXt', hkX⟩ := hX
  have hX3 : 3 ≤ X := hXg.trans hXg'
  have hx := one_le_x (show 1 ≤ X by omega)
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hη : 0 < η X (specExp p k) := Real.rpow_pos_of_pos hxpos _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hxpos _
  have hm := m_pos_of_targets hA
  have hCount := specK_card_le (show 1 ≤ X by omega) hkX hA
  have hTest : x X / 2 ≤ gridMean (P X) (SpecK X A p k) (F X) +
      η X (specExp p k) * gridMean (P X) (grid (P X)) (F X) :=
    few_spec_test_mass (p := specExp p k) hA.1 hxpos hm (fun n hn => hGapAt X hXg' n (hA.1 hn))
  have hEightOut : 8 ≤ x X ^ (ξ (specExp p k) / 2) := by simpa using hOutsideAt X hXo'
  have hEightLow : 8 ≤ x X ^ (p.s - 4 * ξ p) := by simpa using hLowAt X hXt'
  have hOutside : η X (specExp p k) * gridMean (P X) (grid (P X)) (F X) ≤ x X / 8 := by
    calc
      _ ≤ η X (specExp p k) * x X ^ (1 + ξ (specExp p k) / 2) :=
        mul_le_mul_of_nonneg_left (hNormAt X hXn') hη.le
      _ = x X / x X ^ (ξ (specExp p k) / 2) := by
        rw [η, ← Real.rpow_add hxpos,
          show -ξ (specExp p k) + (1 + ξ (specExp p k) / 2) = 1 - ξ (specExp p k) / 2 by ring,
          Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left hxpos.le (by norm_num) hEightOut
  have hChosen (j : ℕ) := hArcAt X hXa' (α_k X j) _ ((chosenArc X j).property hX3)
  let low := (SpecK X A p k).filter fun j => ¬B₀ X p ≤ B_k X j
  let C := (x X ^ ξ p) ^ 2 * (x X * B₀ X p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLowPoint : ∀ j ∈ low, ‖F X (α_k X j)‖ ^ 2 ≤ C := by
    intro j hj
    have hjB : B_k X j ≤ B₀ X p := (lt_of_not_ge (mem_filter.mp hj).2).le
    have hscale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hjB hxpos.le)
    have hpoint := ((hChosen j).2.2.1).trans (mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg hxpos.le _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x X * B₀ X p)] at hsq
    exact hsq
  have hLowCard : (low.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (Nat.cast_nonneg (P X))).trans hCount
  have hLow : gridMean (P X) low (F X) ≤ x X / 8 := by
    unfold gridMean
    calc
      _ ≤ (∑ j ∈ low, C) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hLowPoint) (Nat.cast_nonneg _)
      _ = (low.card : ℝ) / P X * C := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
      _ ≤ x X ^ (2 * ξ p - a p) * C := mul_le_mul_of_nonneg_right hLowCard hC
      _ = x X ^ (1 - (p.s - 4 * ξ p)) := fewLocal_local_EnergyKShell_low_arc_power_k hxpos
      _ ≤ _ := by
        rw [Real.rpow_sub hxpos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hxpos.le (by norm_num) hEightLow
  have hSplit : gridMean (P X) (ℋK X A p k) (F X) + gridMean (P X) low (F X) =
      gridMean (P X) (SpecK X A p k) (F X) :=
    gridMean_filter_add (P X) (SpecK X A p k) (F X) (fun j => B₀ X p ≤ B_k X j)
  refine ⟨⟨hCount, ?_⟩, by linarith only [hTest, hOutside, hLow, hSplit]⟩
  intro j hj
  have hjB : B₀ X p ≤ B_k X j := (mem_filter.mp hj).2
  have hquot : x X / B_k X j ≤ x X ^ (1 - a p + p.s) := by
    calc
      _ ≤ x X / B₀ X p := div_le_div_of_nonneg_left hxpos.le hB₀ hjB
      _ = _ := by
        rw [B₀, show 1 - a p + p.s = 1 - (a p - p.s) by ring,
          Real.rpow_sub hxpos 1 (a p - p.s), Real.rpow_one]
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1 - a p + p.s) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a c
    linarith only [p.c_pos, p.s_pos]
  calc
    _ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B_k X j) := (hChosen j).2.2.2.2
    _ ≤ x X ^ ξ p * x X ^ (1 - a p + p.s) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hquot) (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos, add_comm]

set_option maxHeartbeats 2500000 in
lemma discarded_mean_k {X : ℕ} {E : Finset ℕ} {p : PSExponents} {Z : ℝ → ℂ}
    (hx : 0 < x X) (hc : (E.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p)) (ell : ℝ)
    (hZ : ∀ j ∈ E, ‖Z (α_k X j)‖ ≤ 2 * x X ^ ell * V X p) :
    gridMean (P X) E Z ≤ 4 * x X ^ (1 - (2 * p.s - 2 * ξ p - 2 * ell)) := by
  calc
    _ ≤ (E.card : ℝ) / P X * (2 * x X ^ ell * V X p) ^ 2 :=
      GeneralTargets.gridMean_le_card_mul
        (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hZ j hj) 2)
    _ ≤ x X ^ (2 * ξ p - a p) * (2 * x X ^ ell * V X p) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 4 * ((x X ^ (2 * ξ p - a p) * x X ^ (ell * (2 : ℕ))) *
        x X ^ (dStar p * (2 : ℕ))) := by
      rw [Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le, V]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      unfold dStar w
      congr 2
      push_cast
      ring

set_option maxHeartbeats 2500000 in
theorem high_shell_k (p : PSExponents) (k : ℕ) : ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, ShellBoundsK X A p k → x X / 4 ≤ gridMean (P X) (ℋK X A p k) (F X) →
      x X / 8 ≤ gridMean (P X) (highShellK X A p k) (F X) ∧
      ∀ j ∈ highShellK X A p k, ∀ d : ℕ, 1 ≤ d → d ≤ X →
        V X p ≤ ‖stepError X d (α_k X j)‖ := by
  obtain ⟨Xu, hXu, hunit⟩ := ps_unit_on_shell_of p
  have hmargin₁ : 0 < 2 * p.s - 2 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  let exponent := 1 - a p + p.s + 2 * ξ p
  have hmargin₂ : 0 < dStar p - exponent := by
    have hm := p.margin
    unfold rangeGap at hm
    dsimp [exponent, dStar, w, a, c, ξ, s]
    linarith only [hm, p.s_pos]
  obtain ⟨Xl, _, hlow⟩ := ps_log_budget_of 32 _ 0 hmargin₁
  obtain ⟨Xg, _, hgap⟩ := ps_log_budget_of 2 _ 0 hmargin₂
  refine ⟨max Xu (max Xl Xg), hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hShell hmass
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  have hlowMass : gridMean (P X)
      ((ℋK X A p k).filter fun j => ¬2 * V X p ≤ ‖F X (α_k X j)‖) (F X) ≤ x X / 8 := by
    have hc : ((((ℋK X A p k).filter fun j => ¬2 * V X p ≤ ‖F X (α_k X j)‖).card : ℕ) : ℝ) /
        P X ≤ x X ^ (2 * ξ p - a p) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        ((filter_subset _ _).trans (shellK_subset_specK X A p k)))) (Nat.cast_nonneg _)).trans
        hShell.1
    refine (discarded_mean_k (Z := F X) hx hc 0 ?_).trans ?_
    · intro j hj
      rw [Real.rpow_zero, mul_one]
      exact (lt_of_not_ge (mem_filter.mp hj).2).le
    · have h32 : 32 ≤ x X ^ (2 * p.s - 2 * ξ p) := by simpa using hlow X (by omega)
      have hexp : (1 - (2 * p.s - 2 * ξ p - 2 * 0) : ℝ) = 1 - (2 * p.s - 2 * ξ p) := by ring
      rw [hexp, Real.rpow_sub hx, Real.rpow_one]
      have hd : x X / x X ^ (2 * p.s - 2 * ξ p) ≤ x X / 32 :=
        div_le_div_of_nonneg_left hx.le (by norm_num) h32
      linarith
  have hsplit := gridMean_filter_add (P X) (ℋK X A p k) (F X)
    (fun j => 2 * V X p ≤ ‖F X (α_k X j)‖)
  change gridMean (P X) (highShellK X A p k) (F X) + _ = _ at hsplit
  refine ⟨by linarith only [hmass, hlowMass, hsplit], ?_⟩
  intro j hj d hd hdX
  have hjs := highShellK_subset_shellK X A p k hj
  have hjgrid : j < P X := mem_range.mp (shellK_subset_grid X A p k hjs)
  have hunitAt : ‖expSum (unitDensity d) (Y X) (α_k X j)‖ ≤ x X ^ exponent :=
    hunit X (by omega) j d hjgrid (mem_filter.mp hjs).2 hd hdX
  have hmodelAt : ‖Sg X (α_k X j)‖ ≤ x X ^ exponent := (hShell.2 j hjs).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp [exponent]; linarith only [xi_pos p]))
  have htwo : 2 * x X ^ exponent ≤ V X p := calc
    _ ≤ x X ^ (dStar p - exponent) * x X ^ exponent :=
      mul_le_mul_of_nonneg_right (by simpa using hgap X (by omega)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, V]
  have hF : F X (α_k X j) =
      stepError X d (α_k X j) + expSum (unitDensity d) (Y X) (α_k X j) - Sg X (α_k X j) := by
    rw [Boxes.centered_eq]
    unfold stepError
    ring
  have hnorm : ‖F X (α_k X j)‖ ≤ ‖stepError X d (α_k X j)‖ + V X p := calc
    _ ≤ ‖stepError X d (α_k X j)‖ + ‖expSum (unitDensity d) (Y X) (α_k X j)‖ +
        ‖Sg X (α_k X j)‖ := by
      rw [hF]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hunitAt, hmodelAt, htwo]
  have hlarge := (mem_filter.mp hj).2
  linarith only [hlarge, hnorm]

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset Boxes

open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_EnergyKBoxes_concatenate {ι : Type*} (R : Finset ι) (ok : Piece → Prop) (Z : ι → ℝ → ℂ)
    (rect : ∀ B : R, ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, ok (T i)) ∧ ∀ α, Z B α = ∑ i, (T i).val α) :
    ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 * R.card ∧ (∀ i, ok (T i)) ∧
      ∀ α, (∑ i, (T i).val α) = ∑ B ∈ R, Z B α := by
  choose size family hsize had hval using rect
  let Index := Σ B : R, Fin (size B)
  let en := (Fintype.equivFin Index).symm
  let T := fun i : Fin (Fintype.card Index) => family (en i).1 (en i).2
  refine ⟨_, T, ?_, fun i => had (en i).1 (en i).2, ?_⟩
  · calc
      Fintype.card Index = ∑ B : R, size B := by simp [Index]
      _ ≤ ∑ _B : R, 64 := sum_le_sum fun B _ => hsize B
      _ = 64 * R.card := by simp [Nat.mul_comm]
  · intro α
    calc
      _ = ∑ j : Index, (family j.1 j.2).val α := Fintype.sum_equiv en _ _ fun _ => rfl
      _ = ∑ B : R, ∑ j, (family B j).val α :=
        Fintype.sum_sigma' (fun (B : R) (j : Fin (size B)) => (family B j).val α)
      _ = ∑ B : R, Z B α := sum_congr rfl fun B _ => (hval B α).symm
      _ = _ := (sum_subtype R (fun _ => Iff.rfl) (fun B => Z B α)).symm

set_option maxHeartbeats 2500000 in
theorem box_package_k (p : PSExponents) : ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ Sh : Finset ℕ, Sh ⊆ grid (P X) → (∀ j ∈ Sh, B₀ X p ≤ B_k X j) →
      ((Sh.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p)) →
      (∀ j ∈ Sh, ‖Sg X (α_k X j)‖ ≤ x X ^ (1 - a p + p.s + ξ p)) →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X (refA X p) (T i) p) ∧
        gridMean (P X) Sh (residual X T) ≤ x X / 256 := by
  obtain ⟨Xr, hr3, hr⟩ := GeneralTargets.box_rectangles ps_log_budget_of ps_divisor_budget_of
    ps_interval_geom_of p
  obtain ⟨Xd, _, hd⟩ := ps_box_discard_of ps_log_budget_of ps_divisor_budget_of
    ps_interval_geom_of p
  obtain ⟨Xc, _, hcount⟩ := ps_log_budget_of 65536 (ξ p) 8 (Boxes.xi_pos p)
  obtain ⟨Xz, _, hmob⟩ := ps_log_budget_of 2 (b p - 1/4) 0
    (by unfold b; linarith [p.c_pos, p.s_pos])
  have hmargin : 0 < 2 * p.s - 2 * ξ p - 2 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨Xa, _, habs⟩ := ps_log_budget_of 1024 _ 0 hmargin
  refine ⟨max (max Xr Xd) (max Xc (max Xz Xa)), by omega, ?_⟩
  intro X hX Sh hSh hArc hc hModel
  have hX3 : 3 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  obtain ⟨hHB, hcard⟩ := ps_hb_boxes_of X hX3
  have hscale := Boxes.count_budget p hX3 hcard (by simpa using hcount X (by omega))
  have hz := Boxes.z_bound p hx0 (by simpa using hmob X (by omega))
  let R := (boxes X).filter fun B => x X ^ u p < (B.U : ℝ) ∧ ∀ i, (B.D i : ℝ) ≤ x X ^ b p
  have hsub : R ⊆ boxes X := filter_subset _ _
  have hbox (B : Box X) (hB : B ∈ boxes X) : B.U ≤ Y X := (mem_filter.mp hB).2
  have rect (B : R) : ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, Admissible X (refA X p) (T i) p) ∧ ∀ α : ℝ, B.val.val α = ∑ i, (T i).val α := by
    obtain ⟨hB, hU, hD⟩ := mem_filter.mp B.property
    exact hr X (by omega) (refA X p) B (refA_card_lower X p) hU (hbox _ hB) hD
  obtain ⟨l, T, hlen, had, hsum⟩ :=
    fewLocal_local_EnergyKBoxes_concatenate R (fun t => Admissible X (refA X p) t p) Box.val rect
  have htotal := hlen.trans (Nat.mul_le_mul_left 64 (card_le_card hsub))
  refine ⟨l, T, (by exact_mod_cast htotal : (l : ℝ) ≤ 64 * ((boxes X).card : ℝ)).trans hscale,
    had, ?_⟩
  have hres (α : ℝ) : residual X T α = (∑ B ∈ boxes X \ R, B.val α) - Sg X α := by
    rw [residual, Boxes.centered_eq, hHB, hsum, ← sum_sdiff hsub]
    abel
  refine (discarded_mean_k (Z := residual X T) hx0 hc (ξ p) ?_).trans ?_
  · intro j hj
    have hjg : j < P X := mem_range.mp (hSh hj)
    have hjB := hArc j hj
    have hV := Real.rpow_nonneg hx0.le (dStar p)
    change 0 ≤ V X p at hV
    have discarded (B : Box X) (hB : B ∈ boxes X \ R) : ‖B.val (α_k X j)‖ ≤ V X p := by
      obtain ⟨hB, hNR⟩ := mem_sdiff.mp hB
      have hdis := hd X (by omega) B j (hbox _ hB) hjg hjB
      by_cases hshort : (B.U : ℝ) ≤ x X ^ u p
      · exact hdis (Or.inl hshort)
      · have hnall : ¬∀ i, (B.D i : ℝ) ≤ x X ^ b p :=
          fun h => hNR (mem_filter.mpr ⟨hB, lt_of_not_ge hshort, h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hnall
        by_cases hs : B.j ≤ i.val
        · exact hdis (Or.inr ⟨i, hs, (lt_of_not_ge hi).le⟩)
        · have hzi : (z X : ℝ) < B.D i := hz.trans_lt (lt_of_not_ge hi)
          rw [Boxes.val_zero_of_mobius B i (lt_of_not_ge hs) (by exact_mod_cast hzi), norm_zero]
          exact hV
    have hdc := norm_sum_le_of_le (boxes X \ R) discarded
    rw [sum_const, nsmul_eq_mul] at hdc
    have hdc' : (((boxes X \ R).card : ℕ) : ℝ) ≤ (boxes X).card := by
      exact_mod_cast card_le_card (sdiff_subset : boxes X \ R ⊆ boxes X)
    have hsize' : ((boxes X).card : ℝ) ≤ x X ^ ξ p := by
      have : (0 : ℝ) ≤ (boxes X).card := Nat.cast_nonneg _
      linarith
    have hone : 1 ≤ x X ^ ξ p := Real.one_le_rpow hx (Boxes.xi_pos p).le
    rw [hres]
    calc
      _ ≤ ‖∑ B ∈ boxes X \ R, B.val (α_k X j)‖ + ‖Sg X (α_k X j)‖ := norm_sub_le _ _
      _ ≤ (x X ^ ξ p) * V X p + V X p := add_le_add
        (hdc.trans (mul_le_mul_of_nonneg_right (hdc'.trans hsize') hV))
        ((hModel j hj).trans (Boxes.model_le_V p hx))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hone hV]
  · have h1024 : 1024 ≤ x X ^ (2 * p.s - 2 * ξ p - 2 * ξ p) := by
      simpa using habs X (by omega)
    rw [Real.rpow_sub hx0, Real.rpow_one]
    have hd' : x X / x X ^ (2 * p.s - 2 * ξ p - 2 * ξ p) ≤ x X / 1024 :=
      div_le_div_of_nonneg_left hx0.le (by norm_num) h1024
    linarith

end

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
lemma grid_no_wrap_k {X M N k : ℕ} (hX : 1 ≤ X) (hkX : k ≤ X) (hprod : M * N ≤ Y X) :
    ((k * (2 * X) : ℕ) : ℤ) + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ 2 * (X : ℤ) := by
    unfold Y at hprod
    exact_mod_cast hprod
  have hk : (k : ℤ) ≤ X := by exact_mod_cast hkX
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℤ) ≤ X := by positivity
  unfold P
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk hX0, mul_le_mul_of_nonneg_left hX₁ hX0]

set_option maxHeartbeats 2500000 in
theorem piece_bad_mass_k {X : ℕ} {A : Finset ℕ} {T : Piece} {E : Finset ℕ} {p : PSExponents}
    {k : ℕ} (hX : 3 ≤ X) (hkX : k ≤ X) (hA : FewTargets X A p k)
    (hT : Admissible X (refA X p) T p) (hE : E ⊆ SpecK X A p k)
    (hrow : ∀ j ∈ E, pieceRowK X A k T j ≤ W_TK X A k T p) :
    gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p := by
  obtain ⟨hM, hN, hprod, _, _, hcoeff, hmodes⟩ := hT
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx : 0 < x X := lt_of_lt_of_le one_pos hx1
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hη : 0 < η X (specExp p k) := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hm := m_pos_of_targets hA
  have hgrid : E ⊆ range (P X) := fun _ hj => (mem_filter.mp (hE hj)).1
  let c₀ : ℝ := (η X (specExp p k) * m A) ^ k
  have hc₀ : 0 < c₀ := pow_pos (mul_pos hη hm) _
  have hspec : ∀ j ∈ E, c₀ ≤ ‖gridFourierMap (tuples A k) tupleSum (P X) j‖ := by
    intro j hj
    rw [gridFourierMap_tuples, norm_pow]
    exact pow_le_pow_left₀ (mul_nonneg hη.le hm.le) (mem_filter.mp (hE hj)).2 k
  have hc₀sq : m A ^ (2 * k) ≤ x X ^ (2 * ξ p) * c₀ ^ 2 := by
    have hlow := eta_pow_lower hx1 p k
    have hsq : c₀ ^ 2 = η X (specExp p k) ^ (2 * k) * m A ^ (2 * k) := by
      simp only [c₀]
      rw [← pow_mul, mul_pow, mul_comm k 2]
    have hxx : x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p)) = 1 := by
      rw [← Real.rpow_add hx]
      simp
    rw [hsq]
    calc
      m A ^ (2 * k) = (x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p))) * m A ^ (2 * k) := by
        rw [hxx, one_mul]
      _ ≤ (x X ^ (2 * ξ p) * η X (specExp p k) ^ (2 * k)) * m A ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm.le _)
        exact mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hx.le _)
      _ = _ := by ring
  have hprod' : (T.M : ℝ) * (T.N : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  have hcoefloss : Bcoef X p ^ 4 * x X ^ (2 * ξ p) = x X ^ (6 * ξ p) := by
    unfold Bcoef
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  let Z (h : ℕ) (α : ℝ) := bilinSum (T.a h) (T.b h) T.M T.N α
  let bound : ℝ := 8 * x X ^ (1 + 6 * ξ p) * v X p
  have hmode (h : ℕ) : gridMean (P X) E (Z h) ≤ bound := by
    have hs := weighted_schur_map (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) (P X) T.M T.N
      (fun t ht => tupleSum_mem (support_of_few hA.1) ht)
      (grid_no_wrap_k (by omega) hkX hprod) hM hN E hgrid c₀ (W_TK X A k T p) hc₀
      (by unfold W_TK; positivity) hspec hrow
      (T.a h) (T.b h) (Bcoef X p) (Bcoef X p) (fun i => (hcoeff h i).1) (fun i => (hcoeff h i).2)
    have hW : W_TK X A k T p / c₀ ^ 2 ≤ v X p * (T.N : ℝ) * x X ^ (2 * ξ p) := by
      rw [div_le_iff₀ (pow_pos hc₀ 2)]
      calc
        W_TK X A k T p = v X p * (T.N : ℝ) * m A ^ (2 * k) := rfl
        _ ≤ v X p * (T.N : ℝ) * (x X ^ (2 * ξ p) * c₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hc₀sq (by positivity)
        _ = _ := by ring
    have hBc : 0 ≤ Bcoef X p := Real.rpow_nonneg hx.le _
    calc
      _ ≤ (4 * (T.M : ℝ) * Bcoef X p ^ 2 * Bcoef X p ^ 2 * (P X : ℝ) * W_TK X A k T p /
          c₀ ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Z, gridPoint] using hs
      _ = 4 * (T.M : ℝ) * Bcoef X p ^ 4 * (W_TK X A k T p / c₀ ^ 2) := by
        field_simp
        try ring
      _ ≤ 4 * (T.M : ℝ) * Bcoef X p ^ 4 * (v X p * (T.N : ℝ) * x X ^ (2 * ξ p)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 4 * ((T.M : ℝ) * (T.N : ℝ)) * v X p * (Bcoef X p ^ 4 * x X ^ (2 * ξ p)) := by ring
      _ ≤ 4 * (2 * x X) * v X p * (Bcoef X p ^ 4 * x X ^ (2 * ξ p)) := by gcongr
      _ = bound := by
        dsimp only [bound]
        rw [hcoefloss, Real.rpow_add hx 1 (6 * ξ p), Real.rpow_one]
        ring
  have hw (h : ℕ) (hh : h ∈ range (U_N T.N)) : 0 ≤ modeWeight T.N h := by
    have hupper : (h : ℝ) ≤ (U_N T.N : ℝ) := Nat.cast_le.mpr (mem_range.mp hh).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg h) (sub_nonneg.mpr hupper)))
  have hbound : 0 ≤ bound :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _)) hv.le
  calc
    _ ≤ (∑ h ∈ range (U_N T.N), modeWeight T.N h) ^ 2 * bound :=
      Rows.gridMean_weighted_sum_le (P X) E (range (U_N T.N)) _ Z bound hw (fun h _ => hmode h)
    _ ≤ Bcoef X p ^ 2 * bound :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hmodes 2) hbound
    _ = _ := by
      dsimp only [Bcoef, bound]
      rw [← Real.rpow_mul_natCast hx.le]
      calc
        _ = 8 * (x X ^ (1 + 6 * ξ p) * x X ^ (ξ p * 2)) * v X p := by push_cast; ring
        _ = _ := by
          rw [← Real.rpow_add hx, show 1 + 6 * ξ p + ξ p * 2 = 1 + 8 * ξ p by ring]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKPieces_low_piece_family_bound_k {X : ℕ} {p : PSExponents} (hx : 0 < x X)
    (hlarge : 2048 ≤ x X ^ (10 * ξ p)) :
    (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) ≤ x X / 256 := by
  have heq : (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) =
      8 * x X ^ (1 - 10 * ξ p) := by
    rw [v, ← Real.rpow_mul_natCast hx.le]
    calc
      _ = 8 * (x X ^ (ξ p * ((2 : ℕ) : ℝ)) * x X ^ (1 + 8 * ξ p) * x X ^ (-20 * ξ p)) := by
        ring
      _ = 8 * x X ^ (ξ p * ((2 : ℕ) : ℝ) + (1 + 8 * ξ p) + -20 * ξ p) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ = _ := by
        congr 2
        push_cast
        ring
  rw [heq, Real.rpow_sub hx, Real.rpow_one]
  have hd : x X / x X ^ (10 * ξ p) ≤ x X / 2048 :=
    div_le_div_of_nonneg_left hx.le (by norm_num) hlarge
  linarith

set_option maxHeartbeats 2500000 in
theorem good_piece_k (H : DirichletLZerosOnLine) (p : PSExponents) (k : ℕ) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), FewTargets X A p k → ShellBoundsK X A p k → E ⊆ ℋK X A p k →
      x X / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X (refA X p) T p ∧
        goodCountLower X p ≤ ((𝒢_TK X A k T E p).card : ℝ) := by
  obtain ⟨X₁, hX₁, hpackage⟩ := box_package_k p
  obtain ⟨X₂, _, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of H p
  have hmargin : 0 < 10 * ξ p := by linarith only [PowerSavingShell.xi_pos p]
  obtain ⟨X₃, _, hlarge⟩ := ps_log_budget_of 2048 _ 0 hmargin
  refine ⟨max X₁ (max X₂ (max X₃ k)), hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A E hA hShell hE hmass
  simp only [max_le_iff] at hX
  obtain ⟨hX₁', hX₂', hX₃', hkX⟩ := hX
  have hX3 : 3 ≤ X := hX₁.trans hX₁'
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hShellCard : ((ℋK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (shellK_subset_specK X A p k)))
      (Nat.cast_nonneg _)).trans hShell.1
  obtain ⟨l, T, hl, hT, hres⟩ := hpackage X hX₁' (ℋK X A p k) (shellK_subset_grid X A p k)
    (fun j hj => (mem_filter.mp hj).2) hShellCard hShell.2
  let G := (univ : Finset (Fin l)).biUnion fun i => 𝒢_TK X A k (T i) E p
  let bad := E \ G
  have hG : G ⊆ E := biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have hbadShell : bad ⊆ ℋK X A p k := sdiff_subset.trans hE
  have hbadSpec : bad ⊆ SpecK X A p k := hbadShell.trans (shellK_subset_specK X A p k)
  have hbadRows (i : Fin l) : ∀ j ∈ bad, pieceRowK X A k (T i) j ≤ W_TK X A k (T i) p := by
    intro j hj
    obtain ⟨hjE, hjG⟩ := mem_sdiff.mp hj
    exact le_of_not_ge (fun hjrow => hjG (mem_biUnion.mpr
      ⟨i, mem_univ i, mem_filter.mpr ⟨hjE, hjrow⟩⟩))
  have hresid : gridMean (P X) bad (residual X T) ≤ x X / 256 :=
    (Rows.gridMean_mono (P X) hbadShell (residual X T)).trans hres
  let pieces : ℝ → ℂ := fun α => ∑ i, (T i).val α
  let B : ℝ := 8 * x X ^ (1 + 8 * ξ p) * v X p
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
    (Real.rpow_nonneg hx.le _)
  have hpieces : gridMean (P X) bad pieces ≤ x X / 256 := by
    have hsum := Rows.gridMean_weighted_sum_le (P X) bad (univ : Finset (Fin l))
      (fun _ => 1) (fun i => (T i).val) B (fun _ _ => zero_le_one)
      (fun i _ => piece_bad_mass_k hX3 hkX hA (hT i) hbadSpec (hbadRows i))
    have hweight : gridMean (P X) bad pieces ≤ (l : ℝ) ^ 2 * B := by simpa [pieces] using hsum
    calc
      _ ≤ (l : ℝ) ^ 2 * B := hweight
      _ ≤ (x X ^ ξ p) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2) hB
      _ ≤ _ := fewLocal_local_EnergyKPieces_low_piece_family_bound_k hx (by simpa using hlarge X hX₃')
  have hFbad : gridMean (P X) bad (F X) ≤ x X / 64 := by
    have hdecomp : F X = fun α => residual X T α + pieces α := by
      funext α
      simp only [residual, pieces, sub_add_cancel]
    calc
      _ ≤ 2 * gridMean (P X) bad (residual X T) + 2 * gridMean (P X) bad pieces := by
        rw [hdecomp]
        exact Rows.gridMean_add_le _ _ _ _
      _ ≤ _ := by linarith only [hresid, hpieces]
  have hF (j : ℕ) : ‖F X (α_k X j)‖ ^ 2 ≤ x X ^ (3 / 2 + 2 * ξ p) := by
    have hu := (harc X hX₂' (α_k X j) (chosenArc X j).val
      ((chosenArc X j).property hX3)).2.2.2.1
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  by_contra hno
  have hcard (i : Fin l) : ((𝒢_TK X A k (T i) E p).card : ℝ) ≤ goodCountLower X p :=
    le_of_not_ge (fun hi => hno ⟨T i, hT i, hi⟩)
  have hgc : 0 ≤ goodCountLower X p :=
    div_nonneg (mul_nonneg hP.le (Real.rpow_nonneg hx.le _)) (by norm_num)
  have hGcard : (G.card : ℝ) ≤ x X ^ ξ p * goodCountLower X p := by
    calc
      _ ≤ ∑ i : Fin l, ((𝒢_TK X A k (T i) E p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := fun i : Fin l => 𝒢_TK X A k (T i) E p))
      _ ≤ ∑ _ : Fin l, goodCountLower X p := sum_le_sum fun i _ => hcard i
      _ = (l : ℝ) * goodCountLower X p := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hgc
  have hGmass : gridMean (P X) G (F X) ≤ x X / 16 := by
    calc
      _ ≤ (G.card : ℝ) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        GeneralTargets.gridMean_le_card_mul fun j _ => hF j
      _ ≤ (x X ^ ξ p * goodCountLower X p) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGcard hP.le) (by positivity)
      _ = _ := by
        unfold goodCountLower
        calc
          _ = ((x X ^ ξ p * x X ^ (-1 / 2 - 3 * ξ p)) * x X ^ (3 / 2 + 2 * ξ p)) / 16 := by
            field_simp [hP.ne']
          _ = _ := by
            rw [← Real.rpow_add hx, ← Real.rpow_add hx,
              show ξ p + (-1 / 2 - 3 * ξ p) + (3 / 2 + 2 * ξ p) = 1 by ring, Real.rpow_one]
  have hsplit := Rows.gridMean_sdiff_add (P X) hG (F X)
  change gridMean (P X) bad (F X) + gridMean (P X) G (F X) = gridMean (P X) E (F X) at hsplit
  linarith only [hsplit, hmass, hFbad, hGmass, hx]

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
theorem divisor_budget_k (p : PSExponents) : ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k : ℕ, 1 ≤ k → k ≤ X → ∀ n : ℕ, 1 ≤ n → n ≤ 4 * (k * X) →
      (n.divisors.card : ℝ) ≤ Dv X p := by
  obtain ⟨X₁, hX₁, hdiv⟩ := ps_divisor_budget_of (specExp p 1)
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX k hk hkX n hn hnk
  have hkX' : X₁ ≤ k * X := hX.trans (Nat.le_mul_of_pos_left X hk)
  have h := (hdiv (k * X) hkX' n hn hnk).1
  refine h.trans ?_
  have hx : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 ≤ x X := zero_le_one.trans hx
  have hkx : x (k * X) ≤ x X ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    unfold x
    have hle : k * X ≤ X ^ 2 := by nlinarith
    exact_mod_cast hle
  have hξ : 0 ≤ ξ p := (PowerSavingShell.xi_pos p).le
  unfold Dv
  rw [xi_specExp]
  calc
    x (k * X) ^ (ξ p / (((1 : ℕ) : ℝ) + 1)) ≤ (x X ^ (2 : ℝ)) ^ (ξ p / (((1 : ℕ) : ℝ) + 1)) :=
      Real.rpow_le_rpow (by unfold x; positivity) hkx (by positivity)
    _ = x X ^ ξ p := by
      rw [← Real.rpow_mul hx0]
      congr 1
      push_cast
      ring

set_option maxHeartbeats 2500000 in
theorem fine_rows_k (p : PSExponents) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (j : ℕ), FewTargets X A p k → Admissible X (refA X p) T p →
      W_TK X A k T p ≤ pieceRowK X A k T j →
      ((tripleSetMap (tuples A k) tupleSum T.N).card : ℝ) ≤ Dv X p * m A ^ (2 * k) ∧
        v X p * m A ^ (2 * k) / 2 ≤
          ((fineTriplesMap (tuples A k) tupleSum T.N (α_k X j) (fineWidth X T.N p)).card : ℝ) := by
  obtain ⟨X₁, hX₁, hdivs⟩ := divisor_budget_k p
  have hgap : 0 < p.s - 20 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨X₂, _, hlarge⟩ := ps_log_budget_of 8 (p.s - 20 * ξ p) 0 hgap
  refine ⟨max X₁ (max X₂ k), hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A T j hA hT hrow
  simp only [max_le_iff] at hX
  obtain ⟨hX₁', hX₂', hkX⟩ := hX
  have hX1 : 1 ≤ X := by omega
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x hX1
  have hx : 0 < x X := lt_of_lt_of_le one_pos hx1
  have hDv : 0 < Dv X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hΛ : 0 < Λ X p := div_pos (mul_pos (by norm_num) hDv) hv
  have hNr : 0 < (T.N : ℝ) := by exact_mod_cast hT.2.1
  have hm := m_pos_of_targets hA
  have hsupp := support_of_few hA.1
  let total : ℝ := (tripleSetMap (tuples A k) tupleSum T.N).card
  let fine : ℝ :=
    (fineTriplesMap (tuples A k) tupleSum T.N (α_k X j) (fineWidth X T.N p)).card
  change total ≤ Dv X p * m A ^ (2 * k) ∧ v X p * m A ^ (2 * k) / 2 ≤ fine
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ ((k * (2 * X) : ℕ) : ℤ)) :
      ((Ico T.N (2 * T.N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊Dv X p⌋₊ := by
    have hpos : 1 ≤ h.natAbs := by
      have hc : (1 : ℤ) ≤ (h.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact hlo
      exact_mod_cast hc
    have hupper : h.natAbs ≤ k * (2 * X) := by
      have hc : (h.natAbs : ℤ) ≤ ((k * (2 * X) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hhi
      exact_mod_cast hc
    have hupper' : h.natAbs ≤ 4 * (k * X) := by nlinarith [hupper, Nat.zero_le (k * X)]
    refine (card_le_card (t := h.natAbs.divisors) ?_).trans
      (Nat.le_floor (hdivs X hX₁' k hk hkX h.natAbs hpos hupper'))
    intro n hn
    obtain ⟨q, hq⟩ := (mem_filter.mp hn).2
    refine Nat.mem_divisors.mpr ⟨⟨q.natAbs, ?_⟩, by omega⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hq
  have htotal : total ≤ Dv X p * m A ^ (2 * k) := by
    have ht := tripleSetMap_card_le (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) T.N
      ⌊Dv X p⌋₊ (fun t ht => tupleSum_mem hsupp ht) hshort
    rw [card_tuples] at ht
    have hc : total ≤ (⌊Dv X p⌋₊ : ℝ) * ((A.card : ℝ) ^ k) ^ 2 := by
      change ((tripleSetMap (tuples A k) tupleSum T.N).card : ℝ) ≤ _
      exact_mod_cast ht
    rw [← pow_mul, mul_comm k 2] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hDv.le) (by positivity))
  have hnorm : v X p * m A ^ (2 * k) ≤
      (T.N : ℝ) * (energy k A : ℝ) + fine + total / (2 * Λ X p) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = W_TK X A k T p := by rw [W_TK]; ring
      _ ≤ pieceRowK X A k T j := hrow
      _ ≤ _ := by
        have hb := weightedRowMap_bound (tuples A k) tupleSum T.M T.N hT.2.1 (Λ X p) hΛ (α_k X j)
        rw [diffCountMap_tuples_zero] at hb
        simpa only [pieceRowK, fine, fineWidth, total] using hb
  have hsmall : 8 * x X ^ (-p.s) ≤ v X p := by
    have hbound : (8 : ℝ) ≤ x X ^ (p.s - 20 * ξ p) := by simpa using hlarge X hX₂'
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hx.le (-p.s))
    rw [← Real.rpow_add hx, show p.s - 20 * ξ p + -p.s = -20 * ξ p by ring] at hmul
    unfold v
    linarith only [hmul]
  have ha0 : 0 ≤ a p := by unfold a c; linarith [p.c_lt]
  have hE : (energy k A : ℝ) * x X ^ a p ≤ m A ^ (2 * k) := by linarith [hA.2.2]
  have hdiag : (T.N : ℝ) * (energy k A : ℝ) ≤ v X p * m A ^ (2 * k) / 4 := by
    have hN1 : (T.N : ℝ) ≤ m (refA X p) * x X ^ (-p.s) := hT.2.2.2.2.1
    have hN2 : (T.N : ℝ) ≤ 2 * x X ^ a p * x X ^ (-p.s) :=
      hN1.trans (mul_le_mul_of_nonneg_right (refA_card_upper hX1 p ha0)
        (Real.rpow_nonneg hx.le _))
    have hmk : 0 ≤ m A ^ (2 * k) := pow_nonneg hm.le _
    calc
      (T.N : ℝ) * (energy k A : ℝ) ≤ (2 * x X ^ a p * x X ^ (-p.s)) * (energy k A : ℝ) :=
        mul_le_mul_of_nonneg_right hN2 (Nat.cast_nonneg _)
      _ = 2 * x X ^ (-p.s) * ((energy k A : ℝ) * x X ^ a p) := by ring
      _ ≤ 2 * x X ^ (-p.s) * m A ^ (2 * k) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ (v X p / 4) * m A ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right _ hmk
        linarith [hsmall]
      _ = _ := by ring
  have htail : total / (2 * Λ X p) ≤ v X p * m A ^ (2 * k) / 4 := by
    calc
      _ ≤ (Dv X p * m A ^ (2 * k)) / (2 * Λ X p) :=
        div_le_div_of_nonneg_right htotal (by positivity)
      _ = _ := by
        rw [Λ]
        field_simp [hDv.ne', hv.ne']
        try ring
  exact ⟨htotal, by linarith only [hnorm, hdiag, htail]⟩

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKTriples_sum_fine_card_eq_sum_witnesses_k (X N : ℕ) (A : Finset ℕ) (k : ℕ)
    (Θ : Finset ℕ) (width : ℝ) :
    ∑ j ∈ Θ, ((fineTriplesMap (tuples A k) tupleSum N (α_k X j) width).card : ℝ) =
      ∑ t ∈ tripleSetMap (tuples A k) tupleSum N,
        (witnessCount (P X) Θ (quotMap tupleSum t) width : ℝ) := by
  let close (j : ℕ) (t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) :=
    torusDist ((quotMap tupleSum t : ℝ) * α_k X j) ≤ width
  change (∑ j ∈ Θ, (((tripleSetMap (tuples A k) tupleSum N).filter (close j)).card : ℝ)) =
    ∑ t ∈ tripleSetMap (tuples A k) tupleSum N, ((Θ.filter (fun j => close j t)).card : ℝ)
  calc
    _ = ∑ j ∈ Θ, ∑ t ∈ tripleSetMap (tuples A k) tupleSum N,
        if close j t then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, close]
    _ = ∑ t ∈ tripleSetMap (tuples A k) tupleSum N, ∑ j ∈ Θ,
        if close j t then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

set_option maxHeartbeats 2500000 in
theorem commonTriplesK_card_lower {X N k : ℕ} {A Θ : Finset ℕ} {p : PSExponents}
    (hΘ : Θ.Nonempty) (hDv : 0 < Dv X p) (hv : 0 < v X p)
    (htotal : ((tripleSetMap (tuples A k) tupleSum N).card : ℝ) ≤ Dv X p * m A ^ (2 * k))
    (hfine : ∀ j ∈ Θ, v X p * m A ^ (2 * k) / 2 ≤
      ((fineTriplesMap (tuples A k) tupleSum N (α_k X j) (fineWidth X N p)).card : ℝ)) :
    v X p * m A ^ (2 * k) / 4 ≤ ((commonTriplesK X A k N Θ p).card : ℝ) := by
  let triples := tripleSetMap (tuples A k) tupleSum N
  let R : ℝ := Θ.card
  let witnesses (t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) : ℝ :=
    witnessCount (P X) Θ (quotMap tupleSum t) (fineWidth X N p)
  let isCommon (t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) : Prop := ω X p * R ≤ witnesses t
  have hR : 0 < R := Nat.cast_pos.mpr (card_pos.mpr hΘ)
  have hω : 0 ≤ ω X p := div_nonneg hv.le (mul_nonneg (by norm_num) hDv.le)
  have hcount : R * (v X p * m A ^ (2 * k) / 2) ≤ ∑ t ∈ triples, witnesses t := by
    calc
      _ = ∑ _ ∈ Θ, v X p * m A ^ (2 * k) / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Θ,
          ((fineTriplesMap (tuples A k) tupleSum N (α_k X j) (fineWidth X N p)).card : ℝ) :=
        sum_le_sum hfine
      _ = _ := fewLocal_local_EnergyKTriples_sum_fine_card_eq_sum_witnesses_k X N A k Θ (fineWidth X N p)
  have hωDv : ω X p * Dv X p = v X p / 4 := by
    rw [ω]
    field_simp [hDv.ne']
  have hupper : (∑ t ∈ triples, witnesses t) ≤
      ((commonTriplesK X A k N Θ p).card : ℝ) * R + R * (v X p * m A ^ (2 * k) / 4) := by
    rw [← sum_filter_add_sum_filter_not triples isCommon witnesses]
    refine add_le_add ?_ ?_
    · calc
        ∑ t ∈ triples.filter isCommon, witnesses t ≤ ∑ _ ∈ triples.filter isCommon, R :=
          sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)
        _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
    · calc
        ∑ t ∈ triples.filter (fun t => ¬ isCommon t), witnesses t ≤
            ∑ _ ∈ triples.filter (fun t => ¬ isCommon t), ω X p * R :=
          sum_le_sum fun _ ht => le_of_not_ge (mem_filter.mp ht).2
        _ = ((triples.filter (fun t => ¬ isCommon t)).card : ℝ) * (ω X p * R) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (triples.card : ℝ) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (mul_nonneg hω hR.le)
        _ ≤ (Dv X p * m A ^ (2 * k)) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right htotal (mul_nonneg hω hR.le)
        _ = (ω X p * Dv X p) * m A ^ (2 * k) * R := by ring
        _ = _ := by rw [hωDv]; ring
  apply le_of_mul_le_mul_right _ hR
  linarith only [hcount, hupper]

set_option maxHeartbeats 2500000 in
lemma quot_bounds_k {X N k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ} (ht : t ∈ tripleSetMap (tuples A k) tupleSum N) :
    quotMap tupleSum t ≠ 0 ∧ |quotMap tupleSum t| * (N : ℤ) ≤ (k : ℤ) * X := by
  obtain ⟨ht, hne, hdvd⟩ := mem_filter.mp ht
  obtain ⟨hab, hn⟩ := mem_product.mp ht
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := tupleSum_bounds hA ha
  have hb' := tupleSum_bounds hA hb
  have hn' : (N : ℤ) ≤ t.2 := by exact_mod_cast (mem_Ico.mp hn).1
  have hmul : quotMap tupleSum t * (t.2 : ℤ) = tupleSum t.1.1 - tupleSum t.1.2 :=
    Int.ediv_mul_cancel hdvd
  refine ⟨fun he => hne (sub_eq_zero.mp ?_), ?_⟩
  · simpa only [he, zero_mul] using hmul.symm
  · calc
      |quotMap tupleSum t| * (N : ℤ) ≤ |quotMap tupleSum t| * (t.2 : ℤ) :=
        mul_le_mul_of_nonneg_left hn' (abs_nonneg _)
      _ = |tupleSum t.1.1 - tupleSum t.1.2| := by
        rw [← hmul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ (k : ℤ) * X := by
        rw [abs_le]
        constructor <;> nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]

set_option maxHeartbeats 2500000 in
theorem common_quotients_k (p : PSExponents) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), FewTargets X A p k →
      Admissible X (refA X p) T p → Θ.Nonempty →
      (∀ j ∈ Θ, W_TK X A k T p ≤ pieceRowK X A k T j) →
      v X p * m A ^ (2 * k) / 4 ≤ ((commonTriplesK X A k T.N Θ p).card : ℝ) ∧
      ∀ h ∈ (commonTriplesK X A k T.N Θ p).image (quotMap tupleSum), h ≠ 0 ∧
        |h| * (T.N : ℤ) ≤ (k : ℤ) * X ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ) := by
  obtain ⟨X₁, hX₁, hfine⟩ := fine_rows_k p k hk
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A T Θ hA hT hΘ hrows
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨j, hj⟩ := hΘ
  have htotal := (hfine X hX A T j hA hT (hrows j hj)).1
  refine ⟨commonTriplesK_card_lower ⟨j, hj⟩ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos hx _) htotal (fun i hi => (hfine X hX A T i hA hT (hrows i hi)).2), ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
  obtain ⟨htT, htGood⟩ := mem_filter.mp ht
  obtain ⟨hzero, hbound⟩ := quot_bounds_k (support_of_few hA.1) htT
  exact ⟨hzero, hbound, htGood⟩

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset

open scoped Classical

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKClosing_witnessCount_natAbs (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) :
    witnessCount modulus Θ (h.natAbs : ℤ) width = witnessCount modulus Θ h width := by
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · simp only [witnessCount, abs_of_neg hh, Int.cast_neg, neg_mul,
      PowerSavingRankRange.torusDist_neg]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKClosing_rank_scales {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    Λ X p = 2 * x X ^ (21 * ξ p) ∧ ω X p = x X ^ (-21 * ξ p) / 4 := by
  constructor
  · rw [Λ, Dv, v, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  · rw [ω, Dv, v, div_mul_eq_div_div_swap, ← Real.rpow_sub hx]
    congr 2
    ring

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKClosing_rank_gap (p : PSExponents) : 0 < r p - 2 * δ p - 46 * ξ p := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold r u a c δ ξ s
  linarith only [hm, p.s_pos]

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_EnergyKClosing_rank_length_bound {X N : ℕ} (p : PSExponents) (hx : 0 < x X) (hN : 0 < (N : ℝ))
    {C count : ℝ} (hC : 0 < C) (hlog : L X ^ 4 ≤ x X ^ ξ p)
    (hlower : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 ≤ count)
    (hupper : count ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2) :
    (N : ℝ) ≤ 128 * C * x X ^ (2 * δ p + 46 * ξ p) := by
  have hΛ := (fewLocal_local_EnergyKClosing_rank_scales hx p).1
  have hV : V X p ^ 2 = x X ^ (3 / 2 - 2 * δ p) := by
    rw [V, ← Real.rpow_mul_natCast hx.le]
    congr 1
    unfold dStar w a c δ
    push_cast
    ring
  have hnum : x X * x X ^ ξ p * x X ^ (21 * ξ p) = x X ^ (1 + 22 * ξ p) := calc
    _ = x X ^ (1 : ℝ) * x X ^ ξ p * x X ^ (21 * ξ p) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hratio : x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2 =
      x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) := by
    rw [hV, hnum, ← Real.rpow_sub hx]
    congr 1
    ring
  have hb : count ≤ (2 * C) * (P X : ℝ) * x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) / (N : ℝ) := calc
    _ ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2 := hupper
    _ ≤ C * (P X : ℝ) * x X * x X ^ ξ p * (2 * x X ^ (21 * ξ p) / (N : ℝ)) / V X p ^ 2 := by
      rw [fineWidth, hΛ]
      gcongr
    _ = (2 * C) * (P X : ℝ) * (x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2) / (N : ℝ) := by
      ring
    _ = _ := by rw [hratio]
  have hsplit : x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) =
      x X ^ (-1 / 2 - 24 * ξ p) * x X ^ (2 * δ p + 46 * ξ p) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hcompare := (le_div_iff₀ hN).mp (hlower.trans hb)
  rw [hsplit] at hcompare
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  apply le_of_mul_le_mul_right _
    (show 0 < (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 by positivity)
  convert hcompare using 1 <;> ring

set_option maxHeartbeats 2500000 in
theorem rank_no_targets_k (H : DirichletLZerosOnLine) (p : PSExponents) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, ¬ FewTargets X A p k := by
  obtain ⟨Xs, hXs, hshell⟩ := shell_mass_k H p k
  obtain ⟨Xh, _, hhigh⟩ := high_shell_k p k
  obtain ⟨Xg, _, hgood⟩ := good_piece_k H p k
  obtain ⟨Xq, _, hcommon⟩ := common_quotients_k p k hk
  obtain ⟨C, hC, hoccupancy⟩ := GeneralTargets.rank_occupancy H
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 (ξ p) 4 (PowerSavingShell.xi_pos p)
  obtain ⟨Xp, _, hpower⟩ :=
    PowerSavingProgressions.eventually_rpow_gt (128 * C) _ (by positivity) (fewLocal_local_EnergyKClosing_rank_gap p)
  have hδ : 0 < δ p := by unfold δ; linarith only [p.c_pos, p.s_pos]
  have hr : 0 < r p := by linarith only [fewLocal_local_EnergyKClosing_rank_gap p, hδ, PowerSavingShell.xi_pos p]
  obtain ⟨Xk, _, hkr⟩ := PowerSavingProgressions.eventually_rpow_gt k (r p) (Nat.cast_nonneg k) hr
  obtain ⟨XΛ, _, hkΛ⟩ := PowerSavingProgressions.eventually_rpow_gt k (21 * ξ p)
    (Nat.cast_nonneg k) (by linarith only [PowerSavingShell.xi_pos p])
  let X₁ := max Xs (max Xh (max Xg (max Xq (max Xl (max Xp (max Xk XΛ))))))
  refine ⟨X₁, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [X₁, max_le_iff] at hX
  obtain ⟨hXs', hXh', hXg', hXq', hXl', hXp', hXk', hXΛ'⟩ := hX
  have hX3 : 3 ≤ X := hXs.trans hXs'
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨hShell, hmass⟩ := hshell X hXs' A hA
  obtain ⟨hE, hlargeStep⟩ := hhigh X hXh' A hShell hmass
  let E := highShellK X A p k
  have hEs : E ⊆ ℋK X A p k := highShellK_subset_shellK X A p k
  obtain ⟨T, hT, hcount⟩ := hgood X hXg' A E hA hShell hEs hE
  let Θ := 𝒢_TK X A k T E p
  have hΘE : Θ ⊆ E := filter_subset _ _
  have hR : 0 < (Θ.card : ℝ) :=
    (show 0 < goodCountLower X p by unfold goodCountLower P; positivity).trans_le hcount
  have hΘne : Θ.Nonempty := card_pos.mp (Nat.cast_pos.mp hR)
  have hrow : ∀ j ∈ Θ, W_TK X A k T p ≤ pieceRowK X A k T j := fun _ hj => (mem_filter.mp hj).2
  obtain ⟨htriples, hquotient⟩ := hcommon X hXq' A T Θ hA hT hΘne hrow
  have hm := m_pos_of_targets hA
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have htriplesne : (commonTriplesK X A k T.N Θ p).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp
      ((show 0 < v X p * m A ^ (2 * k) / 4 by positivity).trans_le htriples))
  obtain ⟨triple, htriple⟩ := htriplesne
  let h := quotMap tupleSum triple
  obtain ⟨hh, hhN, hwitness⟩ := hquotient h (mem_image_of_mem _ htriple)
  let d := h.natAbs
  let width := fineWidth X T.N p
  have hd : 1 ≤ d := Int.natAbs_pos.mpr hh
  have hN : 1 ≤ T.N := hT.2.1
  have hNr : 0 < (T.N : ℝ) := Nat.cast_pos.mpr hN
  have hNk : (k : ℝ) ≤ T.N := (hkr X hXk').le.trans hT.2.2.2.1
  have hkN : k ≤ T.N := by exact_mod_cast hNk
  have hdN : d * T.N ≤ k * X := by
    have hcast : (d : ℤ) * (T.N : ℤ) ≤ (k : ℤ) * (X : ℤ) := by
      simpa only [d, Int.natCast_natAbs] using hhN
    exact_mod_cast hcast
  have hdX : d ≤ X := by
    have hle : d * T.N ≤ X * T.N :=
      hdN.trans (by rw [mul_comm X]; exact Nat.mul_le_mul_right X hkN)
    exact Nat.le_of_mul_le_mul_right hle hN
  obtain ⟨hΛ, hω⟩ := fewLocal_local_EnergyKClosing_rank_scales hx p
  have hΛk : (k : ℝ) ≤ Λ X p := by
    rw [hΛ]
    have h1 := (hkΛ X hXΛ').le
    have h2 : (0 : ℝ) ≤ x X ^ (21 * ξ p) := Real.rpow_nonneg hx.le _
    linarith
  have hdwidth : (d : ℝ) / x X ≤ width := by
    have hdN' : (d : ℝ) * (T.N : ℝ) ≤ (k : ℝ) * x X := by unfold x; exact_mod_cast hdN
    have hratio : (d : ℝ) / x X ≤ (k : ℝ) / (T.N : ℝ) := by
      rw [div_le_div_iff₀ hx hNr]
      linarith
    exact hratio.trans (div_le_div_of_nonneg_right hΛk hNr.le)
  have hbig : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 ≤
      (witnessCount (P X) E (d : ℤ) width : ℝ) := calc
    _ = ω X p * goodCountLower X p := by
      rw [hω, goodCountLower, show -1 / 2 - 24 * ξ p = -21 * ξ p + (-1 / 2 - 3 * ξ p) by ring,
        Real.rpow_add hx]
      ring
    _ ≤ ω X p * (Θ.card : ℝ) := mul_le_mul_of_nonneg_left hcount (by rw [hω]; positivity)
    _ ≤ (witnessCount (P X) Θ h width : ℝ) := hwitness
    _ ≤ _ := by
      rw [← fewLocal_local_EnergyKClosing_witnessCount_natAbs (P X) Θ h width]
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hΘE))
  have hsmall := hoccupancy X p E d width hX3 (hEs.trans (shellK_subset_grid X A p k))
    hd hdX (fun j hj => hlargeStep j hj d hd hdX)
  rw [max_eq_left hdwidth] at hsmall
  have hlogs : L X ^ 4 ≤ x X ^ ξ p := by simpa using hlog X hXl'
  have hlength := fewLocal_local_EnergyKClosing_rank_length_bound p hx hNr hC hlogs hbig hsmall
  have hlarge : 128 * C * x X ^ (2 * δ p + 46 * ξ p) < x X ^ r p := calc
    _ < x X ^ (r p - 2 * δ p - 46 * ξ p) * x X ^ (2 * δ p + 46 * ξ p) :=
      mul_lt_mul_of_pos_right (hpower X hXp') (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  exact (not_lt_of_ge (hT.2.2.2.1.trans hlength)) hlarge

end Goldbach.FewEnergy

end


section

namespace Goldbach.FewEnergy

open Goldbach.EnergyK

open Finset

set_option maxHeartbeats 2500000 in
theorem goldbach_few_energy_third : DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ fewX X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 3 + ε)) := by
  intro H k hk ε hε
  have hθ : (1 / 3 : ℝ) < 1 / 3 + ε := by linarith
  let p := GeneralTargets.exponentsFor (1 / 3 + ε) hθ
  obtain ⟨X₁, hX₁, hnone⟩ := rank_no_targets_k H p k hk
  refine ⟨X₁, fun X hX A hA => ?_⟩
  have hx1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx0 : (0 : ℝ) < X := by linarith
  rcases A.eq_empty_or_nonempty with hempty | hne
  · subst hempty
    have hzero : ((∅ : Finset ℕ).card : ℝ) ^ (2 * k) = 0 := by
      rw [card_empty, Nat.cast_zero]
      exact zero_pow (by omega)
    rw [hzero, zero_mul]
    exact Nat.cast_nonneg _
  · have hlt : m A ^ (2 * k) < x X ^ a p * (energy k A : ℝ) := by
      by_contra hge
      exact hnone X hX A ⟨hA, hne, le_of_not_gt hge⟩
    have ha : a p ≤ 1 / 3 + ε := by
      change 1 / 2 - (1 / 2 - min (1 / 3 + ε) (5 / 12)) ≤ 1 / 3 + ε
      linarith [min_le_left (1 / 3 + ε) (5 / 12)]
    have hxa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx0 _
    have hxX : 0 < x X := hx0
    have h1 : m A ^ (2 * k) * x X ^ (-(a p)) ≤ (energy k A : ℝ) := by
      rw [Real.rpow_neg hxX.le, ← div_eq_mul_inv, div_le_iff₀ hxa]
      linarith
    have h2 : (X : ℝ) ^ (-(1 / 3 + ε)) ≤ x X ^ (-(a p)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc
      (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 3 + ε)) ≤ m A ^ (2 * k) * x X ^ (-(a p)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1

set_option maxHeartbeats 2500000 in
theorem goldbach_few_energy_two_third (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ fewX X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(1 / 3 + ε)) :=
  goldbach_few_energy_third H 2 (by norm_num) ε hε

end Goldbach.FewEnergy

end


section

open Finset

open scoped Classical

namespace QuadraticFew

set_option maxHeartbeats 2500000 in
noncomputable def window (W : ℕ → Prop) (a b : ℕ) := (Icc a b).filter W

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_DyadicFew_split (W : ℕ → Prop) (y : ℕ) :
    (window W 1 (2*y)).card ≤ (window W 1 y).card + (window W y (2*y)).card := by
  apply le_trans (card_le_card (t:=(window W 1 y ∪ window W y (2*y))) ?_) (card_union_le _ _)
  intro n hn
  obtain ⟨hn,hw⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  by_cases h : n≤y
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h⟩,hw⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h2⟩,hw⟩)

set_option maxHeartbeats 2500000 in
theorem prefix_of_dyadic (W : ℕ → Prop) {α C : ℝ} (ha : 0<α) (hc : 0<C)
    (H : ∀ x : ℕ, 3≤x → ((window W x (2*x)).card:ℝ) ≤ C*(x:ℝ)^α) :
    ∃ K : ℝ, 0<K ∧ ∀ y : ℕ, 1≤y → ((window W 1 y).card:ℝ) ≤ K*(y:ℝ)^α := by
  let r : ℝ := 2^α
  have hr : 1<r := Real.one_lt_rpow (by norm_num) ha
  let D : ℝ := 1+(C+4)/(r-1)
  have hd : 0<D := by dsimp [D];positivity
  have hd1 : 1≤D := by
    dsimp [D]
    exact le_add_of_nonneg_right (div_nonneg (by linarith) (sub_nonneg.mpr hr.le))
  have hstep : D+(C+4) ≤ D*r := by
    have h := div_mul_cancel₀ (C+4) (ne_of_gt (sub_pos.mpr hr))
    dsimp [D]
    nlinarith only [h,hr]
  have hall (x : ℕ) (hx : 1≤x) : ((window W x (2*x)).card:ℝ) ≤ (C+4)*(x:ℝ)^α := by
    have hxR : 1≤(x:ℝ) := by exact_mod_cast hx
    have hRx := Real.one_le_rpow hxR ha.le
    by_cases h : 3≤x
    · exact (H _ h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hj := card_filter_le (Icc x (2*x)) W
      change (window W x (2*x)).card ≤ _ at hj
      rw [Nat.card_Icc] at hj
      have : ((window W x (2*x)).card:ℝ) ≤ 4 := by exact_mod_cast (by omega : (window W x (2*x)).card≤4)
      nlinarith only [this,mul_le_mul_of_nonneg_left hRx (show 0≤C+4 by linarith),hc]
  have core (m : ℕ) : ((window W 1 (2^m)).card:ℝ) ≤ D*((2^m:ℕ):ℝ)^α := by
    induction m with
    | zero =>
      have h := card_filter_le (Icc (1:ℕ) 1) W
      have hc0 : (window W 1 1).card ≤ 1 := by simpa [window] using h
      have hc1 : ((window W 1 1).card:ℝ) ≤ 1 := by exact_mod_cast hc0
      simpa only [pow_zero,Nat.cast_one,Real.one_rpow,mul_one] using hc1.trans hd1
    | succ m ih =>
      let z : ℕ := 2^m
      have hz : 1≤z := Nat.succ_le_of_lt (by positivity : 0<(2:ℕ)^m)
      have hs : ((window W 1 (2*z)).card:ℝ) ≤ (window W 1 z).card+(window W z (2*z)).card := by exact_mod_cast fewLocal_local_DyadicFew_split W z
      rw [pow_succ, Nat.mul_comm (2^m) 2]
      change ((window W 1 (2*z)).card:ℝ) ≤ D*((2*z:ℕ):ℝ)^α
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg z)]
      change _ ≤ D*(r*(z:ℝ)^α)
      calc
        _ ≤ (D+(C+4))*(z:ℝ)^α := by linarith only [hs,ih,hall z hz]
        _ ≤ (D*r)*(z:ℝ)^α := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = _ := by ring
  refine ⟨D*r,mul_pos hd (zero_lt_one.trans hr),?_⟩
  intro y hy
  let m := Nat.log 2 y+1
  have hl : y≤2^m := (Nat.lt_pow_succ_log_self (by decide) y).le
  have hu : 2^m ≤ 2*y := by
    dsimp [m]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have hsub : window W 1 y ⊆ window W 1 (2^m) := by
    intro n hn
    obtain ⟨hn,hw⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hl⟩,hw⟩
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg (2^m)) (by exact_mod_cast hu : ((2^m:ℕ):ℝ)≤((2*y:ℕ):ℝ)) ha.le
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg y)] at hh
  calc
    _ ≤ ((window W 1 (2^m)).card:ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := core m
    _ ≤ D*(r*(y:ℝ)^α) := mul_le_mul_of_nonneg_left hh hd.le
    _ = _ := by ring

end QuadraticFew

end


section

open Finset Polynomial

open scoped Classical

namespace QuadraticFew

set_option maxHeartbeats 2500000 in
noncomputable def rep (z : ℤ) : ℕ :=
  ((Icc 2 z.toNat).filter (fun p => p.Prime ∧ (z.toNat-p).Prime)).card

set_option maxHeartbeats 2500000 in
noncomputable def few (c : ℝ) (n : ℕ) : Prop :=
  Even n ∧ (rep n:ℝ)<c*(n:ℝ)/Real.log n^2

set_option maxHeartbeats 2500000 in
def size (P : Polynomial ℤ) :=
  (P.coeff 2).natAbs+(P.coeff 1).natAbs+(P.coeff 0).natAbs+4

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticFew_eval_two (P : Polynomial ℤ) (hd : P.natDegree=2) (n : ℤ) :
    P.eval n=P.coeff 2*n^2+P.coeff 1*n+P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range,hd]
  simp [Finset.sum_range_succ]
  <;> ring

set_option maxHeartbeats 2500000 in
theorem control (P : Polynomial ℤ) (hd : P.natDegree=2) (hp : 0<P.leadingCoeff) :
    (∀ n : ℕ, size P ≤ n → 2<2*P.eval (n:ℤ)) ∧
    (∀ x y : ℕ, size P ≤ x → x<y → P.eval (x:ℤ)<P.eval (y:ℤ)) ∧
    (∀ n X : ℕ, n≤X → 1≤X → 2*P.eval (n:ℤ) ≤ ((6*size P*X^2:ℕ):ℤ)) := by
  let a:=P.coeff 2
  let b:=P.coeff 1
  let c:=P.coeff 0
  have ha : 1≤a := by
    change 1≤P.coeff 2
    rw [←hd]
    exact hp
  have vals (z : ℤ) : -((z.natAbs:ℕ):ℤ)≤z ∧ z≤(z.natAbs:ℤ) := by
    rw [Int.natCast_natAbs]
    exact ⟨neg_abs_le _,le_abs_self _⟩
  obtain ⟨_,haU⟩ := vals a
  obtain ⟨hbL,hbU⟩ := vals b
  obtain ⟨hcL,hcU⟩ := vals c
  have hs : (size P:ℤ) = (a.natAbs:ℤ)+b.natAbs+c.natAbs+4 := by simp [size,a,b,c]
  have hlin (n : ℕ) (hn : size P≤n) : 1≤a*(n:ℤ)+b := by
    have hRN : (size P:ℤ) ≤ n := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)
    omega
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have hRN : (size P:ℤ) ≤ n := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right (hlin n hn) (Int.natCast_nonneg n)
    rw [fewLocal_local_QuadraticFew_eval_two P hd]
    change 2<2*(a*(n:ℤ)^2+b*n+c)
    nlinarith only [hmul,hs,hRN,hcL,Int.natCast_nonneg a.natAbs,Int.natCast_nonneg b.natAbs]
  · intro x y hx hxy
    have hdiff : 0<(y:ℤ)-x := sub_pos.mpr (by exact_mod_cast hxy)
    have hq : 0<a*((y:ℤ)+x)+b := by nlinarith only [hlin x hx,mul_nonneg (le_trans (by norm_num : (0:ℤ)≤1) ha) (Int.natCast_nonneg y)]
    rw [fewLocal_local_QuadraticFew_eval_two P hd,fewLocal_local_QuadraticFew_eval_two P hd]
    change a*(x:ℤ)^2+b*x+c<a*(y:ℤ)^2+b*y+c
    nlinarith only [mul_pos hdiff hq]
  · intro n X hn hx
    have hnx : (n:ℤ)≤X := by exact_mod_cast hn
    have hx1 : (1:ℤ)≤X := by exact_mod_cast hx
    have hss : 0≤(size P:ℤ) := by positivity
    have hu : a ≤ (size P:ℤ) ∧ b ≤ (size P:ℤ) ∧ c ≤ (size P:ℤ) := by omega
    have hn2 := pow_le_pow_left₀ (Int.natCast_nonneg n) hnx 2
    have hxx : (X:ℤ) ≤ (X:ℤ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hx1 (Int.natCast_nonneg X)]
    have t1 := mul_le_mul hu.1 hn2 (sq_nonneg _) hss
    have t2 := mul_le_mul hu.2.1 (hnx.trans hxx) (Int.natCast_nonneg n) hss
    have t3 := mul_le_mul_of_nonneg_left (hx1.trans hxx) hss
    rw [fewLocal_local_QuadraticFew_eval_two P hd]
    push_cast
    change 2*(a*(n:ℤ)^2+b*n+c) ≤ 6*(size P:ℤ)*X^2
    linarith only [t1,t2,t3,hu.2.2]

set_option maxHeartbeats 2500000 in
noncomputable def deficit (P : Polynomial ℤ) (c : ℝ) (n : ℕ) : Prop :=
  let z := 2*P.eval (n:ℤ)
  z≤2 ∨ (rep z:ℝ)<c*(z:ℝ)/Real.log z^2

set_option maxHeartbeats 2500000 in
theorem finite_transfer_where (P : Polynomial ℤ) (hd : P.natDegree=2) (hp : 0<P.leadingCoeff)
    (W : ℕ → Prop) (onImage : ∀ n : ℕ, size P ≤ n → W (2*P.eval (n:ℤ)).toNat)
    (c : ℝ) (X : ℕ) (hX : 2≤X) :
    Nat.card {v : Icc 1 X // deficit P c v} ≤
      size P + (window (fun v => W v ∧ few c v) 1 (6*size P*X^2)).card := by
  classical
  let S := (Icc 1 X).filter (deficit P c)
  let E := S.filter (fun n => size P ≤ n)
  have he : {v : Icc 1 X // deficit P c v} ≃ ↥S :=
    ⟨fun v => ⟨v.val.val,mem_filter.mpr ⟨v.val.property,v.property⟩⟩,
     fun v => ⟨⟨v.val,(mem_filter.mp v.property).1⟩,(mem_filter.mp v.property).2⟩,
     fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hsub : S ⊆ range (size P) ∪ E := by
    intro n hn
    by_cases h : size P ≤ n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  obtain ⟨hpos,hinc,hsize⟩ := control P hd hp
  have hE : E.card ≤ (window (fun v => W v ∧ few c v) 1 (6*size P*X^2)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (2*P.eval (n:ℤ)).toNat)
    · intro n hn
      obtain ⟨hnS,hnT⟩ := mem_filter.mp hn
      obtain ⟨hnX,hbad⟩ := mem_filter.mp hnS
      let z := 2*P.eval (n:ℤ)
      have hz : 2<z := hpos n hnT
      have hz' : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hu := hsize n X (mem_Icc.mp hnX).2 (by omega)
      change z ≤ _ at hu
      change z.toNat ∈ window (fun v => W v ∧ few c v) 1 (6*size P*X^2)
      simp only [window,mem_filter]
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,onImage n hnT,?_,?_⟩
      · refine ⟨(P.eval (n:ℤ)).toNat,?_⟩
        dsimp [z] at *
        omega
      · change z≤2 ∨ (rep z:ℝ)<c*(z:ℝ)/Real.log z^2 at hbad
        have hh := hbad.resolve_left (not_le_of_gt hz)
        have hcR : (z.toNat:ℝ)=(z:ℝ) := by exact_mod_cast hz'
        change (rep (z.toNat:ℤ):ℝ)<c*(z.toNat:ℝ)/Real.log (z.toNat:ℝ)^2
        rwa [hz',hcR]
    · intro x hx y hy h
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have hx0 := hpos x hx'
      have hy0 := hpos y hy'
      dsimp at h
      rcases lt_trichotomy x y with hxy|hxy|hxy
      · have := hinc x y hx' hxy
        omega
      · exact hxy
      · have := hinc y x hy' hxy
        omega
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simpa using Nat.add_le_add_left hE (size P)))

set_option maxHeartbeats 2500000 in
theorem finite_transfer (P : Polynomial ℤ) (hd : P.natDegree=2) (hp : 0<P.leadingCoeff)
    (c : ℝ) (X : ℕ) (hX : 2≤X) :
    Nat.card {v : Icc 1 X // deficit P c v} ≤
      size P + (window (few c) 1 (6*size P*X^2)).card := by
  simpa [window] using (finite_transfer_where P hd hp (fun _ => True) (by simp) c X hX)

set_option maxHeartbeats 2500000 in
theorem rep_canonical (n : ℕ) :
    rep n = ((Icc 1 n).filter fun p => p.Prime ∧ (n-p).Prime).card := by
  unfold rep
  simp only [Int.toNat_natCast]
  congr 1
  ext p
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hp,hn⟩,s,t⟩
    exact ⟨⟨by omega,hn⟩,s,t⟩
  · rintro ⟨⟨_,hn⟩,s,t⟩
    exact ⟨⟨s.two_le,hn⟩,s,t⟩

set_option maxHeartbeats 2500000 in
def Input (c α : ℝ) : Prop :=
  ∃ D : ℝ, 0<D ∧ ∀ x : ℕ, 3≤x →
    (((Icc x (2*x)).filter (fun n : ℕ => Even n ∧
      (((Icc 1 n).filter (fun p => p.Prime ∧ (n-p).Prime)).card:ℝ) <
        c*(n:ℝ)/Real.log n^2)).card:ℝ) ≤ D*(x:ℝ)^α

set_option maxHeartbeats 2500000 in
theorem quadratic_bound {c α : ℝ} (hc : 0<c) (hα : 0<α) (H : Input c α) :
    ∀ P : Polynomial ℤ, P.natDegree=2 → 0<P.leadingCoeff →
      ∃ K : ℝ, 0<K ∧ ∀ X : ℕ, 2≤X →
        (Nat.card {v : Icc 1 X // deficit P c v}:ℝ) ≤ K*(X:ℝ)^(2*α) := by
  obtain ⟨D,hD,hD'⟩ := H
  have hwin (x : ℕ) (hx : 3≤x) : ((window (few c) x (2*x)).card:ℝ) ≤ D*(x:ℝ)^α := by
    change ((((Icc x (2*x)).filter (fun n : ℕ => few c n)).card:ℝ)) ≤ _
    simpa only [few,rep_canonical] using hD' x hx
  obtain ⟨B,hB,prefBound⟩ := prefix_of_dyadic (few c) hα hD hwin
  intro P hd hp
  let S := size P
  let A := 6*S
  have hS : 0<S := by dsimp [S,size];omega
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨S+B*(A:ℝ)^α,by positivity,?_⟩
  intro X hX
  have finiteB := finite_transfer P hd hp c X hX
  have h1 : 1≤A*X^2 := Nat.succ_le_of_lt (Nat.mul_pos hA (pow_pos (by omega : 0<X) 2))
  have hh := prefBound (A*X^2) h1
  have eqpow : ((A*X^2:ℕ):ℝ)^α = (A:ℝ)^α*(X:ℝ)^(2*α) := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    congr 1
    simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul (Nat.cast_nonneg X (α:=ℝ)) 2 α).symm
  rw [eqpow] at hh
  have hXR : 1≤(X:ℝ) := by exact_mod_cast (by omega : 1≤X)
  have hpow := Real.one_le_rpow hXR (show 0≤2*α by positivity)
  have hm := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg S (α:=ℝ))
  have hf : (Nat.card {v : Icc 1 X // deficit P c v}:ℝ) ≤ (S:ℝ)+(window (few c) 1 (A*X^2)).card := by exact_mod_cast finiteB
  nlinarith only [hf,hh,hm]

end QuadraticFew

end


section

open Finset

open scoped Classical

namespace QuadraticFew

set_option maxHeartbeats 2500000 in
def Frozen : Prop :=
  have x1 : ℤ → ℕ := fun (x1 : ℤ) => {x2 ∈ Finset.Icc (2 : ℕ) x1.toNat | Nat.Prime x2 ∧ Nat.Prime (x1.toNat - x2)}.card; ∀ (x2 : Polynomial ℤ),   x2.natDegree = (2 : ℕ) →     (0 : ℤ) < x2.leadingCoeff →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∀ (x6 : ℝ),             (0 : ℝ) < x6 →               x6 < (4 / 7 : ℝ) →                 ∃ (x9 : ℝ),                   (0 : ℝ) < x9 ∧                     ∀ (x10 : ℕ),                       (2 : ℕ) ≤ x10 →                         have x12 : ℕ → Prop := fun (x12 : ℕ) =>                           have x13 : ℤ := (2 : ℤ) * Polynomial.eval (↑x12) x2;                           x13 ≤ (2 : ℤ) ∨ ↑(x1 x13) < x5 * ↑x13 / Real.log ↑x13 ^ (2 : ℕ);                         ↑(Nat.card { x13 : ↥(Finset.Icc (1 : ℕ) x10) // x12 ↑x13 }) ≤ x9 * ↑x10 ^ ((3 / 7 : ℝ) + x6)

set_option maxHeartbeats 2500000 in
theorem frozen_of_input {c α : ℝ} (hc : 0<c) (hα : 0<α) (hpow : 2*α ≤ 3/7) (H : Input c α) : Frozen := by
  intro P hd hp
  obtain ⟨K,hK,bound⟩ := quadratic_bound hc hα H P hd hp
  refine ⟨c,hc,?_⟩
  intro ε hε _
  refine ⟨K,hK,?_⟩
  intro X hX
  change (Nat.card {v : Icc 1 X // deficit P c v}:ℝ) ≤ K*(X:ℝ)^(3/7+ε)
  exact (bound X hX).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤X))
      (by linarith : 2*α≤3/7+ε)) hK.le)

set_option maxHeartbeats 2500000 in
theorem frozen_of_one_sixth (H : Input (1/192000) (1/6)) : Frozen :=
  frozen_of_input (by norm_num) (by norm_num) (by norm_num) H

set_option maxHeartbeats 2500000 in
theorem frozen_of_ds4 (H : Input (1/768000) (1/6)) : Frozen :=
  frozen_of_input (by norm_num) (by norm_num) (by norm_num) H

end QuadraticFew

end


section

namespace QuadraticTau

open Finset

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_QuadraticTau_succ_le_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) * a ^ e := by
  have ht : 0 < a - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (a - 1) ≤ a ^ e := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) e
    simpa [add_sub_cancel] using this
  have hC1 : 1 ≤ max 1 (1 / (a - 1)) := le_max_left _ _
  have hCt : 1 ≤ max 1 (1 / (a - 1)) * (a - 1) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  have he : (e : ℝ) ≤ max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg e)
    linarith
  calc (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) + max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
        linarith
    _ = max 1 (1 / (a - 1)) * (1 + (e : ℝ) * (a - 1)) := by ring
    _ ≤ max 1 (1 / (a - 1)) * a ^ e :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hC1)

set_option maxHeartbeats 2500000 in
private lemma fewLocal_local_QuadraticTau_succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  calc (e + 1 : ℝ) = 1 + (e : ℝ) * 1 := by ring
    _ ≤ (1 + 1 : ℝ) ^ e := one_add_mul_le_pow (by norm_num) e
    _ = (2 : ℝ) ^ e := by norm_num

set_option maxHeartbeats 2500000 in
theorem divisor_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  intro ε hε
  classical
  have ha : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hC0ex : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ e : ℕ, (e + 1 : ℝ) ≤ C0 * ((2 : ℝ) ^ ε) ^ e :=
    ⟨max 1 (1 / ((2 : ℝ) ^ ε - 1)), le_max_left _ _, fun e => fewLocal_local_QuadraticTau_succ_le_mul_pow ha e⟩
  obtain ⟨C0, hC0, hC0e⟩ := hC0ex
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊
  refine ⟨C0 ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC0) P, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero, Real.zero_rpow hε.ne']
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn
  have hper : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ↓reduceIte]
      have h1 := hC0e (n.factorization p)
      have h2 : ((2 : ℝ) ^ ε) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (le_trans zero_le_one ha.le) hpa _
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hC0))
    · simp only [h, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) _
      simpa using (fewLocal_local_QuadraticTau_succ_le_two_pow (n.factorization p)).trans h2
  have h1 : (n.divisors.card : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        ((if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) := by
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then C0 else 1) ≤ C0 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ hC0 ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p = (n : ℝ) ^ ε := by
    have hcongr : ∀ p ∈ n.primeFactors,
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) (n.factorization p),
        ← Real.rpow_mul hp0 ε (n.factorization p : ℝ),
        ← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul hp0 (n.factorization p : ℝ) ε, mul_comm]
    rw [Finset.prod_congr rfl hcongr, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    have hnprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn
    rw [hnprod]
  rw [Finset.prod_mul_distrib, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
  exact Real.rpow_nonneg (Nat.cast_nonneg n) ε

end QuadraticTau

end


section

open Finset Polynomial

namespace QuadraticEnergy

noncomputable section

open scoped Classical

set_option maxHeartbeats 2500000 in
def energy (k : ℕ) (A : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card

set_option maxHeartbeats 2500000 in
def represented (P : Polynomial ℤ) (v : ℕ) : Prop := ∃ t : ℤ, 2*P.eval t=(v:ℤ)

set_option maxHeartbeats 2500000 in
private def fewLocal_local_QuadraticEnergy_pre (P : Polynomial ℤ) (v : ℕ) : ℤ :=
  if h : represented P v then Classical.choose h else 0

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticEnergy_eval_pre (P : Polynomial ℤ) {v : ℕ} (h : represented P v) :
    2*P.eval (fewLocal_local_QuadraticEnergy_pre P v)=(v:ℤ) := by
  simpa [fewLocal_local_QuadraticEnergy_pre,h] using Classical.choose_spec h

set_option maxHeartbeats 2500000 in
def diff (p : ℕ × ℕ) : ℤ := (p.1:ℤ)-p.2

set_option maxHeartbeats 2500000 in
private def fewLocal_local_QuadraticEnergy_key (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ := fewLocal_local_QuadraticEnergy_pre P p.1 - fewLocal_local_QuadraticEnergy_pre P p.2

set_option maxHeartbeats 2500000 in
private def fewLocal_local_QuadraticEnergy_cofactor (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  2*(P.coeff 2*(fewLocal_local_QuadraticEnergy_pre P p.1+fewLocal_local_QuadraticEnergy_pre P p.2)+P.coeff 1)

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticEnergy_factor (P : Polynomial ℤ) (hd : P.natDegree=2) (p : ℕ × ℕ)
    (hx : represented P p.1) (hy : represented P p.2) :
    diff p=fewLocal_local_QuadraticEnergy_key P p*fewLocal_local_QuadraticEnergy_cofactor P p := by
  have ev (t : ℤ) : P.eval t=P.coeff 2*t^2+P.coeff 1*t+P.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range,hd]
    simp [Finset.sum_range_succ]; ring
  unfold diff fewLocal_local_QuadraticEnergy_key fewLocal_local_QuadraticEnergy_cofactor
  rw [←fewLocal_local_QuadraticEnergy_eval_pre P hx,←fewLocal_local_QuadraticEnergy_eval_pre P hy,ev,ev]
  ring

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticEnergy_same (P : Polynomial ℤ) (hd : P.natDegree=2) (p q : ℕ × ℕ)
    (hx : represented P p.1) (hy : represented P p.2)
    (hj : represented P q.1) (hk : represented P q.2)
    (hne : diff p≠0) (eqn : diff p=diff q) (keyEq : fewLocal_local_QuadraticEnergy_key P p=fewLocal_local_QuadraticEnergy_key P q) : p=q := by
  have f := fewLocal_local_QuadraticEnergy_factor P hd p hx hy
  have g := fewLocal_local_QuadraticEnergy_factor P hd q hj hk
  have nz : fewLocal_local_QuadraticEnergy_key P p≠0 := by intro hz; simp [hz] at f; contradiction
  rw [←keyEq] at g
  have hc := mul_left_cancel₀ nz (f.symm.trans (eqn.trans g))
  have ha : P.coeff 2≠0 := by
    rw [←hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  unfold fewLocal_local_QuadraticEnergy_cofactor at hc
  have hsum : fewLocal_local_QuadraticEnergy_pre P p.1+fewLocal_local_QuadraticEnergy_pre P p.2=fewLocal_local_QuadraticEnergy_pre P q.1+fewLocal_local_QuadraticEnergy_pre P q.2 :=
    mul_left_cancel₀ ha (by omega)
  unfold fewLocal_local_QuadraticEnergy_key at keyEq
  have hxj : fewLocal_local_QuadraticEnergy_pre P p.1=fewLocal_local_QuadraticEnergy_pre P q.1 := by omega
  have hyk : fewLocal_local_QuadraticEnergy_pre P p.2=fewLocal_local_QuadraticEnergy_pre P q.2 := by omega
  have x:=fewLocal_local_QuadraticEnergy_eval_pre P hx
  have y:=fewLocal_local_QuadraticEnergy_eval_pre P hy
  rw [hxj] at x
  rw [hyk] at y
  exact Prod.ext (by have := fewLocal_local_QuadraticEnergy_eval_pre P hj; omega) (by have := fewLocal_local_QuadraticEnergy_eval_pre P hk; omega)

set_option maxHeartbeats 2500000 in
private def fewLocal_local_QuadraticEnergy_signed (n : ℤ) : Finset ℤ :=
  (n.natAbs.divisors.image (fun d : ℕ => (d:ℤ))) ∪
  (n.natAbs.divisors.image (fun d : ℕ => -(d:ℤ)))

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticEnergy_signed_card (n : ℤ) : (fewLocal_local_QuadraticEnergy_signed n).card ≤ 2*n.natAbs.divisors.card := by
  unfold fewLocal_local_QuadraticEnergy_signed
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticEnergy_signed_mem {n h : ℤ} (hn : n ≠ 0) (hd : h ∣ n) : h ∈ fewLocal_local_QuadraticEnergy_signed n := by
  have hh : h.natAbs ∈ n.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,Int.natAbs_ne_zero.mpr hn⟩
  by_cases hpos : 0 ≤ h
  · exact mem_union_left _ (mem_image.mpr ⟨h.natAbs,hh,Int.natAbs_of_nonneg hpos⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨h.natAbs,hh,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hpos)).symm⟩)

set_option maxHeartbeats 2500000 in
private abbrev fewLocal_local_QuadraticEnergy_Row := Fin 2 → ℕ

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_QuadraticEnergy_row_ext {r s : fewLocal_local_QuadraticEnergy_Row} (a : r 0=s 0) (b : r 1=s 1) : r=s := by
  funext i
  rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide) i with rfl|rfl <;> assumption

set_option maxHeartbeats 2500000 in
theorem finite_energy (P : Polynomial ℤ) (hd : P.natDegree=2) (A : Finset ℕ)
    (hA : ∀ v∈A, represented P v) :
    energy 2 A ≤ A.card^2+∑ p∈A×ˢA,2*(diff p).natAbs.divisors.card := by
  let S := ((Fintype.piFinset (fun _ : Fin 2 => A) ×ˢ Fintype.piFinset (fun _ : Fin 2 => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i))
  let diag (q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row) := q.1 0=q.2 0
  have coords {q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row} (h : q∈S) :
      (∀ i,q.1 i∈A) ∧ (∀ i,q.2 i∈A) ∧ q.1 0+q.1 1=q.2 0+q.2 1 := by
    simpa [S,Fin.sum_univ_two,and_assoc] using h
  have D : (S.filter diag).card ≤ (A×ˢA).card := by
    apply card_le_card_of_injOn (fun q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row => (q.1 0,q.1 1))
    · intro q h
      have hs := (coords (mem_filter.mp h).1).1
      exact mem_product.mpr ⟨hs 0,hs 1⟩
    · intro p hp q hq he
      obtain ⟨ps,dp⟩:=mem_filter.mp hp
      obtain ⟨qs,dq⟩:=mem_filter.mp hq
      obtain ⟨a,b⟩:=Prod.mk.inj he
      have pp:=(coords ps).2.2
      have qq:=(coords qs).2.2
      change p.1 0=p.2 0 at dp
      change q.1 0=q.2 0 at dq
      exact Prod.ext (fewLocal_local_QuadraticEnergy_row_ext a b) (fewLocal_local_QuadraticEnergy_row_ext (by omega) (by omega))
  let outer (q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row) := (q.1 0,q.2 0)
  let inner (q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row) := (q.2 1,q.1 1)
  let T := (A×ˢA).sigma (fun p => fewLocal_local_QuadraticEnergy_signed (diff p))
  have info {q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row} (hq : q∈S.filter (fun q=>¬diag q)) :
      outer q∈A×ˢA ∧ represented P (inner q).1 ∧ represented P (inner q).2 ∧
      diff (inner q)≠0 ∧ diff (inner q)=diff (outer q) := by
    obtain ⟨hs,nd⟩ := mem_filter.mp hq
    obtain ⟨hs,ht,e⟩ := coords hs
    have ne : q.1 0 ≠ q.2 0 := nd
    exact ⟨mem_product.mpr ⟨hs 0,ht 0⟩,hA _ (ht 1),hA _ (hs 1),
      by dsimp [diff,inner];omega,by dsimp [diff,inner,outer];omega⟩
  have O : (S.filter (fun q=>¬diag q)).card ≤ T.card := by
    apply card_le_card_of_injOn (fun q : fewLocal_local_QuadraticEnergy_Row × fewLocal_local_QuadraticEnergy_Row =>
      (⟨outer q,fewLocal_local_QuadraticEnergy_key P (inner q)⟩ : Sigma (fun _ : ℕ × ℕ => ℤ)))
    · intro q h
      obtain ⟨hm,hj,hk,hn,he⟩:=info h
      exact mem_sigma.mpr ⟨hm, he ▸ fewLocal_local_QuadraticEnergy_signed_mem hn ⟨_,fewLocal_local_QuadraticEnergy_factor P hd _ hj hk⟩⟩
    · intro p hp q hq he
      have out : outer p=outer q := congrArg Sigma.fst he
      have k : fewLocal_local_QuadraticEnergy_key P (inner p)=fewLocal_local_QuadraticEnergy_key P (inner q) :=
        congrArg (fun z : Sigma (fun _ : ℕ × ℕ => ℤ) => z.2) he
      obtain ⟨_,pi,pj,pn,pe⟩:=info hp
      obtain ⟨_,qi,qj,_,qe⟩:=info hq
      have ins := fewLocal_local_QuadraticEnergy_same P hd _ _ pi pj qi qj pn (pe.trans ((congrArg diff out).trans qe.symm)) k
      exact Prod.ext (fewLocal_local_QuadraticEnergy_row_ext (congrArg Prod.fst out) (congrArg Prod.snd ins))
        (fewLocal_local_QuadraticEnergy_row_ext (congrArg Prod.snd out) (congrArg Prod.fst ins))
  have cnt := S.card_filter_add_card_filter_not diag
  change S.card ≤ _
  rw [←cnt]
  apply Nat.add_le_add
  · simpa [sq] using D
  · apply O.trans
    dsimp [T]
    rw [card_sigma]
    exact sum_le_sum (fun p _ => fewLocal_local_QuadraticEnergy_signed_card _)

set_option maxHeartbeats 2500000 in
theorem bounded_energy (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ (P : Polynomial ℤ), P.natDegree=2 →
    ∀ (Y : ℕ), 1≤Y → ∀ A : Finset ℕ, (∀ v∈A, represented P v ∧ v≤Y) →
      (energy 2 A:ℝ) ≤ K*(Y:ℝ)^η*(A.card:ℝ)^2 := by
  obtain ⟨C,hC,tau⟩:=QuadraticTau.divisor_bound η hη
  refine ⟨1+2*C,by positivity,?_⟩
  intro P hd Y hY A hA
  have hpow := Real.one_le_rpow (by exact_mod_cast hY : (1:ℝ)≤Y) hη.le
  have each (p : ℕ × ℕ) (hp : p∈A×ˢA) :
      ((2*(diff p).natAbs.divisors.card:ℕ):ℝ) ≤ 2*C*(Y:ℝ)^η := by
    obtain ⟨hx,hy⟩:=mem_product.mp hp
    have hu := (hA _ hx).2
    have hv := (hA _ hy).2
    have hm : (diff p).natAbs ≤ Y := by
      have lo : -(Y:ℤ)≤diff p := by dsimp [diff];omega
      have hi : diff p≤(Y:ℤ) := by dsimp [diff];omega
      have habs := abs_le.mpr ⟨lo,hi⟩
      rw [←Int.natCast_natAbs] at habs
      exact_mod_cast habs
    have po := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm : ((diff p).natAbs:ℝ)≤Y) hη.le
    push_cast
    linarith only [tau (diff p).natAbs,mul_le_mul_of_nonneg_left po hC.le]
  have finite := finite_energy P hd A (fun v h => (hA v h).1)
  have sumBd := sum_le_sum each
  simp only [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul] at sumBd
  have freal : (energy 2 A :ℝ) ≤ (A.card:ℝ)^2 + ∑ p∈A×ˢA,((2*(diff p).natAbs.divisors.card:ℕ):ℝ) := by exact_mod_cast finite
  have scale := mul_le_mul_of_nonneg_right hpow (sq_nonneg (A.card:ℝ))
  push_cast at freal sumBd
  nlinarith only [freal,sumBd,scale]

set_option maxHeartbeats 2500000 in
theorem input_energy (P : Polynomial ℤ) (hd : P.natDegree=2) (hp : 0<P.leadingCoeff)
    (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ X : ℕ, 1≤X → ∀ A : Finset ℕ,
      (∀ v∈A, ∃ n : ℕ, n≤X ∧ 2*P.eval (n:ℤ)=(v:ℤ)) →
      (energy 2 A:ℝ) ≤ K*(X:ℝ)^ε*(A.card:ℝ)^2 := by
  let B := 6*QuadraticFew.size P
  have hB : 1≤B := by dsimp [B,QuadraticFew.size];omega
  obtain ⟨K,hK,hbound⟩:=bounded_energy (ε/2) (by linarith)
  refine ⟨K*(B:ℝ)^(ε/2),by positivity,?_⟩
  intro X hX A hA
  have hY : 1≤B*X^2 := by simpa using Nat.mul_le_mul hB (one_le_pow_of_one_le' hX 2)
  have bound:=hbound P hd (B*X^2) hY A (by
    intro v hv
    obtain ⟨n,hn,e⟩:=hA v hv
    have le:= (QuadraticFew.control P hd hp).2.2 n X hn hX
    rw [e] at le
    exact ⟨⟨n,e⟩,by exact_mod_cast le⟩)
  have E : ((B*X^2:ℕ):ℝ)^(ε/2)=(B:ℝ)^(ε/2)*(X:ℝ)^ε := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    congr 1
    have hh:= (Real.rpow_natCast_mul (Nat.cast_nonneg X (α:=ℝ)) 2 (ε/2)).symm
    simpa only [Nat.cast_ofNat,show (2:ℝ)*(ε/2)=ε by ring] using hh
  rw [E] at bound
  linarith only [bound]

end

end QuadraticEnergy

end


section

open Finset Polynomial

namespace QuadraticEnergy

open QuadraticFew

open scoped Classical

set_option maxHeartbeats 2500000 in
def ThirdInput : Prop :=
  ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ A ⊆ (Icc Y (2*Y)).filter (fun n : ℕ => Even n ∧
    (((Icc 1 n).filter (fun p => p.Prime ∧ (n-p).Prime)).card:ℝ) <
      (n:ℝ)/(4*Real.log n^2)),
    (A.card:ℝ)^4*(Y:ℝ)^(-(1/3+1/30:ℝ)) ≤ (energy 2 A:ℝ)

set_option maxHeartbeats 2500000 in
private theorem fewLocal_local_EnergyFrozen_compare {m y U : ℝ} (hm : 0≤ m) (hy : 0<y) (hU : 0<U)
    (he : m^4*y^(-(1/3+1/30:ℝ)) ≤ U*y^(1/30:ℝ)*m^2) :
    m ≤ (U+1)*y^(1/5:ℝ) := by
  by_cases hz : m=0
  · rw [hz];positivity
  have hm2 : 0< m^2 := by positivity
  rw [Real.rpow_neg hy.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hy _)] at he
  have hprod : m^2*m^2 ≤ (U*y^(2/5:ℝ))*m^2 := by
    calc
      _ = m^4 := by ring
      _ ≤ _ := he
      _ = (U*(y^(1/30:ℝ)*y^(1/3+1/30:ℝ)))*m^2 := by ring
      _ = _ := by rw [←Real.rpow_add hy];norm_num
  have hs := le_of_mul_le_mul_right hprod hm2
  have pow2 : y^(2/5:ℝ)=(y^(1/5:ℝ))^2 := by
    rw [←Real.rpow_mul_natCast hy.le];norm_num
  rw [pow2] at hs
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [mul_pow]
  exact hs.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg U] : U ≤ (U+1)^2) (sq_nonneg _))

set_option maxHeartbeats 2500000 in
theorem image_prefix (H : ThirdInput) (P : Polynomial ℤ) (hd : P.natDegree=2) :
    ∃ K : ℝ, 0<K ∧ ∀ Y : ℕ, 1≤Y →
    ((window (fun v => represented P v ∧ few (1/4) v) 1 Y).card : ℝ) ≤ K*(Y:ℝ)^(1/5:ℝ) := by
  classical
  obtain ⟨Y₀,lo⟩:=H
  obtain ⟨K,hK,hi⟩:=bounded_energy (1/30) (by norm_num)
  let U := K*(2:ℝ)^(1/30:ℝ)
  let C := U+1+(2*Y₀:ℕ)
  have hU : 0<U := by dsimp [U];positivity
  have hC : 0<C := by dsimp [C];positivity
  apply prefix_of_dyadic _ (by norm_num) hC
  intro Y hY
  let A := window (fun v => represented P v ∧ few (1/4) v) Y (2*Y)
  have hYR : 1≤(Y:ℝ) := by exact_mod_cast (by omega : 1≤Y)
  have hy : 0<(Y:ℝ) := by linarith
  have hpow := Real.one_le_rpow hYR (by norm_num : (0:ℝ)≤1/5)
  change (A.card:ℝ) ≤ C*(Y:ℝ)^(1/5:ℝ)
  by_cases enough : Y₀≤Y
  · have sub : A ⊆ (Icc Y (2*Y)).filter (fun n : ℕ => Even n ∧
      (((Icc 1 n).filter (fun p => p.Prime ∧ (n-p).Prime)).card:ℝ) < (n:ℝ)/(4*Real.log n^2)) := by
      intro n hn
      simp only [A,window,mem_filter] at hn
      obtain ⟨inside,_,ev,small⟩ := hn
      refine mem_filter.mpr ⟨inside,ev,?_⟩
      change (rep n:ℝ)<(1/4)*(n:ℝ)/Real.log n^2 at small
      rw [rep_canonical] at small
      convert small using 1 <;> ring
    have upper:=hi P hd (2*Y) (by omega) A (by
      intro n hn
      simp only [A,window,mem_filter] at hn
      exact ⟨hn.2.1,(mem_Icc.mp hn.1).2⟩)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hy.le] at upper
    have comb := (lo Y enough A sub).trans upper
    have result := fewLocal_local_EnergyFrozen_compare (Nat.cast_nonneg A.card) hy hU (by
      dsimp [U]; linarith only [comb])
    exact result.trans (mul_le_mul_of_nonneg_right (by dsimp [C];exact le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity))
  · have hcnt : A.card ≤ (Icc Y (2*Y)).card := card_le_card (by intro v hv; simp only [A,window,mem_filter] at hv; exact hv.1)
    change A.card ≤ _ at hcnt
    rw [Nat.card_Icc] at hcnt
    have h : (A.card:ℝ) ≤ (2*Y₀:ℕ) := by exact_mod_cast (by omega : A.card ≤ 2*Y₀)
    have hc : ((2*Y₀:ℕ):ℝ)≤C := by dsimp [C];linarith
    exact (h.trans hc).trans (by simpa using mul_le_mul_of_nonneg_left hpow hC.le)

set_option maxHeartbeats 2500000 in
theorem frozen_of_energy_third (H : ThirdInput) : Frozen := by
  intro P hd hp
  obtain ⟨K,hK,hpref⟩:=image_prefix H P hd
  let S := QuadraticFew.size P
  let B := 6*S
  have hS : 0<S := by dsimp [S,QuadraticFew.size];omega
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨1/4,by norm_num,?_⟩
  intro ε he _
  refine ⟨S+K*(B:ℝ)^(1/5:ℝ),by positivity,?_⟩
  intro X hX
  have hx : 1≤(X:ℝ) := by exact_mod_cast (by omega : 1≤X)
  have h1 : 1≤B*X^2 := Nat.succ_le_of_lt (Nat.mul_pos hB (pow_pos (by omega : 0<X) 2))
  let W := fun v => represented P v ∧ few (1/4) v
  have f:=finite_transfer_where P hd hp (represented P) (by
    intro n hn
    have pos := (QuadraticFew.control P hd hp).1 n hn
    exact ⟨n,(Int.toNat_of_nonneg (by omega)).symm⟩) (1/4) X hX
  have hr : (Nat.card {v : Icc 1 X // deficit P (1/4) v}:ℝ) ≤ (S:ℝ)+(window W 1 (B*X^2)).card := by exact_mod_cast f
  have h:=hpref (B*X^2) h1
  have e : ((B*X^2:ℕ):ℝ)^(1/5:ℝ)=(B:ℝ)^(1/5:ℝ)*(X:ℝ)^(2/5:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    congr 1
    have hh:=(Real.rpow_natCast_mul (Nat.cast_nonneg X (α:=ℝ)) 2 (1/5)).symm
    convert hh using 1 <;> norm_num
  rw [e] at h
  change ((window W 1 (B*X^2)).card:ℝ) ≤ _ at h
  change (Nat.card {v : Icc 1 X // deficit P (1/4) v}:ℝ) ≤ _
  have low:=Real.one_le_rpow hx (by norm_num : (0:ℝ)≤2/5)
  have small : (Nat.card {v : Icc 1 X // deficit P (1/4) v}:ℝ) ≤
      ((S:ℝ)+K*(B:ℝ)^(1/5:ℝ))*(X:ℝ)^(2/5:ℝ) := by
    nlinarith only [hr,h,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg S (α:=ℝ))]
  exact small.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (2/5:ℝ)≤3/7+ε)) (by positivity))

end QuadraticEnergy

end


section

set_option maxHeartbeats 2500000 in
theorem quadratic_frozen_from_registered_grh (H : DirichletLZerosOnLine) :
    QuadraticFew.Frozen := by
  apply QuadraticEnergy.frozen_of_energy_third
  obtain ⟨Y₀,lower⟩ := Goldbach.FewEnergy.goldbach_few_energy_two_third H (1/30) (by norm_num)
  refine ⟨Y₀,?_⟩
  intro Y hY A hA
  apply le_trans (b := (Goldbach.energy 2 A:ℝ))
  · apply lower Y hY A
    intro v hv
    exact hA hv
  · rfl

end


theorem Conjectures.Cuts.Taskb6b5a68651767375a61acf8c : have x1 : ℤ → ℕ := fun (x1 : ℤ) => {x2 ∈ Finset.Icc (2 : ℕ) x1.toNat | Nat.Prime x2 ∧ Nat.Prime (x1.toNat - x2)}.card; ∀ (x2 : Polynomial ℤ),   x2.natDegree = (2 : ℕ) →     (0 : ℤ) < x2.leadingCoeff →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∀ (x6 : ℝ),             (0 : ℝ) < x6 →               x6 < (4 / 7 : ℝ) →                 ∃ (x9 : ℝ),                   (0 : ℝ) < x9 ∧                     ∀ (x10 : ℕ),                       (2 : ℕ) ≤ x10 →                         have x12 : ℕ → Prop := fun (x12 : ℕ) =>                           have x13 : ℤ := (2 : ℤ) * Polynomial.eval (↑x12) x2;                           x13 ≤ (2 : ℤ) ∨ ↑(x1 x13) < x5 * ↑x13 / Real.log ↑x13 ^ (2 : ℕ);                         ↑(Nat.card { x13 : ↥(Finset.Icc (1 : ℕ) x10) // x12 ↑x13 }) ≤ x9 * ↑x10 ^ ((3 / 7 : ℝ) + x6) :=
  quadratic_frozen_from_registered_grh LFunction_eq_zero_re
