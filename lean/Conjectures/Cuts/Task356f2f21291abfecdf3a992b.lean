import Mathlib
import Conjectures.Cuts.Task0a91116ada5cb3f110a24b13
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

section
/- The quantitative lower bound is extracted from @yanze6767's verified
Task0a91116ada5cb3f110a24b13, under the upstream Apache-2.0 license. -/
namespace Goldbach.Linnik6
open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5

theorem six_count_lower : ∀ᶠ N : ℕ in atTop, Even N →
    (1/500 : ℝ) * scale6 N ≤ primeCount6 N 6 := by
  have H : DirichletLZerosOnLine := LFunction_eq_zero_re
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  have hquant : ∀ᶠ N : ℕ in atTop, Even N → (1 / 500 : ℝ) * scale6 N ≤ primeCount6 N 6 := by
    apply LinnikAssembly.eventually_even_of_Y
    obtain ⟨X₆, -, hX₆⟩ := ps_log_budget_of (4 / (1 / 1000)) (1 / 2) 2 (by norm_num)
    filter_upwards [model_main6 (1 / 1000) hε, mixed6 H (1 / 1000) hε,
      centered_cost6 (1 / 1000) hε, pair_energy6 H (1 / 1000) hε,
      tendsto_Y6.eventually (signed_series6 (1 / 1000) hε),
      (halfLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1,
      eventually_ge_atTop X₆, eventually_ge_atTop 1]
      with X hMM hMX hCC hPE hSS hl hX₆' hX1
    obtain ⟨hT1, hT2⟩ := expansion6 X hl
    have hY1 : 1 ≤ Y X := by unfold Y; omega
    have hPP := prime_powers6 (Y X) hY1
    have hSS' := hSS ⟨X, by unfold Y; omega⟩
    have hsmall : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ (1 / 1000) * (Y X : ℝ) := by
      have hb := hX₆ X hX₆'
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / (1 / 1000)), div_mul_eq_mul_div,
        div_le_iff₀ hε, ← Real.sqrt_eq_rpow] at hb
      have hx0 : 0 ≤ x X := by unfold x; positivity
      have hN := PowerSavingGap.cast_Y X
      have hsq := PowerSavingGap.sqrt_Y_le X
      have hlog0 : 0 ≤ Real.log (Y X : ℝ) := Real.log_natCast_nonneg _
      have hlogL : Real.log (Y X : ℝ) ≤ L X := by rw [hN]; unfold L; linarith
      have hlog2 : Real.log (Y X : ℝ) ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
      have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0
      have hmul := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (x X))
      have h1 : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤
          8 * Real.sqrt (x X) * L X ^ 2 := by
        have := mul_le_mul hsq hlog2 (by positivity) (by positivity)
        nlinarith
      have h2 : 8 * Real.sqrt (x X) * L X ^ 2 ≤ (1 / 1000) * (Y X : ℝ) := by
        rw [hN]; nlinarith
      linarith
    obtain ⟨-, hC2lo, hC2hi, -⟩ := lk_twin_of
    have hA := LinnikAssembly.assembly_arith
      (sc := scale6 (Y X)) (l4 := (halfLen (Y X) : ℝ) ^ 6) (N := (Y X : ℝ))
      (C2 := C₂) (mf := mainFloor6) (pc := pairConstant6) (ht := height6)
      (SM := signedMean6 (Y X))
      (Sgg := signed6 (halfLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)))
      (Sfg := signed6 (halfLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X)))
      (cent := centered6 X) (pE := pairEnergy6 X)
      (T := signed6 (halfLen (Y X)) (mangoldtCount6 (Y X)))
      (M4 := mangoldtCount6 (Y X) 6) (P4 := primeCount6 (Y X) 6)
      (E := 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2)
      (ε₁ := 1 / 1000) (ε₂ := 1 / 1000) (ε₃ := 1 / 1000)
      (ε₄ := 1 / 1000) (ε₅ := 1 / 1000) (ε₆ := 1 / 1000)
      rfl (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith)
      (by norm_num [height6]) (by norm_num [height6])
      hPP hsmall hT1 hT2 hMM hSS' hMX hCC hPE (by norm_num) (by norm_num)
    have hm6 := margin6_pos
    unfold margin6 at hm6
    have hsc0 : 0 ≤ scale6 (Y X) := by unfold scale6; positivity
    have hcoef : (1 / 500 : ℝ) ≤ 2 * C₂ * mainFloor6 - height6 * pairConstant6 -
        (1 / 1000 + 2 * (1 / 1000) + 2 * (1 / 1000) + 1 / 1000 + 1 / 1000 + 1 / 1000) := by linarith
    exact (mul_le_mul_of_nonneg_right hcoef hsc0).trans hA
  exact hquant

end Goldbach.Linnik6
end

section
/-!
Uses the unconditional shift-pair sieve and order-factor mean from
`Conjectures.Goldbach.BinaryShiftShortMixedEnergy` (upstream Apache-2.0).
-/

open Finset Filter

namespace Goldbach.Linnik6

/-- Prime hits among the first `halfLen N` positive power-of-two shifts. -/
def shiftedPrimeCount (N x : ℕ) : ℕ :=
  ((Icc 1 (halfLen N)).filter (fun e ↦ Nat.Prime (x - 2 ^ e))).card

private theorem whole_hits_le_pairs (H e f : ℕ) (hef : e < f) :
    ((range H).filter (fun x ↦ Nat.Prime (x - 2 ^ e) ∧ Nat.Prime (x - 2 ^ f))).card ≤
      ((Ico (2 ^ f - 2 ^ e) (2 ^ f - 2 ^ e + H)).filter
        (fun t ↦ Nat.Prime t ∧ Nat.Prime (t - (2 ^ f - 2 ^ e)))).card := by
  have hp : (2 : ℕ)^e ≤ 2^f := Nat.pow_le_pow_right (by decide) hef.le
  have hlarge (x : ℕ) (hx : Nat.Prime (x - 2 ^ f)) : 2 ^ f ≤ x := by
    have hpos := hx.pos
    omega
  apply card_le_card_of_injOn (fun x : ℕ ↦ x - 2 ^ e)
  · intro x hx
    obtain ⟨hxH, hxe, hxf⟩ := mem_filter.mp hx
    have hlt := mem_range.mp hxH
    have hf := hlarge x hxf
    apply mem_filter.mpr
    refine ⟨?_, hxe, ?_⟩
    · change x - 2 ^ e ∈ Ico (2 ^ f - 2 ^ e) (2 ^ f - 2 ^ e + H)
      exact mem_Ico.mpr ⟨by omega,
        ((Nat.sub_le x (2^e)).trans_lt hlt).trans_le (Nat.le_add_left H _)⟩
    · change Nat.Prime (x - 2 ^ e - (2 ^ f - 2 ^ e))
      rwa [show x - 2 ^ e - (2 ^ f - 2 ^ e) = x - 2 ^ f by omega]
  · intro x hx y hy he
    change x - 2 ^ e = y - 2 ^ e at he
    have hx' := hlarge x (mem_filter.mp hx).2.2
    have hy' := hlarge y (mem_filter.mp hy).2.2
    omega

/-- Full-interval two-shift square budget, with no GRH assumption. -/
theorem shiftedPrimeCount_sq_weighted :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ x ∈ range (2 * N + 1), (shiftedPrimeCount N x : ℝ)^2) *
        (Real.log (N : ℝ))^2 ≤ C * (N : ℝ) * (halfLen N : ℝ)^2 := by
  obtain ⟨T, hT⟩ := Goldbach.ShortShift.pairs
  obtain ⟨B, hB, hmB⟩ := Goldbach.BinarySieve.mean
  have hlog₂ := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  have hevent := log_div_halfLen_tendsto.eventually_lt_const
    (show 2 * Real.log 2 < (2 : ℝ) by linarith)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hevent
  obtain ⟨V, hV⟩ := eventually_atTop.mp (halfLen_tendsto.eventually_ge_atTop 1)
  refine ⟨3 * (4 + 4 * 4114 * B), by positivity, max (max T U) (max V 2), ?_⟩
  intro N hN
  have hNT := (le_max_left T U).trans ((le_max_left _ _).trans hN)
  have hNU := (le_max_right T U).trans ((le_max_left _ _).trans hN)
  have hNV := (le_max_left V 2).trans ((le_max_right _ _).trans hN)
  have hN2 := (le_max_right V 2).trans ((le_max_right _ _).trans hN)
  let H := 2 * N + 1
  let L := halfLen N
  let I := Icc 1 L
  let f (u : ℕ × ℕ) := ((range H).filter
    (fun x ↦ Nat.Prime (x - 2 ^ u.1) ∧ Nat.Prime (x - 2 ^ u.2))).card
  have hHT : T ≤ H := hNT.trans (by dsimp [H]; omega)
  have hLl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hV N hNV)
  have hlog := (div_lt_iff₀ hLl).mp (hU N hNU)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogL : (Real.log (N : ℝ))^2 ≤ 4 * (L : ℝ)^2 := by
    have h := pow_le_pow_left₀ hlog0 hlog.le 2
    nlinarith only [h]
  have hlogs : (Real.log (N : ℝ))^2 ≤ (Real.log (H : ℝ))^2 := by
    apply pow_le_pow_left₀ hlog0 _ 2
    exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (by exact_mod_cast (show N ≤ H by dsimp [H]; omega))
  have hloc (u : ℕ × ℕ) (hu : u ∈ Goldbach.ShortComb.increasing I) :
      (f u : ℝ) * (Real.log (H : ℝ))^2 ≤ 4114 * (H : ℝ) * Goldbach.ShortShift.A (u.2-u.1) := by
    obtain ⟨hI, hef⟩ := mem_filter.mp hu
    obtain ⟨he, _⟩ := mem_product.mp hI
    have he' := (mem_Icc.mp he).1
    have hd : 0 < (2 : ℕ)^u.2 - 2^u.1 := Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right (by decide) hef)
    have heven : 2 ∣ (2 : ℕ)^u.2 - 2^u.1 := Nat.dvd_sub
      (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
    have hp := hT H hHT _ 0 hd heven
    rw [Goldbach.ShortShift.gap _ _ he' hef] at hp
    have hle := whole_hits_le_pairs H u.1 u.2 hef
    have hleR : (f u : ℝ) ≤ (((Ico (2^u.2 - 2^u.1) (2^u.2 - 2^u.1 + H)).filter
      (fun t ↦ Nat.Prime t ∧ Nat.Prime (t - (2^u.2 - 2^u.1)))).card : ℝ) := by
      exact_mod_cast hle
    exact (mul_le_mul_of_nonneg_right hleR (sq_nonneg _)).trans (by simpa only [add_zero] using hp)
  have hAn (h : ℕ) : 0 ≤ Goldbach.ShortShift.A h := by
    apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    positivity
  have hm := (Goldbach.ShortComb.gap_mass L Goldbach.ShortShift.A hAn).trans
    (mul_le_mul_of_nonneg_left (hmB L) (Nat.cast_nonneg L))
  have hoff : (∑ u ∈ Goldbach.ShortComb.increasing I, (f u : ℝ)) *
      (Real.log (N : ℝ))^2 ≤ 4114 * (H : ℝ) * ((L : ℝ) * (B * L)) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ u ∈ Goldbach.ShortComb.increasing I,
          4114 * (H : ℝ) * Goldbach.ShortShift.A (u.2 - u.1) :=
        sum_le_sum fun u hu ↦ (mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg (f u))).trans
          (hloc u hu)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  have henergy := Goldbach.ShortComb.energy (range H) I (fun x e ↦ Nat.Prime (x - 2 ^ e))
  change (∑ x ∈ range H, (shiftedPrimeCount N x)^2) ≤
    (range H).card + 4 * ∑ u ∈ Goldbach.ShortComb.increasing I, f u at henergy
  rw [card_range] at henergy
  have henergyR : (∑ x ∈ range H, (shiftedPrimeCount N x : ℝ)^2) ≤
      (H : ℝ) + 4 * ∑ u ∈ Goldbach.ShortComb.increasing I, (f u : ℝ) := by
    exact_mod_cast henergy
  have hHN : (H : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (show H ≤ 3*N by dsimp [H]; omega)
  calc
    _ ≤ ((H : ℝ) + 4 * ∑ u ∈ Goldbach.ShortComb.increasing I, (f u : ℝ)) *
        (Real.log (N : ℝ))^2 := mul_le_mul_of_nonneg_right henergyR (sq_nonneg _)
    _ ≤ (4 + 4 * 4114 * B) * (H : ℝ) * (L : ℝ)^2 := by
      nlinarith only [hoff, mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg H)]
    _ ≤ (4 + 4 * 4114 * B) * (3 * (N : ℝ)) * (L : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHN (by positivity)) (sq_nonneg _)
    _ = _ := by ring

end Goldbach.Linnik6
end

section
open Finset
namespace LinnikSixResearch
noncomputable section

private def primeFlag (x u : ℕ) : ℝ := if (x-u).Prime then 1 else 0

def shiftHits (l x : ℕ) : ℝ := (((Icc 1 l).filter fun e ↦ (x-2^e).Prime).card : ℝ)

private theorem sum_primeFlag (l x : ℕ) :
    (∑ i : Fin l, primeFlag x (2^(i.val+1))) = shiftHits l x := by
  classical
  let T := (univ : Finset (Fin l)).filter (fun i ↦ (x-2^(i.val+1)).Prime)
  have hc : T.card = ((Icc 1 l).filter fun e ↦ (x-2^e).Prime).card := by
    apply card_bij (fun (i:Fin l) _ ↦ i.val+1)
    · intro i hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, i.isLt⟩, (mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact Fin.ext (by omega)
    · intro e he
      obtain ⟨he1, he2⟩ := mem_Icc.mp (mem_filter.mp he).1
      let i : Fin l := ⟨e-1, by omega⟩
      have hi : i.val+1=e := by dsimp [i]; omega
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ (mem_filter.mp he).2⟩, hi⟩
  change _ = (((Icc 1 l).filter fun e ↦ (x-2^e).Prime).card : ℝ)
  rw [← hc]
  unfold T
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold primeFlag
  split <;> simp only [*, Nat.cast_one, Nat.cast_zero]

private theorem primeWeight_shift_le (M N u v : ℕ) (hMN : M ≤ N) :
    Goldbach.Linnik.primeWeight (M-u-v) ≤
      (∑ x ∈ range (M+1), primeFlag x u * primeFlag (M-x) v) * Real.log N ^ 2 := by
  classical
  let T := (Icc 1 (M-u-v-1)).filter (fun p ↦ p.Prime ∧ (M-u-v-p).Prime)
  let S := (range (M+1)).filter (fun x ↦ (x-u).Prime ∧ (M-x-v).Prime)
  have hcard : T.card ≤ S.card := by
    apply card_le_card_of_injOn (fun p ↦ p+u)
    · intro p hp
      obtain ⟨hpi, hpp, hpq⟩ := mem_filter.mp hp
      obtain ⟨hp1, hpu⟩ := mem_Icc.mp hpi
      have hpos := hpq.pos
      have h1 : p+u < M+1 := by omega
      have heq : M-(p+u)-v=M-u-v-p := by omega
      exact mem_filter.mpr ⟨mem_range.mpr h1, by simpa only [Nat.add_sub_cancel] using hpp,
        heq ▸ hpq⟩
    · intro a _ b _ h
      exact Nat.add_right_cancel h
  have hcast : (S.card:ℝ) = ∑ x ∈ range (M+1), primeFlag x u * primeFlag (M-x) v := by
    unfold S
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    by_cases h1 : (x-u).Prime <;> by_cases h2 : (M-x-v).Prime <;>
      simp only [primeFlag, h1, h2, and_self, and_false, false_and, ite_true, ite_false,
        Nat.cast_zero, Nat.cast_one, one_mul, zero_mul]
  calc
    Goldbach.Linnik.primeWeight (M-u-v) ≤ ∑ _ ∈ T, Real.log N ^ 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpi,hpp,hpq⟩ := mem_filter.mp hp
      have hpn : p ≤ N := by have := (mem_Icc.mp hpi).2; omega
      have hqn : M-u-v-p ≤ N := by omega
      rw [pow_two]
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hpp.pos) (Nat.cast_le.mpr hpn))
        (Real.log_le_log (Nat.cast_pos.mpr hpq.pos) (Nat.cast_le.mpr hqn))
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = (T.card : ℝ) * Real.log N ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * Real.log N ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
    _ = _ := by rw [hcast]

/-- Reflected convolution of two prime-plus-power counts is bounded by their second moment. -/
theorem two_free_le_hits (N M l : ℕ) (hMN : M ≤ N) :
    (∑ i : Fin l, ∑ j : Fin l, Goldbach.Linnik.primeWeight (M-2^(i.val+1)-2^(j.val+1))) ≤
      (∑ x ∈ range (2*N+1), (shiftHits l x)^2) * Real.log N ^ 2 := by
  classical
  let a (i : Fin l) (x : ℕ) := primeFlag x (2^(i.val+1))
  have hf (x : ℕ) : (∑ i : Fin l, ∑ j : Fin l, a i x * a j (M-x)) =
      shiftHits l x * shiftHits l (M-x) := by
    simp only [a, ← mul_sum, ← sum_mul, sum_primeFlag]
  have hswap : (∑ i : Fin l, ∑ j : Fin l, ∑ x ∈ range (M+1), a i x * a j (M-x)) =
      ∑ x ∈ range (M+1), shiftHits l x * shiftHits l (M-x) := by
    calc
      _ = ∑ i : Fin l, ∑ x ∈ range (M+1), ∑ j : Fin l, a i x * a j (M-x) :=
        sum_congr rfl (fun i _ ↦ sum_comm)
      _ = ∑ x ∈ range (M+1), ∑ i : Fin l, ∑ j : Fin l, a i x * a j (M-x) := sum_comm
      _ = _ := sum_congr rfl (fun x _ ↦ hf x)
  have hreflect : (∑ x ∈ range (M+1), shiftHits l (M-x)^2) =
      ∑ x ∈ range (M+1), shiftHits l x ^ 2 := by
    exact sum_range_reflect (fun x ↦ shiftHits l x ^ 2) (M+1)
  have hs : (∑ x ∈ range (M+1), shiftHits l x * shiftHits l (M-x)) ≤
      ∑ x ∈ range (M+1), shiftHits l x ^ 2 := by
    have hb : (∑ x ∈ range (M+1), shiftHits l x * shiftHits l (M-x)) ≤
        ∑ x ∈ range (M+1), (shiftHits l x ^ 2 + shiftHits l (M-x)^2)/2 :=
      sum_le_sum fun x _ ↦ by nlinarith only [sq_nonneg (shiftHits l x - shiftHits l (M-x))]
    rw [← sum_div, sum_add_distrib, hreflect] at hb
    linarith only [hb]
  have hs' := sum_le_sum_of_subset_of_nonneg (f := fun x ↦ shiftHits l x ^ 2)
    (range_mono (show M+1 ≤ 2*N+1 by omega)) (fun _ _ _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin l, ∑ j : Fin l, (∑ x ∈ range (M+1), a i x * a j (M-x)) * Real.log N ^ 2 :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ primeWeight_shift_le M N _ _ hMN
    _ = (∑ x ∈ range (M+1), shiftHits l x * shiftHits l (M-x)) * Real.log N ^ 2 := by
      simp only [← sum_mul, hswap]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs.trans hs') (sq_nonneg _)

end
end LinnikSixResearch
end

section
open Finset

namespace LinnikSixTrim

def shift {r l : ℕ} (v : Fin l → ℕ) (t : Fin r → Fin l) : ℕ :=
  ∑ j, v (t j)

noncomputable def mass (r : ℕ) {l : ℕ} (v : Fin l → ℕ)
    (w : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ t : Fin r → Fin l, w (M-shift v t)

private theorem shift_cons {r l : ℕ} (v : Fin l → ℕ) (i : Fin l)
    (t : Fin r → Fin l) : shift v (Fin.cons i t) = v i + shift v t := by
  unfold shift
  rw [Fin.sum_univ_succ]
  rfl

private theorem mass_succ (r : ℕ) {l : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (M : ℕ) :
    mass (r+1) v w M = ∑ i : Fin l, mass r v w (M-v i) := by
  unfold mass
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (r+1) => Fin l)
    (fun p => w (M - shift v (Fin.cons p.1 p.2))) _ (fun _ => rfl), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  rw [shift_cons, Nat.sub_sub]

private theorem mass_many {l N : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2)
    (r : ℕ) (M : ℕ) (hM : M ≤ N) : mass (r+2) v w M ≤ C*N*(l:ℝ)^(r+2) := by
  induction r generalizing M with
  | zero =>
    rw [show 0+2=2 by rfl, show (2:ℕ)=1+1 by rfl, mass_succ]
    change (∑ i : Fin l, mass (0+1) v w (M-v i)) ≤ _
    simp_rw [mass_succ 0]
    have hzero (K : ℕ) : mass 0 v w K = w K := by
      unfold mass shift
      simp only [Fin.sum_univ_zero, Nat.sub_zero, Fintype.sum_unique]
    simpa only [hzero] using hTwo M hM
  | succ r ih =>
    rw [show r+1+2=r+2+1 by omega, mass_succ]
    calc
      _ ≤ ∑ i : Fin l, C*N*(l:ℝ)^(r+2) :=
        sum_le_sum fun i _ => ih _ ((Nat.sub_le _ _).trans hM)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring

private theorem bad_at_zero {l N : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2) :
    (∑ t : Fin 6 → Fin l, if l-3 ≤ (t 0).val then w (N-shift v t) else 0)
      ≤ 3*C*N*(l:ℝ)^5 := by
  classical
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin 6 => Fin l)
    (fun p => if l-3 ≤ p.1.val then w (N-shift v (Fin.cons p.1 p.2)) else 0) _
    (fun _ => rfl), Fintype.sum_prod_type]
  have hsum (i : Fin l) :
      (∑ t : Fin 5 → Fin l,
        if l-3 ≤ i.val then w (N-shift v (Fin.cons i t)) else 0) =
      if l-3 ≤ i.val then mass 5 v w (N-v i) else 0 := by
    by_cases h : l-3 ≤ i.val
    · simp only [h,ite_true,mass,shift_cons,Nat.sub_sub]
    · simp only [h,ite_false,sum_const_zero]
  simp_rw [hsum]
  let I := (univ : Finset (Fin l)).filter (fun i => l-3 ≤ i.val)
  rw [← sum_filter]
  have hI : I.card ≤ 3 := by
    have hsub := card_le_card_of_injOn (fun i : Fin l => i.val)
      (t := Ico (l-3) l) (s := I)
      (fun i hi => mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩)
      (fun i _ j _ hij => Fin.ext hij)
    rw [Nat.card_Ico] at hsub
    omega
  calc
    _ ≤ ∑ i ∈ I, C*N*(l:ℝ)^5 := by
      apply sum_le_sum
      intro i _
      exact mass_many v w C hTwo 3 (N-v i) (Nat.sub_le _ _)
    _ = (I.card:ℝ)*(C*N*(l:ℝ)^5) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hI : (I.card:ℝ) ≤ 3)
        (show 0 ≤ C*N*(l:ℝ)^5 by positivity)
      exact h.trans_eq (by ring)

/-- Weighted loss from tuples with any coordinate in the top three exponent levels. -/
theorem bad_mass_le {l N : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, 0 ≤ w m)
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2) :
    (∑ t : Fin 6 → Fin l, if ∃ k : Fin 6, l-3 ≤ (t k).val then
      w (N-shift v t) else 0) ≤ 18*C*N*(l:ℝ)^5 := by
  classical
  let f (k : Fin 6) (t : Fin 6 → Fin l) :=
    if l-3 ≤ (t k).val then w (N-shift v t) else 0
  have hf (k t) : 0 ≤ f k t := by
    dsimp only [f]
    split
    · exact hw _
    · exact le_rfl
  have point (t : Fin 6 → Fin l) :
      (if ∃ k : Fin 6, l-3 ≤ (t k).val then w (N-shift v t) else 0) ≤ ∑ k, f k t := by
    split
    · rename_i h
      obtain ⟨k,hk⟩ := h
      have hle := single_le_sum (f := fun j => f j t) (fun j _ => hf j t) (mem_univ k)
      simpa only [f,hk,ite_true] using hle
    · exact sum_nonneg fun k _ => hf k t
  have hcoord (k : Fin 6) : (∑ t, f k t) ≤ 3*C*N*(l:ℝ)^5 := by
    let p : Fin 6 ≃ Fin 6 := Equiv.swap 0 k
    let e : (Fin 6 → Fin l) ≃ (Fin 6 → Fin l) := Equiv.arrowCongr p (Equiv.refl _)
    have he (t : Fin 6 → Fin l) (i : Fin 6) : e t i = t (p.symm i) := rfl
    have heq (t : Fin 6 → Fin l) : f k (e t) = f 0 t := by
      have hk : p.symm k = 0 := by simp only [p,Equiv.symm_swap,Equiv.swap_apply_right]
      have hs : shift v (e t) = shift v t := by
        simp only [shift,he]
        exact p.symm.sum_comp (fun i => v (t i))
      simp only [f,he,hk,hs]
    calc
      _ = ∑ t, f k (e t) := (e.sum_comp (f k)).symm
      _ = ∑ t, f 0 t := sum_congr rfl fun t _ => heq t
      _ ≤ _ := bad_at_zero v w C hC hTwo
  calc
    _ ≤ ∑ t, ∑ k, f k t := sum_le_sum fun t _ => point t
    _ = ∑ k, ∑ t, f k t := sum_comm
    _ ≤ ∑ _k : Fin 6, 3*C*N*(l:ℝ)^5 := sum_le_sum fun k _ => hcoord k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

/-- Once the length exceeds the fixed loss constant, some surviving tuple has nonzero weight. -/
theorem exists_trimmed_tuple {l N : ℕ} (v : Fin l → ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hN : 0 < N) (hC : 0 ≤ C) (hw : ∀ m, 0 ≤ w m)
    (hsize : 9000*C < (l:ℝ))
    (hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, w (M-v i-v j)) ≤ C*N*(l:ℝ)^2)
    (hlower : (1/500:ℝ)*N*(l:ℝ)^6 ≤ mass 6 v w N) :
    ∃ t : Fin 6 → Fin l, (∀ k, (t k).val < l-3) ∧ w (N-shift v t) ≠ 0 := by
  classical
  by_contra h
  have hmass : mass 6 v w N =
      ∑ t : Fin 6 → Fin l, if ∃ k : Fin 6, l-3 ≤ (t k).val then
        w (N-shift v t) else 0 := by
    unfold mass
    apply sum_congr rfl
    intro t _
    split
    · rfl
    · rename_i he
      by_contra ht
      exact h ⟨t,fun k => lt_of_not_ge (fun h' => he ⟨k,h'⟩),ht⟩
  have hbound := bad_mass_le v w C hC hw hTwo
  have hl : 0 < (l:ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ 9000*C) hsize
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hlt : 18*C*N*(l:ℝ)^5 < (1/500:ℝ)*N*(l:ℝ)^6 := by
    have hcoeff : 18*C < (1/500:ℝ)*(l:ℝ) := by linarith only [hsize]
    calc
      _ = (18*C)*(N*(l:ℝ)^5) := by ring
      _ < ((1/500:ℝ)*(l:ℝ))*(N*(l:ℝ)^5) :=
        mul_lt_mul_of_pos_right hcoeff (mul_pos hNR (pow_pos hl _))
      _ = _ := by ring
  rw [hmass] at hlower
  exact hlt.not_ge (hlower.trans hbound)

/-- Removing the highest three levels turns the per-coordinate power cap into
the required bound on the sum of all six shifts. -/
theorem trimmed_binary_shift_le_sqrt {l N : ℕ} (t : Fin 6 → Fin l)
    (ht : ∀ k, (t k).val < l-3) (hcap : (2:ℝ)^l ≤ Real.sqrt (N:ℝ)) :
    (shift (fun i => 2^(i.val+1)) t:ℝ) ≤ Real.sqrt (N:ℝ) := by
  unfold shift
  push_cast
  have hterm (k : Fin 6) : (2:ℝ)^((t k).val+1) ≤ Real.sqrt (N:ℝ)/8 := by
    have he : (t k).val+1+3 ≤ l := by have h := ht k; omega
    have hm := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans hcap
    rw [pow_add, show (2:ℝ)^3 = 8 by norm_num] at hm
    exact (le_div_iff₀ (by norm_num)).mpr hm
  calc
    _ ≤ ∑ _k : Fin 6, Real.sqrt (N:ℝ)/8 := sum_le_sum fun k _ => hterm k
    _ = 6*(Real.sqrt (N:ℝ)/8) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    _ ≤ _ := by linarith only [Real.sqrt_nonneg (N:ℝ)]

end LinnikSixTrim
end

section
namespace LinnikSixResearch

/-- A uniform square-root witness supplies the closed lower end of the ordered branch. -/
theorem ordered_branch_of_endpoint
    (endpoint : ∃ T : ℕ, ∀ N ≥ T, Even N →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ a : Fin 6 → ℕ,
        N = p+q+∑ i, 2^(a i+1) ∧
        ((∑ i, (2:ℕ)^(a i+1) : ℕ):ℝ) ≤ Real.sqrt (N:ℝ)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1/2 ≤ ε →
      ∃ T : ℕ, ∀ N ≥ T, Even N →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ a : Fin 6 → ℕ,
          N = p+q+∑ i, 2^(a i+1) ∧
          ((∑ i, (2:ℕ)^(a i+1) : ℕ):ℝ) ≤ (N:ℝ)^ε ∧ p≤q := by
  intro ε _ _ hε
  obtain ⟨T,hT⟩ := endpoint
  refine ⟨max T 1,?_⟩
  intro N hN he
  obtain ⟨p,q,hp,hq,a,heq,hshift⟩ := hT N ((le_max_left T 1).trans hN) he
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (le_max_right T 1).trans hN
  have hm : Real.sqrt (N:ℝ) ≤ (N:ℝ)^ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hε
  rcases le_total p q with hpq | hqp
  · exact ⟨p,q,hp,hq,a,heq,hshift.trans hm,hpq⟩
  · exact ⟨q,p,hq,hp,a,by rw [Nat.add_comm q p, ← heq],hshift.trans hm,hqp⟩

end LinnikSixResearch
end

section
open Finset Filter Goldbach.Linnik Goldbach.Linnik6
open scoped Topology

namespace LinnikSixResearch

theorem sqrt_witness :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ a : Fin 6 → ℕ,
        N = p+q+∑ i, 2^(a i+1) ∧
        ((∑ i, (2:ℕ)^(a i+1) : ℕ):ℝ) ≤ Real.sqrt (N:ℝ) := by
  obtain ⟨C,hC,T₁,hT₁⟩ := Goldbach.Linnik6.shiftedPrimeCount_sq_weighted
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp Goldbach.Linnik6.six_count_lower
  have hlength : Tendsto (fun n : ℕ => (halfLen n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Goldbach.Linnik6.halfLen_tendsto
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp
    (hlength.eventually (eventually_gt_atTop (9000*C)))
  refine ⟨max (max T₁ T₂) (max T₃ 1),?_⟩
  intro N hN he
  have hN₁ := (le_max_left T₁ T₂).trans ((le_max_left _ _).trans hN)
  have hN₂ := (le_max_right T₁ T₂).trans ((le_max_left _ _).trans hN)
  have hN₃ := (le_max_left T₃ 1).trans ((le_max_right _ _).trans hN)
  have hn1 := (le_max_right T₃ 1).trans ((le_max_right _ _).trans hN)
  let l := halfLen N
  let v (i : Fin l) : ℕ := 2^(i.val+1)
  have hw (m : ℕ) : 0 ≤ primeWeight m := by
    unfold primeWeight
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨_,hpp,hqp⟩ := mem_filter.mp hp
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
      (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le))
  have hTwo : ∀ M ≤ N, (∑ i : Fin l, ∑ j : Fin l, primeWeight (M-v i-v j))
      ≤ C*N*(l:ℝ)^2 := by
    intro M hMN
    exact (two_free_le_hits N M l hMN).trans (hT₁ N hN₁)
  have hlower : (1/500:ℝ)*N*(l:ℝ)^6 ≤ LinnikSixTrim.mass 6 v primeWeight N := by
    have h := hT₂ N hN₂ he
    change (1/500:ℝ)*((N:ℝ)*(l:ℝ)^6) ≤ LinnikSixTrim.mass 6 v primeWeight N at h
    rw [← mul_assoc] at h
    exact h
  obtain ⟨t,ht,htWeight⟩ := LinnikSixTrim.exists_trimmed_tuple v primeWeight C
    (Nat.zero_lt_one.trans_le hn1) hC.le hw (hT₃ N hN₃) hTwo hlower
  have hshift := LinnikSixTrim.trimmed_binary_shift_le_sqrt t ht
    (Goldbach.Linnik6.two_pow_halfLen_le_sqrt N hn1)
  change primeWeight (N-powSum t) ≠ 0 at htWeight
  unfold primeWeight at htWeight
  obtain ⟨p,hp⟩ := nonempty_of_sum_ne_zero htWeight
  rw [mem_filter,mem_Icc] at hp
  obtain ⟨⟨_,hpn⟩,hpp,hqp⟩ := hp
  have hqPos := hqp.pos
  refine ⟨p,N-powSum t-p,hpp,hqp,fun i => (t i).val,?_,hshift⟩
  change N = p+(N-powSum t-p)+powSum t
  omega

end LinnikSixResearch

theorem Conjectures.Cuts.Task356f2f21291abfecdf3a992b : (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → (1 / 2 : ℝ) ≤ x1 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ∃ (x11 : Fin (6 : ℕ) → ℕ), x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧ (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1 ∧ x9 ≤ x10) := by
  exact LinnikSixResearch.ordered_branch_of_endpoint LinnikSixResearch.sqrt_witness
end
