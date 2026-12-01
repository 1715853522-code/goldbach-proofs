import Mathlib
import Conjectures.Goldbach.FiniteMajorPhaseBmorThreeRanges

-- Abel decomposition and high range follow the verified FiniteMajorPhaseBmorThreeRanges.
-- The new lower range uses Chebyshev's estimate and the exact first moment of an interval.
open Finset

private theorem affineCap {T : ℕ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (S : Finset ℕ) (f : ℕ → ℝ) (hs : S ⊆ Finset.range T)
    (hf : ∀ i ∈ S, f i ≤ a * (i : ℝ) + c) :
    ∑ i ∈ S, f i ≤ a * (T : ℝ)^2 / 2 + c * T := by
  have hid : (∑ i ∈ Finset.range T, (i : ℝ)) ≤ (T : ℝ)^2/2 := by
    have h : ∑ i ∈ Finset.range T, (i : ℝ) = ((∑ i ∈ Finset.range T, i : ℕ) : ℝ) := by simp
    rw [h, Finset.sum_range_id]
    have hdiv : (((T * (T-1) / 2 : ℕ) : ℝ)) ≤ ((T * (T-1) : ℕ) : ℝ)/2 := Nat.cast_div_le
    have hp : ((T-1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
    push_cast at hdiv
    nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) T)]
  calc
    _ ≤ ∑ i ∈ S, (a * (i : ℝ) + c) := Finset.sum_le_sum hf
    _ ≤ ∑ i ∈ Finset.range T, (a * (i : ℝ) + c) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = a * (∑ i ∈ Finset.range T, (i : ℝ)) + c*T := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hid ha]

theorem Conjectures.Goldbach.FiniteMajorPhaseBmorTailCutoff :
(∀ (q a m : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 3000000000000 ≤ m → |(∑ k ∈ (Finset.range (m+1)).filter (fun k => k  %  q = a  %  q), ArithmeticFunction.vonMangoldt k) - (m:ℝ)/Nat.totient q| ≤ (m:ℝ)/(840*Real.log (m:ℝ))) → let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); ∀ (q a n : ℕ) (β : ℝ), 3≤q → q≤105 → a<q → Nat.Coprime a q → 4000000000000000000≤n → |β|≤105/(n:ℝ) → ‖∑ k ∈ Finset.Icc 1 n, (((if k % q=a then ArithmeticFunction.vonMangoldt k else 0) - 1/(Nat.totient q:ℝ):ℝ):ℂ)*E ((k:ℝ)*β)‖ ≤ (n:ℝ)*(1/(10^9:ℝ)+1/(840*42)) + Real.pi * |β| * (n:ℝ)^2/(840*34) := by
  intro hbmor
  dsimp only
  intro q a n β hq3 hq105 ha hcop hn hβ
  have hq_pos : 0 < q := by omega
  have hphi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have ha_mod : a % q = a := Nat.mod_eq_of_lt ha
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0] at hcop
      have := (Nat.coprime_zero_left q).mp hcop
      omega
    · exact hpos
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos_nat
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos_nat
  have hnR : (4000000000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2 : (16000000000000000000000000000000000000 : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [hnR, sq_nonneg ((n : ℝ) - 4000000000000000000)]
  -- abbreviations
  set z : ℕ → ℂ := fun k => Complex.exp (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I) with hz
  set b : ℕ → ℂ := (fun k =>
    (((if k = 0 then (0 : ℝ)
      else ((if k % q = a then ArithmeticFunction.vonMangoldt k else 0)
        - 1 / (Nat.totient q : ℝ)) : ℝ) : ℂ))) with hb
  have hzE : ∀ k, z k = GoldbachBmorThreeRanges.E ((k : ℝ) * β) := fun k => rfl
  have hznorm1 : ∀ k, ‖z k‖ = 1 := fun k => by rw [hzE]; exact GoldbachBmorThreeRanges.E_norm _
  have hzstep : ∀ k, z (k + 1) - z k = z k * (GoldbachBmorThreeRanges.E β - 1) := by
    intro k
    have h1 : z (k + 1) = z k * GoldbachBmorThreeRanges.E β := by
      rw [hzE, hzE]
      have harg : (((k + 1 : ℕ) : ℝ) * β) = (k : ℝ) * β + β := by push_cast; ring
      rw [harg, GoldbachBmorThreeRanges.E_add]
    rw [h1]; ring
  have hznorm_le : ∀ k, ‖z (k + 1) - z k‖ ≤ 2 * Real.pi * |β| := by
    intro k
    rw [hzstep k, norm_mul, hznorm1 k, one_mul]
    exact GoldbachBmorThreeRanges.E_sub_one_le β
  -- the sums of `b` over initial segments are the AP errors
  have hpartial : ∀ k, (∑ j ∈ Finset.range (k + 1), b j) =
      ((GoldbachBmorThreeRanges.Bfun q a k : ℝ) : ℂ) := by
    intro k
    rw [hb, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_range_succ']
    have hR0 : ((if (0 : ℕ) = 0 then (0 : ℝ)
        else ((if (0 : ℕ) % q = a then ArithmeticFunction.vonMangoldt 0 else 0)
          - 1 / (Nat.totient q : ℝ))) : ℝ) = 0 := by simp
    rw [hR0, add_zero]
    have hstep : (∑ j ∈ Finset.range k,
          (if j + 1 = 0 then (0 : ℝ)
            else ((if (j + 1) % q = a then ArithmeticFunction.vonMangoldt (j + 1) else 0)
              - 1 / (Nat.totient q : ℝ))))
        = ∑ j ∈ Finset.range k,
          (((if (j + 1) % q = a then ArithmeticFunction.vonMangoldt (j + 1) else 0)
              - 1 / (Nat.totient q : ℝ))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [if_neg (by omega)]
    rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [GoldbachBmorThreeRanges.Bfun, GoldbachBmorThreeRanges.ap, Finset.sum_filter]
    have hfg : (∑ j ∈ Finset.range k,
          (if (j + 1) % q = a then ArithmeticFunction.vonMangoldt (j + 1) else 0))
        = ∑ m ∈ Finset.range (k + 1),
          (if m % q = a % q then ArithmeticFunction.vonMangoldt m else 0) := by
      rw [Finset.sum_range_succ']
      have h0 : (if (0 : ℕ) % q = a % q then ArithmeticFunction.vonMangoldt 0 else 0) = 0 := by
        rw [Nat.zero_mod]
        have hne : (0 : ℕ) ≠ a % q := by omega
        simp [hne]
      rw [h0, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [ha_mod]
    rw [hfg, Finset.card_range]
    ring
  have hcrude : ∀ k < 3000000000000,
      ‖(∑ j ∈ Finset.range (k + 1), b j)‖ ≤ 2 * (k : ℝ) + 1800 := by
    intro k hk
    rw [hpartial, Complex.norm_real, Real.norm_eq_abs]
    unfold GoldbachBmorThreeRanges.Bfun GoldbachBmorThreeRanges.ap
    have hpsi : Chebyshev.psi (k : ℝ) ≤ 2 * (k : ℝ) + 1800 := by
      by_cases hzero : k = 0
      · simp [hzero]
      have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hlog : Real.log (k : ℝ) ≤ 30 := by
        apply (Real.log_le_iff_le_exp (by linarith)).2
        calc
          _ ≤ (3000000000000 : ℝ) := by exact_mod_cast hk.le
          _ ≤ (27 / 10 : ℝ)^30 := by norm_num
          _ ≤ Real.exp 1 ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
          _ = Real.exp 30 := by simpa only [Nat.cast_ofNat, mul_one] using (Real.exp_nat_mul 1 30).symm
      have h4 : Real.log 4 ≤ 3/2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
        linarith [Real.log_two_lt_d9]
      have hk0 : 0 ≤ (k : ℝ) := by positivity
      have hcheb := Chebyshev.psi_le hk1
      have hmain := mul_le_mul_of_nonneg_right h4 hk0
      have hs := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * Real.sqrt (k : ℝ))
      nlinarith [Real.sq_sqrt hk0, sq_nonneg (Real.sqrt (k : ℝ) - 60)]
    have hnon : 0 ≤ ∑ m ∈ (Finset.range (k+1)).filter (fun m => m % q = a % q), ArithmeticFunction.vonMangoldt m :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hsub : (∑ m ∈ (Finset.range (k+1)).filter (fun m => m % q = a % q), ArithmeticFunction.vonMangoldt m) ≤ Chebyshev.psi (k : ℝ) := by
      have hi : Finset.Icc 0 k = Finset.range (k+1) := by ext i; simp
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hquot : (k : ℝ) / Nat.totient q ≤ k := div_le_self (by positivity) hphi_ge1
    have hqnon : 0 ≤ (k : ℝ) / Nat.totient q := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- hbmor bounds
  have hBMmid : ∀ k, 3000000000000 ≤ k → k < 600000000000000 →
      ‖(∑ j ∈ Finset.range (k + 1), b j)‖ ≤ (k : ℝ) / 18480 := by
    intro k hk1 hk2
    rw [hpartial, Complex.norm_real, Real.norm_eq_abs]
    have hb0 := hbmor q a k hq3 hq105 ha hcop hk1
    have hlog22 : (22 : ℝ) ≤ Real.log (k : ℝ) := by
      have h1 : (22 : ℝ) ≤ Real.log 8000000000 := GoldbachBmorThreeRanges.log_bounds.1
      have h2 : Real.log 8000000000 ≤ Real.log (k : ℝ) := by
        apply Real.log_le_log (by norm_num); exact_mod_cast (show 8000000000 ≤ k by omega)
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc |GoldbachBmorThreeRanges.Bfun q a k|
        ≤ (k : ℝ) / (840 * Real.log (k : ℝ)) := hb0
      _ ≤ (k : ℝ) / 18480 := by
          apply div_le_div_of_nonneg_left hk0 (by norm_num)
          nlinarith
  have hBMlate : ∀ k, 600000000000000 ≤ k →
      ‖(∑ j ∈ Finset.range (k + 1), b j)‖ ≤ (k : ℝ) / 28560 := by
    intro k hk1
    rw [hpartial, Complex.norm_real, Real.norm_eq_abs]
    have hb0 := hbmor q a k hq3 hq105 ha hcop
      (le_trans (by norm_num : (3000000000000 : ℕ) ≤ 600000000000000) hk1)
    have hlog34 : (34 : ℝ) ≤ Real.log (k : ℝ) := by
      have h1 : (34 : ℝ) ≤ Real.log 600000000000000 := GoldbachBmorThreeRanges.log_bounds.2.2.1
      have h2 : Real.log 600000000000000 ≤ Real.log (k : ℝ) := by
        apply Real.log_le_log (by norm_num); exact_mod_cast hk1
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc |GoldbachBmorThreeRanges.Bfun q a k|
        ≤ (k : ℝ) / (840 * Real.log (k : ℝ)) := hb0
      _ ≤ (k : ℝ) / 28560 := by
          apply div_le_div_of_nonneg_left hk0 (by norm_num)
          nlinarith
  have hBMend : ‖(∑ j ∈ Finset.range (n + 1), b j)‖ ≤ (n : ℝ) / (840 * 42) := by
    rw [hpartial, Complex.norm_real, Real.norm_eq_abs]
    have hn8 : 3000000000000 ≤ n := le_trans (by norm_num : (3000000000000 : ℕ) ≤ 4000000000000000000) hn
    have hb0 := hbmor q a n hq3 hq105 ha hcop hn8
    have hlog42 : (42 : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : (42 : ℝ) ≤ Real.log 4000000000000000000 := GoldbachBmorThreeRanges.log_bounds.2.2.2
      have h2 : Real.log 4000000000000000000 ≤ Real.log (n : ℝ) := by
        apply Real.log_le_log (by norm_num); exact_mod_cast hn
      linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc |GoldbachBmorThreeRanges.Bfun q a n|
        ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := hb0
      _ ≤ (n : ℝ) / (840 * 42) := by
          apply div_le_div_of_nonneg_left hn0 (by norm_num)
          nlinarith
  -- summation by parts
  have habel := GoldbachBmorThreeRanges.abel_range b z n
  have hSrep : (∑ k ∈ Finset.Icc 1 n,
        (((if k % q = a then ArithmeticFunction.vonMangoldt k else 0)
          - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ) * z k)
      = ∑ k ∈ Finset.range (n + 1), b k * z k := by
    have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).filter (fun k => 1 ≤ k) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_filter, hb]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      simp [hk1, hk0]
  -- Abel sum bound, split in three ranges
  have hpart_nonneg : ∀ k, (0 : ℝ) ≤ ‖(∑ j ∈ Finset.range (k + 1), b j)‖ :=
    fun k => norm_nonneg _
  have hβnn : (0 : ℝ) ≤ 2 * Real.pi * |β| := by positivity
  have hsum3 : (∑ k ∈ Finset.range n,
        ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
      ≤ (9000000010000000000000000 : ℝ) + ((600000000000000 : ℝ)) ^ 2 / 36960
        + (n : ℝ) ^ 2 / 57120 := by
    have hsplit1 := Finset.sum_filter_add_sum_filter_not (s := Finset.range n)
      (p := fun k => k < 3000000000000) (f := fun k => ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.range n).filter (fun k => ¬ k < 3000000000000))
      (p := fun k => k < 600000000000000)
      (f := fun k => ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
    have hS1 : (∑ k ∈ (Finset.range n).filter (fun k => k < 3000000000000),
          ‖(∑ j ∈ Finset.range (k+1), b j)‖) ≤ 9000000010000000000000000 := by
      apply le_trans (affineCap (T := 3000000000000) (a := 2) (c := 1800) (by norm_num) (by norm_num) _ _ ?_ ?_)
      · norm_num
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k hk; exact hcrude k (Finset.mem_filter.mp hk).2
    have hS2 : (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 3000000000000 ∧ k < 600000000000000),
          ‖(∑ j ∈ Finset.range (k+1), b j)‖) ≤ ((600000000000000 : ℝ))^2 / 36960 := by
      apply le_trans (affineCap (T := 600000000000000) (a := 1/18480) (c := 0) (by norm_num) (by norm_num) _ _ ?_ ?_)
      · norm_num
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.2
      · intro k hk
        obtain ⟨_, h, h'⟩ := Finset.mem_filter.mp hk
        have hbnd := hBMmid k (by omega) h'
        linarith
    have hS3 : (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
        ‖(∑ j ∈ Finset.range (k + 1), b j)‖) ≤ (n : ℝ) ^ 2 / 57120 := by
      have h1 : (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
          ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
          ≤ ∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
              ((k : ℝ) / 28560) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_filter] at hk
        have hkbot : 600000000000000 ≤ k := by omega
        exact hBMlate k hkbot
      have h2 : (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
            ((k : ℝ) / 28560))
          ≤ (∑ k ∈ Finset.range n, (k : ℝ)) / 28560 := by
        calc (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
              ((k : ℝ) / 28560))
            = (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
                (k : ℝ)) / 28560 := by rw [Finset.sum_div]
          _ ≤ (∑ k ∈ Finset.range n, (k : ℝ)) / 28560 := by
              apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 28560)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (by
                  intro k hk
                  exact (Finset.mem_filter.mp hk).1)
                (by intro k _ _; exact_mod_cast Nat.zero_le k)
      have h3 : (∑ k ∈ Finset.range n, (k : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
        have hnat := Finset.sum_range_id n
        have hcast : ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) = ∑ k ∈ Finset.range n, (k : ℝ) :=
          Nat.cast_sum _ _
        rw [← hcast, hnat]
        have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          have h1 : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 :=
            Nat.cast_div_le
          have hcastn : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          linarith
        have hle2 : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
          nlinarith [hn_pos]
        linarith
      calc (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
              ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
          ≤ ∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
              ((k : ℝ) / 28560) := h1
        _ ≤ (∑ k ∈ Finset.range n, (k : ℝ)) / 28560 := h2
        _ ≤ ((n : ℝ) ^ 2 / 2) / 28560 := by
            apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 28560)
            exact h3
        _ = (n : ℝ) ^ 2 / 57120 := by ring
    -- combine the two splits
    have hsecond : (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 3000000000000),
          ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
        = (∑ k ∈ (Finset.range n).filter
              (fun k => ¬ k < 3000000000000 ∧ k < 600000000000000),
            ‖(∑ j ∈ Finset.range (k + 1), b j)‖)
          + (∑ k ∈ (Finset.range n).filter (fun k => ¬ k < 600000000000000),
            ‖(∑ j ∈ Finset.range (k + 1), b j)‖) := by
      have e1 : ((Finset.range n).filter (fun k => ¬ k < 3000000000000)).filter
            (fun k => k < 600000000000000)
          = (Finset.range n).filter (fun k => ¬ k < 3000000000000 ∧ k < 600000000000000) := by
        rw [Finset.filter_filter]
      have e2 : ((Finset.range n).filter (fun k => ¬ k < 3000000000000)).filter
            (fun k => ¬ k < 600000000000000)
          = (Finset.range n).filter (fun k => ¬ k < 600000000000000) := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro k _
        constructor
        · rintro ⟨-, h3⟩; exact h3
        · intro h3; exact ⟨by omega, h3⟩
      rw [← e1, ← e2]
      exact hsplit2.symm
    rw [← hsplit1, hsecond]
    linarith [hS1, hS2, hS3]
  -- the Abel remainder is bounded
  have hT_bound : ‖(∑ k ∈ Finset.range n,
        ((∑ j ∈ Finset.range (k + 1), b j) * (z (k + 1) - z k)))‖
      ≤ 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
          + ((600000000000000 : ℝ)) ^ 2 / 36960 + (n : ℝ) ^ 2 / 57120) := by
    calc ‖(∑ k ∈ Finset.range n,
            ((∑ j ∈ Finset.range (k + 1), b j) * (z (k + 1) - z k)))‖
        ≤ ∑ k ∈ Finset.range n,
            ‖((∑ j ∈ Finset.range (k + 1), b j) * (z (k + 1) - z k))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n,
            ‖(∑ j ∈ Finset.range (k + 1), b j)‖ * ‖z (k + 1) - z k‖ := by
          apply Finset.sum_congr rfl
          intro k _; exact norm_mul _ _
      _ ≤ ∑ k ∈ Finset.range n,
            ‖(∑ j ∈ Finset.range (k + 1), b j)‖ * (2 * Real.pi * |β|) := by
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_left (hznorm_le k) (hpart_nonneg k)
      _ = (∑ k ∈ Finset.range n, ‖(∑ j ∈ Finset.range (k + 1), b j)‖) * (2 * Real.pi * |β|) := by
          rw [Finset.sum_mul]
      _ ≤ ((9000000010000000000000000 : ℝ) + ((600000000000000 : ℝ)) ^ 2 / 36960
            + (n : ℝ) ^ 2 / 57120) * (2 * Real.pi * |β|) := by
          exact mul_le_mul_of_nonneg_right hsum3 hβnn
      _ = 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
            + ((600000000000000 : ℝ)) ^ 2 / 36960 + (n : ℝ) ^ 2 / 57120) := by ring
  -- numerical domination of the early/middle ranges
  have hE1M : (9000000010000000000000000 : ℝ) + ((600000000000000 : ℝ)) ^ 2 / 36960
      ≤ 19500000000000000000000000 := by norm_num
  have hnum1 : 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
        + ((600000000000000 : ℝ)) ^ 2 / 36960) ≤ (n : ℝ) / 10 ^ 9 := by
    have h1 : 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
          + ((600000000000000 : ℝ)) ^ 2 / 36960)
        ≤ 2 * Real.pi * (105 / (n : ℝ)) * 19500000000000000000000000 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) hE1M
      · linarith
      · positivity
    have h2 : 2 * Real.pi * (105 / (n : ℝ)) * 19500000000000000000000000
        ≤ (n : ℝ) / 10 ^ 9 := by
      have hn0 : 0 < (n : ℝ) := hn_pos
      rw [show 2 * Real.pi * (105 / (n : ℝ)) * 19500000000000000000000000
          = (2 * Real.pi * 105 * 19500000000000000000000000) / (n : ℝ) by ring]
      rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 10 ^ 9)]
      -- 2π·105·1.95e25 ≤ n·(n/1e9)  i.e. multiply both sides by 1e9
      have hpi : Real.pi ≤ 3.15 := le_of_lt Real.pi_lt_d2
      have hkey : 2 * Real.pi * 105 * 19500000000000000000000000 * 10 ^ 9
          ≤ (16000000000000000000000000000000000000 : ℝ) := by
        nlinarith [hpi]
      nlinarith [hn2, hkey]
    linarith
  have hnum2 : 2 * Real.pi * |β| * ((n : ℝ) ^ 2 / 57120)
      = Real.pi * |β| * (n : ℝ) ^ 2 / (840 * 34) := by
    rw [show (57120 : ℝ) = 2 * 28560 by norm_num]
    rw [show (840 : ℝ) * 34 = 28560 by norm_num]
    field_simp <;> ring
  -- final assembly
  have hmain : ‖(∑ k ∈ Finset.range (n + 1), b k * z k)‖
      ≤ (n : ℝ) / (840 * 42) + (n : ℝ) / 10 ^ 9
        + Real.pi * |β| * (n : ℝ) ^ 2 / (840 * 34) := by
    have h1 : ‖(∑ k ∈ Finset.range (n + 1), b k * z k)‖
        ≤ ‖(∑ j ∈ Finset.range (n + 1), b j) * z n‖
          + ‖(∑ k ∈ Finset.range n,
              ((∑ j ∈ Finset.range (k + 1), b j) * (z (k + 1) - z k)))‖ := by
      rw [habel]
      exact norm_sub_le _ _
    have h2 : ‖(∑ j ∈ Finset.range (n + 1), b j) * z n‖ ≤ (n : ℝ) / (840 * 42) := by
      rw [norm_mul, hznorm1 n, mul_one]
      exact hBMend
    have h3 : ‖(∑ k ∈ Finset.range n,
          ((∑ j ∈ Finset.range (k + 1), b j) * (z (k + 1) - z k)))‖
        ≤ 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
            + ((600000000000000 : ℝ)) ^ 2 / 36960)
          + 2 * Real.pi * |β| * ((n : ℝ) ^ 2 / 57120) := by
      calc _ ≤ 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
            + ((600000000000000 : ℝ)) ^ 2 / 36960 + (n : ℝ) ^ 2 / 57120) := hT_bound
        _ = 2 * Real.pi * |β| * ((9000000010000000000000000 : ℝ)
            + ((600000000000000 : ℝ)) ^ 2 / 36960)
          + 2 * Real.pi * |β| * ((n : ℝ) ^ 2 / 57120) := by ring
    linarith [h1, h2, h3, hnum1, hnum2]
  calc ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = a then ArithmeticFunction.vonMangoldt k else 0)
          - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ) * z k)‖
      = ‖(∑ k ∈ Finset.range (n + 1), b k * z k)‖ := by rw [hSrep]
    _ ≤ (n : ℝ) * (1 / (10 ^ 9 : ℝ) + 1 / (840 * 42))
          + Real.pi * |β| * (n : ℝ) ^ 2 / (840 * 34) := by
        have h : (n : ℝ) * (1 / (10 ^ 9 : ℝ) + 1 / (840 * 42))
            = (n : ℝ) / 10 ^ 9 + (n : ℝ) / (840 * 42) := by ring
        rw [h]
        linarith [hmain]
