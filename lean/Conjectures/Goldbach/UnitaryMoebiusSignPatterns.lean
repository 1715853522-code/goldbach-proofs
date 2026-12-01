import Mathlib
import Conjectures.Goldbach.ArcMajorFloor

-- Generic part of the Mertens bootstrap (definitions muR, Mert, Rpsi, mb_l, mb_s and the lemmas up to
-- mb_T3): adapted from Conjectures.Cuts.Task489a40c6a852ca12aefaa364 (kewang0622).
section

namespace UMob

open Finset ArithmeticFunction

/-- the Moebius function as a real arithmetic function -/
noncomputable def muR : ArithmeticFunction ℝ := ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

theorem muR_apply (n : ℕ) : muR n = ((moebius n : ℤ) : ℝ) := rfl

/-- the Mertens function -/
noncomputable def Mert (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, muR n

/-- the Chebyshev remainder -/
noncomputable def Rpsi (N : ℕ) : ℝ := (∑ k ∈ Ioc 0 N, vonMangoldt k) - N

theorem muR_abs_le (n : ℕ) : |muR n| ≤ 1 := by
  rw [muR_apply]
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  have h' : ((|moebius n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  simpa [Int.cast_abs] using h'

theorem Mert_abs_le (N : ℕ) : |Mert N| ≤ N := by
  unfold Mert
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ n ∈ Ioc 0 N, (1:ℝ) := sum_le_sum fun n _ => muR_abs_le n
    _ = N := by simp

theorem Mert_succ (N : ℕ) : Mert (N+1) = Mert N + muR (N+1) := by
  unfold Mert
  rw [sum_Ioc_succ_top (Nat.zero_le N)]

theorem mu_mul_vonMangoldt (n : ℕ) : (muR * vonMangoldt) n = -muR n * Real.log n := by
  have hPmul : pmul muR ArithmeticFunction.log * (zeta : ArithmeticFunction ℝ) = -vonMangoldt := by
    apply ArithmeticFunction.ext
    intro m
    rw [coe_mul_zeta_apply]
    have h := sum_moebius_mul_log_eq (n := m)
    calc (∑ i ∈ m.divisors, (pmul muR ArithmeticFunction.log) i)
        = ∑ i ∈ m.divisors, ((moebius i : ℤ) : ℝ) * ArithmeticFunction.log i := by
          apply sum_congr rfl
          intro i _
          rfl
      _ = -vonMangoldt m := h
      _ = (-vonMangoldt) m := rfl
  have hQ : (muR * vonMangoldt) * (zeta : ArithmeticFunction ℝ) = vonMangoldt := by
    unfold muR
    rw [mul_assoc, vonMangoldt_mul_zeta, moebius_mul_log_eq_vonMangoldt]
  have hPQ : pmul muR ArithmeticFunction.log + muR * vonMangoldt = 0 := by
    calc pmul muR ArithmeticFunction.log + muR * vonMangoldt
        = (pmul muR ArithmeticFunction.log + muR * vonMangoldt) * 1 := (mul_one _).symm
      _ = (pmul muR ArithmeticFunction.log + muR * vonMangoldt) * ((zeta : ArithmeticFunction ℝ) * muR) := by
          unfold muR
          rw [coe_zeta_mul_coe_moebius]
      _ = ((pmul muR ArithmeticFunction.log + muR * vonMangoldt) * (zeta : ArithmeticFunction ℝ)) * muR :=
          (mul_assoc _ _ _).symm
      _ = 0 := by rw [add_mul, hPmul, hQ, neg_add_cancel, zero_mul]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hPQ
  have h2 : muR n * Real.log n + (muR * vonMangoldt) n = 0 := h
  linarith

/-- the low part of `Λ - 1` -/
noncomputable def rlo (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d < D ∧ d ≠ 0 then vonMangoldt d - 1 else 0, by simp⟩

/-- the high part of `Λ - 1` -/
noncomputable def rhi (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if D ≤ d ∧ d ≠ 0 then vonMangoldt d - 1 else 0, by simp⟩

theorem rlo_apply (D d : ℕ) : rlo D d = if d < D ∧ d ≠ 0 then vonMangoldt d - 1 else 0 := rfl

theorem rhi_apply (D d : ℕ) : rhi D d = if D ≤ d ∧ d ≠ 0 then vonMangoldt d - 1 else 0 := rfl

theorem vonMangoldt_split (D : ℕ) :
    (vonMangoldt : ArithmeticFunction ℝ) = (zeta : ArithmeticFunction ℝ) + rlo D + rhi D := by
  ext d
  rw [add_apply, add_apply, natCoe_apply, zeta_apply, rlo_apply, rhi_apply]
  by_cases h0 : d = 0
  · simp [h0]
  · by_cases hd : d < D
    · simp [h0, hd, not_le.mpr hd]
    · simp [h0, hd, not_lt.mp hd]

theorem sum_one_Ioc (N : ℕ) (hN : 1 ≤ N) : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℝ) n = 1 := by
  rw [sum_eq_single 1]
  · simp
  · intro b _ hb
    exact one_apply_ne hb
  · intro h
    exact absurd (mem_Ioc.mpr ⟨by norm_num, hN⟩) h

theorem sum_rhi (D J : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Ioc 0 J, rhi D d = if D ≤ J then Rpsi J - Rpsi (D-1) else 0 := by
  split_ifs with h
  · have h1 : ∑ d ∈ Ioc 0 J, rhi D d = ∑ d ∈ Ioc (D-1) J, (vonMangoldt d - 1) := by
      rw [← sum_Ioc_consecutive _ (Nat.zero_le (D-1)) (by omega : D-1 ≤ J)]
      have hz : ∑ d ∈ Ioc 0 (D-1), rhi D d = 0 := by
        apply sum_eq_zero
        intro d hd
        rw [rhi_apply, if_neg]
        intro hh
        have := (mem_Ioc.mp hd).2
        omega
      rw [hz, zero_add]
      apply sum_congr rfl
      intro d hd
      rw [rhi_apply, if_pos]
      have := (mem_Ioc.mp hd).1
      constructor <;> omega
    have h2 : ∀ K : ℕ, ∑ d ∈ Ioc 0 K, (vonMangoldt d - 1) = Rpsi K := by
      intro K
      unfold Rpsi
      rw [sum_sub_distrib]
      simp
    rw [h1, ← h2 J, ← h2 (D-1), ← sum_Ioc_consecutive _ (Nat.zero_le (D-1)) (by omega : D-1 ≤ J)]
    ring
  · apply sum_eq_zero
    intro d hd
    rw [rhi_apply, if_neg]
    intro hh
    have := (mem_Ioc.mp hd).2
    omega

/-- Abel summation for the logarithmic weight -/
theorem Mert_log_abel (N : ℕ) (hN : 1 ≤ N) :
    Mert N * Real.log N = (∑ n ∈ Ioc 0 N, muR n * Real.log n) +
      ∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Mert, Ioc_self]
  | succ N hN ih =>
    rw [Mert_succ, sum_Ioc_succ_top (Nat.zero_le N), Nat.add_sub_cancel]
    have h1 : ∑ n ∈ Ioc 0 N, Mert n * (Real.log ((n:ℝ)+1) - Real.log n) =
        (∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n)) + Mert N * (Real.log ((N:ℝ)+1) - Real.log N) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      rw [sum_Ioc_succ_top (Nat.zero_le M), Nat.add_sub_cancel]
    rw [h1]
    push_cast
    linear_combination ih

/-- the basic inequality behind the bootstrap -/
theorem Mert_log_ineq (N D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N) :
    |Mert N| * Real.log N ≤ (∑ n ∈ Ioc 0 (N-1), |Mert n| / n) + 1
      + (∑ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)|)
      + ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) := by
  have hN : 1 ≤ N := hD.trans hDN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  -- the weighted sum
  have hA : ∑ n ∈ Ioc 0 N, (muR * rlo D) n = ∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d) := by
    rw [mul_comm, sum_Ioc_mul_eq_sum_sum]
    have hsub : Ioc 0 (D-1) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (by omega)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro d _
      rfl
    · intro d _ hd
      have : rlo D d = 0 := by
        rw [rlo_apply, if_neg]
        intro hh
        apply hd
        have := hh.1
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [this, zero_mul]
  have hB : ∑ n ∈ Ioc 0 N, (muR * rhi D) n = ∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1)) := by
    rw [sum_Ioc_mul_eq_sum_sum]
    have hsub : Ioc 0 (N/D) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (Nat.div_le_self N D)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro k hk
      rw [sum_rhi D (N/k) hD, if_pos]
      obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
      rw [Nat.le_div_iff_mul_le hk1]
      have := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp hk2
      rw [mul_comm]; exact this
    · intro k hk hk'
      rw [sum_rhi D (N/k) hD, if_neg, mul_zero]
      intro hh
      apply hk'
      obtain ⟨hk1, _⟩ := mem_Ioc.mp hk
      have := (Nat.le_div_iff_mul_le hk1).mp hh
      exact mem_Ioc.mpr ⟨hk1, (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by rw [mul_comm]; exact this)⟩
  have hsum : ∑ n ∈ Ioc 0 N, muR n * Real.log n =
      -(1 + (∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)) + ∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1))) := by
    have h1 : ∑ n ∈ Ioc 0 N, muR n * Real.log n = -∑ n ∈ Ioc 0 N, (muR * vonMangoldt) n := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro n _
      rw [mu_mul_vonMangoldt]; ring
    have h2 : muR * vonMangoldt = 1 + muR * rlo D + muR * rhi D := by
      conv_lhs => rw [vonMangoldt_split D]
      rw [mul_add, mul_add]
      unfold muR
      rw [coe_moebius_mul_coe_zeta]
    rw [h1, h2]
    simp only [add_apply]
    rw [sum_add_distrib, sum_add_distrib, sum_one_Ioc N hN, hA, hB]
  have habel := Mert_log_abel N hN
  rw [hsum] at habel
  have e : |Mert N| * Real.log N = |Mert N * Real.log N| := by rw [abs_mul, abs_of_nonneg hlogN]
  rw [e, habel]
  -- the three bounds
  have b1 : |∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n)| ≤ ∑ n ∈ Ioc 0 (N-1), |Mert n| / n := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    rw [abs_mul, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : Real.log ((n:ℝ)+1) - Real.log n = Real.log (((n:ℝ)+1)/n) := by
      rw [Real.log_div (by positivity) hn0.ne']
    rw [h1]
    have h2 : 0 ≤ Real.log (((n:ℝ)+1)/n) := Real.log_nonneg (by rw [le_div_iff₀ hn0]; linarith)
    rw [abs_of_nonneg h2]
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+1)/n by positivity)
    have h4 : ((n:ℝ)+1)/n - 1 = (n:ℝ)⁻¹ := by
      field_simp
      ring
    linarith
  have b2 : |∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)| ≤ ∑ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro d _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [rlo_apply]
    have hv : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; linarith
  have b3 : |∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1))| ≤ ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    calc
      _ ≤ 1 * |Rpsi (N/k) - Rpsi (D-1)| := mul_le_mul_of_nonneg_right (muR_abs_le k) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_sub _ _
  have t1 := abs_add_le (-(1 + (∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)) + ∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1))))
    (∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n))
  rw [abs_neg] at t1
  have t2 := abs_add_le (1 + ∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)) (∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1)))
  have t3 := abs_add_le (1:ℝ) (∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d))
  rw [abs_one] at t3
  linarith

end UMob

end
section

namespace UMob

open Finset ArithmeticFunction Filter

/-- the harmonic sum (from the harmonic number bound of Mathlib) -/
theorem mb_harm (Y : ℕ) : ∑ q ∈ Finset.Icc 1 Y, (q:ℝ)⁻¹ ≤ 1 + Real.log (Y+1) := by
  have h1 := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  rcases Nat.eq_zero_or_pos Y with h0 | h0
  · subst h0
    simp
  · have h2 : Real.log (Y:ℝ) ≤ Real.log ((Y:ℝ)+1) :=
      Real.log_le_log (by exact_mod_cast h0) (by linarith)
    linarith

/-- the logarithmic scale -/
noncomputable def mb_l (n : ℕ) : ℝ := Real.log ((n:ℝ)+3)

/-- the square root of the logarithmic scale -/
noncomputable def mb_s (n : ℕ) : ℝ := Real.sqrt (mb_l n)

theorem mb_l_gt (n : ℕ) : 1 < mb_l n := by
  unfold mb_l
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem mb_l_mono {n m : ℕ} (h : n ≤ m) : mb_l n ≤ mb_l m := by
  unfold mb_l
  apply Real.log_le_log (by positivity)
  have : (n:ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem mb_s_ge (n : ℕ) : 1 ≤ mb_s n := by
  unfold mb_s
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_of_lt (mb_l_gt n))

theorem mb_s_sq (n : ℕ) : mb_s n ^ 2 = mb_l n := Real.sq_sqrt (by have := mb_l_gt n; linarith)

theorem mb_s_mono {n m : ℕ} (h : n ≤ m) : mb_s n ≤ mb_s m := Real.sqrt_le_sqrt (mb_l_mono h)

theorem mb_s_le_l (n : ℕ) : mb_s n ≤ mb_l n := by
  have h1 := mb_s_ge n
  have h2 := mb_s_sq n
  nlinarith

theorem mb_s_half {N m : ℕ} (h : N ≤ (m+3)^2) : mb_s N ≤ 2 * mb_s m := by
  have h1 : mb_l N ≤ 4 * mb_l m := by
    unfold mb_l
    have hm : (3:ℝ) ≤ (m:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (N:ℝ)+3 ≤ ((m:ℝ)+3)^4 := by
      have h0 : (N:ℝ) ≤ ((m:ℝ)+3)^2 := by exact_mod_cast h
      have hy : (9:ℝ) ≤ ((m:ℝ)+3)^2 := by nlinarith
      have e : ((m:ℝ)+3)^4 = (((m:ℝ)+3)^2)^2 := by ring
      rw [e]
      nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  unfold mb_s
  have h4 : Real.sqrt (4 * mb_l m) = 2 * Real.sqrt (mb_l m) := by
    rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt h1

theorem mb_sum_inv_sqrt (K : ℕ) : ∑ k ∈ Ioc 0 K, 1/Real.sqrt k ≤ 2*Real.sqrt K := by
  induction K with
  | zero => simp [Ioc_self]
  | succ K ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le K)]
    have h1 : (0:ℝ) < Real.sqrt ((K+1 : ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Real.sqrt (K:ℝ) ≤ Real.sqrt ((K+1 : ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have h3 : Real.sqrt ((K+1 : ℕ):ℝ)^2 = (K:ℝ)+1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have h4 : Real.sqrt (K:ℝ)^2 = (K:ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    have h5 : 1/Real.sqrt ((K+1 : ℕ):ℝ) ≤ 2*(Real.sqrt ((K+1 : ℕ):ℝ) - Real.sqrt (K:ℝ)) := by
      rw [div_le_iff₀ h1]
      nlinarith [Real.sqrt_nonneg (K:ℝ), sq_nonneg (Real.sqrt ((K+1 : ℕ):ℝ) - Real.sqrt (K:ℝ))]
    linarith

theorem mb_T1 (j : ℕ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) (N : ℕ) :
    ∑ n ∈ Ioc 0 (N-1), |Mert n| / n ≤ c * Real.sqrt N + c * 2^j * N / mb_s N ^ j := by
  have hsN : 0 < mb_s N ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge N)) j
  have hterm : ∀ n ∈ Ioc 0 (N-1), |Mert n| / n ≤
      c * (if (n+3)^2 < N then 1 else 0) + c * 2^j / mb_s N ^ j := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < mb_s n ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge n)) j
    have h1 : |Mert n| / n ≤ c / mb_s n ^ j := by
      rw [div_le_iff₀ hn0]
      calc _ ≤ c * n / mb_s n ^ j := hM n
        _ = _ := by ring
    split_ifs with hlt
    · have h2 : c / mb_s n ^ j ≤ c := div_le_self hc (one_le_pow₀ (mb_s_ge n))
      have h3 : 0 ≤ c * 2^j / mb_s N ^ j := by positivity
      linarith
    · have h2 : mb_s N ≤ 2 * mb_s n := mb_s_half (not_lt.mp hlt)
      have h3 : mb_s N ^ j ≤ 2^j * mb_s n ^ j := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [mb_s_ge N]) h2 j
      have h4 : c / mb_s n ^ j ≤ c * 2^j / mb_s N ^ j := by
        rw [div_le_div_iff₀ hsn hsN]
        nlinarith
      linarith
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hcount : ∑ n ∈ Ioc 0 (N-1), (if (n+3)^2 < N then (1:ℝ) else 0) ≤ Real.sqrt N := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Ioc 0 (N-1)).filter (fun n => (n+3)^2 < N) ⊆ Ioc 0 (Nat.sqrt N) := by
      intro n hn
      obtain ⟨h1, h2⟩ := mem_filter.mp hn
      refine mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1, ?_⟩
      rw [Nat.le_sqrt]
      nlinarith
    have h1 := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h1
    calc (((Ioc 0 (N-1)).filter (fun n => (n+3)^2 < N)).card : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast h1
      _ ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hcard : ((Ioc 0 (N-1)).card : ℝ) ≤ N := by
    rw [Nat.card_Ioc]
    have : N - 1 - 0 ≤ N := by omega
    exact_mod_cast this
  have h0 : 0 ≤ c * 2^j / mb_s N ^ j := by positivity
  have e : c * 2^j * N / mb_s N ^ j = N * (c * 2^j / mb_s N ^ j) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hcount hc
  have := mul_le_mul_of_nonneg_right hcard h0
  linarith

theorem mb_T3 (j : ℕ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) (N D : ℕ)
    (hD : 1 ≤ D) (hDN : D^2 ≤ N) :
    ∑ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)| ≤
      (1 + Real.log D)^2 * (c * 2^j * N / mb_s N ^ j) := by
  have hsN : 0 < mb_s N ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge N)) j
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have hterm : ∀ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)| ≤
      (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) * (d:ℝ)⁻¹ := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
    have h1 : vonMangoldt d + 1 ≤ 1 + Real.log D := by
      have h2 : vonMangoldt d ≤ Real.log d := vonMangoldt_le_log
      have h3 : Real.log d ≤ Real.log D := Real.log_le_log hd0 (by exact_mod_cast (by omega : d ≤ D))
      linarith
    have hm : N ≤ (N/d+3)^2 := by
      have h4 := Nat.lt_mul_div_succ N hd1
      have h5 : D ≤ N/d := by
        by_contra hcon
        have h6 : N/d + 1 ≤ D := by omega
        have h7 : d * (N/d + 1) ≤ (D-1) * D := Nat.mul_le_mul hd2 h6
        have h8 : (D-1) * D ≤ D * D := Nat.mul_le_mul_right D (Nat.sub_le D 1)
        have h9 : D^2 = D*D := sq D
        linarith
      have h10 : d * (N/d + 1) ≤ (N/d) * (N/d + 1) := Nat.mul_le_mul_right _ (by omega)
      have h11 : (N/d) * (N/d + 1) ≤ (N/d + 3)^2 := by
        calc (N/d) * (N/d + 1) ≤ (N/d + 3) * (N/d + 3) := Nat.mul_le_mul (by omega) (by omega)
          _ = (N/d + 3)^2 := (sq _).symm
      linarith
    have hsm : 0 < mb_s (N/d) ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge _)) j
    have h6 : mb_s N ^ j ≤ 2^j * mb_s (N/d) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [mb_s_ge N]) (mb_s_half hm) j
    have h7 : |Mert (N/d)| ≤ c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹ := by
      apply (hM (N/d)).trans
      have h8 : ((N/d : ℕ):ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
      have h9 : c * ((N/d : ℕ):ℝ) / mb_s (N/d) ^ j ≤ c * ((N:ℝ)/d) / mb_s (N/d) ^ j := by gcongr
      apply h9.trans
      rw [div_le_iff₀ hsm]
      have h10 : c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹ * mb_s (N/d) ^ j =
          (c * ((N:ℝ)/d)) * ((2^j * mb_s (N/d) ^ j) / mb_s N ^ j) := by
        field_simp
      rw [h10]
      have h11 : 1 ≤ (2^j * mb_s (N/d) ^ j) / mb_s N ^ j := by
        rw [le_div_iff₀ hsN, one_mul]; exact h6
      have h12 : 0 ≤ c * ((N:ℝ)/d) := by positivity
      nlinarith
    have h13 : 0 ≤ c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹ := by positivity
    calc
      _ ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹) :=
        mul_le_mul h1 h7 (abs_nonneg _) (by linarith)
      _ = _ := by ring
  apply (sum_le_sum hterm).trans
  rw [← mul_sum]
  have hharm : ∑ d ∈ Ioc 0 (D-1), (d:ℝ)⁻¹ ≤ 1 + Real.log D := by
    have h1 := mb_harm (D-1)
    have h2 : ((D-1 : ℕ):ℝ) + 1 = D := by
      rw [Nat.cast_sub hD]; simp
    rw [h2] at h1
    exact h1
  have h0 : 0 ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) := by positivity
  calc
    _ ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) * (1 + Real.log D) := mul_le_mul_of_nonneg_left hharm h0
    _ = _ := by ring

end UMob

end

-- New definitions of the sign pattern proof.
namespace UMob

open Finset ArithmeticFunction

/-- the sign of the number of distinct prime factors -/
def g (n : ℕ) : ℤ := (-1 : ℤ) ^ (n.primeFactors.card)

/-- the sign of the pair `(x, N - x)` -/
def ps (N x : ℕ) : ℤ := g x * g (N - x)

/-- the number of `a` in `[1, N - 1]` whose pair has the sign `σ` -/
def PP (N : ℕ) (σ : ℤ) : ℕ := ((Finset.Icc 1 (N - 1)).filter (fun a : ℕ => g a * g (N - a) = σ)).card

/-- the number of `a` in `[1, N - 1]` with the sign pattern `(s, t)` -/
def RR (N : ℕ) (s t : ℤ) : ℕ :=
  ((Finset.Icc 1 (N - 1)).filter (fun a : ℕ => g a = s ∧ g (N - a) = t)).card

/-- the summatory function of the sign -/
def SS (n : ℕ) : ℤ := ∑ a ∈ Finset.Ioc 0 n, g a

/-- half of `q + 1` -/
def hh (q : ℕ) : ℕ := (q + 1) / 2

/-- the cofactor `u = (N - A) / q ^ 2` of the construction -/
def uu (N q A : ℕ) : ℕ := (N - A) / q ^ 2

/-- the first member `q h u` of the second pair -/
def x2 (N q A : ℕ) : ℕ := q * hh q * uu N q A

/-- the first member `2 v` of the third pair, `v = N - q h u` -/
def x3 (N q A : ℕ) : ℕ := 2 * (N - x2 N q A)

/-- the first member `(q + 1) A` of the fourth pair -/
def x4 (q A : ℕ) : ℕ := (q + 1) * A

/-- the admissible `A`: in the class of `N` modulo `q ^ 2`, with `(q + 1) A < N` -/
def setA (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun A : ℕ => A % q ^ 2 = N % q ^ 2 ∧ (q + 1) * A < N)

/-- the sign as a real arithmetic function -/
noncomputable def gA : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ((g n : ℤ) : ℝ), by simp⟩

/-- the convolution of the sign with the constant one -/
noncomputable def kapA : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * gA

theorem gA_apply (n : ℕ) : gA n = if n = 0 then 0 else ((g n : ℤ) : ℝ) := rfl

end UMob

namespace UMob
open Finset ArithmeticFunction

/-- the error term of the trivial character modulo one is the Chebyshev remainder -/
theorem psi_err (N : ℕ) :
    OAI.LargePrimeGaps.primeCharacterError (N : ℝ) (1 : DirichletCharacter ℂ 1)
      = ((Rpsi N : ℝ) : ℂ) := by
  unfold OAI.LargePrimeGaps.primeCharacterError OAI.LargePrimeGaps.primeCharacterPrefix
  rw [if_pos rfl, Nat.floor_natCast]
  unfold Rpsi
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]

/-- the Siegel-Walfisz theorem at the modulus one: the prime number theorem with the saving `log ^ 20` -/
theorem psi_large : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, 3 ≤ N₁ ∧
    ∀ N : ℕ, N₁ ≤ N → |Rpsi N| ≤ M * N / Real.log (N : ℝ) ^ 20 := by
  obtain ⟨M, hM, x₀, hx₀, hb⟩ := OAI.LargePrimeGaps.siegelWalfisz 20 1 (by norm_num) (by norm_num)
  refine ⟨M, hM, max ⌈x₀⌉₊ 3, le_max_right _ _, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNx : x₀ ≤ (N : ℝ) := by
    have h1 : ⌈x₀⌉₊ ≤ N := le_trans (le_max_left _ _) hN
    have h2 : ((⌈x₀⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    exact le_trans (Nat.le_ceil x₀) h2
  have hN3r : (3:ℝ) ≤ N := by exact_mod_cast hN3
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hd : ((1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    simpa using hlog1
  have h := hb (N : ℝ) hNx 1 (by norm_num) hd (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
  rw [psi_err, Complex.norm_real, Real.norm_eq_abs] at h
  have e : Real.log (N : ℝ) ^ (-(20:ℝ)) = (Real.log (N : ℝ) ^ 20)⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
    congr 1
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 20
  rw [e] at h
  rw [div_eq_mul_inv]
  exact h

/-- a crude bound for every `N` -/
theorem psi_small (N : ℕ) : |Rpsi N| ≤ 2 * N * mb_l N := by
  have h1 : ∑ k ∈ Ioc 0 N, vonMangoldt k ≤ N * mb_l N := by
    calc ∑ k ∈ Ioc 0 N, vonMangoldt k ≤ ∑ k ∈ Ioc 0 N, mb_l N := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
          have h2 : vonMangoldt k ≤ Real.log k := vonMangoldt_le_log
          have h3 : Real.log (k : ℝ) ≤ mb_l N := by
            unfold mb_l
            apply Real.log_le_log (by exact_mod_cast hk1)
            have : (k : ℝ) ≤ N := by exact_mod_cast hk2
            linarith
          linarith
      _ = N * mb_l N := by simp
  have h0 : 0 ≤ ∑ k ∈ Ioc 0 N, vonMangoldt k := Finset.sum_nonneg fun k _ => vonMangoldt_nonneg
  have hl := mb_l_gt N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hNl : (N : ℝ) * 1 ≤ N * mb_l N := mul_le_mul_of_nonneg_left hl.le hN
  unfold Rpsi
  rw [abs_le]
  constructor
  · linarith
  · linarith

theorem psi_global : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |Rpsi N| ≤ C * N / mb_l N ^ 20 := by
  obtain ⟨M, hM, N₁, hN₁, hb⟩ := psi_large
  have hl1 : 0 < mb_l N₁ := lt_trans one_pos (mb_l_gt N₁)
  have hK : 0 < mb_l N₁ ^ 21 := pow_pos hl1 21
  have hM2 : 0 < M * 2 ^ 20 := mul_pos hM (by norm_num)
  refine ⟨M * 2 ^ 20 + 2 * mb_l N₁ ^ 21, by linarith, fun N => ?_⟩
  have hl : 0 < mb_l N := lt_trans one_pos (mb_l_gt N)
  have hlpos : 0 < mb_l N ^ 20 := pow_pos hl 20
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [le_div_iff₀ hlpos]
  rcases lt_or_ge N N₁ with hlt | hge
  · have h1 := psi_small N
    have h2 : mb_l N ≤ mb_l N₁ := mb_l_mono hlt.le
    have h3 : mb_l N ^ 21 ≤ mb_l N₁ ^ 21 := pow_le_pow_left₀ hl.le h2 21
    have h4 : 2 * (N : ℝ) * mb_l N ^ 21 ≤ 2 * (N : ℝ) * mb_l N₁ ^ 21 :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : 0 ≤ M * 2 ^ 20 * N := mul_nonneg hM2.le hN0
    calc |Rpsi N| * mb_l N ^ 20 ≤ 2 * N * mb_l N * mb_l N ^ 20 :=
          mul_le_mul_of_nonneg_right h1 hlpos.le
      _ = 2 * N * mb_l N ^ 21 := by ring
      _ ≤ 2 * N * mb_l N₁ ^ 21 := h4
      _ ≤ (M * 2 ^ 20 + 2 * mb_l N₁ ^ 21) * N := by linarith
  · have h1 := hb N hge
    have hN3 : (3:ℝ) ≤ N := by exact_mod_cast le_trans hN₁ hge
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hlog20 : 0 < Real.log (N : ℝ) ^ 20 := pow_pos hlogpos 20
    have h2 : mb_l N ≤ 2 * Real.log (N : ℝ) := by
      unfold mb_l
      have h3 : (N : ℝ) + 3 ≤ (N : ℝ) ^ 2 := by nlinarith
      have h4 := Real.log_le_log (by linarith) h3
      rw [Real.log_pow] at h4
      push_cast at h4
      linarith
    have h5 : mb_l N ^ 20 ≤ 2 ^ 20 * Real.log (N : ℝ) ^ 20 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hl.le h2 20
    have h6 : |Rpsi N| * Real.log (N : ℝ) ^ 20 ≤ M * N := by
      rw [← le_div_iff₀ hlog20]
      exact h1
    have h7 : 0 ≤ 2 * mb_l N₁ ^ 21 * N := mul_nonneg (by linarith) hN0
    calc |Rpsi N| * mb_l N ^ 20 ≤ |Rpsi N| * (2 ^ 20 * Real.log (N : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = 2 ^ 20 * (|Rpsi N| * Real.log (N : ℝ) ^ 20) := by ring
      _ ≤ 2 ^ 20 * (M * N) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ ≤ (M * 2 ^ 20 + 2 * mb_l N₁ ^ 21) * N := by linarith
end UMob

namespace UMob
open Finset ArithmeticFunction

-- The fourth term of the Mertens bootstrap under a psi bound with a power of the logarithm saved:
-- adapted from mb_T4 of Conjectures.Cuts.Task489a40c6a852ca12aefaa364 (kewang0622).

/-- the harmonic sum over `k ≤ N / D` -/
theorem mt4_harm (N D : ℕ) : ∑ k ∈ Ioc 0 (N/D), (k:ℝ)⁻¹ ≤ 2 * mb_l N := by
  have h1 : ∑ k ∈ Ioc 0 (N/D), (k:ℝ)⁻¹ ≤ 1 + Real.log (((N/D : ℕ):ℝ)+1) := mb_harm (N/D)
  have h2 : Real.log (((N/D : ℕ):ℝ)+1) ≤ mb_l N := by
    unfold mb_l
    apply Real.log_le_log (by positivity)
    have h3 : ((N/D : ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.div_le_self N D
    linarith
  have h4 := mb_l_gt N
  linarith

/-- the count of the second terms -/
theorem mt4_count (N D : ℕ) : ((N/D : ℕ):ℝ) * ((D-1 : ℕ):ℝ) ≤ (N:ℝ) := by
  have h3 : (N/D) * (D-1) ≤ N :=
    le_trans (Nat.mul_le_mul_left _ (Nat.sub_le D 1)) (Nat.div_mul_le_self N D)
  exact_mod_cast h3

theorem mert_T4 (C : ℝ) (hC : 0 ≤ C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * N / mb_l N ^ 20) (N D : ℕ)
    (hD : 1 ≤ D) :
    ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) ≤ 3 * C * N * mb_l N / mb_l (D-1) ^ 20 := by
  have hl1 : 1 < mb_l (D-1) := mb_l_gt (D-1)
  have hl0 : 0 < mb_l (D-1) := by linarith
  have hL : 0 < mb_l (D-1) ^ 20 := pow_pos hl0 20
  have hlN : 1 < mb_l N := mb_l_gt N
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hcoef : 0 ≤ C * N / mb_l (D-1) ^ 20 := div_nonneg (mul_nonneg hC hN0) hL.le
  have hterm : ∀ k ∈ Ioc 0 (N/D), |Rpsi (N/k)| + |Rpsi (D-1)| ≤
      C * N / mb_l (D-1) ^ 20 * (k:ℝ)⁻¹ + C * ((D-1 : ℕ):ℝ) / mb_l (D-1) ^ 20 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have hkD : k * D ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hk2
    have hDk : D ≤ N/k := (Nat.le_div_iff_mul_le hk1).mpr (by rw [Nat.mul_comm]; exact hkD)
    have a1 : |Rpsi (N/k)| ≤ C * N / mb_l (D-1) ^ 20 * (k:ℝ)⁻¹ := by
      apply (hpsi (N/k)).trans
      have h1 : ((N/k : ℕ):ℝ) ≤ (N:ℝ)/k := Nat.cast_div_le
      have h2 : mb_l (D-1) ^ 20 ≤ mb_l (N/k) ^ 20 :=
        pow_le_pow_left₀ hl0.le (mb_l_mono (by omega)) 20
      have h3 : C * ((N/k : ℕ):ℝ) ≤ C * ((N:ℝ)/k) := mul_le_mul_of_nonneg_left h1 hC
      have h4 : 0 ≤ C * ((N:ℝ)/k) := mul_nonneg hC (div_nonneg hN0 hk0.le)
      calc C * ((N/k : ℕ):ℝ) / mb_l (N/k) ^ 20 ≤ C * ((N:ℝ)/k) / mb_l (N/k) ^ 20 :=
            div_le_div_of_nonneg_right h3 (le_trans hL.le h2)
        _ ≤ C * ((N:ℝ)/k) / mb_l (D-1) ^ 20 := div_le_div_of_nonneg_left h4 hL h2
        _ = C * N / mb_l (D-1) ^ 20 * (k:ℝ)⁻¹ := by
            rw [div_eq_mul_inv (N:ℝ) (k:ℝ)]
            ring
    have a2 : |Rpsi (D-1)| ≤ C * ((D-1 : ℕ):ℝ) / mb_l (D-1) ^ 20 := hpsi (D-1)
    linarith
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have h1 := mt4_harm N D
  have t1 : C * N / mb_l (D-1) ^ 20 * ∑ k ∈ Ioc 0 (N/D), (k:ℝ)⁻¹ ≤
      C * N / mb_l (D-1) ^ 20 * (2 * mb_l N) := mul_le_mul_of_nonneg_left h1 hcoef
  have h2 := mt4_count N D
  have t2 : ((N/D : ℕ):ℝ) * (C * ((D-1 : ℕ):ℝ) / mb_l (D-1) ^ 20) ≤
      C * N / mb_l (D-1) ^ 20 * mb_l N := by
    have e2 : ((N/D : ℕ):ℝ) * (C * ((D-1 : ℕ):ℝ) / mb_l (D-1) ^ 20) =
        C / mb_l (D-1) ^ 20 * (((N/D : ℕ):ℝ) * ((D-1 : ℕ):ℝ)) := by ring
    have h4 : 0 ≤ C / mb_l (D-1) ^ 20 := div_nonneg hC hL.le
    have h5 : C / mb_l (D-1) ^ 20 * (((N/D : ℕ):ℝ) * ((D-1 : ℕ):ℝ)) ≤ C / mb_l (D-1) ^ 20 * N :=
      mul_le_mul_of_nonneg_left h2 h4
    have h6 : C / mb_l (D-1) ^ 20 * N = C * N / mb_l (D-1) ^ 20 := by ring
    have h7 : C * N / mb_l (D-1) ^ 20 * 1 ≤ C * N / mb_l (D-1) ^ 20 * mb_l N :=
      mul_le_mul_of_nonneg_left hlN.le hcoef
    rw [e2]
    linarith
  have e3 : 3 * C * N * mb_l N / mb_l (D-1) ^ 20 =
      C * N / mb_l (D-1) ^ 20 * (2 * mb_l N) + C * N / mb_l (D-1) ^ 20 * mb_l N := by ring
  rw [e3]
  linarith
end UMob

namespace UMob
open Finset ArithmeticFunction
open Filter

-- One step of the Mertens bootstrap under a psi bound with a power of the logarithm saved:
-- adapted from mb_ev1, mb_ev3, mb_step of Conjectures.Cuts.Task489a40c6a852ca12aefaa364 (kewang0622).
-- The cut is D = floor (exp r) + 1 with r = sqrt (mb_s N).

/-- what is needed of a large `N` -/
theorem ms_ev : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ 16 ≤ mb_l N ∧ mb_l N ^ 4 ≤ Real.sqrt N := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound (show (0:ℝ) < 1/2 by norm_num)
  have hc : Tendsto (fun N : ℕ => (N:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => mb_l N) atTop atTop := by
    unfold mb_l
    exact Real.tendsto_log_atTop.comp hc
  filter_upwards [hc.eventually h, eventually_ge_atTop 16, hl.eventually_ge_atTop 16]
    with N hN hN16 hl16
  refine ⟨hN16, hl16, ?_⟩
  have hN0 : (16:ℝ) ≤ N := by exact_mod_cast hN16
  have hl0 : 0 ≤ mb_l N := by linarith
  have h1 : mb_l N ^ 8 ≤ 1/2 * ((N:ℝ)+3) := by
    have hl' : 0 ≤ Real.log ((N:ℝ)+3) := hl0
    have h2 : ‖Real.log ((N:ℝ)+3) ^ 8‖ ≤ 1/2 * ‖(N:ℝ)+3‖ := hN
    rw [Real.norm_of_nonneg (pow_nonneg hl' _), Real.norm_of_nonneg (by positivity)] at h2
    exact h2
  have h2 : (mb_l N ^ 4)^2 ≤ N := by
    have e : (mb_l N ^ 4)^2 = mb_l N ^ 8 := by ring
    rw [e]
    linarith
  exact Real.le_sqrt_of_sq_le h2

/-- the logarithm of `N` against the scale -/
theorem ms_logN (N : ℕ) (hN : 16 ≤ N) : mb_l N / 2 ≤ Real.log N := by
  have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N:ℝ)+3 ≤ (N:ℝ)^2 := by nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  unfold mb_l
  linarith

/-- the cut `D = ⌊exp r⌋₊ + 1` -/
theorem ms_floor (r : ℝ) (hr : 1 ≤ r) :
    ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 2 * Real.exp r ∧ r ≤ mb_l (D - 1) := by
  have he : 0 < Real.exp r := Real.exp_pos r
  have h1 : Real.exp r < (⌊Real.exp r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (⌊Real.exp r⌋₊ : ℝ) ≤ Real.exp r := Nat.floor_le he.le
  have h3 : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
  refine ⟨⌊Real.exp r⌋₊ + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · push_cast
    linarith
  · rw [Nat.add_sub_cancel]
    unfold mb_l
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith

/-- the square of the cut is at most `N`, in real variables -/
theorem ms_sq (r s l x d : ℝ) (hr1 : 1 ≤ r) (hr2 : r ^ 2 = s) (hs2 : s ^ 2 = l) (hs4 : 4 ≤ s)
    (hx : 16 ≤ x) (hexp : Real.exp l = x + 3) (hd0 : 0 ≤ d) (hd : d ≤ 2 * Real.exp r) :
    d ^ 2 ≤ x := by
  have hrs : r ≤ s := by
    have h1 : r * 1 ≤ r * r := mul_le_mul_of_nonneg_left hr1 (by linarith)
    have h2 : r ^ 2 = r * r := sq r
    linarith
  have hsl : 4 * s ≤ l := by
    have h1 : 4 * s ≤ s * s := mul_le_mul_of_nonneg_right hs4 (by linarith)
    have h2 : s ^ 2 = s * s := sq s
    linarith
  have h2r : r + r + 4 ≤ l := by linarith
  have h3 : Real.exp (r + r + 4) ≤ x + 3 := by
    rw [← hexp]
    exact Real.exp_le_exp.mpr h2r
  rw [Real.exp_add, Real.exp_add] at h3
  have h4 : (4:ℝ) + 1 ≤ Real.exp 4 := Real.add_one_le_exp 4
  have he : 0 < Real.exp r := Real.exp_pos r
  have hee : 0 ≤ Real.exp r * Real.exp r := mul_nonneg he.le he.le
  have h5 : Real.exp r * Real.exp r * 5 ≤ Real.exp r * Real.exp r * Real.exp 4 :=
    mul_le_mul_of_nonneg_left (by linarith) hee
  have h6 : d ^ 2 ≤ (2 * Real.exp r) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have h7 : (2 * Real.exp r) ^ 2 = 4 * (Real.exp r * Real.exp r) := by ring
  linarith

/-- the logarithm of the cut, in real variables -/
theorem ms_log (r s d : ℝ) (hr1 : 1 ≤ r) (hr2 : r ^ 2 = s) (hd1 : 1 ≤ d)
    (hd : d ≤ 2 * Real.exp r) : (1 + Real.log d) ^ 2 ≤ 9 * s := by
  have he : 0 < Real.exp r := Real.exp_pos r
  have h1 : Real.log d ≤ r + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have h2 : (1:ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    have h3 : Real.exp r * 2 ≤ Real.exp r * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    linarith
  have h4 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have h5 : 1 + Real.log d ≤ 3 * r := by linarith
  have h6 : (1 + Real.log d) ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
  have h7 : (3 * r) ^ 2 = 9 * r ^ 2 := by ring
  rw [h7, hr2] at h6
  exact h6

/-- the saving of the fourth term, in real variables -/
theorem ms_pow (r s l m : ℝ) (hr1 : 1 ≤ r) (hr2 : r ^ 2 = s) (hs2 : s ^ 2 = l) (hm : r ≤ m) :
    l * s ^ 8 ≤ m ^ 20 := by
  have h1 : r ^ 20 ≤ m ^ 20 := pow_le_pow_left₀ (by linarith) hm 20
  have h2 : l * s ^ 8 = r ^ 20 := by
    rw [← hs2, ← hr2]
    ring
  rw [h2]
  exact h1

/-- the cut and its four properties -/
theorem ms_cut (N : ℕ) (hN : 16 ≤ N) (hl : 16 ≤ mb_l N) :
    ∃ D : ℕ, 1 ≤ D ∧ D ^ 2 ≤ N ∧ (1 + Real.log D) ^ 2 ≤ 9 * mb_s N ∧
      mb_l N * mb_s N ^ 8 ≤ mb_l (D - 1) ^ 20 := by
  have hs1 : 1 ≤ mb_s N := mb_s_ge N
  have hs2 : mb_s N ^ 2 = mb_l N := mb_s_sq N
  have hs0 : 0 ≤ mb_s N := by linarith
  have hs4 : 4 ≤ mb_s N := by
    unfold mb_s
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hl)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (mb_s N) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = mb_s N := by
    rw [hr]
    exact Real.sq_sqrt hs0
  have hr1 : 1 ≤ r := by
    rw [hr, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hs1
  obtain ⟨D, hD1, hDhi, hDlo⟩ := ms_floor r hr1
  have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hD1r : (1:ℝ) ≤ D := by exact_mod_cast hD1
  have hexp : Real.exp (mb_l N) = (N:ℝ) + 3 := by
    unfold mb_l
    exact Real.exp_log (by positivity)
  refine ⟨D, hD1, ?_, ?_, ?_⟩
  · have h := ms_sq r (mb_s N) (mb_l N) N D hr1 hr2 hs2 hs4 hNr hexp (Nat.cast_nonneg D) hDhi
    exact_mod_cast h
  · exact ms_log r (mb_s N) D hr1 hr2 hD1r hDhi
  · exact ms_pow r (mb_s N) (mb_l N) (mb_l (D - 1)) hr1 hr2 hs2 hDlo

/-- the fourth term against the scale, in real variables -/
theorem ms_t4 (C x l Y M : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) (hY : 0 < Y) (hM : l * Y ≤ M)
    (hM0 : 0 < M) : 3 * C * x * l / M ≤ 3 * C * (x / Y) := by
  rw [div_le_iff₀ hM0]
  have hYne : Y ≠ 0 := hY.ne'
  have h1 : 0 ≤ 3 * C * (x / Y) := mul_nonneg (mul_nonneg (by norm_num) hC) (div_nonneg hx hY.le)
  have h2 : 3 * C * (x / Y) * (l * Y) ≤ 3 * C * (x / Y) * M := mul_le_mul_of_nonneg_left hM h1
  have h3 : 3 * C * (x / Y) * (l * Y) = 3 * C * x * l := by
    field_simp
  linarith

/-- the final inequality of the step, in real variables -/
theorem ms_num (m Lg l s x q Y P c C B T1 T3 T4 : ℝ)
    (hm : 0 ≤ m) (hs : 1 ≤ s) (hl : l = s ^ 2) (hLg : l / 2 ≤ Lg)
    (hq1 : 1 ≤ q) (hqq : q * q = x) (hY0 : 0 < Y) (hYq : Y ≤ q) (hP : 0 ≤ P) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hB : B ≤ 9 * s)
    (hineq : m * Lg ≤ T1 + 1 + T3 + T4)
    (t1 : T1 ≤ c * q + c * P * x / Y)
    (t3 : T3 ≤ B * (c * P * x / Y))
    (t4 : T4 ≤ 3 * C * (x / Y)) :
    m * (Y * s) ≤ 2 * (c + 10 * c * P + 1 + 3 * C) * x := by
  have hYne : Y ≠ 0 := hY0.ne'
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = x / Y := ⟨_, rfl⟩
  have hXY : X * Y = x := by
    rw [hX]
    field_simp
  have hqX : q ≤ X := by
    rw [hX, le_div_iff₀ hY0]
    calc q * Y ≤ q * q := mul_le_mul_of_nonneg_left hYq (by linarith)
      _ = x := hqq
  have hX1 : 1 ≤ X := le_trans hq1 hqX
  have hX0 : 0 ≤ X := by linarith
  have e1 : c * P * x / Y = c * P * X := by
    rw [hX]
    ring
  rw [e1] at t1 t3
  rw [← hX] at t4
  have hXZ : X ≤ s * X := by
    have h := mul_le_mul_of_nonneg_right hs hX0
    linarith
  have hcP : 0 ≤ c * P := mul_nonneg hc hP
  have a1 : c * q ≤ c * (s * X) := mul_le_mul_of_nonneg_left (le_trans hqX hXZ) hc
  have a2 : c * P * X ≤ c * P * (s * X) := mul_le_mul_of_nonneg_left hXZ hcP
  have a3 : B * (c * P * X) ≤ 9 * s * (c * P * X) :=
    mul_le_mul_of_nonneg_right hB (mul_nonneg hcP hX0)
  have a4 : C * X ≤ C * (s * X) := mul_le_mul_of_nonneg_left hXZ hC
  have tot : m * Lg ≤ (c + 10 * c * P + 1 + 3 * C) * (s * X) := by
    have e : (c + 10 * c * P + 1 + 3 * C) * (s * X) =
        c * (s * X) + c * P * (s * X) + s * X + 9 * s * (c * P * X) + 3 * (C * (s * X)) := by
      ring
    rw [e]
    linarith
  have h1 : m * (l / 2) ≤ m * Lg := mul_le_mul_of_nonneg_left hLg hm
  have h2 : (m * s) * s ≤ (2 * (c + 10 * c * P + 1 + 3 * C) * X) * s := by
    have e2 : (m * s) * s = 2 * (m * (l / 2)) := by
      rw [hl]
      ring
    have e3 : (2 * (c + 10 * c * P + 1 + 3 * C) * X) * s =
        2 * ((c + 10 * c * P + 1 + 3 * C) * (s * X)) := by ring
    rw [e2, e3]
    linarith
  have h3 : m * s ≤ 2 * (c + 10 * c * P + 1 + 3 * C) * X :=
    le_of_mul_le_mul_right h2 (by linarith)
  have h4 : (m * s) * Y ≤ (2 * (c + 10 * c * P + 1 + 3 * C) * X) * Y :=
    mul_le_mul_of_nonneg_right h3 hY0.le
  have e4 : m * (Y * s) = (m * s) * Y := by ring
  have e5 : (2 * (c + 10 * c * P + 1 + 3 * C) * X) * Y =
      2 * (c + 10 * c * P + 1 + 3 * C) * (X * Y) := by ring
  rw [e4, ← hXY, ← e5]
  exact h4

/-- one step of the bootstrap: half a power of the logarithm is gained -/
theorem mert_step (C : ℝ) (hC : 0 < C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * N / mb_l N ^ 20) (j : ℕ)
    (hj : j ≤ 7) (c : ℝ) (hc : 1 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ n : ℕ, |Mert n| ≤ c' * n / mb_s n ^ (j+1) := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp ms_ev
  have hc0 : 0 ≤ c := by linarith
  have hP0 : (0:ℝ) ≤ 2 ^ j := pow_nonneg (by norm_num) j
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = c + 10 * c * 2 ^ j + 1 + 3 * C := ⟨_, rfl⟩
  have hK0 : 1 ≤ K0 := by
    have h1 : 0 ≤ 10 * c * (2:ℝ) ^ j := mul_nonneg (mul_nonneg (by norm_num) hc0) hP0
    rw [hK0def]
    linarith
  refine ⟨max (2 * K0) (mb_s N1 ^ (j+1)), le_trans (by linarith) (le_max_left _ _), fun N => ?_⟩
  have hs1 : 1 ≤ mb_s N := mb_s_ge N
  have hsNpos : 0 < mb_s N ^ (j+1) := pow_pos (by linarith) _
  rcases lt_or_ge N N1 with hlt | hge
  · have h1 : mb_s N ^ (j+1) ≤ mb_s N1 ^ (j+1) :=
      pow_le_pow_left₀ (by linarith) (mb_s_mono hlt.le) _
    rw [le_div_iff₀ hsNpos]
    calc |Mert N| * mb_s N ^ (j+1) ≤ N * mb_s N1 ^ (j+1) :=
          mul_le_mul (Mert_abs_le N) h1 hsNpos.le (Nat.cast_nonneg N)
      _ ≤ max (2 * K0) (mb_s N1 ^ (j+1)) * N := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)
  · obtain ⟨hN16, hl16, hE⟩ := hN1 N hge
    obtain ⟨D, hD1, hD2, hlogD, hcut⟩ := ms_cut N hN16 hl16
    have hDN : D ≤ N := le_trans (Nat.le_self_pow (by norm_num) D) hD2
    have hineq := Mert_log_ineq N D hD1 hDN
    have t1 := mb_T1 j c hc0 hM N
    have t3 := mb_T3 j c hc0 hM N D hD1 hD2
    have hl1 : 1 < mb_l N := mb_l_gt N
    have hs2 : mb_s N ^ 2 = mb_l N := mb_s_sq N
    have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN16
    have hsj : 0 < mb_s N ^ j := pow_pos (by linarith) j
    have hsj8 : mb_s N ^ j ≤ mb_s N ^ 8 := pow_le_pow_right₀ hs1 (by omega)
    have hs8 : mb_s N ^ 8 = mb_l N ^ 4 := by
      rw [← hs2]
      ring
    have hsjN : mb_s N ^ j ≤ Real.sqrt N := by
      rw [hs8] at hsj8
      exact hsj8.trans hE
    have hq1 : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hqq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hM0 : 0 < mb_l (D-1) ^ 20 := pow_pos (by linarith [mb_l_gt (D-1)]) 20
    have hlY : mb_l N * mb_s N ^ j ≤ mb_l (D-1) ^ 20 :=
      (mul_le_mul_of_nonneg_left hsj8 (by linarith)).trans hcut
    have t4 := (mert_T4 C hC.le hpsi N D hD1).trans
      (ms_t4 C N (mb_l N) (mb_s N ^ j) (mb_l (D-1) ^ 20) hC.le (Nat.cast_nonneg N) hsj hlY hM0)
    have key := ms_num |Mert N| (Real.log N) (mb_l N) (mb_s N) N (Real.sqrt N) (mb_s N ^ j)
      (2 ^ j) c C ((1 + Real.log D) ^ 2) _ _ _ (abs_nonneg _) hs1 hs2.symm (ms_logN N hN16) hq1
      hqq hsj hsjN hP0 hc0 hC.le hlogD hineq t1 t3 t4
    rw [← hK0def] at key
    have e : mb_s N ^ (j+1) = mb_s N ^ j * mb_s N := pow_succ _ _
    rw [le_div_iff₀ hsNpos, e]
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N))
end UMob

namespace UMob
open Finset ArithmeticFunction

/-- the bootstrap: `j` steps, for `j ≤ 8` -/
theorem mert_bound_aux (C : ℝ) (hC : 0 < C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * N / mb_l N ^ 20)
    (j : ℕ) (hj : j ≤ 8) : ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j := by
  induction j with
  | zero => exact ⟨1, le_refl _, fun n => by simpa using Mert_abs_le n⟩
  | succ j ih =>
    obtain ⟨c, hc, hM⟩ := ih (by omega)
    exact mert_step C hC hpsi j (by omega) c hc hM

theorem mert_bound : ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, |Mert n| ≤ c * n / mb_l n ^ 4 := by
  obtain ⟨C, hC, hpsi⟩ := psi_global
  obtain ⟨c, hc, hM⟩ := mert_bound_aux C hC hpsi 8 (le_refl _)
  refine ⟨c, hc, fun n => ?_⟩
  have e : mb_s n ^ 8 = mb_l n ^ 4 := by
    rw [← mb_s_sq n]
    ring
  rw [← e]
  exact hM n
end UMob

namespace UMob
open Finset ArithmeticFunction

/-- the sign at `1` -/
theorem kb_g_one : g 1 = 1 := by
  unfold g
  simp

/-- the sign is multiplicative on coprime arguments -/
theorem kb_g_mul {m n : ℕ} (h : m.Coprime n) : g (m * n) = g m * g n := by
  unfold g
  rw [h.primeFactors_mul, card_union_of_disjoint h.disjoint_primeFactors, pow_add]

/-- the sign of a prime power with positive exponent -/
theorem kb_g_prime_pow (p i : ℕ) (hp : p.Prime) (hi : i ≠ 0) : g (p ^ i) = -1 := by
  unfold g
  rw [Nat.primeFactors_prime_pow hi hp, card_singleton, pow_one]

theorem kb_gA_one : gA 1 = 1 := by
  rw [gA_apply, if_neg one_ne_zero, kb_g_one]
  simp

theorem kb_gA_prime_pow (p i : ℕ) (hp : p.Prime) (hi : i ≠ 0) : gA (p ^ i) = -1 := by
  rw [gA_apply, if_neg (pow_ne_zero i hp.ne_zero), kb_g_prime_pow p i hp hi]
  simp

theorem kb_gA_mult : ArithmeticFunction.IsMultiplicative gA := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨kb_gA_one, ?_⟩
  intro m n hm hn h
  rw [gA_apply, gA_apply, gA_apply, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn), kb_g_mul h,
    Int.cast_mul]

/-- the sign is the convolution of `kapA` with the Moebius function -/
theorem kb_gA_eq : gA = kapA * muR := by
  unfold kapA muR
  rw [mul_comm (zeta : ArithmeticFunction ℝ) gA, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

theorem kap_mult : ArithmeticFunction.IsMultiplicative kapA := by
  unfold kapA
  exact ArithmeticFunction.isMultiplicative_zeta.natCast.mul kb_gA_mult
theorem kap_prime_pow (p e : ℕ) (hp : p.Prime) : kapA (p ^ e) = 1 - (e : ℝ) := by
  unfold kapA
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero =>
    rw [sum_range_one, pow_zero, kb_gA_one]
    simp
  | succ e ih =>
    rw [sum_range_succ, ih, kb_gA_prime_pow p (e + 1) hp (Nat.succ_ne_zero e)]
    push_cast
    ring
theorem sg_convolution (n : ℕ) :
    ((SS n : ℤ) : ℝ) = ∑ d ∈ Finset.Ioc 0 n, kapA d * Mert (n / d) := by
  have h1 : ((SS n : ℤ) : ℝ) = ∑ a ∈ Ioc 0 n, gA a := by
    unfold SS
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro a ha
    rw [gA_apply, if_neg]
    have := (mem_Ioc.mp ha).1
    omega
  rw [h1, kb_gA_eq, sum_Ioc_mul_eq_sum_sum]
  rfl
end UMob

namespace UMob
open Finset ArithmeticFunction

/-- the weighted absolute value of `kapA` -/
noncomputable def ks_f (n : ℕ) : ℝ := |kapA n| / (n : ℝ) ^ (3 / 4 : ℝ)

theorem ks_f_nonneg (n : ℕ) : 0 ≤ ks_f n :=
  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem ks_f_one : ks_f 1 = 1 := by
  unfold ks_f
  rw [kap_mult.1, abs_one, Nat.cast_one, Real.one_rpow, div_one]

theorem ks_f_mul {m n : ℕ} (h : m.Coprime n) : ks_f (m * n) = ks_f m * ks_f n := by
  unfold ks_f
  rw [kap_mult.2 h, abs_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),
    mul_div_mul_comm]

/-- the value at a prime power, with `x = p ^ (-3/4)` -/
theorem ks_f_prime_pow (p e : ℕ) (hp : p.Prime) :
    ks_f (p ^ e) = |1 - (e : ℝ)| * (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ e := by
  unfold ks_f
  rw [kap_prime_pow p e hp, Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg p), div_eq_mul_inv,
    inv_pow]

theorem ks_y_pow (p : ℕ) : ((p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (p : ℝ) ^ 3 := by
  have h : ((3 : ℝ) / 4) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), h, Real.rpow_natCast]

theorem ks_x_sq (p : ℕ) : (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ 2 = 1 / (p : ℝ) ^ (3 / 2 : ℝ) := by
  have h : ((3 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), h, one_div]

/-- `x = p ^ (-3/4)` lies in `[0, 3/5]` for a prime `p` -/
theorem ks_x_bounds (p : ℕ) (hp : p.Prime) :
    0 ≤ ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ ∧ ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤ 3 / 5 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hy0 : 0 ≤ (p : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hy4 : ((p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (p : ℝ) ^ 3 := ks_y_pow p
  have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
  have h53 : ((5 : ℝ) / 3) ^ 4 < 8 := by norm_num
  have hy : (5 / 3 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
    by_contra hcon
    have hlt : (p : ℝ) ^ (3 / 4 : ℝ) < 5 / 3 := not_le.mp hcon
    have h4 := pow_lt_pow_left₀ hlt hy0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hy4] at h4
    linarith
  constructor
  · exact inv_nonneg.mpr hy0
  · calc ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤ ((5 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) hy
      _ = 3 / 5 := by norm_num

/-- the series `∑ |1 - e| x ^ e` -/
theorem ks_hasSum_geom (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun e : ℕ => |1 - (e : ℝ)| * x ^ e) (x * (x / (1 - x) ^ 2) + 1) := by
  have hn : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 : HasSum (fun n : ℕ => x * ((n : ℝ) * x ^ n)) (x * (x / (1 - x) ^ 2)) := h1.mul_left x
  have e3 : (fun n : ℕ => |1 - ((n + 1 : ℕ) : ℝ)| * x ^ (n + 1)) =
      fun n : ℕ => x * ((n : ℝ) * x ^ n) := by
    funext n
    have h : |1 - ((n + 1 : ℕ) : ℝ)| = (n : ℝ) := by
      push_cast
      rw [show (1 : ℝ) - ((n : ℝ) + 1) = -(n : ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [h, pow_succ]
    ring
  have h3 : HasSum (fun n : ℕ => |1 - ((n + 1 : ℕ) : ℝ)| * x ^ (n + 1)) (x * (x / (1 - x) ^ 2)) := by
    rw [e3]
    exact h2
  have h4 := (hasSum_nat_add_iff (f := fun e : ℕ => |1 - (e : ℝ)| * x ^ e) 1).mp h3
  have h5 : ∑ i ∈ range 1, |1 - (i : ℝ)| * x ^ i = 1 := by
    rw [sum_range_one]
    simp
  rw [h5] at h4
  exact h4

/-- a real inequality for the value of the series -/
theorem ks_num (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 5) :
    x * (x / (1 - x) ^ 2) + 1 ≤ 1 + 7 * x ^ 2 := by
  have h1 : (2 / 5 : ℝ) ≤ 1 - x := by linarith
  have h2 : (4 / 25 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith [mul_self_nonneg (1 - x - 2 / 5)]
  have h3 : (0 : ℝ) < (1 - x) ^ 2 := by linarith
  have h4 : x / (1 - x) ^ 2 ≤ 7 * x := by
    rw [div_le_iff₀ h3]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h2)]
  have h5 := mul_le_mul_of_nonneg_left h4 hx0
  have h6 : x * (7 * x) = 7 * x ^ 2 := by ring
  linarith

theorem ks_prime_hasSum (p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => ks_f (p ^ e))
      (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ *
        (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ / (1 - ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ 2) + 1) := by
  obtain ⟨h0, h1⟩ := ks_x_bounds p hp
  have h := ks_hasSum_geom _ h0 (by linarith)
  have e : (fun e : ℕ => ks_f (p ^ e)) =
      fun e : ℕ => |1 - (e : ℝ)| * (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ e := by
    funext e
    exact ks_f_prime_pow p e hp
  rw [e]
  exact h

theorem ks_prime_tsum_le (p : ℕ) (hp : p.Prime) :
    ∑' e : ℕ, ks_f (p ^ e) ≤ 1 + 7 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨h0, h1⟩ := ks_x_bounds p hp
  rw [(ks_prime_hasSum p hp).tsum_eq, ← ks_x_sq p]
  exact ks_num _ h0 h1

theorem ks_f_summable {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖ks_f (p ^ n)‖) := by
  have h := (ks_prime_hasSum p hp).summable
  have e : (fun n : ℕ => ‖ks_f (p ^ n)‖) = fun n : ℕ => ks_f (p ^ n) := by
    funext n
    exact Real.norm_of_nonneg (ks_f_nonneg _)
  rw [e]
  exact h

/-- the finite sum is at most the Euler product over the primes up to `D` -/
theorem ks_sum_le_prod (D : ℕ) :
    ∑ d ∈ Ioc 0 D, ks_f d ≤ ∏ p ∈ (D + 1).primesBelow, ∑' e : ℕ, ks_f (p ^ e) := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    ks_f_one ks_f_mul ks_f_summable (D + 1)).2
  have h2 : HasSum ((Nat.smoothNumbers (D + 1)).indicator ks_f)
      (∏ p ∈ (D + 1).primesBelow, ∑' e : ℕ, ks_f (p ^ e)) :=
    hasSum_subtype_iff_indicator.mp h
  have h3 := sum_le_hasSum (Ioc 0 D)
    (fun i _ => Set.indicator_nonneg (fun a _ => ks_f_nonneg a) i) h2
  have e : ∑ d ∈ Ioc 0 D, (Nat.smoothNumbers (D + 1)).indicator ks_f d = ∑ d ∈ Ioc 0 D, ks_f d := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    exact Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hd1 (by omega)) ks_f
  rw [← e]
  exact h3

/-- the Euler product is bounded -/
theorem ks_prod_le (D : ℕ) :
    ∏ p ∈ (D + 1).primesBelow, ∑' e : ℕ, ks_f (p ^ e) ≤
      Real.exp (7 * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h1 : ∀ p ∈ (D + 1).primesBelow,
      ∑' e : ℕ, ks_f (p ^ e) ≤ Real.exp (7 * (1 / (p : ℝ) ^ (3 / 2 : ℝ))) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
    have ha := ks_prime_tsum_le p hpp
    have hb := Real.add_one_le_exp (7 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)))
    linarith
  have h0 : ∀ p ∈ (D + 1).primesBelow, 0 ≤ ∑' e : ℕ, ks_f (p ^ e) :=
    fun p _ => tsum_nonneg (fun e => ks_f_nonneg _)
  have h7 : ∑ p ∈ (D + 1).primesBelow, 1 / (p : ℝ) ^ (3 / 2 : ℝ) ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
    hsum.sum_le_tsum _ (fun n _ => div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  calc ∏ p ∈ (D + 1).primesBelow, ∑' e : ℕ, ks_f (p ^ e)
      ≤ ∏ p ∈ (D + 1).primesBelow, Real.exp (7 * (1 / (p : ℝ) ^ (3 / 2 : ℝ))) :=
        Finset.prod_le_prod₀ h0 h1
    _ = Real.exp (∑ p ∈ (D + 1).primesBelow, 7 * (1 / (p : ℝ) ^ (3 / 2 : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (7 * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h7 (by norm_num)

theorem kappa_sum : ∃ K : ℝ, 0 < K ∧
    ∀ D : ℕ, ∑ d ∈ Finset.Ioc 0 D, |kapA d| / (d : ℝ) ^ (3 / 4 : ℝ) ≤ K := by
  refine ⟨Real.exp (7 * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)), Real.exp_pos _, fun D => ?_⟩
  have h := (ks_sum_le_prod D).trans (ks_prod_le D)
  unfold ks_f at h
  exact h
end UMob

namespace UMob
open Finset ArithmeticFunction

/-- the logarithmic scale at most doubles when `n + 3 ≤ (m + 3) ^ 2` -/
theorem sg_l_half {n m : ℕ} (h : n + 3 ≤ (m + 3) ^ 2) : mb_l n ≤ 2 * mb_l m := by
  unfold mb_l
  have h0 : (0:ℝ) < (n:ℝ) + 3 := by positivity
  have h1 : (n:ℝ) + 3 ≤ ((m:ℝ) + 3) ^ 2 := by exact_mod_cast h
  have h2 := Real.log_le_log h0 h1
  rw [Real.log_pow] at h2
  push_cast at h2
  exact h2

/-- a crude bound of the logarithm by a 64th root -/
theorem sg_log_le (y : ℝ) (hy : 1 ≤ y) (m : ℝ) (hm : 0 ≤ m) (h : m ≤ y ^ 64) :
    Real.log (m + 3) ≤ 64 * y := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hp : 1 ≤ y ^ 64 := one_le_pow₀ hy
  have h1 : m + 3 ≤ 4 * y ^ 64 := by linarith
  have h2 : Real.log (m + 3) ≤ Real.log (4 * y ^ 64) := Real.log_le_log (by linarith) h1
  have h3 : Real.log (4 * y ^ 64) = Real.log 4 + 64 * Real.log y := by
    have h40 : (4:ℝ) ≠ 0 := by norm_num
    have hy64 : y ^ 64 ≠ 0 := by positivity
    rw [Real.log_mul h40 hy64, Real.log_pow]
    push_cast
    ring
  have h4 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h5 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  linarith

/-- the real inequality for the small divisors -/
theorem sg_real_small (c n d t L L' : ℝ) (hc : 0 ≤ c) (hn : 0 ≤ n) (ht : 0 < t) (htd : t ≤ d)
    (hL' : 0 < L') (hLL : L ≤ 2 * L') (hL : 0 < L) :
    c * (n / d) / L' ^ 4 ≤ 16 * c * n / (t * L ^ 4) := by
  have hd : 0 < d := lt_of_lt_of_le ht htd
  have hL4 : 0 < L ^ 4 := pow_pos hL 4
  have hL'4 : 0 < L' ^ 4 := pow_pos hL' 4
  have h4 : L ^ 4 ≤ 16 * L' ^ 4 := by
    have h := pow_le_pow_left₀ hL.le hLL 4
    have e : (2 * L') ^ 4 = 16 * L' ^ 4 := by ring
    linarith
  have e1 : c * (n / d) / L' ^ 4 = c * n / (d * L' ^ 4) := by
    field_simp
  rw [e1, div_le_div_iff₀ (mul_pos hd hL'4) (mul_pos ht hL4)]
  have h5 : t * L ^ 4 ≤ d * (16 * L' ^ 4) := mul_le_mul htd h4 hL4.le hd.le
  have h6 : 0 ≤ c * n := mul_nonneg hc hn
  calc c * n * (t * L ^ 4) ≤ c * n * (d * (16 * L' ^ 4)) := mul_le_mul_of_nonneg_left h5 h6
    _ = 16 * c * n * (d * L' ^ 4) := by ring

/-- the real inequality for the large divisors -/
theorem sg_real_large (n y L : ℝ) (hn : 0 ≤ n) (hy : 1 ≤ y) (hL : 0 < L) (hLy : L ≤ 64 * y) :
    n / y ^ 32 ≤ 64 ^ 4 * n / (y ^ 24 * L ^ 4) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hL4 : 0 < L ^ 4 := pow_pos hL 4
  have hy24 : 0 < y ^ 24 := pow_pos hy0 24
  have h4 : L ^ 4 ≤ (64 * y) ^ 4 := pow_le_pow_left₀ hL.le hLy 4
  have h8 : y ^ 4 ≤ y ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h5 : y ^ 24 * L ^ 4 ≤ 64 ^ 4 * y ^ 32 := by
    calc y ^ 24 * L ^ 4 ≤ y ^ 24 * (64 * y) ^ 4 := mul_le_mul_of_nonneg_left h4 hy24.le
      _ = 64 ^ 4 * (y ^ 24 * y ^ 4) := by ring
      _ ≤ 64 ^ 4 * (y ^ 24 * y ^ 8) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hy24.le) (by norm_num)
      _ = 64 ^ 4 * y ^ 32 := by ring
  rw [div_le_div_iff₀ (pow_pos hy0 32) (mul_pos hy24 hL4)]
  calc n * (y ^ 24 * L ^ 4) ≤ n * (64 ^ 4 * y ^ 32) := mul_le_mul_of_nonneg_left h5 hn
    _ = 64 ^ 4 * n * y ^ 32 := by ring

/-- the weight `d ^ (3/4)` is at most `d` -/
theorem sg_rpow_le (d : ℕ) (hd : 1 ≤ d) : (d : ℝ) ^ (3 / 4 : ℝ) ≤ d := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at h2

/-- the 32nd power of the 32nd root -/
theorem sg_rpow_32 (d : ℕ) : ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 32 = d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num

/-- the 24th power of the 32nd root is the weight -/
theorem sg_rpow_24 (d : ℕ) : ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 24 = (d : ℝ) ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num

/-- the bound of one Mertens value in the convolution, with the weight `d ^ (3/4)` -/
theorem sg_mert_term (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_l n ^ 4)
    (n d : ℕ) (hd1 : 1 ≤ d) :
    |Mert (n / d)| ≤ (16 * c + 64 ^ 4) * n / ((d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
  have hd1r : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 < mb_l n := lt_trans zero_lt_one (mb_l_gt n)
  have ht : 0 < (d : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hd0 _
  have hden : 0 < (d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4 := mul_pos ht (pow_pos hL 4)
  have hcast : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  by_cases hsq : d * d ≤ n
  · have hdm : d ≤ n / d := (Nat.le_div_iff_mul_le hd1).mpr hsq
    have hlt : n < d * (n / d + 1) := Nat.lt_mul_div_succ n hd1
    have hm : n + 3 ≤ (n / d + 3) ^ 2 := by
      have h1 : d * (n / d + 1) ≤ (n / d) * (n / d + 1) := Nat.mul_le_mul_right _ hdm
      nlinarith
    have hhalf : mb_l n ≤ 2 * mb_l (n / d) := sg_l_half hm
    have hL' : 0 < mb_l (n / d) := lt_trans zero_lt_one (mb_l_gt _)
    have htd : (d : ℝ) ^ (3 / 4 : ℝ) ≤ d := sg_rpow_le d hd1
    have h1 : |Mert (n / d)| ≤ c * ((n : ℝ) / d) / mb_l (n / d) ^ 4 :=
      (hM (n / d)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hc) (pow_pos hL' 4).le)
    have h2 := sg_real_small c n d _ (mb_l n) (mb_l (n / d)) hc hn0 ht htd hL' hhalf hL
    have h3 : 16 * c * n / ((d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4) ≤
        (16 * c + 64 ^ 4) * n / ((d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4) := by
      apply div_le_div_of_nonneg_right _ hden.le
      have h4 : (0:ℝ) ≤ 64 ^ 4 * n := mul_nonneg (by norm_num) hn0
      linarith
    exact h1.trans (h2.trans h3)
  · have hlt : n < d * d := not_le.mp hsq
    have hy1 : 1 ≤ (d : ℝ) ^ (1 / 32 : ℝ) := Real.one_le_rpow hd1r (by norm_num)
    have hy32 : ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 32 = d := sg_rpow_32 d
    have hy24 : ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 24 = (d : ℝ) ^ (3 / 4 : ℝ) := sg_rpow_24 d
    have hn64 : (n : ℝ) ≤ ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 64 := by
      have h1 : (n : ℝ) ≤ (d : ℝ) * d := by exact_mod_cast hlt.le
      have h2 : ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 64 =
          ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 32 * ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 32 := by ring
      rw [h2, hy32]
      exact h1
    have hlog : mb_l n ≤ 64 * (d : ℝ) ^ (1 / 32 : ℝ) := sg_log_le _ hy1 n hn0 hn64
    have h1 : |Mert (n / d)| ≤ (n : ℝ) / ((d : ℝ) ^ (1 / 32 : ℝ)) ^ 32 := by
      rw [hy32]
      exact (Mert_abs_le _).trans hcast
    have h2 := sg_real_large n _ (mb_l n) hn0 hy1 hL hlog
    rw [hy24] at h2
    have h3 : 64 ^ 4 * (n : ℝ) / ((d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4) ≤
        (16 * c + 64 ^ 4) * n / ((d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4) := by
      apply div_le_div_of_nonneg_right _ hden.le
      have h4 : (0:ℝ) ≤ 16 * c * n := mul_nonneg (mul_nonneg (by norm_num) hc) hn0
      linarith
    exact h1.trans (h2.trans h3)

theorem sg_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |((SS n : ℤ) : ℝ)| ≤ C * n / mb_l n ^ 4 := by
  obtain ⟨c, hc, hM⟩ := mert_bound
  obtain ⟨K, hK, hkap⟩ := kappa_sum
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have hC0 : (0:ℝ) < 16 * c + 64 ^ 4 := by
    have h : (0:ℝ) < 64 ^ 4 := by norm_num
    linarith
  refine ⟨K * (16 * c + 64 ^ 4), mul_pos hK hC0, fun n => ?_⟩
  have hL4 : 0 < mb_l n ^ 4 := pow_pos (lt_trans zero_lt_one (mb_l_gt n)) 4
  have hB : 0 ≤ (16 * c + 64 ^ 4) * (n : ℝ) / mb_l n ^ 4 :=
    div_nonneg (mul_nonneg hC0.le (Nat.cast_nonneg n)) hL4.le
  have hterm : ∀ d ∈ Finset.Ioc 0 n, |kapA d * Mert (n / d)| ≤
      |kapA d| / (d : ℝ) ^ (3 / 4 : ℝ) * ((16 * c + 64 ^ 4) * (n : ℝ) / mb_l n ^ 4) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
    have ht : 0 < (d : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hd0 _
    have h1 := sg_mert_term c hc0 hM n d hd1
    rw [abs_mul]
    calc |kapA d| * |Mert (n / d)|
        ≤ |kapA d| * ((16 * c + 64 ^ 4) * n / ((d : ℝ) ^ (3 / 4 : ℝ) * mb_l n ^ 4)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |kapA d| / (d : ℝ) ^ (3 / 4 : ℝ) * ((16 * c + 64 ^ 4) * (n : ℝ) / mb_l n ^ 4) := by
          field_simp
  rw [sg_convolution]
  calc |∑ d ∈ Finset.Ioc 0 n, kapA d * Mert (n / d)|
      ≤ ∑ d ∈ Finset.Ioc 0 n, |kapA d * Mert (n / d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ioc 0 n,
          |kapA d| / (d : ℝ) ^ (3 / 4 : ℝ) * ((16 * c + 64 ^ 4) * (n : ℝ) / mb_l n ^ 4) :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ Finset.Ioc 0 n, |kapA d| / (d : ℝ) ^ (3 / 4 : ℝ)) *
          ((16 * c + 64 ^ 4) * (n : ℝ) / mb_l n ^ 4) := by
        rw [Finset.sum_mul]
    _ ≤ K * ((16 * c + 64 ^ 4) * (n : ℝ) / mb_l n ^ 4) :=
        mul_le_mul_of_nonneg_right (hkap n) hB
    _ = K * (16 * c + 64 ^ 4) * n / mb_l n ^ 4 := by ring
end UMob

namespace UMob
open Finset

/-- a real inequality: the main term beats the two error terms once `t ≥ 100` -/
theorem qs_real (t L : ℝ) (ht : 100 ≤ t) (hL1 : 693 / 1000 ≤ L) (hL2 : L ≤ 7 / 10) :
    3 / 5 * t ^ 4 ≤ t ^ 4 * L - (L + 4 * t) - 2 * t ^ 2 * (4 * t) := by
  have ht0 : 0 ≤ t := by linarith
  have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have h4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
  have a1 : 100 * t ^ 3 ≤ t * t ^ 3 := mul_le_mul_of_nonneg_right ht h3
  have b1 : 100 * t ≤ t * t := mul_le_mul_of_nonneg_right ht ht0
  have b2 : 100 * t * t ≤ t * t * t := mul_le_mul_of_nonneg_right b1 ht0
  have a3 : t ^ 4 * (693 / 1000) ≤ t ^ 4 * L := mul_le_mul_of_nonneg_left hL1 h4
  linarith

/-- the Chebyshev lower bound of Mathlib in the form `θ(n) ≥ (3/5) n`, for `n = t ^ 4` with `t ≥ 100` -/
theorem qs_theta_ge_aux (n : ℕ) (t : ℝ) (ht : 100 ≤ t) (hnt : (n : ℝ) = t ^ 4) :
    3 / 5 * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hth := Chebyshev.theta_ge n
  have hsq : Real.sqrt (n : ℝ) = t ^ 2 := by
    have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [hnt, e]
    exact Real.sqrt_sq (sq_nonneg t)
  have hlog : Real.log (n : ℝ) ≤ 4 * t := by
    have h := Real.log_le_sub_one_of_pos ht0
    have e : Real.log (t ^ 4) = 4 * Real.log t := by
      rw [Real.log_pow]
      norm_num
    rw [hnt, e]
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    rw [hnt]
    exact one_le_pow₀ (by linarith)
  have h2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) (by linarith)
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log (n : ℝ) := by
    rw [← h2n]
    exact Real.log_le_log (by linarith) (by linarith)
  have hprod : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * t ^ 2 * (4 * t) := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hfin := qs_real t (Real.log 2) ht (by linarith [Real.log_two_gt_d9])
    (by linarith [Real.log_two_lt_d9])
  have e : (n : ℝ) * Real.log 2 = t ^ 4 * Real.log 2 := by rw [hnt]
  linarith

/-- `θ(n) ≥ (3/5) n` for every `n ≥ 10 ^ 8` -/
theorem qs_theta_ge (n : ℕ) (hn : 100000000 ≤ n) :
    3 / 5 * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
  have hx : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hs : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hx0
  have ht : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs1 : (10000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have h : (10000 : ℝ) ^ 2 = 100000000 := by norm_num
    rw [h]
    exact hx
  have ht1 : (100 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have h : (100 : ℝ) ^ 2 = 10000 := by norm_num
    rw [h]
    exact hs1
  apply qs_theta_ge_aux n (Real.sqrt (Real.sqrt (n : ℝ))) ht1
  have e : Real.sqrt (Real.sqrt (n : ℝ)) ^ 4 = (Real.sqrt (Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
  rw [e, ht, hs]

/-- the primes below `q` divide `2 N`, so their product is at most `2 N` and `θ(q - 1) ≤ log 2 + log N` -/
theorem qs_theta_le (N q : ℕ) (hN : 1 ≤ N) (hq : q.Prime)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N) :
    Chebyshev.theta ((q - 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (N : ℝ) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hdvd : primorial (q - 1) ∣ 2 * N := by
    unfold primorial
    apply Finset.prod_primes_dvd
    · intro a ha
      exact (Finset.mem_filter.mp ha).2.prime
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      by_cases h2 : a = 2
      · rw [h2]
        exact dvd_mul_right 2 N
      · have hlt : a < q := by
          have := hq.pos
          omega
        exact (hmin a ha.2 h2 hlt).mul_left 2
  have hle : primorial (q - 1) ≤ 2 * N := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < primorial (q - 1) := primorial_pos _
  have h1 : ((primorial (q - 1) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hle
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hN0)
  have h3 : Real.log ((primorial (q - 1) : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hpos) h1
  linarith

theorem q_small : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ q : ℕ, q.Prime → q ≠ 2 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N) → (q : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  refine ⟨Nat.ceil (Real.exp 50000000), fun N hN q hq hq2 hmin => ?_⟩
  have hNc : ((Nat.ceil (Real.exp 50000000) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : Real.exp 50000000 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) hNc
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hNr
  have hN1 : 1 ≤ N := by
    have h : 0 < N := by exact_mod_cast hN0
    omega
  have hlog : (50000000 : ℝ) ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hN0).mpr hNr
  have hth := qs_theta_le N q hN1 hq hmin
  by_cases hm : 100000000 ≤ q - 1
  · have hge := qs_theta_ge (q - 1) hm
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq.one_le]
      simp
    have hl2 := Real.log_two_lt_d9
    linarith
  · have hq8 : q ≤ 100000000 := by omega
    have hqr : (q : ℝ) ≤ 100000000 := by exact_mod_cast hq8
    linarith
end UMob

namespace UMob
open Finset

theorem constr_arith (N q A : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hA : A ∈ setA N q) :
    ∃ u v w : ℕ, 1 ≤ A ∧ 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ 2 * hh q = q + 1 ∧ uu N q A = u ∧
      N = A + q ^ 2 * u ∧ N = q * hh q * u + v ∧ N = 2 * v + w ∧ N = (q + 1) * A + q * w ∧
      q * u = A + w ∧
      x2 N q A = q * hh q * u ∧ x3 N q A = 2 * v ∧ x4 q A = (q + 1) * A ∧
      N - A = q ^ 2 * u ∧ N - x2 N q A = v ∧ N - x3 N q A = w ∧ N - x4 q A = q * w := by
  have hAm := Finset.mem_filter.mp hA
  have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hAm.1).1
  have hAN : A ≤ N - 1 := (Finset.mem_Icc.mp hAm.1).2
  have hmod : A % q ^ 2 = N % q ^ 2 := hAm.2.1
  have hlt : (q + 1) * A < N := hAm.2.2
  have hqpos : 0 < q := hq.pos
  obtain ⟨k, hk⟩ := hq.eq_two_or_odd'.resolve_left hq2
  have hh2 : 2 * hh q = q + 1 := by
    unfold hh
    omega
  have hdvd : q ^ 2 ∣ N - A := (Nat.modEq_iff_dvd' (by omega : A ≤ N)).mp hmod
  obtain ⟨u, hu⟩ := hdvd
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, Nat.mul_zero] at hu
      omega
    · exact h0
  have huu : uu N q A = u := by
    unfold uu
    rw [hu]
    exact Nat.mul_div_cancel_left u (pow_pos hqpos 2)
  -- names for the products that are not linear
  obtain ⟨a, ha⟩ : ∃ a, a = q * u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q ^ 2 * u := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = q * hh q * u := ⟨_, rfl⟩
  have hba : b = q * a := by
    rw [hb, ha]
    ring
  have hca : 2 * c = b + a := by
    have h1 : 2 * c = (2 * hh q) * (q * u) := by
      rw [hc]
      ring
    rw [h1, hh2, hb, ha]
    ring
  have hNb : N = A + b := by
    rw [hb]
    omega
  have hab : a ≤ b := by
    rw [hba]
    exact Nat.le_mul_of_pos_left a hqpos
  have h4 : (q + 1) * A = q * A + A := by ring
  have hAa : A < a := by
    have h1 : q * A < q * a := by omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hd : q * (a - A) + q * A = b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hAa.le, hba]
  have hx2 : x2 N q A = c := by
    unfold x2
    rw [huu, hc]
  have hx3 : x3 N q A = 2 * (N - c) := by
    unfold x3
    rw [hx2]
  have hx4 : x4 q A = (q + 1) * A := rfl
  have hw : N - 2 * (N - c) = a - A := by omega
  refine ⟨u, N - c, a - A, hA1, hu1, by omega, by omega, hh2, huu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [← hb]
    exact hNb
  · rw [← hc]
    omega
  · omega
  · omega
  · rw [← ha]
    omega
  · rw [hx2, hc]
  · exact hx3
  · exact hx4
  · exact hu
  · rw [hx2]
  · rw [hx3]
    exact hw
  · rw [hx4]
    omega
end UMob

namespace UMob
open Finset

/-- the sign indicator of divisibility: `-1` if `p ∣ m`, else `1` -/
def es_eps (p m : ℕ) : ℤ := if p ∣ m then -1 else 1

theorem es_eps_of_dvd {p m : ℕ} (hd : p ∣ m) : es_eps p m = -1 := ite_eq_left hd

theorem es_eps_of_not_dvd {p m : ℕ} (hd : ¬ p ∣ m) : es_eps p m = 1 := ite_eq_right hd

theorem es_eps_sq (p m : ℕ) : es_eps p m * es_eps p m = 1 := by
  by_cases hd : p ∣ m
  · rw [es_eps_of_dvd hd]
    norm_num
  · rw [es_eps_of_not_dvd hd]
    norm_num

/-- a factor not divisible by the prime `p` does not change the indicator -/
theorem es_eps_mul_left {p a m : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    es_eps p (a * m) = es_eps p m := by
  by_cases hm : p ∣ m
  · rw [es_eps_of_dvd hm, es_eps_of_dvd (Dvd.dvd.mul_left hm a)]
  · have ham : ¬ p ∣ a * m := fun hd => (hp.dvd_mul.mp hd).elim ha hm
    rw [es_eps_of_not_dvd hm, es_eps_of_not_dvd ham]

/-- `g m` as a product of indicators over a finite set of primes containing the prime factors -/
theorem es_g_eq_prod (m : ℕ) (hm : m ≠ 0) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hsub : m.primeFactors ⊆ T) : g m = ∏ p ∈ T, es_eps p m := by
  have h1 : ∏ p ∈ m.primeFactors, es_eps p m = ∏ p ∈ T, es_eps p m := by
    apply Finset.prod_subset hsub
    intro p hpT hp
    apply es_eps_of_not_dvd
    intro hd
    exact hp (Nat.mem_primeFactors.mpr ⟨hT p hpT, hd, hm⟩)
  have h2 : ∏ p ∈ m.primeFactors, es_eps p m = ∏ _p ∈ m.primeFactors, (-1 : ℤ) := by
    apply Finset.prod_congr rfl
    intro p hp
    exact es_eps_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  unfold g
  rw [← h1, h2, Finset.prod_const]

/-- `g m` as a product over the primes up to `N`, for `1 ≤ m ≤ N` -/
theorem es_g_le (N m : ℕ) (hm0 : m ≠ 0) (hmN : m ≤ N) :
    g m = ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, es_eps p m := by
  apply es_g_eq_prod m hm0
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩

/-- a pair with sum `N`, at a prime dividing `N`: both members divisible or neither -/
theorem es_pair_dvd {p x y N : ℕ} (hN : N = x + y) (hp : p ∣ N) :
    es_eps p x * es_eps p y = 1 := by
  rw [hN] at hp
  by_cases hx : p ∣ x
  · have hy : p ∣ y := (Nat.dvd_add_right hx).mp hp
    rw [es_eps_of_dvd hx, es_eps_of_dvd hy]
    norm_num
  · have hy : ¬ p ∣ y := fun hy => hx ((Nat.dvd_add_left hy).mp hp)
    rw [es_eps_of_not_dvd hx, es_eps_of_not_dvd hy]
    norm_num

/-- a pair with sum `N`, at a prime not dividing `N`, first member divisible -/
theorem es_pair_left {p x y N : ℕ} (hN : N = x + y) (hp : ¬ p ∣ N) (hx : p ∣ x) :
    es_eps p x * es_eps p y = -1 := by
  rw [hN] at hp
  have hy : ¬ p ∣ y := fun hy => hp (dvd_add hx hy)
  rw [es_eps_of_dvd hx, es_eps_of_not_dvd hy]
  norm_num

/-- a pair with sum `N`, at a prime not dividing `N`, second member divisible -/
theorem es_pair_right {p x y N : ℕ} (hN : N = x + y) (hp : ¬ p ∣ N) (hy : p ∣ y) :
    es_eps p x * es_eps p y = -1 := by
  rw [hN] at hp
  have hx : ¬ p ∣ x := fun hx => hp (dvd_add hx hy)
  rw [es_eps_of_not_dvd hx, es_eps_of_dvd hy]
  norm_num

/-- a pair with no member divisible -/
theorem es_pair_none {p x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) :
    es_eps p x * es_eps p y = 1 := by
  rw [es_eps_of_not_dvd hx, es_eps_of_not_dvd hy]
  norm_num

/-- a pair with odd sum: exactly one member is even -/
theorem es_pair_two {x y N : ℕ} (hN : N = x + y) (hp : ¬ 2 ∣ N) :
    es_eps 2 x * es_eps 2 y = -1 := by
  by_cases hx : 2 ∣ x
  · exact es_pair_left hN hp hx
  · have hy : 2 ∣ y := by omega
    exact es_pair_right hN hp hy

/-- the product of the eight indicators at `p` -/
def es_E (p q h A u v w : ℕ) : ℤ :=
  es_eps p A * es_eps p (q ^ 2 * u) * (es_eps p (q * h * u) * es_eps p v) *
    (es_eps p (2 * v) * es_eps p w) * (es_eps p ((q + 1) * A) * es_eps p (q * w))

/-- case `p ∣ N`: every pair gives `1` -/
theorem es_case_dvd (N p q h A u v w : ℕ) (hpN : p ∣ N)
    (e1 : N = A + q ^ 2 * u) (e2 : N = q * h * u + v) (e3 : N = 2 * v + w)
    (e4 : N = (q + 1) * A + q * w) : es_E p q h A u v w = 1 := by
  have p1 : es_eps p A * es_eps p (q ^ 2 * u) = 1 := es_pair_dvd e1 hpN
  have p2 : es_eps p (q * h * u) * es_eps p v = 1 := es_pair_dvd e2 hpN
  have p3 : es_eps p (2 * v) * es_eps p w = 1 := es_pair_dvd e3 hpN
  have p4 : es_eps p ((q + 1) * A) * es_eps p (q * w) = 1 := es_pair_dvd e4 hpN
  unfold es_E
  rw [p1, p2, p3, p4]
  norm_num

/-- case `p = 2`, `N` odd: every pair gives `-1` -/
theorem es_case_two (N q h A u v w : ℕ) (h2N : ¬ 2 ∣ N)
    (e1 : N = A + q ^ 2 * u) (e2 : N = q * h * u + v) (e3 : N = 2 * v + w)
    (e4 : N = (q + 1) * A + q * w) : es_E 2 q h A u v w = 1 := by
  have p1 : es_eps 2 A * es_eps 2 (q ^ 2 * u) = -1 := es_pair_two e1 h2N
  have p2 : es_eps 2 (q * h * u) * es_eps 2 v = -1 := es_pair_two e2 h2N
  have p3 : es_eps 2 (2 * v) * es_eps 2 w = -1 := es_pair_two e3 h2N
  have p4 : es_eps 2 ((q + 1) * A) * es_eps 2 (q * w) = -1 := es_pair_two e4 h2N
  unfold es_E
  rw [p1, p2, p3, p4]
  norm_num

/-- case `p = q`: three pairs give `-1`, the pair `(2 v, w)` gives `1` -/
theorem es_case_q (N q h A u v w : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqN : ¬ q ∣ N)
    (e1 : N = A + q ^ 2 * u) (e2 : N = q * h * u + v) (e3 : N = 2 * v + w)
    (e4 : N = (q + 1) * A + q * w) : es_E q q h A u v w = -1 := by
  have d1 : q ∣ q ^ 2 * u := Dvd.dvd.mul_right (dvd_pow_self q (by norm_num)) u
  have d2 : q ∣ q * h * u := Dvd.dvd.mul_right (dvd_mul_right q h) u
  have d4 : q ∣ q * w := dvd_mul_right q w
  have n1 : ¬ q ∣ 2 * v := by
    intro hd
    rcases hq.dvd_mul.mp hd with h2 | hv
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    · apply hqN
      rw [e2]
      exact dvd_add d2 hv
  have n2 : ¬ q ∣ w := by
    intro hd
    have e5 : N + w = 2 * (q * h * u) := by omega
    have h3 : q ∣ N + w := by
      rw [e5]
      exact Dvd.dvd.mul_left d2 2
    exact hqN ((Nat.dvd_add_left hd).mp h3)
  have p1 : es_eps q A * es_eps q (q ^ 2 * u) = -1 := es_pair_right e1 hqN d1
  have p2 : es_eps q (q * h * u) * es_eps q v = -1 := es_pair_left e2 hqN d2
  have p3 : es_eps q (2 * v) * es_eps q w = 1 := es_pair_none n1 n2
  have p4 : es_eps q ((q + 1) * A) * es_eps q (q * w) = -1 := es_pair_right e4 hqN d4
  unfold es_E
  rw [p1, p2, p3, p4]
  norm_num

/-- case `p` odd, `q < p`: `p` divides none of `q`, `h`, `q + 1`, `2`, so only `A`, `u`, `v`, `w`
matter and each of them occurs twice -/
theorem es_case_large (p q h A u v w : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hqp : q < p)
    (hq1 : 1 < q) (hh2 : 2 * h = q + 1) : es_E p q h A u v w = 1 := by
  have hpq : ¬ p ∣ q := by
    intro hd
    have hle : p ≤ q := Nat.le_of_dvd (by omega) hd
    omega
  have hph : ¬ p ∣ h := by
    intro hd
    have hle : p ≤ h := Nat.le_of_dvd (by omega) hd
    omega
  have hp2' : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hpq1 : ¬ p ∣ q + 1 := by
    rw [← hh2]
    intro hd
    exact (hp.dvd_mul.mp hd).elim hp2' hph
  have hpqq : ¬ p ∣ q ^ 2 := fun hd => hpq (hp.dvd_of_dvd_pow hd)
  have hpqh : ¬ p ∣ q * h := fun hd => (hp.dvd_mul.mp hd).elim hpq hph
  have r2 : es_eps p (q ^ 2 * u) = es_eps p u := es_eps_mul_left hp hpqq
  have r3 : es_eps p (q * h * u) = es_eps p u := es_eps_mul_left hp hpqh
  have r5 : es_eps p (2 * v) = es_eps p v := es_eps_mul_left hp hp2'
  have r7 : es_eps p ((q + 1) * A) = es_eps p A := es_eps_mul_left hp hpq1
  have r8 : es_eps p (q * w) = es_eps p w := es_eps_mul_left hp hpq
  have sA : es_eps p A * es_eps p A = 1 := es_eps_sq p A
  have su : es_eps p u * es_eps p u = 1 := es_eps_sq p u
  have sv : es_eps p v * es_eps p v = 1 := es_eps_sq p v
  have sw : es_eps p w * es_eps p w = 1 := es_eps_sq p w
  unfold es_E
  rw [r2, r3, r5, r7, r8]
  calc es_eps p A * es_eps p u * (es_eps p u * es_eps p v) * (es_eps p v * es_eps p w) *
        (es_eps p A * es_eps p w)
      = (es_eps p A * es_eps p A) * (es_eps p u * es_eps p u) * (es_eps p v * es_eps p v) *
        (es_eps p w * es_eps p w) := by ring
    _ = 1 := by
      rw [sA, su, sv, sw]
      norm_num

/-- the product of the eight indicators at a prime `p ≠ q` is `1` -/
theorem es_E_ne (N q h A u v w : ℕ) (hq : q.Prime)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N)
    (hh2 : 2 * h = q + 1)
    (e1 : N = A + q ^ 2 * u) (e2 : N = q * h * u + v) (e3 : N = 2 * v + w)
    (e4 : N = (q + 1) * A + q * w) (p : ℕ) (hp : p.Prime) (hpq : p ≠ q) :
    es_E p q h A u v w = 1 := by
  by_cases hpN : p ∣ N
  · exact es_case_dvd N p q h A u v w hpN e1 e2 e3 e4
  · by_cases hp2 : p = 2
    · rw [hp2] at hpN
      rw [hp2]
      exact es_case_two N q h A u v w hpN e1 e2 e3 e4
    · have hqp : q < p := by
        rcases Nat.lt_or_ge p q with hlt | hge
        · exact absurd (hmin p hp hp2 hlt) hpN
        · omega
      exact es_case_large p q h A u v w hp hp2 hqp hq.one_lt hh2

theorem eight_sign (N q h A u v w : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqN : ¬ q ∣ N)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N)
    (hh2 : 2 * h = q + 1) (hA : 1 ≤ A) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (e1 : N = A + q ^ 2 * u) (e2 : N = q * h * u + v) (e3 : N = 2 * v + w)
    (e4 : N = (q + 1) * A + q * w) :
    g A * g (q ^ 2 * u) * (g (q * h * u) * g v) * (g (2 * v) * g w) *
      (g ((q + 1) * A) * g (q * w)) = -1 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hh0 : h ≠ 0 := by omega
  have hA0 : A ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have n2 : q ^ 2 * u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq0) hu0
  have n3 : q * h * u ≠ 0 := mul_ne_zero (mul_ne_zero hq0 hh0) hu0
  have n5 : 2 * v ≠ 0 := by omega
  have n7 : (q + 1) * A ≠ 0 := mul_ne_zero (Nat.succ_ne_zero q) hA0
  have n8 : q * w ≠ 0 := mul_ne_zero hq0 hw0
  have g1 := es_g_le N A hA0 (by omega)
  have g2 := es_g_le N (q ^ 2 * u) n2 (by omega)
  have g3 := es_g_le N (q * h * u) n3 (by omega)
  have g4 := es_g_le N v hv0 (by omega)
  have g5 := es_g_le N (2 * v) n5 (by omega)
  have g6 := es_g_le N w hw0 (by omega)
  have g7 := es_g_le N ((q + 1) * A) n7 (by omega)
  have g8 := es_g_le N (q * w) n8 (by omega)
  have hqT : q ∈ (Finset.range (N + 1)).filter Nat.Prime := by
    have hle : q ≤ q * w := Nat.le_mul_of_pos_right q (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have hprod : g A * g (q ^ 2 * u) * (g (q * h * u) * g v) * (g (2 * v) * g w) *
      (g ((q + 1) * A) * g (q * w)) =
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, es_E p q h A u v w := by
    rw [g1, g2, g3, g4, g5, g6, g7, g8]
    simp only [es_E, Finset.prod_mul_distrib]
  rw [hprod, Finset.prod_eq_single q]
  · exact es_case_q N q h A u v w hq hq2 hqN e1 e2 e3 e4
  · intro p hp hpq
    exact es_E_ne N q h A u v w hq hmin hh2 e1 e2 e3 e4 p (Finset.mem_filter.mp hp).2 hpq
  · intro hq'
    exact absurd hqT hq'
end UMob

namespace UMob
open Finset

/-- the sign `g` takes the values `1` and `-1` only -/
theorem ca_g_pm (n : ℕ) : g n = 1 ∨ g n = -1 := by
  unfold g
  exact neg_one_pow_eq_or ℤ _

/-- a pair sign is `1` or `-1` -/
theorem ca_ps_pm (N x : ℕ) : ps N x = 1 ∨ ps N x = -1 := by
  unfold ps
  rcases ca_g_pm x with h1 | h1 <;> rcases ca_g_pm (N - x) with h2 | h2 <;> rw [h1, h2] <;> simp

/-- four signs with product `-1`: every sign occurs among them -/
theorem ca_sign (a b c d σ : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hσ : σ = 1 ∨ σ = -1)
    (h : a * b * c * d = -1) : a = σ ∨ b = σ ∨ c = σ ∨ d = σ := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases hσ with rfl | rfl <;> omega

/-- the four pair signs of an element of `setA` multiply to `-1` -/
theorem ca_four (N q A : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqN : ¬ q ∣ N)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N) (hA : A ∈ setA N q) :
    ps N A * ps N (x2 N q A) * ps N (x3 N q A) * ps N (x4 q A) = -1 := by
  obtain ⟨u, v, w, hA1, hu, hv, hw, hh2, huu, e1, e2, e3, e4, e5, d2, d3, d4, s1, s2, s3, s4⟩ :=
    constr_arith N q A hq hq2 hA
  have h := eight_sign N q (hh q) A u v w hq hq2 hqN hmin hh2 hA1 hu hv hw e1 e2 e3 e4
  unfold ps
  rw [s1, s2, s3, s4, d2, d3, d4]
  exact h

/-- one of the four pairs of an element of `setA` has the sign `σ` -/
theorem ca_one_of_four (N q A : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqN : ¬ q ∣ N)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hA : A ∈ setA N q) :
    ps N A = σ ∨ ps N (x2 N q A) = σ ∨ ps N (x3 N q A) = σ ∨ ps N (x4 q A) = σ :=
  ca_sign _ _ _ _ σ (ca_ps_pm _ _) (ca_ps_pm _ _) (ca_ps_pm _ _) (ca_ps_pm _ _) hσ
    (ca_four N q A hq hq2 hqN hmin hA)

/-- range of the first member of the first pair -/
theorem ca_range1 (N q A : ℕ) (hA : A ∈ setA N q) : 1 ≤ A ∧ A ≤ N - 1 := by
  unfold setA at hA
  rw [Finset.mem_filter, Finset.mem_Icc] at hA
  exact hA.1

/-- range of the first member of the second pair -/
theorem ca_range2 (N q A : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hA : A ∈ setA N q) :
    1 ≤ x2 N q A ∧ x2 N q A ≤ N - 1 := by
  obtain ⟨u, v, w, hA1, hu, hv, hw, hh2, huu, e1, e2, e3, e4, e5, d2, d3, d4, s1, s2, s3, s4⟩ :=
    constr_arith N q A hq hq2 hA
  rw [d2]
  omega

/-- range of the first member of the third pair -/
theorem ca_range3 (N q A : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hA : A ∈ setA N q) :
    1 ≤ x3 N q A ∧ x3 N q A ≤ N - 1 := by
  obtain ⟨u, v, w, hA1, hu, hv, hw, hh2, huu, e1, e2, e3, e4, e5, d2, d3, d4, s1, s2, s3, s4⟩ :=
    constr_arith N q A hq hq2 hA
  rw [d3]
  omega

/-- range of the first member of the fourth pair -/
theorem ca_range4 (N q A : ℕ) (hA : A ∈ setA N q) : 1 ≤ x4 q A ∧ x4 q A ≤ N - 1 := by
  unfold setA at hA
  rw [Finset.mem_filter, Finset.mem_Icc] at hA
  unfold x4
  have h1 : 0 < (q + 1) * A := Nat.mul_pos (Nat.succ_pos q) hA.1.1
  have h2 : (q + 1) * A < N := hA.2.2
  omega

/-- the map `x2` is injective on `setA` -/
theorem ca_inj2 (N q A B : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hA : A ∈ setA N q)
    (hB : B ∈ setA N q) (h : x2 N q A = x2 N q B) : A = B := by
  obtain ⟨u, v, w, hA1, hu, hv, hw, hh2, huu, e1, e2, e3, e4, e5, d2, d3, d4, s1, s2, s3, s4⟩ :=
    constr_arith N q A hq hq2 hA
  obtain ⟨u', v', w', hB1, hu', hv', hw', hh2', huu', e1', e2', e3', e4', e5', d2', d3', d4',
    s1', s2', s3', s4'⟩ := constr_arith N q B hq hq2 hB
  rw [d2, d2'] at h
  have hq0 : 0 < q := hq.pos
  have hh0 : 0 < hh q := by omega
  have hpos : 0 < q * hh q := Nat.mul_pos hq0 hh0
  have hu2 : u = u' := Nat.eq_of_mul_eq_mul_left hpos h
  rw [← hu2] at e1'
  omega

/-- the map `x3` is injective on `setA` -/
theorem ca_inj3 (N q A B : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hA : A ∈ setA N q)
    (hB : B ∈ setA N q) (h : x3 N q A = x3 N q B) : A = B := by
  apply ca_inj2 N q A B hq hq2 hA hB
  have hA2 := ca_range2 N q A hq hq2 hA
  have hB2 := ca_range2 N q B hq hq2 hB
  unfold x3 at h
  omega

/-- the map `x4` is injective -/
theorem ca_inj4 (q A B : ℕ) (h : x4 q A = x4 q B) : A = B := by
  unfold x4 at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) h

/-- a map from `setA` into `[1, N - 1]`, injective on `setA`: the elements whose image pair has
the sign `σ` are at most `PP N σ` -/
theorem ca_card (N q : ℕ) (σ : ℤ) (f : ℕ → ℕ)
    (hr : ∀ A ∈ setA N q, 1 ≤ f A ∧ f A ≤ N - 1)
    (hi : ∀ A ∈ setA N q, ∀ B ∈ setA N q, f A = f B → A = B) :
    ((setA N q).filter (fun A : ℕ => ps N (f A) = σ)).card ≤ PP N σ := by
  unfold PP
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter] at hA
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hr A hA.1, hA.2⟩
  · intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    exact hi A hA.1 B hB.1 hAB

/-- four sets of at most `m` elements each -/
theorem ca_union4 (S1 S2 S3 S4 : Finset ℕ) (m : ℕ) (h1 : S1.card ≤ m) (h2 : S2.card ≤ m)
    (h3 : S3.card ≤ m) (h4 : S4.card ≤ m) : (S1 ∪ (S2 ∪ (S3 ∪ S4))).card ≤ 4 * m := by
  have a1 := Finset.card_union_le S1 (S2 ∪ (S3 ∪ S4))
  have a2 := Finset.card_union_le S2 (S3 ∪ S4)
  have a3 := Finset.card_union_le S3 S4
  omega

theorem card_A_le (N q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqN : ¬ q ∣ N)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (setA N q).card ≤ 4 * PP N σ := by
  have h1 : ((setA N q).filter (fun A : ℕ => ps N A = σ)).card ≤ PP N σ :=
    ca_card N q σ (fun A : ℕ => A) (fun A hA => ca_range1 N q A hA) (fun A _ B _ h => h)
  have h2 : ((setA N q).filter (fun A : ℕ => ps N (x2 N q A) = σ)).card ≤ PP N σ :=
    ca_card N q σ (fun A : ℕ => x2 N q A) (fun A hA => ca_range2 N q A hq hq2 hA)
      (fun A hA B hB h => ca_inj2 N q A B hq hq2 hA hB h)
  have h3 : ((setA N q).filter (fun A : ℕ => ps N (x3 N q A) = σ)).card ≤ PP N σ :=
    ca_card N q σ (fun A : ℕ => x3 N q A) (fun A hA => ca_range3 N q A hq hq2 hA)
      (fun A hA B hB h => ca_inj3 N q A B hq hq2 hA hB h)
  have h4 : ((setA N q).filter (fun A : ℕ => ps N (x4 q A) = σ)).card ≤ PP N σ :=
    ca_card N q σ (fun A : ℕ => x4 q A) (fun A hA => ca_range4 N q A hA)
      (fun A _ B _ h => ca_inj4 q A B h)
  have hcov : setA N q ⊆ (setA N q).filter (fun A : ℕ => ps N A = σ) ∪
      ((setA N q).filter (fun A : ℕ => ps N (x2 N q A) = σ) ∪
        ((setA N q).filter (fun A : ℕ => ps N (x3 N q A) = σ) ∪
          (setA N q).filter (fun A : ℕ => ps N (x4 q A) = σ))) := by
    intro A hA
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    rcases ca_one_of_four N q A hq hq2 hqN hmin σ hσ hA with h | h | h | h
    · exact Or.inl ⟨hA, h⟩
    · exact Or.inr (Or.inl ⟨hA, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hA, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hA, h⟩))
  exact le_trans (Finset.card_le_card hcov) (ca_union4 _ _ _ _ _ h1 h2 h3 h4)
end UMob

namespace UMob
open Finset

/-- the progression `r + j Q`, `j < J`, lies in the residue class set and is injective, so the set
has at least `J` elements -/
theorem cl_count (N q Q r T J : ℕ) (hQ : 0 < Q) (hr1 : 1 ≤ r) (hrQ : r < Q) (hrN : N % Q = r)
    (hN : 1 ≤ N) (hT : (q + 1) * T ≤ N - 1) (hJ : J * Q ≤ T + Q - r) :
    J ≤ ((Finset.Icc 1 (N - 1)).filter (fun A : ℕ => A % Q = N % Q ∧ (q + 1) * A < N)).card := by
  have hcard : (Finset.range J).card ≤
      ((Finset.Icc 1 (N - 1)).filter (fun A : ℕ => A % Q = N % Q ∧ (q + 1) * A < N)).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => r + j * Q)
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      have h1 : (j + 1) * Q ≤ J * Q := Nat.mul_le_mul_right Q hj
      have h1' : j * Q + Q ≤ J * Q := by
        have e : (j + 1) * Q = j * Q + Q := by ring
        rw [← e]
        exact h1
      have h2 : r + j * Q ≤ T := by omega
      have h3 : (q + 1) * (r + j * Q) ≤ (q + 1) * T := Nat.mul_le_mul_left (q + 1) h2
      have h4 : T ≤ (q + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos q)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrQ, hrN]
      · exact lt_of_le_of_lt (le_trans h3 hT) (by omega)
    · intro a _ b _ hab
      have hab' : r + a * Q = r + b * Q := hab
      exact Nat.eq_of_mul_eq_mul_right hQ (Nat.add_left_cancel hab')
  rwa [Finset.card_range] at hcard

/-- the count `J = (T + q² - r) / q²` with `T = (N - 1) / (q + 1)`, `r = N % q²`, in natural numbers:
`J` is at most the cardinality of `setA N q`, and `N ≤ (q + 1) q² (J + 1)` -/
theorem cl_nat (N q : ℕ) (hq : q.Prime) (hqN : ¬ q ∣ N) :
    ∃ J : ℕ, J ≤ (setA N q).card ∧ N ≤ (q + 1) * (q ^ 2 * (J + 1)) := by
  have hQ : 0 < q ^ 2 := pow_pos hq.pos 2
  have hN : 1 ≤ N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0] at hqN
    exact hqN (dvd_zero q)
  have hrQ : N % q ^ 2 < q ^ 2 := Nat.mod_lt N hQ
  have hr1 : 1 ≤ N % q ^ 2 := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    exact hqN (dvd_trans (dvd_pow_self q two_ne_zero) (Nat.dvd_of_mod_eq_zero h0))
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = (N - 1) / (q + 1) := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = (T + q ^ 2 - N % q ^ 2) / q ^ 2 := ⟨_, rfl⟩
  have hT1 : (q + 1) * T ≤ N - 1 := by
    rw [hTdef]
    exact Nat.mul_div_le (N - 1) (q + 1)
  have hq1 : 0 < q + 1 := Nat.succ_pos q
  have hT2 : N - 1 < (q + 1) * T + (q + 1) := by
    have h1 : (q + 1) * ((N - 1) / (q + 1)) + (N - 1) % (q + 1) = N - 1 :=
      Nat.div_add_mod (N - 1) (q + 1)
    have h2 : (N - 1) % (q + 1) < q + 1 := Nat.mod_lt (N - 1) hq1
    rw [← hTdef] at h1
    omega
  have hJ1 : J * q ^ 2 ≤ T + q ^ 2 - N % q ^ 2 := by
    rw [hJdef]
    exact Nat.div_mul_le_self _ _
  have hJ2 : T + q ^ 2 - N % q ^ 2 < J * q ^ 2 + q ^ 2 := by
    have h1 : (T + q ^ 2 - N % q ^ 2) / q ^ 2 * q ^ 2 + (T + q ^ 2 - N % q ^ 2) % q ^ 2 =
        T + q ^ 2 - N % q ^ 2 := Nat.div_add_mod' (T + q ^ 2 - N % q ^ 2) (q ^ 2)
    have h2 : (T + q ^ 2 - N % q ^ 2) % q ^ 2 < q ^ 2 := Nat.mod_lt (T + q ^ 2 - N % q ^ 2) hQ
    rw [← hJdef] at h1
    omega
  refine ⟨J, cl_count N q (q ^ 2) (N % q ^ 2) T J hQ hr1 hrQ rfl hN hT1 hJ1, ?_⟩
  have h1 : T + 1 ≤ q ^ 2 * (J + 1) := by
    have e : q ^ 2 * (J + 1) = J * q ^ 2 + q ^ 2 := by ring
    rw [e]
    omega
  have h2 : (q + 1) * (T + 1) ≤ (q + 1) * (q ^ 2 * (J + 1)) := Nat.mul_le_mul_left (q + 1) h1
  have e2 : (q + 1) * (T + 1) = (q + 1) * T + (q + 1) := by ring
  omega

theorem card_A_lower (N q : ℕ) (hq : q.Prime) (hqN : ¬ q ∣ N) :
    (N : ℝ) / (((q : ℝ) + 1) * (q : ℝ) ^ 2) - 1 ≤ ((setA N q).card : ℝ) := by
  obtain ⟨J, hcount, hnat⟩ := cl_nat N q hq hqN
  have hreal : (N : ℝ) ≤ ((q : ℝ) + 1) * ((q : ℝ) ^ 2 * ((J : ℝ) + 1)) := by exact_mod_cast hnat
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hden : (0 : ℝ) < ((q : ℝ) + 1) * (q : ℝ) ^ 2 := by positivity
  have hdiv : (N : ℝ) / (((q : ℝ) + 1) * (q : ℝ) ^ 2) ≤ (J : ℝ) + 1 := by
    rw [div_le_iff₀ hden]
    have e : ((J : ℝ) + 1) * (((q : ℝ) + 1) * (q : ℝ) ^ 2) =
        ((q : ℝ) + 1) * ((q : ℝ) ^ 2 * ((J : ℝ) + 1)) := by ring
    rw [e]
    exact hreal
  have hJc : (J : ℝ) ≤ ((setA N q).card : ℝ) := by exact_mod_cast hcount
  linarith
end UMob

namespace UMob
open Finset

theorem ci_g_cases (n : ℕ) : g n = 1 ∨ g n = -1 := by
  unfold g
  exact neg_one_pow_eq_or ℤ _

theorem ci_point (x y s t : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    4 * (if x = s ∧ y = t then (1:ℤ) else 0) - 2 * (if x * y = s * t then (1:ℤ) else 0)
      = s * x + t * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hs with rfl | rfl <;>
    rcases ht with rfl | rfl <;> norm_num

theorem ci_reflect (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 (N - 1), g (N - a) = ∑ a ∈ Finset.Icc 1 (N - 1), g a := by
  apply Finset.sum_nbij' (fun a => N - a) (fun a => N - a)
  · intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    show N - (N - a) = a
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    show N - (N - a) = a
    omega
  · intro a _
    rfl

theorem ci_abs (S s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    -(2 * |S|) ≤ (s + t) * S := by
  have ha := neg_abs_le S
  have hb := le_abs_self S
  have hc := abs_nonneg S
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have e : ((1:ℤ) + 1) * S = 2 * S := by ring
    rw [e]
    linarith
  · have e : ((1:ℤ) + -1) * S = 0 := by ring
    rw [e]
    linarith
  · have e : ((-1:ℤ) + 1) * S = 0 := by ring
    rw [e]
    linarith
  · have e : ((-1:ℤ) + -1) * S = -(2 * S) := by ring
    rw [e]
    linarith

theorem count_identity (N : ℕ) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    2 * (PP N (s * t) : ℤ) - 2 * |SS (N - 1)| ≤ 4 * (RR N s t : ℤ) := by
  have hP : (PP N (s * t) : ℤ) =
      ∑ a ∈ Finset.Icc 1 (N - 1), (if g a * g (N - a) = s * t then (1:ℤ) else 0) := by
    unfold PP
    rw [Finset.natCast_card_filter]
  have hR : (RR N s t : ℤ) =
      ∑ a ∈ Finset.Icc 1 (N - 1), (if g a = s ∧ g (N - a) = t then (1:ℤ) else 0) := by
    unfold RR
    rw [Finset.natCast_card_filter]
  have hI : Finset.Icc 1 (N - 1) = Finset.Ioc 0 (N - 1) := Finset.Icc_succ_left_eq_Ioc _ _
  have hS : SS (N - 1) = ∑ a ∈ Finset.Icc 1 (N - 1), g a := by
    unfold SS
    rw [hI]
  have key : 4 * (RR N s t : ℤ) - 2 * (PP N (s * t) : ℤ) = (s + t) * SS (N - 1) := by
    rw [hP, hR, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : ∀ a ∈ Finset.Icc 1 (N - 1),
        4 * (if g a = s ∧ g (N - a) = t then (1:ℤ) else 0)
          - 2 * (if g a * g (N - a) = s * t then (1:ℤ) else 0) = s * g a + t * g (N - a) :=
      fun a _ => ci_point _ _ s t (ci_g_cases a) (ci_g_cases (N - a)) hs ht
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ci_reflect]
    ring
  have h2 := ci_abs (SS (N - 1)) s t hs ht
  linarith
end UMob

-- The main theorem from the interface lemmas.
namespace UMob

open Finset

/-- the smallest odd prime that does not divide `N` -/
theorem exists_q (N : ℕ) (hN : 1 ≤ N) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ N ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p < q → p ∣ N := by
  classical
  have hex : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ N := by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (N + 3)
    refine ⟨p, hpp, by omega, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2, ?_⟩
  intro p hp hp2 hlt
  by_contra hnd
  exact Nat.find_min hex hlt ⟨hp, hp2, hnd⟩

/-- the final numerical inequality, in real variables only -/
theorem final_num (C x L qr a P R S : ℝ) (hC : 0 < C) (h1 : 3 ≤ qr) (h2 : qr ≤ 2 * L)
    (h3 : x / ((qr + 1) * qr ^ 2) - 1 ≤ a) (h4 : a ≤ 4 * P) (h5 : 2 * P - 2 * S ≤ 4 * R)
    (h6 : S ≤ C * x / L ^ 4) (h7 : 256 * C ≤ L) (h8 : 64 * L ^ 3 ≤ x) :
    x ≤ 128 * L ^ 3 * R := by
  have hL : 0 < L := by linarith
  have hD : 0 < L ^ 3 := pow_pos hL 3
  have hx : 0 < x := by linarith
  have hq0 : 0 < qr := by linarith
  have hden0 : 0 < (qr + 1) * qr ^ 2 := by positivity
  have hden : (qr + 1) * qr ^ 2 ≤ 32 / 3 * L ^ 3 := by
    have ha : (qr + 1) * qr ^ 2 ≤ 4 / 3 * qr * qr ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg qr)
    have hb : qr ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hq0.le h2 3
    have hc : 4 / 3 * qr * qr ^ 2 = 4 / 3 * qr ^ 3 := by ring
    have hd : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
    linarith
  have key1 : 3 * x ≤ 32 * L ^ 3 * (a + 1) := by
    have h31 : x / ((qr + 1) * qr ^ 2) ≤ a + 1 := by linarith
    have ha1 : 0 ≤ a + 1 := le_trans (by positivity) h31
    have h32 : x ≤ (a + 1) * ((qr + 1) * qr ^ 2) := (div_le_iff₀ hden0).mp h31
    have h33 : (a + 1) * ((qr + 1) * qr ^ 2) ≤ (a + 1) * (32 / 3 * L ^ 3) :=
      mul_le_mul_of_nonneg_left hden ha1
    linarith
  have key2 : S * (256 * L ^ 3) ≤ x := by
    have h61 : S * (256 * L ^ 3) ≤ C * x / L ^ 4 * (256 * L ^ 3) :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    have h62 : C * x / L ^ 4 * (256 * L ^ 3) = 256 * C * x / L := by
      field_simp
    have h63 : 256 * C * x / L ≤ x := by
      rw [div_le_iff₀ hL]
      have := mul_le_mul_of_nonneg_right h7 hx.le
      linarith
    linarith
  have e1 : 32 * L ^ 3 * (2 * P - 2 * S) ≤ 32 * L ^ 3 * (4 * R) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have e2 : 16 * L ^ 3 * a ≤ 16 * L ^ 3 * (4 * P) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith [e1, e2, key1, key2, h8]

theorem main : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    (N : ℝ) ≤ 128 * (Real.log (N : ℝ)) ^ 3 *
      (((Finset.Icc 1 (N - 1)).filter (fun a : ℕ => g a = s ∧ g (N - a) = t)).card : ℝ) := by
  obtain ⟨C, hC, hS⟩ := sg_bound
  obtain ⟨N₁, hq⟩ := q_small
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 256 * C ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, 64 * Real.log (N : ℝ) ^ 3 ≤ N := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (show (0:ℝ) < 1 / 64 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, Filter.eventually_ge_atTop 1]
      with N hN hN1
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have h2 : ‖Real.log (N : ℝ) ^ 3‖ ≤ 1 / 64 * ‖(N : ℝ)‖ := hN
    rw [Real.norm_of_nonneg (pow_nonneg hl _), Real.norm_of_nonneg (Nat.cast_nonneg N)] at h2
    linarith
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨max (max N₁ N₂) 1, fun N hN s t hs ht => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN0 : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨h7, h8⟩ := hN₂ N hN2
  have hL : 0 < Real.log (N : ℝ) := by linarith
  obtain ⟨q, hqp, hq2, hqN, hmin⟩ := exists_q N hN0
  have hqs := hq N hN1 q hqp hq2 hmin
  have hq3 : (3:ℝ) ≤ q := by
    have h3 : 3 ≤ q := by
      have := hqp.two_le
      omega
    exact_mod_cast h3
  have hσ : s * t = 1 ∨ s * t = -1 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  have h3 := card_A_lower N q hqp hqN
  have h4 : ((setA N q).card : ℝ) ≤ 4 * (PP N (s * t) : ℝ) := by
    exact_mod_cast card_A_le N q hqp hq2 hqN hmin (s * t) hσ
  have h5 : 2 * (PP N (s * t) : ℝ) - 2 * |((SS (N - 1) : ℤ) : ℝ)| ≤ 4 * (RR N s t : ℝ) := by
    have h := count_identity N s t hs ht
    have h' : ((2 * (PP N (s * t) : ℤ) - 2 * |SS (N - 1)| : ℤ) : ℝ) ≤ ((4 * (RR N s t : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr h
    push_cast at h'
    exact h'
  have h6 : |((SS (N - 1) : ℤ) : ℝ)| ≤ C * N / Real.log (N : ℝ) ^ 4 := by
    apply (hS (N - 1)).trans
    have hc1 : (((N - 1 : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hN0r : (0:ℝ) < N := by exact_mod_cast hN0
    have hc2 : Real.log (N : ℝ) ≤ mb_l (N - 1) := by
      unfold mb_l
      apply Real.log_le_log hN0r
      have : (N : ℝ) = (((N - 1 : ℕ) : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hN0]
        simp
      linarith [Nat.cast_nonneg (α := ℝ) (N - 1)]
    have hc3 : Real.log (N : ℝ) ^ 4 ≤ mb_l (N - 1) ^ 4 := pow_le_pow_left₀ hL.le hc2 4
    have hc4 : 0 < Real.log (N : ℝ) ^ 4 := pow_pos hL 4
    have hc5 : C * (((N - 1 : ℕ) : ℕ) : ℝ) ≤ C * N := mul_le_mul_of_nonneg_left hc1 hC.le
    calc C * (((N - 1 : ℕ) : ℕ) : ℝ) / mb_l (N - 1) ^ 4
        ≤ C * (((N - 1 : ℕ) : ℕ) : ℝ) / Real.log (N : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) hc4 hc3
      _ ≤ C * N / Real.log (N : ℝ) ^ 4 := div_le_div_of_nonneg_right hc5 hc4.le
  exact final_num C N (Real.log (N : ℝ)) q _ _ _ _ hC hq3 hqs h3 h4 h5 h6 h7 h8

end UMob

theorem Conjectures.Goldbach.UnitaryMoebiusSignPatterns : (by
  classical
  exact ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    (N : ℝ) ≤ 128 * (Real.log (N : ℝ)) ^ 3 * (((Finset.Icc 1 (N - 1)).filter (fun a : ℕ => (-1 : ℤ) ^ ((a.primeFactors).card) = s ∧ (-1 : ℤ) ^ (((N - a).primeFactors).card) = t)).card : ℝ)) := by
  exact UMob.main
