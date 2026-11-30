import Mathlib
import Main
import Conjectures.Cuts.Taskb0bd46f76b5c763cb7f03868
import Conjectures.TwinPrimes.MoebiusMoments

section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the parameters of the cell as functions of `n` -/
noncomputable def pU (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
noncomputable def pB2 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
noncomputable def pB3 (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊
noncomputable def pA0 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/2:ℝ)⌋₊
noncomputable def pr (n : ℕ) : ℝ := ((256*pB2 n*Nat.log 2 (n+2)^2 : ℕ):ℝ)/n

/-- the modulus of the model -/
def modelW (n : ℕ) : ℕ := (Finset.Icc 1 (Nat.log 2 (n+2)/64)).lcm id

/-- a residue class below `n` -/
def cls (n r : ℕ) : Finset ℕ := (Finset.range (n+1)).filter (fun m => m % modelW n = r)

/-- the model term -/
noncomputable def model (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.image (fun m : ℕ => m % modelW n) (Finset.range (n+1)),
    ((∑ m ∈ cls n r, wT (pU n) (pB2 n) (pB3 n) m) * ∑ m ∈ cls n r, wT (pU n) (pB2 n) (pB3 n) (n - m)) / ((cls n r).card : ℝ)

/-- Moebius mean value over the integers coprime to `q` -/
noncomputable def mq (q Y : ℕ) : ℝ :=
  ∑ e ∈ (Finset.Icc 1 Y).filter (fun e => e.Coprime q), ((moebius e : ℤ) : ℝ)/e

/-- the resonance coefficient of the step `d*k` at the denominator `q` -/
noncomputable def Ecoef (U q k : ℕ) : ℝ :=
  -∑ d ∈ (Finset.Icc 1 U).filter (fun d => q ∣ d*k), ((moebius d : ℤ) : ℝ)/d

/-- coefficients of the elementary main term -/
noncomputable def rho (U A1 A2 n q m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioc U (n/A1), if A1*k < m ∧ m ≤ A2*k then vonMangoldt k / k * Ecoef U q k else 0

/-- the elementary main term -/
noncomputable def NN (U A1 A2 n q : ℕ) (b : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n, ((rho U A1 A2 n q m : ℝ) : ℂ) * ee ((m:ℝ)*b)

/-- the size of the coefficients of the elementary main term -/
noncomputable def kap (U K q : ℕ) : ℝ := ∑ k ∈ Finset.Ioc U K, vonMangoldt k / k * |Ecoef U q k|

/-- the main term on the arcs of denominator `q` -/
noncomputable def Pq (n q : ℕ) (b : ℝ) : ℂ :=
  Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) * geo n b + NN (pU n) (pA0 n) (pB3 n) n q b

/-- the size of the main term on the arcs of denominator `q` -/
noncomputable def Kq (n q : ℕ) : ℝ :=
  ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n))‖ + kap (pU n) (n/pA0 n) q

theorem NN_cont (U A1 A2 n q : ℕ) : Continuous (NN U A1 A2 n q) := by
  unfold NN
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))

theorem Pq_cont (n q : ℕ) : Continuous (Pq n q) := by
  unfold Pq
  exact (continuous_const.mul (geo_cont n)).add (NN_cont _ _ _ n q)

theorem cq_le (q n : ℕ) : ‖cq q n‖ ≤ q := by
  unfold cq
  apply (norm_sum_le _ _).trans
  simp only [ee_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)

end T33

end
section

namespace T33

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

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

theorem mb_psi (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |Rpsi N| ≤ C * Real.sqrt N * Real.log ((N:ℝ)+3)^2 := by
  obtain ⟨C, hC, h⟩ := mm_psi_bound hRH
  refine ⟨C, hC, fun N => ?_⟩
  have h1 := h N
  have e : ∑ k ∈ Finset.range (N+1), vonMangoldt k = ∑ k ∈ Ioc 0 N, vonMangoldt k := by
    have : Finset.range (N+1) = insert 0 (Ioc 0 N) := by
      ext x; simp only [mem_range, mem_insert, mem_Ioc]; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [e] at h1
  unfold Rpsi
  apply h1.trans
  have h2 : Real.log (2 + (N:ℝ)) ≤ Real.log ((N:ℝ)+3) := Real.log_le_log (by positivity) (by linarith)
  have h3 : 0 ≤ Real.log (2 + (N:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h4 := pow_le_pow_left₀ h3 h2 2
  have h5 : 0 ≤ C * Real.sqrt N := by positivity
  exact mul_le_mul_of_nonneg_left h4 h5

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
    have h1 := HalfW.harm_Icc (D-1)
    have h2 : ((D-1 : ℕ):ℝ) + 1 = D := by
      rw [Nat.cast_sub hD]; simp
    rw [h2] at h1
    exact h1
  have h0 : 0 ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) := by positivity
  calc
    _ ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) * (1 + Real.log D) := mul_le_mul_of_nonneg_left hharm h0
    _ = _ := by ring

theorem mb_T4 (C : ℝ) (hC : 0 ≤ C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * Real.sqrt N * mb_l N ^2) (N D : ℕ)
    (hD : 1 ≤ D) :
    ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) ≤ 3 * C * N * mb_l N ^2 / Real.sqrt D := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hl0 : 0 ≤ mb_l N := by have := mb_l_gt N; linarith
  have hterm : ∀ k ∈ Ioc 0 (N/D), |Rpsi (N/k)| + |Rpsi (D-1)| ≤
      C * mb_l N ^2 * Real.sqrt N * (1/Real.sqrt k) + C * mb_l N ^2 * Real.sqrt D := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have hkD : k * D ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hk2
    have hDN : D ≤ N := by nlinarith
    have a1 : |Rpsi (N/k)| ≤ C * mb_l N ^2 * Real.sqrt N * (1/Real.sqrt k) := by
      apply (hpsi (N/k)).trans
      have h1 : Real.sqrt ((N/k : ℕ):ℝ) ≤ Real.sqrt N * (1/Real.sqrt k) := by
        rw [mul_one_div, ← Real.sqrt_div (Nat.cast_nonneg N)]
        exact Real.sqrt_le_sqrt Nat.cast_div_le
      have h2 : mb_l (N/k) ^ 2 ≤ mb_l N ^ 2 :=
        pow_le_pow_left₀ (by have := mb_l_gt (N/k); linarith) (mb_l_mono (Nat.div_le_self N k)) 2
      calc
        _ ≤ C * (Real.sqrt N * (1/Real.sqrt k)) * mb_l N ^ 2 := by gcongr
        _ = _ := by ring
    have a2 : |Rpsi (D-1)| ≤ C * mb_l N ^2 * Real.sqrt D := by
      apply (hpsi (D-1)).trans
      have h1 : Real.sqrt ((D-1 : ℕ):ℝ) ≤ Real.sqrt D :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le D 1)
      have h2 : mb_l (D-1) ^ 2 ≤ mb_l N ^ 2 :=
        pow_le_pow_left₀ (by have := mb_l_gt (D-1); linarith) (mb_l_mono (by omega)) 2
      calc
        _ ≤ C * Real.sqrt D * mb_l N ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have h1 := mb_sum_inv_sqrt (N/D)
  have h2 : Real.sqrt ((N/D : ℕ):ℝ) ≤ Real.sqrt N / Real.sqrt D := by
    rw [← Real.sqrt_div (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt Nat.cast_div_le
  have h3 : ((N/D : ℕ):ℝ) ≤ (N:ℝ)/D := Nat.cast_div_le
  have h4 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have h5 : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have hc0 : 0 ≤ C * mb_l N ^2 := by positivity
  have t1 : C * mb_l N ^2 * Real.sqrt N * ∑ k ∈ Ioc 0 (N/D), 1/Real.sqrt k ≤
      C * mb_l N ^2 * Real.sqrt N * (2 * (Real.sqrt N / Real.sqrt D)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have t2 : ((N/D : ℕ):ℝ) * (C * mb_l N ^2 * Real.sqrt D) ≤ (N:ℝ)/D * (C * mb_l N ^2 * Real.sqrt D) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have e1 : C * mb_l N ^2 * Real.sqrt N * (2 * (Real.sqrt N / Real.sqrt D)) = 2 * C * N * mb_l N ^2 / Real.sqrt D := by
    have e0 : C * mb_l N ^2 * Real.sqrt N * (2 * (Real.sqrt N / Real.sqrt D)) =
        2 * C * (Real.sqrt N * Real.sqrt N) * mb_l N ^2 / Real.sqrt D := by ring
    rw [e0, h4]
  have e2 : (N:ℝ)/D * (C * mb_l N ^2 * Real.sqrt D) = C * N * mb_l N ^2 / Real.sqrt D := by
    have e0 : (N:ℝ)/D * (C * mb_l N ^2 * Real.sqrt D) = C * N * mb_l N ^2 * (Real.sqrt D / D) := by ring
    have e00 : Real.sqrt D / D = 1 / Real.sqrt D := by
      rw [div_eq_div_iff hD0.ne' hsD.ne', one_mul, h5]
    rw [e0, e00]; ring
  rw [e1] at t1
  rw [e2] at t2
  have e3 : 3 * C * N * mb_l N ^2 / Real.sqrt D = 2 * C * N * mb_l N ^2 / Real.sqrt D + C * N * mb_l N ^2 / Real.sqrt D := by ring
  rw [e3]
  linarith

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

theorem mb_ev1 (j : ℕ) : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ 2 * mb_l N ^ (j+4) ≤ Real.sqrt N := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2*(j+4))).bound (show (0:ℝ) < 1/32 by norm_num)
  have hc : Tendsto (fun N : ℕ => (N:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually h, eventually_ge_atTop 16] with N hN hN16
  refine ⟨hN16, ?_⟩
  have hN0 : (16:ℝ) ≤ N := by exact_mod_cast hN16
  have hl : 0 ≤ mb_l N := by have := mb_l_gt N; linarith
  have h1 : mb_l N ^ (2*(j+4)) ≤ 1/32 * ((N:ℝ)+3) := by
    have hl' : 0 ≤ Real.log ((N:ℝ)+3) := hl
    have h2 : ‖Real.log ((N:ℝ)+3) ^ (2*(j+4))‖ ≤ 1/32 * ‖(N:ℝ)+3‖ := hN
    rw [Real.norm_of_nonneg (pow_nonneg hl' _), Real.norm_of_nonneg (by positivity)] at h2
    exact h2
  have h2 : (2 * mb_l N ^ (j+4))^2 ≤ N := by
    have e : (2 * mb_l N ^ (j+4))^2 = 4 * mb_l N ^ (2*(j+4)) := by ring
    rw [e]; linarith
  exact Real.le_sqrt_of_sq_le h2

theorem mb_ev3 (j : ℕ) : ∀ᶠ N : ℕ in atTop, (2 + ((j:ℝ)+4) * Real.log (mb_l N))^2 ≤ mb_s N := by
  have key : ∀ᶠ x : ℝ in atTop, (2 + ((j:ℝ)+4) * Real.log x)^2 ≤ Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).bound
      (show (0:ℝ) < 1/(2*((j:ℝ)+4)) by positivity)
    have h2 : ∀ᶠ x : ℝ in atTop, (4:ℝ) ≤ x^(1/8:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
    filter_upwards [h, h2, eventually_ge_atTop 1] with x hx hx4 hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hx
    have h3 : ((j:ℝ)+4) * Real.log x ≤ x^(1/8:ℝ)/2 := by
      have h30 := mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ (j:ℝ)+4 by positivity)
      have e : ((j:ℝ)+4) * (1/(2*((j:ℝ)+4)) * x^(1/8:ℝ)) = x^(1/8:ℝ)/2 := by field_simp
      linarith
    have h4 : 2 + ((j:ℝ)+4) * Real.log x ≤ x^(1/8:ℝ) := by linarith
    have h5 : 0 ≤ 2 + ((j:ℝ)+4) * Real.log x := by positivity
    have h6 := pow_le_pow_left₀ h5 h4 2
    have h7 : (x^(1/8:ℝ))^2 = x^(1/4:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have h8 : x^(1/4:ℝ) ≤ x^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.sqrt_eq_rpow]
    linarith
  have hl : Tendsto (fun N : ℕ => mb_l N) atTop atTop := by
    unfold mb_l
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact hl.eventually key

set_option maxHeartbeats 1000000 in
/-- one step of the bootstrap: half a power of the logarithm is gained -/
theorem mb_step (C : ℝ) (hC : 0 < C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * Real.sqrt N * mb_l N ^2) (j : ℕ) (c : ℝ)
    (hc : 1 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ n : ℕ, |Mert n| ≤ c' * n / mb_s n ^ (j+1) := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp ((mb_ev1 j).and (mb_ev3 j))
  let K0 := c + 2*c*2^j + 1 + 3*C
  have hK0 : 1 ≤ K0 := by
    have : 0 ≤ 2*c*(2:ℝ)^j := by positivity
    dsimp only [K0]; linarith
  refine ⟨max (2*K0) (mb_s N1 ^ (j+1)), le_trans (by linarith) (le_max_left _ _), fun N => ?_⟩
  have hs1 : 1 ≤ mb_s N := mb_s_ge N
  have hsNpos : 0 < mb_s N ^ (j+1) := by positivity
  rcases lt_or_ge N N1 with hlt | hge
  · have h1 : mb_s N ^ (j+1) ≤ mb_s N1 ^ (j+1) := pow_le_pow_left₀ (by linarith) (mb_s_mono hlt.le) _
    rw [le_div_iff₀ hsNpos]
    calc |Mert N| * mb_s N ^ (j+1) ≤ N * mb_s N1 ^ (j+1) :=
          mul_le_mul (Mert_abs_le N) h1 (by positivity) (Nat.cast_nonneg N)
      _ ≤ max (2*K0) (mb_s N1 ^ (j+1)) * N := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)
  · obtain ⟨⟨hN16, hE1⟩, hE3⟩ := hN1 N hge
    have hl1 : 1 < mb_l N := mb_l_gt N
    have hs2 : mb_s N ^ 2 = mb_l N := mb_s_sq N
    have hsl : mb_s N ≤ mb_l N := mb_s_le_l N
    have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN16
    have hN0 : (0:ℝ) < N := by linarith
    let D := ⌈mb_l N ^ (j+4)⌉₊
    have hlp : 1 ≤ mb_l N ^ (j+4) := one_le_pow₀ hl1.le
    have hD_ge : mb_l N ^ (j+4) ≤ D := Nat.le_ceil _
    have hD_lt : (D:ℝ) < mb_l N ^ (j+4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hD1r : (1:ℝ) ≤ D := hlp.trans hD_ge
    have hD1 : 1 ≤ D := by exact_mod_cast hD1r
    have hD_le : (D:ℝ) ≤ Real.sqrt N := by linarith
    have hsqrtN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hD2 : D^2 ≤ N := by
      have h1 : (D:ℝ)^2 ≤ N := by nlinarith [Real.sqrt_nonneg (N:ℝ)]
      exact_mod_cast h1
    have hDN : D ≤ N := by nlinarith
    have hineq := Mert_log_ineq N D hD1 hDN
    have t1 := mb_T1 j c (by linarith) hM N
    have t3 := mb_T3 j c (by linarith) hM N D hD1 hD2
    have t4 := mb_T4 C hC.le hpsi N D hD1
    have hlogN : mb_l N/2 ≤ Real.log N := by
      have h1 : (N:ℝ)+3 ≤ (N:ℝ)^2 := by nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      unfold mb_l
      linarith
    have hsj : 0 < mb_s N ^ j := by positivity
    have hsjN : mb_s N ^ j ≤ Real.sqrt N := by
      calc mb_s N ^ j ≤ mb_l N ^ j := pow_le_pow_left₀ (by linarith) hsl j
        _ ≤ mb_l N ^ (j+4) := pow_le_pow_right₀ hl1.le (by omega)
        _ ≤ Real.sqrt N := by linarith
    have hE4 : Real.sqrt N ≤ N / mb_s N ^ j := by
      rw [le_div_iff₀ hsj]
      calc Real.sqrt N * mb_s N ^ j ≤ Real.sqrt N * Real.sqrt N :=
            mul_le_mul_of_nonneg_left hsjN (Real.sqrt_nonneg _)
        _ = N := hsqrtN
    have hone : 1 ≤ N / mb_s N ^ j := by
      have : (1:ℝ) ≤ Real.sqrt N := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hlogD : (1 + Real.log D)^2 ≤ mb_s N := by
      have h1 : Real.log D ≤ 1 + ((j:ℝ)+4) * Real.log (mb_l N) := by
        have h2 : (D:ℝ) ≤ 2 * mb_l N ^ (j+4) := by linarith
        have h3 := Real.log_le_log (by linarith) h2
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
        have := Real.log_two_lt_d9
        push_cast at h3
        linarith
      have h4 : 0 ≤ Real.log D := Real.log_nonneg hD1r
      have h5 : 1 + Real.log D ≤ 2 + ((j:ℝ)+4) * Real.log (mb_l N) := by linarith
      exact (pow_le_pow_left₀ (by linarith) h5 2).trans hE3
    have hsqrtD : mb_s N ^ (j+4) ≤ Real.sqrt D := by
      apply Real.le_sqrt_of_sq_le
      calc (mb_s N ^ (j+4))^2 = (mb_s N ^ 2)^(j+4) := by ring
        _ = mb_l N ^ (j+4) := by rw [hs2]
        _ ≤ D := hD_ge
    have ht4 : 3 * C * N * mb_l N ^ 2 / Real.sqrt D ≤ 3 * C * (N / mb_s N ^ j) := by
      have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ hsD]
      have h1 : mb_l N ^ 2 = mb_s N ^ 4 := by rw [← hs2]; ring
      have h2 : mb_s N ^ 4 * mb_s N ^ j = mb_s N ^ (j+4) := by ring
      have h3 : 3 * C * (N / mb_s N ^ j) * Real.sqrt D = 3 * C * N * (Real.sqrt D / mb_s N ^ j) := by ring
      rw [h3, h1]
      have h4 : mb_s N ^ 4 ≤ Real.sqrt D / mb_s N ^ j := by
        rw [le_div_iff₀ hsj, h2]; exact hsqrtD
      have h5 : 0 ≤ 3 * C * (N:ℝ) := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      linarith
    have htot : |Mert N| * Real.log N ≤ (N / mb_s N ^ j) * mb_s N * K0 := by
      have hX : 0 ≤ (N:ℝ) / mb_s N ^ j := by positivity
      have a1 : c * Real.sqrt N ≤ c * (N / mb_s N ^ j) := mul_le_mul_of_nonneg_left hE4 (by linarith)
      have a2 : c * 2^j * N / mb_s N ^ j = c * 2^j * (N / mb_s N ^ j) := by ring
      have a3 : (1 + Real.log D)^2 * (c * 2^j * N / mb_s N ^ j) ≤ mb_s N * (c * 2^j * (N / mb_s N ^ j)) := by
        rw [a2]; exact mul_le_mul_of_nonneg_right hlogD (by positivity)
      have b1 : c * (N / mb_s N ^ j) ≤ (N / mb_s N ^ j) * mb_s N * c := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ c * (N / mb_s N ^ j) by positivity)
        linarith
      have b2 : c * 2^j * (N / mb_s N ^ j) ≤ (N / mb_s N ^ j) * mb_s N * (c * 2^j) := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ c * 2^j * (N / mb_s N ^ j) by positivity)
        linarith
      have b3 : (1:ℝ) ≤ (N / mb_s N ^ j) * mb_s N * 1 := by
        have := mul_le_mul hone hs1 (by norm_num) hX
        linarith
      have b4 : 3 * C * (N / mb_s N ^ j) ≤ (N / mb_s N ^ j) * mb_s N * (3 * C) := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 3 * C * (N / mb_s N ^ j) by positivity)
        linarith
      rw [a2] at t1
      have e : (N / mb_s N ^ j) * mb_s N * K0 = (N / mb_s N ^ j) * mb_s N * c
          + 2 * ((N / mb_s N ^ j) * mb_s N * (c * 2^j)) + (N / mb_s N ^ j) * mb_s N * 1
          + (N / mb_s N ^ j) * mb_s N * (3 * C) := by
        dsimp only [K0]; ring
      rw [e]
      have a4 : mb_s N * (c * 2^j * (N / mb_s N ^ j)) = (N / mb_s N ^ j) * mb_s N * (c * 2^j) := by ring
      rw [a4] at a3
      linarith
    have hlogpos : 0 < Real.log N := by linarith
    rw [le_div_iff₀ hsNpos]
    have h1 : |Mert N| ≤ (N / mb_s N ^ j) * mb_s N * K0 / Real.log N := by
      rw [le_div_iff₀ hlogpos]; exact htot
    have h2 : (N / mb_s N ^ j) * mb_s N * K0 / Real.log N ≤ (N / mb_s N ^ j) * mb_s N * K0 / (mb_l N/2) := by
      apply div_le_div_of_nonneg_left _ (by linarith) hlogN
      positivity
    have h3 : (N / mb_s N ^ j) * mb_s N * K0 / (mb_l N/2) * mb_s N ^ (j+1) = 2 * K0 * N := by
      rw [← hs2]
      field_simp
      ring
    calc |Mert N| * mb_s N ^ (j+1) ≤ (N / mb_s N ^ j) * mb_s N * K0 / (mb_l N/2) * mb_s N ^ (j+1) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hsNpos.le
      _ = 2 * K0 * N := h3
      _ ≤ max (2*K0) (mb_s N1 ^ (j+1)) * N := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)

/-- arbitrary logarithmic saving for the Mertens function under RH -/
theorem mb_all (hRH : RiemannHypothesis) (j : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j := by
  obtain ⟨C, hC, hpsi⟩ := mb_psi hRH
  induction j with
  | zero => exact ⟨1, le_refl _, fun n => by simpa using Mert_abs_le n⟩
  | succ j ih =>
    obtain ⟨c, hc, hM⟩ := ih
    exact mb_step C hC hpsi j c hc hM

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

/-- the Moebius mean value -/
noncomputable def mN (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, muR n / n

theorem mb_mN_succ (N : ℕ) : mN (N+1) = mN N + muR (N+1) / ((N:ℝ)+1) := by
  unfold mN
  rw [sum_Ioc_succ_top (Nat.zero_le N)]
  push_cast
  rfl

theorem mb_mN_abel (N : ℕ) (hN : 1 ≤ N) :
    mN N = Mert N / N + ∑ n ∈ Ioc 0 (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [mN, Mert, Ioc_self]
  | succ N hN ih =>
    rw [mb_mN_succ, Mert_succ, Nat.add_sub_cancel]
    have h1 : ∑ n ∈ Ioc 0 N, Mert n / ((n:ℝ) * ((n:ℝ)+1)) =
        (∑ n ∈ Ioc 0 (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1))) + Mert N / ((N:ℝ) * ((N:ℝ)+1)) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      rw [sum_Ioc_succ_top (Nat.zero_le M), Nat.add_sub_cancel]
    rw [h1, ih]
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    push_cast
    field_simp
    ring

theorem mb_tele (u : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (u n - u (n+1)) = u (a+1) - u (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [Ioc_self]
  | succ b hb ih => rw [sum_Ioc_succ_top hb, ih]; ring

theorem mb_key (n : ℕ) :
    1/(((n:ℝ)+1) * mb_l n ^2) ≤ 3 * (1/Real.log ((n:ℝ)+2) - 1/mb_l n) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hb1 : 1 < mb_l n := mb_l_gt n
  have hb0 : 0 < mb_l n := by linarith
  have ha : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith)
  have hab : Real.log ((n:ℝ)+2) ≤ mb_l n := Real.log_le_log (by linarith) (by linarith)
  have hdiff : 1/((n:ℝ)+3) ≤ mb_l n - Real.log ((n:ℝ)+2) := by
    have h1 : mb_l n - Real.log ((n:ℝ)+2) = Real.log (((n:ℝ)+3)/((n:ℝ)+2)) := by
      unfold mb_l; rw [Real.log_div (by linarith) (by linarith)]
    rw [h1]
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < ((n:ℝ)+3)/((n:ℝ)+2) by positivity)
    have h3 : 1 - (((n:ℝ)+3)/((n:ℝ)+2))⁻¹ = 1/((n:ℝ)+3) := by
      field_simp
      ring
    linarith
  have h4 : (mb_l n - Real.log ((n:ℝ)+2))/(mb_l n ^2) ≤ 1/Real.log ((n:ℝ)+2) - 1/mb_l n := by
    have e : 1/Real.log ((n:ℝ)+2) - 1/mb_l n =
        (mb_l n - Real.log ((n:ℝ)+2))/(Real.log ((n:ℝ)+2) * mb_l n) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h5 : 1/(((n:ℝ)+1) * mb_l n ^2) ≤ 3 * ((1/((n:ℝ)+3))/(mb_l n ^2)) := by
    have e1 : 1/(((n:ℝ)+1) * mb_l n ^2) = (1/((n:ℝ)+1)) * (1/mb_l n^2) := by field_simp
    have e2 : 3 * ((1/((n:ℝ)+3))/(mb_l n ^2)) = (3/((n:ℝ)+3)) * (1/mb_l n^2) := by field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h6 : (1/((n:ℝ)+3))/(mb_l n ^2) ≤ (mb_l n - Real.log ((n:ℝ)+2))/(mb_l n ^2) :=
    div_le_div_of_nonneg_right hdiff (by positivity)
  linarith

theorem mb_mN_diff (A : ℕ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_l n ^ (A+2))
    (N' N : ℕ) (hN' : 1 ≤ N') (hNN : N' ≤ N) : |mN N - mN N'| ≤ 5 * c / mb_l N' ^ A := by
  have hN : 1 ≤ N := hN'.trans hNN
  have hl' : 1 < mb_l N' := mb_l_gt N'
  have hlA : 0 < mb_l N' ^ A := by positivity
  let u : ℕ → ℝ := fun n => 1/Real.log ((n:ℝ)+2)
  have hu1 (n : ℕ) : u (n+1) = 1/mb_l n := by
    dsimp only [u, mb_l]; push_cast; ring_nf
  have hu0 (n : ℕ) : 0 ≤ u n := by
    dsimp only [u]
    have : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have hsplit : ∑ n ∈ Ioc 0 (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) =
      (∑ n ∈ Ioc 0 (N'-1), Mert n / ((n:ℝ) * ((n:ℝ)+1))) + ∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) :=
    (sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)).symm
  have hdiff : mN N - mN N' = Mert N / N - Mert N' / N' + ∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) := by
    rw [mb_mN_abel N hN, mb_mN_abel N' hN', hsplit]; ring
  -- single terms
  have hone (n : ℕ) (hn : N' ≤ n) : |Mert n| / n ≤ c / mb_l N' ^ A := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (hN'.trans hn)
    have hln : 1 < mb_l n := mb_l_gt n
    rw [div_le_iff₀ hn0]
    apply (hM n).trans
    have h1 : mb_l N' ^ A ≤ mb_l n ^ (A+2) := by
      calc mb_l N' ^ A ≤ mb_l n ^ A := pow_le_pow_left₀ (by linarith) (mb_l_mono hn) A
        _ ≤ mb_l n ^ (A+2) := pow_le_pow_right₀ hln.le (by omega)
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) le_rfl hlA h1
  have hsum : |∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1))| ≤ 3 * c / mb_l N' ^ A := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hterm : ∀ n ∈ Ioc (N'-1) (N-1), |Mert n / ((n:ℝ) * ((n:ℝ)+1))| ≤
        (3 * c / mb_l N' ^ A) * (u n - u (n+1)) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      have hnN : N' ≤ n := by omega
      have hn0 : (0:ℝ) < n := by exact_mod_cast (hN'.trans hnN)
      have hln : 1 < mb_l n := mb_l_gt n
      rw [abs_div, abs_of_pos (show (0:ℝ) < (n:ℝ) * ((n:ℝ)+1) by positivity)]
      have h1 : |Mert n| / ((n:ℝ) * ((n:ℝ)+1)) ≤ c / (((n:ℝ)+1) * mb_l n ^ (A+2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 := hM n
        rw [le_div_iff₀ (by positivity)] at h2
        nlinarith
      have h3 : c / (((n:ℝ)+1) * mb_l n ^ (A+2)) ≤ (c / mb_l N' ^ A) * (1/(((n:ℝ)+1) * mb_l n ^2)) := by
        have h4 : mb_l N' ^ A ≤ mb_l n ^ A := pow_le_pow_left₀ (by linarith) (mb_l_mono hnN) A
        have e : (c / mb_l N' ^ A) * (1/(((n:ℝ)+1) * mb_l n ^2)) = c / (((n:ℝ)+1) * (mb_l N' ^ A * mb_l n ^2)) := by
          field_simp
        rw [e]
        apply div_le_div_of_nonneg_left hc (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have h5 := mb_key n
      rw [← hu1 n] at h5
      have h6 : 0 ≤ c / mb_l N' ^ A := by positivity
      have h7 := mul_le_mul_of_nonneg_left h5 h6
      calc
        _ ≤ (c / mb_l N' ^ A) * (1/(((n:ℝ)+1) * mb_l n ^2)) := h1.trans h3
        _ ≤ (c / mb_l N' ^ A) * (3 * (u n - u (n+1))) := h7
        _ = _ := by ring
    apply (sum_le_sum hterm).trans
    rw [← mul_sum, mb_tele u (N'-1) (N-1) (by omega)]
    have h8 : u (N'-1+1) ≤ 1 := by
      rw [hu1]
      rw [div_le_one (by linarith [mb_l_gt (N'-1)])]
      exact (mb_l_gt _).le
    have h9 := hu0 (N-1+1)
    have h10 : 0 ≤ 3 * c / mb_l N' ^ A := by positivity
    calc
      _ ≤ (3 * c / mb_l N' ^ A) * 1 := mul_le_mul_of_nonneg_left (by linarith) h10
      _ = _ := mul_one _
  rw [hdiff]
  have a1 : |Mert N / N| ≤ c / mb_l N' ^ A := by
    rw [abs_div, abs_of_nonneg (a := (N:ℝ)) (Nat.cast_nonneg N)]; exact hone N hNN
  have a2 : |Mert N' / N'| ≤ c / mb_l N' ^ A := by
    rw [abs_div, abs_of_nonneg (a := (N':ℝ)) (Nat.cast_nonneg N')]; exact hone N' le_rfl
  have t1 := abs_add_le (Mert N / N - Mert N' / N') (∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)))
  have t2 := abs_sub (Mert N / N) (Mert N' / N')
  have e : 5 * c / mb_l N' ^ A = c / mb_l N' ^ A + c / mb_l N' ^ A + 3 * c / mb_l N' ^ A := by ring
  rw [e]
  linarith

/-- the Moebius mean value with an arbitrary logarithmic saving, under RH -/
theorem mb_m (hRH : RiemannHypothesis) (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |mN N| ≤ C / mb_l N ^ A := by
  obtain ⟨c, hc, hM⟩ := mb_all hRH (2*(A+2))
  have hM' : ∀ n : ℕ, |Mert n| ≤ c * n / mb_l n ^ (A+2) := by
    intro n
    have := hM n
    rwa [pow_mul, mb_s_sq] at this
  have hlim : Tendsto mN atTop (nhds 0) := by
    have h := (Conjectures.TwinPrimes.MoebiusMoments hRH).1
    refine h.congr (fun N => ?_)
    rfl
  refine ⟨5*c, by positivity, fun N' => ?_⟩
  rcases Nat.eq_zero_or_pos N' with h0 | hpos
  · subst h0
    have hl : 1 < mb_l 0 := mb_l_gt 0
    have : mN 0 = 0 := by simp [mN, Ioc_self]
    rw [this, abs_zero]
    positivity
  · have hev : ∀ᶠ N in atTop, |mN N - mN N'| ≤ 5*c/mb_l N' ^ A := by
      filter_upwards [eventually_ge_atTop N'] with N hN
      exact mb_mN_diff A c (by linarith) hM' N' N hpos hN
    have ht : Tendsto (fun N => |mN N - mN N'|) atTop (nhds |0 - mN N'|) :=
      (hlim.sub tendsto_const_nhds).abs
    have := le_of_tendsto ht hev
    simpa using this

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

/-- Moebius mean value over the integers free of the primes in `S` -/
noncomputable def mS (S : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ e ∈ (Ioc 0 Y).filter (fun e => ∀ p ∈ S, ¬ p ∣ e), muR e / e

theorem mb_mS_empty (Y : ℕ) : mS ∅ Y = mN Y := by
  unfold mS mN
  congr 1
  apply filter_true_of_mem
  intro e _ p hp
  exact absurd hp (notMem_empty p)

theorem mb_muR_prime_mul {p e : ℕ} (hp : p.Prime) : muR (p*e) = if p ∣ e then 0 else -muR e := by
  rw [muR_apply, muR_apply]
  split_ifs with h
  · have hns : ¬ Squarefree (p*e) := by
      intro hsq
      obtain ⟨k, rfl⟩ := h
      have h2 : p * p ∣ p * (p * k) := ⟨k, by ring⟩
      exact (Nat.prime_iff.mp hp).not_unit (hsq p h2)
    rw [moebius_eq_zero_of_not_squarefree hns]; simp
  · have hcop : Nat.Coprime p e := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
    rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hcop, moebius_apply_prime hp]
    push_cast; ring

theorem mb_mS_rec (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) (Y : ℕ) :
    mS (insert p S) Y = mS S Y + (1/(p:ℝ)) * mS (insert p S) (Y/p) := by
  have hp0 : 0 < p := hp.pos
  have hpr : (0:ℝ) < p := by exact_mod_cast hp0
  have h1 : mS S Y = mS (insert p S) Y +
      ∑ e ∈ ((Ioc 0 Y).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)).filter (fun e => p ∣ e), muR e / e := by
    unfold mS
    rw [← sum_filter_add_sum_filter_not ((Ioc 0 Y).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)) (fun e => p ∣ e), add_comm]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  have h2 : ∑ e ∈ ((Ioc 0 Y).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)).filter (fun e => p ∣ e), muR e / e =
      ∑ e' ∈ (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e), muR (p*e') / ((p*e' : ℕ):ℝ) := by
    apply sum_nbij' (fun e => e / p) (fun e' => p * e')
    · intro e he
      simp only [mem_filter, mem_Ioc] at he ⊢
      obtain ⟨⟨⟨he1, he2⟩, heS⟩, hpe⟩ := he
      obtain ⟨k, rfl⟩ := hpe
      rw [Nat.mul_div_cancel_left k hp0]
      refine ⟨⟨Nat.pos_of_mul_pos_left he1 |> fun h => ?_, ?_⟩, fun q hq hqk => heS q hq (Dvd.dvd.mul_left hqk p)⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at he1; simp at he1
        · exact h0
      · exact (Nat.le_div_iff_mul_le hp0).mpr (by rw [mul_comm]; exact he2)
    · intro e' he'
      simp only [mem_filter, mem_Ioc] at he' ⊢
      obtain ⟨⟨he1, he2⟩, heS⟩ := he'
      refine ⟨⟨⟨Nat.mul_pos hp0 he1, ?_⟩, ?_⟩, Dvd.intro e' rfl⟩
      · have := (Nat.le_div_iff_mul_le hp0).mp he2
        rw [mul_comm]; exact this
      · intro q hq hqd
        have hqp := hS q hq
        rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
        · have : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp h
          rw [this] at hq
          exact hpS hq
        · exact heS q hq h
    · intro e he
      simp only [mem_filter] at he
      exact Nat.mul_div_cancel' he.2
    · intro e' _
      exact Nat.mul_div_cancel_left e' hp0
    · intro e he
      simp only [mem_filter] at he
      rw [Nat.mul_div_cancel' he.2]
  have h3 : ∑ e' ∈ (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e), muR (p*e') / ((p*e' : ℕ):ℝ) =
      -(1/(p:ℝ)) * mS (insert p S) (Y/p) := by
    unfold mS
    have hset : (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ insert p S, ¬ q ∣ e) =
        ((Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)).filter (fun e => ¬ p ∣ e) := by
      ext e
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    have hterm : ∀ e ∈ (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e), muR (p*e) / ((p*e : ℕ):ℝ) =
        if ¬ p ∣ e then -(1/(p:ℝ)) * (muR e / e) else 0 := by
      intro e he
      have he0 : (0:ℝ) < e := by
        have := (mem_Ioc.mp (mem_filter.mp he).1).1
        exact_mod_cast this
      rw [mb_muR_prime_mul hp]
      by_cases hpe : p ∣ e
      · simp [hpe]
      · simp only [hpe, if_false, not_false_eq_true, if_true]
        push_cast
        field_simp
    rw [mul_sum, sum_congr rfl hterm, ← sum_filter, ← hset]
  rw [h1, h2, h3]
  ring

theorem mb_fac1_pos {p : ℕ} (hp : p.Prime) : 0 < (1 - 1/(p:ℝ))⁻¹ := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : 1/(p:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact inv_pos.mpr (by linarith)

theorem mb_sqrt_prime {p : ℕ} (hp : p.Prime) : (4/3:ℝ) ≤ Real.sqrt p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply Real.le_sqrt_of_sq_le
  norm_num
  linarith

theorem mb_fac2_pos {p : ℕ} (hp : p.Prime) : 0 < (1 - 1/Real.sqrt p)⁻¹ := by
  have h3 := mb_sqrt_prime hp
  have h4 : 1/Real.sqrt p ≤ 3/4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact inv_pos.mpr (by linarith)

/-- the bound for the mean value over integers free of the primes in `S` -/
theorem mb_mS_bound (G : ℕ → ℝ) (hG0 : ∀ w, 0 ≤ G w) (hG : ∀ w Y : ℕ, w ≤ Y → |mN Y| ≤ G w) (w : ℕ) (hw : 1 ≤ w)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Y : ℕ) :
    |mS S Y| ≤ (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) * G w +
      (∏ p ∈ S, (1 - 1/Real.sqrt p)⁻¹) * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    rw [mb_mS_empty, prod_empty, prod_empty, one_mul, one_mul]
    have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
    have hlog : 0 ≤ Real.log ((Y:ℝ)+1) := Real.log_nonneg (by linarith)
    have hT : 0 ≤ (1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)) := by positivity
    by_cases h : w ≤ Y
    · have := hG w Y h
      linarith
    · have hwY : (Y:ℝ)+1 ≤ w := by exact_mod_cast (by omega : Y+1 ≤ w)
      have h1 : |mN Y| ≤ 1 + Real.log ((Y:ℝ)+1) := by
        unfold mN
        apply (abs_sum_le_sum_abs _ _).trans
        refine le_trans ?_ (HalfW.harm_Icc Y)
        apply sum_le_sum
        intro n hn
        have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
        rw [abs_div, abs_of_pos hn0, div_eq_mul_inv]
        have := muR_abs_le n
        have hi : 0 ≤ (n:ℝ)⁻¹ := by positivity
        nlinarith
      have h2 : 1 ≤ Real.sqrt (w/((Y:ℝ)+1)) := by
        rw [Real.one_le_sqrt, le_div_iff₀ (by linarith)]
        linarith
      have h3 : 1 + Real.log ((Y:ℝ)+1) ≤ (1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + Real.log ((Y:ℝ)+1) by linarith)
        linarith
      have := hG0 w
      linarith
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have ih' := fun Y => ih hS' Y
    rw [prod_insert hpS, prod_insert hpS]
    have hx2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hr := mb_sqrt_prime hp
    have hr2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
    have hP1 : 0 ≤ ∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹ := prod_nonneg fun q hq => (mb_fac1_pos (hS' q hq)).le
    have hP2 : 0 ≤ ∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹ := prod_nonneg fun q hq => (mb_fac2_pos (hS' q hq)).le
    have hf1 := mb_fac1_pos hp
    have hf2 := mb_fac2_pos hp
    induction Y using Nat.strong_induction_on with
    | _ Y ihY =>
      have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
      have hlog : 0 ≤ Real.log ((Y:ℝ)+1) := Real.log_nonneg (by linarith)
      have hT : 0 ≤ (1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)) := by positivity
      have hGw := hG0 w
      rcases Nat.eq_zero_or_pos Y with h0 | hpos
      · have : mS (insert p S) Y = 0 := by rw [h0]; simp [mS, Ioc_self]
        rw [this, abs_zero]
        positivity
      · have hlt : Y/p < Y := Nat.div_lt_self hpos hp.one_lt
        have b1 := ih' Y
        have b2 := ihY (Y/p) hlt
        rw [mb_mS_rec S hS' p hp hpS Y]
        have hT2 : (1 + Real.log (((Y/p : ℕ):ℝ)+1)) * Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)) ≤
            Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) := by
          have c1 : Real.log (((Y/p : ℕ):ℝ)+1) ≤ Real.log ((Y:ℝ)+1) := by
            apply Real.log_le_log (by positivity)
            have : ((Y/p : ℕ):ℝ) ≤ Y := by exact_mod_cast Nat.div_le_self Y p
            linarith
          have c2 : Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)) ≤ Real.sqrt p * Real.sqrt (w/((Y:ℝ)+1)) := by
            rw [← Real.sqrt_mul (by linarith)]
            apply Real.sqrt_le_sqrt
            have h4 : (Y:ℝ)+1 ≤ p * (((Y/p : ℕ):ℝ)+1) := by
              have := Nat.lt_mul_div_succ Y hp.pos
              have h5 : Y + 1 ≤ p * (Y/p + 1) := this
              exact_mod_cast h5
            rw [div_le_iff₀ (by positivity)]
            have h6 : (p:ℝ) * (w/((Y:ℝ)+1)) * (((Y/p : ℕ):ℝ)+1) = w * ((p * (((Y/p : ℕ):ℝ)+1))/((Y:ℝ)+1)) := by
              field_simp
            rw [h6]
            have h7 : 1 ≤ (p * (((Y/p : ℕ):ℝ)+1))/((Y:ℝ)+1) := by
              rw [le_div_iff₀ (by linarith)]; linarith
            have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
            nlinarith
          have c3 : 0 ≤ Real.log (((Y/p : ℕ):ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Y/p)])
          calc
            _ ≤ (1 + Real.log ((Y:ℝ)+1)) * (Real.sqrt p * Real.sqrt (w/((Y:ℝ)+1))) :=
              mul_le_mul (by linarith) c2 (Real.sqrt_nonneg _) (by linarith)
            _ = _ := by ring
        -- the algebra of the two Euler factors
        have e1 : 1 + (1/(p:ℝ)) * (1 - 1/(p:ℝ))⁻¹ = (1 - 1/(p:ℝ))⁻¹ := by
          have : (p:ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
        have e2 : 1 + (1/(p:ℝ)) * ((1 - 1/Real.sqrt p)⁻¹ * Real.sqrt p) = (1 - 1/Real.sqrt p)⁻¹ := by
          have hgen : ∀ r : ℝ, 4/3 ≤ r → r * r = (p:ℝ) → 1 + (1/(p:ℝ)) * ((1 - 1/r)⁻¹ * r) = (1 - 1/r)⁻¹ := by
            intro r hr4 hrr
            have h8 : r - 1 ≠ 0 := by linarith
            have h9 : r ≠ 0 := by linarith
            rw [← hrr]
            field_simp
            ring
          exact hgen _ hr hr2
        have hpinv : 0 ≤ 1/(p:ℝ) := by positivity
        have t1 := abs_add_le (mS S Y) ((1/(p:ℝ)) * mS (insert p S) (Y/p))
        rw [abs_mul, abs_of_nonneg hpinv] at t1
        have t2 := mul_le_mul_of_nonneg_left b2 hpinv
        have t3 : (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
            ((1 + Real.log (((Y/p : ℕ):ℝ)+1)) * Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)))) ≤
            (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
            (Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hf2.le) hP2
        have t4 := mul_le_mul_of_nonneg_left t3 hpinv
        -- collect
        have key : (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
            (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) +
            (1/(p:ℝ)) * ((1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
              (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
              (Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)))))) =
            (1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
            (1 - 1/Real.sqrt p)⁻¹ * (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) *
              ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) := by
          have k1 : (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w + (1/(p:ℝ)) * ((1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w) =
              (1 + (1/(p:ℝ)) * (1 - 1/(p:ℝ))⁻¹) * ((∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w) := by ring
          have k2 : (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) +
              (1/(p:ℝ)) * ((∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
              (Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)))))) =
              (1 + (1/(p:ℝ)) * ((1 - 1/Real.sqrt p)⁻¹ * Real.sqrt p)) * ((∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) *
              ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)))) := by ring
          rw [e1] at k1
          rw [e2] at k2
          linear_combination k1 + k2
        have b2' : |mS (insert p S) (Y/p)| ≤ (1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
            (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
            ((1 + Real.log (((Y/p : ℕ):ℝ)+1)) * Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)))) := by
          refine b2.trans (le_of_eq ?_)
          ring
        have t5 := mul_le_mul_of_nonneg_left b2' hpinv
        rw [← key]
        nlinarith [t1, b1, t5, t4]

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

theorem mb_mq_eq (q Y : ℕ) (hq : 1 ≤ q) : mq q Y = mS q.primeFactors Y := by
  unfold mq mS
  apply sum_congr
  · ext e
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      refine ⟨⟨h1, h2⟩, fun p hp hpe => ?_⟩
      have hpq := Nat.dvd_of_mem_primeFactors hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hpe hpq)
    · rintro ⟨⟨h1, h2⟩, hfree⟩
      exact ⟨⟨h1, h2⟩, Nat.coprime_of_dvd (fun k hk hke hkq =>
        hfree k (Nat.mem_primeFactors.mpr ⟨hk, hkq, by omega⟩) hke)⟩
  · intro e _; rfl

theorem mb_P1 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹ ≤ S.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a.Prime := hS a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hnot : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [prod_insert hnot, card_insert_of_notMem hnot]
    have ih' := ih hs
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Ico 2 a := fun x hx => mem_Ico.mpr ⟨(hs x hx).two_le, hmax x hx⟩
      have h1 := card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 := ha.two_le
      omega
    have hc0 : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
    have ha2 : (s.card:ℝ) + 2 ≤ a := by exact_mod_cast hcard
    have hfac : (1 - 1/(a:ℝ))⁻¹ ≤ 1 + 1/((s.card:ℝ)+1) := by
      have ha0 : (0:ℝ) < a := by linarith
      have h1 : (1 - 1/(a:ℝ))⁻¹ = a/((a:ℝ)-1) := by
        have : (a:ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [h1, div_le_iff₀ (by linarith)]
      have h2 : (1 + 1/((s.card:ℝ)+1)) * ((a:ℝ)-1) = ((a:ℝ) - 1) + ((a:ℝ)-1)/((s.card:ℝ)+1) := by ring
      rw [h2]
      have h3 : 1 ≤ ((a:ℝ)-1)/((s.card:ℝ)+1) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hprod0 : 0 ≤ ∏ p ∈ s, (1 - 1/(p:ℝ))⁻¹ := prod_nonneg fun p hp => (mb_fac1_pos (hs p hp)).le
    calc (1 - 1/(a:ℝ))⁻¹ * ∏ p ∈ s, (1 - 1/(p:ℝ))⁻¹ ≤ (1 + 1/((s.card:ℝ)+1)) * ((s.card:ℝ)+1) :=
          mul_le_mul hfac ih' hprod0 (by positivity)
      _ = ((s.card + 1 : ℕ):ℝ) + 1 := by
        push_cast
        field_simp

theorem mb_P2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, (1 - 1/Real.sqrt p)⁻¹ ≤ 4^S.card := by
  have h : ∀ p ∈ S, (1 - 1/Real.sqrt p)⁻¹ ≤ 4 := by
    intro p hp
    have h3 := mb_sqrt_prime (hS p hp)
    have h4 : 1/Real.sqrt p ≤ 3/4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc _ ≤ ∏ _p ∈ S, (4:ℝ) := Finset.prod_le_prod₀ (fun p hp => (mb_fac2_pos (hS p hp)).le) h
    _ = 4^S.card := by rw [prod_const]

theorem mb_omega_le (q : ℕ) (hq : 1 ≤ q) : 2^q.primeFactors.card ≤ q := by
  have h1 : 2^q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact h1.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))

theorem mb_two_pow_omega_le_divisors (q : ℕ) (hq : 1 ≤ q) : 2^q.primeFactors.card ≤ q.divisors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
  · intro s hs
    have hs' := mem_powerset.mp (mem_coe.mp hs)
    apply mem_coe.mpr
    rw [Nat.mem_divisors]
    exact ⟨(prod_dvd_prod_of_subset _ _ _ hs').trans (Nat.prod_primeFactors_dvd q), by omega⟩
  · intro s hs t ht hst
    have hs' := mem_powerset.mp (mem_coe.mp hs)
    have ht' := mem_powerset.mp (mem_coe.mp ht)
    have e1 := Nat.primeFactors_prod (s := s) (fun p hp => Nat.prime_of_mem_primeFactors (hs' hp))
    have e2 := Nat.primeFactors_prod (s := t) (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))
    dsimp only at hst
    rw [← e1, ← e2, hst]

theorem mb_ev_log (A : ℕ) : ∀ᶠ x : ℝ in atTop, 8*(1 + Real.log x)^(A+1) ≤ x^(43/10000:ℝ) := by
  have hr : (0:ℝ) < 43/10000 := by norm_num
  have h := (Real.isLittleO_pow_log_id_atTop (n := A+1)).bound
    (show (0:ℝ) < (43/10000)^(A+1)/(8*2^(A+1)) by positivity)
  have ht : Tendsto (fun x : ℝ => x^(43/10000:ℝ)) atTop atTop := tendsto_rpow_atTop hr
  filter_upwards [ht.eventually h, eventually_ge_atTop (3:ℝ)] with x hx hx3
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hx' : ‖Real.log (x^(43/10000:ℝ)) ^ (A+1)‖ ≤ (43/10000)^(A+1)/(8*2^(A+1)) * ‖x^(43/10000:ℝ)‖ := hx
  rw [Real.log_rpow hx0, Real.norm_of_nonneg (pow_nonneg (mul_nonneg (by norm_num) (by linarith)) _),
    Real.norm_of_nonneg (by positivity)] at hx'
  have h1 : (43/10000:ℝ)^(A+1) * Real.log x^(A+1) ≤ (43/10000)^(A+1) * (x^(43/10000:ℝ)/(8*2^(A+1))) := by
    rw [← mul_pow]
    refine hx'.trans (le_of_eq ?_)
    ring
  have h2 : Real.log x^(A+1) ≤ x^(43/10000:ℝ)/(8*2^(A+1)) :=
    le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (1 + Real.log x)^(A+1) ≤ 2^(A+1) * Real.log x^(A+1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 : (2:ℝ)^(A+1) * Real.log x^(A+1) ≤ 2^(A+1) * (x^(43/10000:ℝ)/(8*2^(A+1))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : (2:ℝ)^(A+1) * (x^(43/10000:ℝ)/(8*2^(A+1))) = x^(43/10000:ℝ)/8 := by field_simp
  rw [e2] at h4
  linarith

set_option maxHeartbeats 1000000 in
/-- the Moebius mean value over integers coprime to a small modulus -/
theorem mob_small (hRH : RiemannHypothesis) (A : ℕ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) → ∀ Y : ℕ, (n:ℝ)^(1/100:ℝ) ≤ Y → Y ≤ n → |mq q Y| ≤ 1/(1 + Real.log n)^A := by
  obtain ⟨C, hC, hm⟩ := mb_m hRH (A+2)
  obtain ⟨Cd, hCd1, hCd⟩ := HalfW.divisorPower 1000 (by norm_num)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, Cd ≤ x^(1/20:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev2 : ∀ᶠ x : ℝ in atTop, 4*C*2000^(A+2) ≤ 1 + Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (4*C*2000^(A+2))] with x hx
    linarith
  have ev : ∀ᶠ x : ℝ in atTop, Cd ≤ x^(1/20:ℝ) ∧ 4*C*2000^(A+2) ≤ 1 + Real.log x ∧
      8*(1 + Real.log x)^(A+1) ≤ x^(43/10000:ℝ) ∧ 3 ≤ x :=
    ev1.and (ev2.and ((mb_ev_log A).and (eventually_ge_atTop 3)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨N₀, fun n hn q hq hqn Y hY1 hY2 => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hN₀ n hn
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = 1 + Real.log (n:ℝ) := ⟨_, rfl⟩
  rw [← hLL] at g2 g3 ⊢
  have hLL2 : 2 ≤ LL := by rw [hLL]; linarith
  have hLL0 : 0 < LL := by linarith
  have hLLlog : LL ≤ 2 * Real.log n := by rw [hLL]; linarith
  -- the threshold
  let w := ⌊(n:ℝ)^(1/1000:ℝ)⌋₊
  have hw1 : 1 ≤ w := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 1/1000))
  have hw_le : (w:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := Nat.floor_le (hp _).le
  have hw_gt : (n:ℝ)^(1/1000:ℝ) < (w:ℝ) + 1 := Nat.lt_floor_add_one _
  let G : ℕ → ℝ := fun v => C / mb_l v ^ (A+2)
  have hG0 : ∀ v, 0 ≤ G v := fun v => by
    have := mb_l_gt v
    dsimp only [G]; positivity
  have hG : ∀ v Y' : ℕ, v ≤ Y' → |mN Y'| ≤ G v := by
    intro v Y' hv
    apply (hm Y').trans
    dsimp only [G]
    have h1 := mb_l_gt v
    apply div_le_div_of_nonneg_left hC.le (by positivity)
    exact pow_le_pow_left₀ (by linarith) (mb_l_mono hv) _
  have hS : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hb := mb_mS_bound G hG0 hG w hw1 q.primeFactors hS Y
  rw [← mb_mq_eq q Y hq] at hb
  -- the number of prime factors
  have hcard : (q.primeFactors.card:ℝ) ≤ 2 * Real.log n := by
    have h1 : (2:ℝ)^q.primeFactors.card ≤ n := by
      have h2 : (2:ℝ)^q.primeFactors.card ≤ q := by exact_mod_cast mb_omega_le q hq
      have h3 : (n:ℝ)^(1/20:ℝ) ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
      rw [Real.rpow_one] at h3
      linarith
    have h4 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h4
    have h5 := Real.log_two_gt_d9
    have hc0 : (0:ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  have hP1 : ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ))⁻¹ ≤ 2 * LL := by
    apply (mb_P1 _ hS).trans
    rw [hLL]; linarith
  -- the first term
  have hlw : LL/2000 ≤ mb_l w := by
    have h1 : (n:ℝ)^(1/1000:ℝ) ≤ (w:ℝ) + 3 := by linarith
    have h2 := Real.log_le_log (hp _) h1
    rw [Real.log_rpow hx0] at h2
    unfold mb_l
    linarith
  have hGw : G w ≤ C * 2000^(A+2) / LL^(A+2) := by
    dsimp only [G]
    have hlw0 : 0 < mb_l w := by have := mb_l_gt w; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (LL/2000)^(A+2) ≤ mb_l w ^ (A+2) := pow_le_pow_left₀ (by positivity) hlw _
    have h2 : (LL/2000)^(A+2) = LL^(A+2)/2000^(A+2) := div_pow _ _ _
    rw [h2, div_le_iff₀ (by positivity)] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hC.le
    linarith
  have hfirst : (∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ))⁻¹) * G w ≤ (1/2)/LL^A := by
    have hP1' : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ))⁻¹ := prod_nonneg fun p hp => (mb_fac1_pos (hS p hp)).le
    calc
      _ ≤ (2*LL) * (C * 2000^(A+2) / LL^(A+2)) := mul_le_mul hP1 hGw (hG0 w) (by linarith)
      _ = (2 * C * 2000^(A+2)) / LL^(A+1) := by
        field_simp
        ring
      _ ≤ (1/2)/LL^A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hA : 0 ≤ LL^A := by positivity
        have e3 : LL^(A+1) = LL^A * LL := pow_succ LL A
        rw [e3]
        have h5 := mul_le_mul_of_nonneg_left g2 hA
        linarith
  -- the tail
  have hP2 : ∏ p ∈ q.primeFactors, (1 - 1/Real.sqrt p)⁻¹ ≤ (n:ℝ)^(1/5000:ℝ) := by
    apply (mb_P2 _ hS).trans
    have h1 : (2:ℝ)^q.primeFactors.card ≤ q.divisors.card := by
      exact_mod_cast mb_two_pow_omega_le_divisors q hq
    have h2 : (q.divisors.card:ℝ)^1000 ≤ (n:ℝ)^(1/10:ℝ) := by
      calc (q.divisors.card:ℝ)^1000 ≤ Cd * q := hCd q (by omega)
        _ ≤ (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(1/20:ℝ) := mul_le_mul g1 hqn (Nat.cast_nonneg _) (hp _).le
        _ = (n:ℝ)^(1/10:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h3 : ((n:ℝ)^(1/10000:ℝ))^1000 = (n:ℝ)^(1/10:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [← h3] at h2
    have h4 : (q.divisors.card:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) :=
      (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (hp _).le (by norm_num)).mp h2
    calc (4:ℝ)^q.primeFactors.card = ((2:ℝ)^q.primeFactors.card)^2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ ((n:ℝ)^(1/10000:ℝ))^2 := pow_le_pow_left₀ (by positivity) (h1.trans h4) 2
      _ = (n:ℝ)^(1/5000:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
  have hlogY : 1 + Real.log ((Y:ℝ)+1) ≤ 2 * LL := by
    have h1 : (Y:ℝ) + 1 ≤ 2 * n := by
      have : (Y:ℝ) ≤ n := by exact_mod_cast hY2
      linarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2
    have h3 := Real.log_two_lt_d9
    rw [hLL]; linarith
  have hsq : Real.sqrt (w/((Y:ℝ)+1)) ≤ (n:ℝ)^(-(9/2000):ℝ) := by
    have h1 : (w:ℝ)/((Y:ℝ)+1) ≤ (n:ℝ)^(-(9/1000):ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      calc (w:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := hw_le
        _ = (n:ℝ)^(-(9/1000):ℝ) * (n:ℝ)^(1/100:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        _ ≤ (n:ℝ)^(-(9/1000):ℝ) * ((Y:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) (hp _).le
    calc Real.sqrt (w/((Y:ℝ)+1)) ≤ Real.sqrt ((n:ℝ)^(-(9/1000):ℝ)) := Real.sqrt_le_sqrt h1
      _ = (n:ℝ)^(-(9/2000):ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have htail : (∏ p ∈ q.primeFactors, (1 - 1/Real.sqrt p)⁻¹) *
      ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) ≤ (1/2)/LL^A := by
    have hP2' : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1/Real.sqrt p)⁻¹ :=
      prod_nonneg fun p hp => (mb_fac2_pos (hS p hp)).le
    have hl0 : 0 ≤ 1 + Real.log ((Y:ℝ)+1) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ (Y:ℝ)+1 by linarith); linarith
    have hxr := hp (43/10000)
    calc
      _ ≤ (n:ℝ)^(1/5000:ℝ) * ((2*LL) * (n:ℝ)^(-(9/2000):ℝ)) :=
        mul_le_mul hP2 (mul_le_mul hlogY hsq (Real.sqrt_nonneg _) (by linarith)) (by positivity) (hp _).le
      _ = 2 * LL * (n:ℝ)^(-(43/10000):ℝ) := by
        have e0 : (n:ℝ)^(1/5000:ℝ) * (n:ℝ)^(-(9/2000):ℝ) = (n:ℝ)^(-(43/10000):ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
        rw [← e0]; ring
      _ ≤ (1/2)/LL^A := by
        rw [Real.rpow_neg hx0.le, le_div_iff₀ (by positivity)]
        have e : 2 * LL * ((n:ℝ)^(43/10000:ℝ))⁻¹ * LL^A = (2 * LL^(A+1)) / (n:ℝ)^(43/10000:ℝ) := by
          field_simp
          ring
        rw [e, div_le_iff₀ hxr]
        have : 0 ≤ LL^(A+1) := by positivity
        linarith
  have e : 1/LL^A = (1/2)/LL^A + (1/2)/LL^A := by ring
  rw [e]
  linarith

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

/-- the resonance coefficient in closed form -/
theorem km_Ecoef (U q k : ℕ) (hq : 1 ≤ q) :
    Ecoef U q k = -(((moebius (q / q.gcd k) : ℤ) : ℝ) / ((q / q.gcd k : ℕ) : ℝ)) *
      mq (q / q.gcd k) (U / (q / q.gcd k)) := by
  have hg0 : 0 < q.gcd k := Nat.gcd_pos_of_pos_left k hq
  obtain ⟨q', hq'⟩ : ∃ q', q' = q / q.gcd k := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = k / q.gcd k := ⟨_, rfl⟩
  have hqe : q = q.gcd k * q' := by rw [hq', Nat.mul_div_cancel' (Nat.gcd_dvd_left q k)]
  have hke : k = q.gcd k * k' := by rw [hk', Nat.mul_div_cancel' (Nat.gcd_dvd_right q k)]
  have hcop : Nat.Coprime q' k' := by rw [hq', hk']; exact Nat.coprime_div_gcd_div_gcd hg0
  have hq'0 : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with h | h
    · rw [h, mul_zero] at hqe; omega
    · exact h
  have hq'r : (0:ℝ) < q' := by exact_mod_cast hq'0
  rw [← hq']
  have hdvd : ∀ d : ℕ, q ∣ d * k ↔ q' ∣ d := by
    intro d
    constructor
    · intro h
      have h1 : q.gcd k * q' ∣ q.gcd k * (d * k') := by
        have e : d * k = q.gcd k * (d * k') := by
          conv_lhs => rw [hke]
          ring
        rw [← e, ← hqe]; exact h
      have h2 : q' ∣ d * k' := Nat.dvd_of_mul_dvd_mul_left hg0 h1
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop h2
    · rintro ⟨c, rfl⟩
      refine ⟨c * k', ?_⟩
      conv_lhs => rw [hke]
      conv_rhs => rw [hqe]
      ring
  unfold Ecoef mq
  have hfil : (Icc 1 U).filter (fun d => q ∣ d * k) = (Icc 1 U).filter (fun d => q' ∣ d) :=
    filter_congr (fun d _ => hdvd d)
  rw [hfil]
  have hbij : ∑ d ∈ (Icc 1 U).filter (fun d => q' ∣ d), ((moebius d : ℤ) : ℝ)/d =
      ∑ e ∈ Icc 1 (U/q'), ((moebius (q'*e) : ℤ) : ℝ)/((q'*e : ℕ):ℝ) := by
    apply sum_nbij' (fun d => d / q') (fun e => q' * e)
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd ⊢
      obtain ⟨⟨hd1, hd2⟩, c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left c hq'0]
      constructor
      · rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hd1; simp at hd1
        · exact h0
      · exact (Nat.le_div_iff_mul_le hq'0).mpr (by rw [mul_comm]; exact hd2)
    · intro e he
      simp only [mem_filter, mem_Icc] at he ⊢
      obtain ⟨he1, he2⟩ := he
      refine ⟨⟨Nat.mul_pos hq'0 he1, ?_⟩, Dvd.intro e rfl⟩
      have := (Nat.le_div_iff_mul_le hq'0).mp he2
      rw [mul_comm]; exact this
    · intro d hd
      simp only [mem_filter] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro e _
      exact Nat.mul_div_cancel_left e hq'0
    · intro d hd
      simp only [mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hterm : ∀ e ∈ Icc 1 (U/q'), ((moebius (q'*e) : ℤ) : ℝ)/((q'*e : ℕ):ℝ) =
      if e.Coprime q' then (((moebius q' : ℤ) : ℝ) / (q':ℝ)) * (((moebius e : ℤ) : ℝ)/e) else 0 := by
    intro e he
    have he0 : (0:ℝ) < e := by exact_mod_cast (mem_Icc.mp he).1
    split_ifs with hc
    · rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius (Nat.Coprime.symm hc)]
      push_cast
      field_simp
    · have hns : ¬ Squarefree (q'*e) := by
        intro hsq
        exact hc (Nat.Coprime.symm (Nat.squarefree_mul_iff.mp hsq).1)
      rw [moebius_eq_zero_of_not_squarefree hns]
      simp
  rw [sum_congr rfl hterm, ← sum_filter, ← mul_sum]
  ring

/-- the von Mangoldt mass of the prime powers below `n` that are not coprime to `q` -/
theorem km_primepow (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k.Coprime q), vonMangoldt k ≤
      q.primeFactors.card * (Nat.log 2 n) * Real.log n := by
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  let T := ((Icc 1 n).filter (fun k => ¬ k.Coprime q)).filter (fun k => vonMangoldt k ≠ 0)
  have h1 : ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k.Coprime q), vonMangoldt k = ∑ k ∈ T, vonMangoldt k := by
    dsimp only [T]
    exact (sum_filter_ne_zero _).symm
  have hsub : T ⊆ image (fun x : ℕ × ℕ => x.1 ^ x.2) (q.primeFactors ×ˢ Icc 1 (Nat.log 2 n)) := by
    intro k hk
    dsimp only [T] at hk
    obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    obtain ⟨hk3, hk4⟩ := mem_filter.mp hk1
    obtain ⟨hk5, hk6⟩ := mem_Icc.mp hk3
    obtain ⟨p, j, hp, hj, hpj⟩ := (isPrimePow_nat_iff k).mp (vonMangoldt_ne_zero_iff.mp hk2)
    have hpq : p ∣ q := by
      by_contra hnd
      have hc : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
      apply hk4
      rw [← hpj]
      exact Nat.Coprime.pow_left j hc
    have hjlog : j ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2^j ≤ p^j := Nat.pow_le_pow_left hp.two_le j
        _ = k := hpj
        _ ≤ n := hk6
    apply mem_image.mpr
    refine ⟨(p, j), mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩, mem_Icc.mpr ⟨hj, hjlog⟩⟩, hpj⟩
  rw [h1]
  have h2 : ∑ k ∈ T, vonMangoldt k ≤ ∑ _k ∈ T, Real.log n := by
    apply sum_le_sum
    intro k hk
    dsimp only [T] at hk
    obtain ⟨hk5, hk6⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1
    have h3 : vonMangoldt k ≤ Real.log k := vonMangoldt_le_log
    have h4 : Real.log k ≤ Real.log n := Real.log_le_log (by exact_mod_cast hk5) (by exact_mod_cast hk6)
    linarith
  apply h2.trans
  rw [sum_const, nsmul_eq_mul]
  have h5 : T.card ≤ q.primeFactors.card * Nat.log 2 n := by
    calc T.card ≤ (image (fun x : ℕ × ℕ => x.1 ^ x.2) (q.primeFactors ×ˢ Icc 1 (Nat.log 2 n))).card :=
          card_le_card hsub
      _ ≤ (q.primeFactors ×ˢ Icc 1 (Nat.log 2 n)).card := card_image_le
      _ = q.primeFactors.card * Nat.log 2 n := by rw [card_product, Nat.card_Icc]; simp
  have h6 : (T.card : ℝ) ≤ (q.primeFactors.card : ℝ) * (Nat.log 2 n : ℝ) := by exact_mod_cast h5
  exact mul_le_mul_of_nonneg_right h6 hlogn

theorem km_ev_log (r : ℝ) (hr : 0 < r) (c : ℝ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, c*(1 + Real.log x)^k ≤ x^r := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := k)).bound
    (show (0:ℝ) < r^k/((|c|+1)*2^k) by positivity)
  have ht : Tendsto (fun x : ℝ => x^r) atTop atTop := tendsto_rpow_atTop hr
  filter_upwards [ht.eventually h, eventually_ge_atTop (3:ℝ)] with x hx hx3
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hxr : 0 < x^r := Real.rpow_pos_of_pos hx0 r
  have hx' : ‖Real.log (x^r) ^ k‖ ≤ r^k/((|c|+1)*2^k) * ‖x^r‖ := hx
  rw [Real.log_rpow hx0, Real.norm_of_nonneg (pow_nonneg (mul_nonneg hr.le (by linarith)) _),
    Real.norm_of_nonneg hxr.le] at hx'
  have h1 : r^k * Real.log x^k ≤ r^k * (x^r/((|c|+1)*2^k)) := by
    rw [← mul_pow]
    refine hx'.trans (le_of_eq ?_)
    ring
  have h2 : Real.log x^k ≤ x^r/((|c|+1)*2^k) := le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (1 + Real.log x)^k ≤ 2^k * Real.log x^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 : (2:ℝ)^k * Real.log x^k ≤ 2^k * (x^r/((|c|+1)*2^k)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : (2:ℝ)^k * (x^r/((|c|+1)*2^k)) = x^r/(|c|+1) := by field_simp
  rw [e2] at h4
  have h5 : (1 + Real.log x)^k ≤ x^r/(|c|+1) := h3.trans h4
  have h6 : 0 ≤ (1 + Real.log x)^k := by positivity
  have h7 : c*(1 + Real.log x)^k ≤ |c| * (x^r/(|c|+1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) h6).trans (mul_le_mul_of_nonneg_left h5 (abs_nonneg c))
  have h8 : |c| * (x^r/(|c|+1)) ≤ x^r := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  linarith

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

set_option maxHeartbeats 2000000 in
/-- main-term coefficients, Moebius saving -/
theorem kap_mob (hRH : RiemannHypothesis) (A : ℕ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) → ∀ K : ℕ, K ≤ n → kap (pU n) K q ≤ 1/(q * (1 + Real.log n)^A) := by
  obtain ⟨Nm, hmob⟩ := mob_small hRH (A+3)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, (3:ℝ) ≤ x^(1/400:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev : ∀ᶠ x : ℝ in atTop, (3:ℝ) ≤ x^(1/400:ℝ) ∧ 64*(1 + Real.log x)^3 ≤ x^(1/80:ℝ) ∧ 16 ≤ x :=
    ev1.and ((km_ev_log (1/80) (by norm_num) 64 3).and (eventually_ge_atTop 16))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨max N₁ Nm, fun n hn q hq hqn K hK => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnm : Nm ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨g1, g2, g3⟩ := hN₁ n hn1
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hn0 : 1 ≤ n := by exact_mod_cast hx1
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hlog2 : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hx0]
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = 1 + Real.log (n:ℝ) := ⟨_, rfl⟩
  rw [← hLL] at g2 ⊢
  have hLL3 : 3 ≤ LL := by rw [hLL]; linarith
  have hLL0 : 0 < LL := by linarith
  have hlogle : Real.log n ≤ LL := by rw [hLL]; linarith
  have hlogn0 : 0 ≤ Real.log n := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  -- the size of U
  have hU_le : ((pU n : ℕ):ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
  have hU_gt : (n:ℝ)^(1/16:ℝ) < ((pU n : ℕ):ℝ) + 1 := Nat.lt_floor_add_one _
  have h116 : (n:ℝ)^(1/16:ℝ) = (n:ℝ)^(1/400:ℝ) * (n:ℝ)^(3/50:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have h350 : (n:ℝ)^(3/50:ℝ) = (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(1/100:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have h120 : 1 ≤ (n:ℝ)^(1/20:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h1100 : 1 ≤ (n:ℝ)^(1/100:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hUlow : (n:ℝ)^(1/20:ℝ) * ((n:ℝ)^(1/100:ℝ) + 1) ≤ ((pU n : ℕ):ℝ) := by
    have h1 : 3 * (n:ℝ)^(3/50:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := by
      rw [h116]; exact mul_le_mul_of_nonneg_right g1 (hp _).le
    have h2 : (n:ℝ)^(1/20:ℝ) ≤ (n:ℝ)^(3/50:ℝ) := hmono (by norm_num)
    have h3 : (n:ℝ)^(1/20:ℝ) * ((n:ℝ)^(1/100:ℝ) + 1) = (n:ℝ)^(3/50:ℝ) + (n:ℝ)^(1/20:ℝ) := by rw [h350]; ring
    rw [h3]
    linarith
  have hU1 : 1 ≤ pU n := by
    have h1 : (1:ℝ) ≤ ((pU n : ℕ):ℝ) := by nlinarith
    exact_mod_cast h1
  have hUr : (0:ℝ) < ((pU n : ℕ):ℝ) := by exact_mod_cast hU1
  have hUn : pU n ≤ n := by
    have h1 : (n:ℝ)^(1/16:ℝ) ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
    rw [Real.rpow_one] at h1
    exact_mod_cast hU_le.trans h1
  -- coefficient bound
  have hE : ∀ k : ℕ, 1 ≤ k → |Ecoef (pU n) q k| ≤ ((q.gcd k : ℕ) : ℝ) / q * (1 / LL^(A+3)) := by
    intro k hk
    have hg0 : 0 < q.gcd k := Nat.gcd_pos_of_pos_left k hq
    obtain ⟨q', hq'⟩ : ∃ q', q' = q / q.gcd k := ⟨_, rfl⟩
    have hqe : q = q.gcd k * q' := by rw [hq', Nat.mul_div_cancel' (Nat.gcd_dvd_left q k)]
    have hq'0 : 0 < q' := by
      rcases Nat.eq_zero_or_pos q' with h | h
      · rw [h, mul_zero] at hqe; omega
      · exact h
    have hq'r : (0:ℝ) < q' := by exact_mod_cast hq'0
    have hq'le : q' ≤ q := by rw [hq']; exact Nat.div_le_self q _
    have hq'n : (q':ℝ) ≤ (n:ℝ)^(1/20:ℝ) := le_trans (by exact_mod_cast hq'le) hqn
    rw [km_Ecoef (pU n) q k hq, ← hq']
    have hY1 : (n:ℝ)^(1/100:ℝ) ≤ ((pU n / q' : ℕ):ℝ) := by
      have h1 : ((pU n : ℕ):ℝ) < (((pU n / q' : ℕ):ℝ) + 1) * q' := by
        have h0 := Nat.lt_mul_div_succ (pU n) hq'0
        have h2 : pU n < (pU n / q' + 1) * q' := by rw [mul_comm]; exact h0
        exact_mod_cast h2
      have h3 : (n:ℝ)^(1/20:ℝ) * ((n:ℝ)^(1/100:ℝ) + 1) < (n:ℝ)^(1/20:ℝ) * (((pU n / q' : ℕ):ℝ) + 1) := by
        calc _ ≤ ((pU n : ℕ):ℝ) := hUlow
          _ < (((pU n / q' : ℕ):ℝ) + 1) * q' := h1
          _ ≤ (((pU n / q' : ℕ):ℝ) + 1) * (n:ℝ)^(1/20:ℝ) := mul_le_mul_of_nonneg_left hq'n (by positivity)
          _ = _ := mul_comm _ _
      have h4 := lt_of_mul_lt_mul_left h3 (hp (1/20)).le
      linarith
    have hY2 : pU n / q' ≤ n := (Nat.div_le_self _ _).trans hUn
    have hm := hmob n hnm q' hq'0 hq'n (pU n / q') hY1 hY2
    rw [← hLL] at hm
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hq'r]
    have hmu : |((moebius q' : ℤ) : ℝ)| ≤ 1 := muR_abs_le q'
    have hgq : ((q.gcd k : ℕ) : ℝ) / q = 1 / (q':ℝ) := by
      have hgr : (0:ℝ) < ((q.gcd k : ℕ):ℝ) := by exact_mod_cast hg0
      have e0 : (q:ℝ) = ((q.gcd k : ℕ):ℝ) * q' := by exact_mod_cast hqe
      rw [e0]; field_simp
    rw [hgq]
    apply mul_le_mul _ hm (abs_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right hmu hq'r.le
  -- the sum
  have hterm : ∀ k ∈ Ioc (pU n) K, vonMangoldt k / k * |Ecoef (pU n) q k| ≤
      (1 / (q * LL^(A+3))) * (Real.log n * (k:ℝ)⁻¹ +
        (if ¬ k.Coprime q then vonMangoldt k * (q / ((pU n : ℕ):ℝ)) else 0)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
    have hk0 : 1 ≤ k := by omega
    have hkr : (0:ℝ) < k := by exact_mod_cast hk0
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk2.trans hK
    have hΛ0 : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    have hΛ : vonMangoldt k ≤ Real.log n := vonMangoldt_le_log.trans (Real.log_le_log hkr hkn)
    have h1 := hE k hk0
    have h2 : vonMangoldt k / k * |Ecoef (pU n) q k| ≤
        vonMangoldt k / k * (((q.gcd k : ℕ) : ℝ) / q * (1 / LL^(A+3))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    apply h2.trans
    have h3 : vonMangoldt k / k * (((q.gcd k : ℕ) : ℝ) / q * (1 / LL^(A+3))) =
        (1 / (q * LL^(A+3))) * (vonMangoldt k / k * ((q.gcd k : ℕ) : ℝ)) := by
      field_simp
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hc : k.Coprime q
    · rw [if_neg (not_not.mpr hc), add_zero]
      have hg : q.gcd k = 1 := by rw [Nat.gcd_comm]; exact hc
      rw [hg, Nat.cast_one, mul_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hΛ (by positivity)
    · rw [if_pos hc]
      have hg : ((q.gcd k : ℕ) : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q k)
      have hkU : ((pU n : ℕ):ℝ) ≤ k := by exact_mod_cast hk1.le
      have h4 : vonMangoldt k / k * ((q.gcd k : ℕ) : ℝ) ≤ vonMangoldt k * (q / ((pU n : ℕ):ℝ)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hkr]
        have h5 : vonMangoldt k * (q / ((pU n : ℕ):ℝ)) * k = vonMangoldt k * q * (k / ((pU n : ℕ):ℝ)) := by ring
        rw [h5]
        have h6 : 1 ≤ (k:ℝ) / ((pU n : ℕ):ℝ) := by rw [le_div_iff₀ hUr]; linarith
        have h7 : vonMangoldt k * ((q.gcd k : ℕ) : ℝ) ≤ vonMangoldt k * q := mul_le_mul_of_nonneg_left hg hΛ0
        have h8 : 0 ≤ vonMangoldt k * (q:ℝ) := by positivity
        have h9 := mul_le_mul_of_nonneg_left h6 h8
        linarith
      have h9 : 0 ≤ Real.log n * (k:ℝ)⁻¹ := by positivity
      linarith
  unfold kap
  apply (sum_le_sum hterm).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  -- the two sums
  have s1 : ∑ k ∈ Ioc (pU n) K, (k:ℝ)⁻¹ ≤ LL + 1 := by
    have hsub : Ioc (pU n) K ⊆ Icc 1 K := by
      intro k hk
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hk
      exact mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : ∑ k ∈ Ioc (pU n) K, (k:ℝ)⁻¹ ≤ ∑ k ∈ Icc 1 K, (k:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    have h2 := HalfW.harm_Icc K
    have h3 : Real.log ((K:ℝ)+1) ≤ Real.log n + 1 := by
      have h4 : (K:ℝ) + 1 ≤ 2 * n := by
        have : (K:ℝ) ≤ n := by exact_mod_cast hK
        linarith
      have h5 := Real.log_le_log (by positivity) h4
      rw [Real.log_mul (by norm_num) hx0.ne'] at h5
      have := Real.log_two_lt_d9
      linarith
    rw [hLL]; linarith
  have s2 : ∑ k ∈ Ioc (pU n) K, (if ¬ k.Coprime q then vonMangoldt k * (q / ((pU n : ℕ):ℝ)) else 0) ≤ 1 := by
    rw [← sum_filter, ← sum_mul]
    have hsub : (Ioc (pU n) K).filter (fun k => ¬ k.Coprime q) ⊆ (Icc 1 n).filter (fun k => ¬ k.Coprime q) := by
      intro k hk
      obtain ⟨h1, h2⟩ := mem_filter.mp hk
      obtain ⟨h3, h4⟩ := mem_Ioc.mp h1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h4.trans hK⟩, h2⟩
    have h1 : ∑ k ∈ (Ioc (pU n) K).filter (fun k => ¬ k.Coprime q), vonMangoldt k ≤
        ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k.Coprime q), vonMangoldt k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => vonMangoldt_nonneg)
    have h2 := km_primepow q n hq hn0
    have hom : (q.primeFactors.card:ℝ) ≤ 2 * Real.log n := by
      have h3 : (2:ℝ)^q.primeFactors.card ≤ n := by
        have h4 : (2:ℝ)^q.primeFactors.card ≤ q := by exact_mod_cast mb_omega_le q hq
        have h5 : (n:ℝ)^(1/20:ℝ) ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
        rw [Real.rpow_one] at h5
        linarith
      have h6 := Real.log_le_log (by positivity) h3
      rw [Real.log_pow] at h6
      have h7 := Real.log_two_gt_d9
      have hc0 : (0:ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
      nlinarith
    have hlg : ((Nat.log 2 n : ℕ):ℝ) ≤ 2 * Real.log n := by
      have h3 : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h6 := Real.log_le_log (by positivity) h3
      rw [Real.log_pow] at h6
      have h7 := Real.log_two_gt_d9
      have hc0 : (0:ℝ) ≤ ((Nat.log 2 n : ℕ):ℝ) := Nat.cast_nonneg _
      nlinarith
    have h8 : ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k.Coprime q), vonMangoldt k ≤ 4 * LL^3 := by
      apply h2.trans
      have h9 : (q.primeFactors.card:ℝ) * ((Nat.log 2 n : ℕ):ℝ) ≤ (2 * Real.log n) * (2 * Real.log n) :=
        mul_le_mul hom hlg (Nat.cast_nonneg _) (by linarith)
      have h10 : (q.primeFactors.card:ℝ) * ((Nat.log 2 n : ℕ):ℝ) * Real.log n ≤
          (2 * Real.log n) * (2 * Real.log n) * Real.log n :=
        mul_le_mul_of_nonneg_right h9 hlogn0
      have h11 : (2 * Real.log n) * (2 * Real.log n) * Real.log n = 4 * Real.log n ^ 3 := by ring
      have h12 : Real.log n ^ 3 ≤ LL^3 := pow_le_pow_left₀ hlogn0 hlogle 3
      linarith
    have hqU : (q:ℝ) / ((pU n : ℕ):ℝ) ≤ 2 * (n:ℝ)^(-(1/80):ℝ) := by
      rw [div_le_iff₀ hUr]
      have h3 : (n:ℝ)^(1/16:ℝ) ≤ 2 * ((pU n : ℕ):ℝ) := by
        have : (1:ℝ) ≤ ((pU n : ℕ):ℝ) := by exact_mod_cast hU1
        linarith
      have h4 : (n:ℝ)^(1/20:ℝ) = (n:ℝ)^(-(1/80):ℝ) * (n:ℝ)^(1/16:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      have h5 := hp (-(1/80))
      calc (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) := hqn
        _ = (n:ℝ)^(-(1/80):ℝ) * (n:ℝ)^(1/16:ℝ) := h4
        _ ≤ (n:ℝ)^(-(1/80):ℝ) * (2 * ((pU n : ℕ):ℝ)) := mul_le_mul_of_nonneg_left h3 h5.le
        _ = _ := by ring
    have h13 : 0 ≤ ∑ k ∈ (Ioc (pU n) K).filter (fun k => ¬ k.Coprime q), vonMangoldt k :=
      sum_nonneg fun k _ => vonMangoldt_nonneg
    calc
      _ ≤ (4 * LL^3) * (2 * (n:ℝ)^(-(1/80):ℝ)) :=
        mul_le_mul (h1.trans h8) hqU (by positivity) (by positivity)
      _ = (8 * LL^3) / (n:ℝ)^(1/80:ℝ) := by
        rw [Real.rpow_neg hx0.le]; ring
      _ ≤ 1 := by
        rw [div_le_one (hp _)]
        have : 0 ≤ LL^3 := by positivity
        linarith
  -- conclusion
  have hsum : Real.log n * ∑ k ∈ Ioc (pU n) K, (k:ℝ)⁻¹ +
      ∑ k ∈ Ioc (pU n) K, (if ¬ k.Coprime q then vonMangoldt k * (q / ((pU n : ℕ):ℝ)) else 0) ≤ LL^3 := by
    have h1 : Real.log n * ∑ k ∈ Ioc (pU n) K, (k:ℝ)⁻¹ ≤ LL * (LL + 1) :=
      mul_le_mul hlogle s1 (sum_nonneg fun k _ => by positivity) hLL0.le
    have h2 : 3 * LL ≤ LL^2 := by nlinarith
    have h3 : 3 * LL^2 ≤ LL^3 := by nlinarith [sq_nonneg LL]
    have h4 : 9 ≤ LL^2 := by nlinarith
    nlinarith
  calc
    _ ≤ (1 / (q * LL^(A+3))) * LL^3 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / (q * LL^A) := by
      rw [pow_add]
      field_simp

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the harmonic sum up to `N` -/
theorem elm_kt_harm (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, (j:ℝ)⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h

/-- the harmonic sum over the multiples of `a` up to `N` -/
theorem elm_kt_harm_dvd (a N : ℕ) (ha : 0 < a) :
    ∑ d ∈ Finset.Icc 1 N, (if a ∣ d then (d:ℝ)⁻¹ else 0) ≤ (a:ℝ)⁻¹ * (1 + Real.log N) := by
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hinj : Set.InjOn (fun d => d/a) (((Finset.Icc 1 N).filter (fun d => a ∣ d) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have h3 := (Finset.mem_filter.mp hx).2
    have h4 := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    rw [← Nat.div_mul_cancel h3, ← Nat.div_mul_cancel h4, hxy]
  have hterm : ∀ d ∈ (Finset.Icc 1 N).filter (fun d => a ∣ d),
      (d:ℝ)⁻¹ = (a:ℝ)⁻¹ * (((d/a : ℕ)):ℝ)⁻¹ := by
    intro d hd
    have had := (Finset.mem_filter.mp hd).2
    rw [Nat.cast_div had har.ne', inv_div, ← mul_div_assoc, inv_mul_cancel₀ har.ne', one_div]
  rw [← Finset.sum_filter, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_image (f := fun j : ℕ => (j:ℝ)⁻¹) hinj]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr har.le)
  refine le_trans ?_ (elm_kt_harm N)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hd1, had⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd1
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) had) ha, (Nat.div_le_self d a).trans h2⟩
  · intro j _ _
    positivity

/-- trivial bound for the resonance coefficient -/
theorem elm_kt_Ecoef (U q k : ℕ) :
    |Ecoef U q k| ≤ ∑ d ∈ Finset.Icc 1 U, if q ∣ d*k then (d:ℝ)⁻¹ else 0 := by
  unfold Ecoef
  rw [abs_neg, ← Finset.sum_filter]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have h1 : |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    have h := abs_moebius_le_one (n := d)
    exact_mod_cast h
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) h1

/-- a divisor of a product splits into a divisor of each factor -/
theorem elm_kt_split (q d k : ℕ) (hq : 0 < q) (h : q ∣ d*k) : ∃ g ∈ q.divisors, g ∣ k ∧ q/g ∣ d := by
  refine ⟨q.gcd k, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, hq.ne'⟩, Nat.gcd_dvd_right q k, ?_⟩
  have hg : 0 < q.gcd k := Nat.gcd_pos_of_pos_left k hq
  have hcop : Nat.Coprime (q / q.gcd k) (k / q.gcd k) := Nat.coprime_div_gcd_div_gcd hg
  apply hcop.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  have e : q.gcd k * (d * (k / q.gcd k)) = d * k := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right q k)]
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q k), e]
  exact h

/-- the double sum over the pairs `(d, k)` with `q ∣ d*k` -/
theorem elm_kt_pair (q N : ℕ) (hq : 0 < q) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, (if q ∣ d*k then (k:ℝ)⁻¹ * (d:ℝ)⁻¹ else 0) ≤
      q.divisors.card * ((q:ℝ)⁻¹ * (1 + Real.log N)^2) := by
  have hL : 0 ≤ 1 + Real.log N := by
    have := Real.log_natCast_nonneg N
    linarith
  have hpt (k d : ℕ) : (if q ∣ d*k then (k:ℝ)⁻¹ * (d:ℝ)⁻¹ else 0) ≤
      ∑ g ∈ q.divisors, (if g ∣ k then (k:ℝ)⁻¹ else 0) * (if q/g ∣ d then (d:ℝ)⁻¹ else 0) := by
    have hnn : ∀ g ∈ q.divisors,
        0 ≤ (if g ∣ k then (k:ℝ)⁻¹ else 0) * (if q/g ∣ d then (d:ℝ)⁻¹ else 0) := by
      intro g _
      apply mul_nonneg
      · split_ifs <;> positivity
      · split_ifs <;> positivity
    by_cases h : q ∣ d*k
    · obtain ⟨g, hgm, hgk, hgd⟩ := elm_kt_split q d k hq h
      have e : (k:ℝ)⁻¹ * (d:ℝ)⁻¹ =
          (if g ∣ k then (k:ℝ)⁻¹ else 0) * (if q/g ∣ d then (d:ℝ)⁻¹ else 0) := by
        rw [ite_eq_left hgk, ite_eq_left hgd]
      rw [ite_eq_left h]
      exact le_trans (le_of_eq e) (Finset.single_le_sum hnn hgm)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg hnn
  have hswap : ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
        ∑ g ∈ q.divisors, (if g ∣ k then (k:ℝ)⁻¹ else 0) * (if q/g ∣ d then (d:ℝ)⁻¹ else 0) =
      ∑ g ∈ q.divisors, (∑ k ∈ Finset.Icc 1 N, if g ∣ k then (k:ℝ)⁻¹ else 0) *
        (∑ d ∈ Finset.Icc 1 N, if q/g ∣ d then (d:ℝ)⁻¹ else 0) := by
    have e1 : ∀ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          ∑ g ∈ q.divisors, (if g ∣ k then (k:ℝ)⁻¹ else 0) * (if q/g ∣ d then (d:ℝ)⁻¹ else 0) =
        ∑ g ∈ q.divisors, (if g ∣ k then (k:ℝ)⁻¹ else 0) *
          ∑ d ∈ Finset.Icc 1 N, if q/g ∣ d then (d:ℝ)⁻¹ else 0 := by
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_mul]
  have hone (g : ℕ) (hgm : g ∈ q.divisors) : (∑ k ∈ Finset.Icc 1 N, if g ∣ k then (k:ℝ)⁻¹ else 0) *
      (∑ d ∈ Finset.Icc 1 N, if q/g ∣ d then (d:ℝ)⁻¹ else 0) ≤ (q:ℝ)⁻¹ * (1 + Real.log N)^2 := by
    have hgq : g ∣ q := (Nat.mem_divisors.mp hgm).1
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hgm
    have hqg0 : 0 < q/g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg0
    have hgr : (0:ℝ) < g := by exact_mod_cast hg0
    have b1 := elm_kt_harm_dvd g N hg0
    have b2 := elm_kt_harm_dvd (q/g) N hqg0
    have n1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, if q/g ∣ d then (d:ℝ)⁻¹ else 0 := by
      apply Finset.sum_nonneg
      intro d _
      split_ifs <;> positivity
    have n2 : (0:ℝ) ≤ (g:ℝ)⁻¹ * (1 + Real.log N) := mul_nonneg (inv_nonneg.mpr hgr.le) hL
    have e : (g:ℝ)⁻¹ * (((q/g : ℕ)):ℝ)⁻¹ = (q:ℝ)⁻¹ := by
      rw [Nat.cast_div hgq hgr.ne', inv_div, ← mul_div_assoc, inv_mul_cancel₀ hgr.ne', one_div]
    have e2 : (g:ℝ)⁻¹ * (1 + Real.log N) * ((((q/g : ℕ)):ℝ)⁻¹ * (1 + Real.log N)) =
        (q:ℝ)⁻¹ * (1 + Real.log N)^2 := by
      rw [← e]; ring
    exact (mul_le_mul b1 b2 n1 n2).trans (le_of_eq e2)
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hpt k d).trans ?_
  rw [hswap]
  exact (Finset.sum_le_sum hone).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

/-- INTERFACE (main-term coefficients, trivial bound) -/
theorem kap_triv (n U K q : ℕ) (hn : 2 ≤ n) (hK : K ≤ n) (hUn : U ≤ n) (hq : 1 ≤ q) :
    kap U K q ≤ q.divisors.card * (1 + Real.log n)^3 / q := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from le_trans (by norm_num) hn)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hterm (k : ℕ) (hk : k ∈ Finset.Ioc U K) : vonMangoldt k / k * |Ecoef U q k| ≤
      Real.log n * ∑ d ∈ Finset.Icc 1 n, (if q ∣ d*k then (k:ℝ)⁻¹ * (d:ℝ)⁻¹ else 0) := by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    have hk0 : 0 < k := by omega
    have hkr : (0:ℝ) < k := by exact_mod_cast hk0
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk2.trans hK
    have hvm : vonMangoldt k ≤ Real.log n := vonMangoldt_le_log.trans (Real.log_le_log hkr hkn)
    have hE : |Ecoef U q k| ≤ ∑ d ∈ Finset.Icc 1 n, if q ∣ d*k then (d:ℝ)⁻¹ else 0 := by
      refine (elm_kt_Ecoef U q k).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_Icc.mpr ⟨h1, h2.trans hUn⟩
      · intro d _ _
        split_ifs <;> positivity
    have h1 : vonMangoldt k / k ≤ Real.log n * (k:ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hvm (inv_nonneg.mpr hkr.le)
    have h2 : 0 ≤ Real.log n * (k:ℝ)⁻¹ := mul_nonneg hlog (inv_nonneg.mpr hkr.le)
    refine (mul_le_mul h1 hE (abs_nonneg _) h2).trans (le_of_eq ?_)
    rw [mul_assoc, Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  have hpair := elm_kt_pair q n hq
  have h1 : kap U K q ≤ Real.log n * ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
      (if q ∣ d*k then (k:ℝ)⁻¹ * (d:ℝ)⁻¹ else 0) := by
    unfold kap
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hlog
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, hk2.trans hK⟩
    · intro k _ _
      apply Finset.sum_nonneg
      intro d _
      split_ifs <;> positivity
  have h2 := mul_le_mul_of_nonneg_left hpair hlog
  have h3 : Real.log n * (q.divisors.card * ((q:ℝ)⁻¹ * (1 + Real.log n)^2)) ≤
      q.divisors.card * (1 + Real.log n)^3 / q := by
    have e : (q.divisors.card:ℝ) * (1 + Real.log n)^3 / q =
        (1 + Real.log n) * (q.divisors.card * ((q:ℝ)⁻¹ * (1 + Real.log n)^2)) := by
      rw [div_eq_mul_inv]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_right (by linarith)
    positivity
  exact h1.trans (h2.trans h3)

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the harmonic sum up to `N` -/
theorem elm_cs_harm (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, (j:ℝ)⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h

/-- one step of the telescoping bound for the inverse squares -/
theorem elm_cs_inv_sq_step (x : ℝ) (hx : 1 ≤ x) : (x^2)⁻¹ ≤ 2/x - 2/(x+1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have e : 2/x - 2/(x+1) = 2/(x*(x+1)) := by
    rw [div_sub_div _ _ hx0.ne' hx1.ne']
    congr 1
    ring
  rw [e, inv_eq_one_div, div_le_div_iff₀ (pow_pos hx0 2) (mul_pos hx0 hx1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0.le]

/-- the sum of the inverse squares is at most 2 -/
theorem elm_cs_inv_sq (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, ((j:ℝ)^2)⁻¹ ≤ 2 := by
  have aux : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, ((j:ℝ)^2)⁻¹ ≤ 2 - 2/((M:ℝ)+1) := by
    intro M
    induction M with
    | zero =>
      rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
      norm_num
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
      have h1 : (1:ℝ) ≤ (M:ℝ)+1 := by
        have : (0:ℝ) ≤ M := Nat.cast_nonneg M
        linarith
      have h2 := elm_cs_inv_sq_step ((M:ℝ)+1) h1
      push_cast
      linarith
  have h1 := aux N
  have h2 : (0:ℝ) ≤ 2/((N:ℝ)+1) := by positivity
  linarith

/-- the multiples `q` of `d` up to `Y`, with the weight `d/q^2` -/
theorem elm_cs_sq_dvd (d Y : ℕ) (hd : 0 < d) :
    ∑ q ∈ (Finset.Icc 1 Y).filter (fun q => d ∣ q), (d:ℝ)/(q:ℝ)^2 ≤ (d:ℝ)⁻¹ * 2 := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hinj : Set.InjOn (fun q => q/d) (((Finset.Icc 1 Y).filter (fun q => d ∣ q) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have h3 := (Finset.mem_filter.mp ha).2
    have h4 := (Finset.mem_filter.mp hb).2
    dsimp only at hab
    rw [← Nat.div_mul_cancel h3, ← Nat.div_mul_cancel h4, hab]
  have hterm : ∀ q ∈ (Finset.Icc 1 Y).filter (fun q => d ∣ q),
      (d:ℝ)/(q:ℝ)^2 = (d:ℝ)⁻¹ * ((((q/d : ℕ)):ℝ)^2)⁻¹ := by
    intro q hq
    have hdq := (Finset.mem_filter.mp hq).2
    rw [Nat.cast_div hdq hdr.ne', div_pow, inv_div, ← mul_div_assoc]
    congr 1
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hdr.ne', one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_image (f := fun j : ℕ => ((j:ℝ)^2)⁻¹) hinj]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hdr.le)
  refine le_trans ?_ (elm_cs_inv_sq Y)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hq1, hdq⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq1
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd, (Nat.div_le_self q d).trans h2⟩
  · intro j _ _
    positivity

/-- INTERFACE (sums over q) -/
theorem cq_sum_sq {n : ℕ} (hn : 0 < n) (Y : ℕ) :
    ∑ q ∈ Finset.Icc 1 Y, ‖cq q n‖/(q:ℝ)^2 ≤ 2*(1 + Real.log n) := by
  have h1 (q : ℕ) (hq : q ∈ Finset.Icc 1 Y) :
      ‖cq q n‖/(q:ℝ)^2 ≤ ∑ d ∈ n.divisors, if d ∣ q then (d:ℝ)/(q:ℝ)^2 else 0 := by
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hset : (q.gcd n).divisors = n.divisors.filter (fun d => d ∣ q) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨a, b⟩, _⟩; exact ⟨⟨b, hn.ne'⟩, a⟩
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨b, a⟩, (Nat.gcd_pos_of_pos_left n hq0).ne'⟩
    rw [← Finset.sum_filter, ← hset, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (cq_bound hq0 hn) (by positivity)
  apply (Finset.sum_le_sum h1).trans
  rw [Finset.sum_comm]
  have h2 (d : ℕ) (hd : d ∈ n.divisors) :
      ∑ q ∈ Finset.Icc 1 Y, (if d ∣ q then (d:ℝ)/(q:ℝ)^2 else 0) ≤ (d:ℝ)⁻¹ * 2 := by
    rw [← Finset.sum_filter]
    exact elm_cs_sq_dvd d Y (Nat.pos_of_mem_divisors hd)
  apply (Finset.sum_le_sum h2).trans
  rw [← Finset.sum_mul]
  have h3 : ∑ d ∈ n.divisors, (d:ℝ)⁻¹ ≤ 1 + Real.log n := by
    refine le_trans ?_ (elm_cs_harm n)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    · intro d _ _
      positivity
  linarith

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the conjugate of the additive character -/
theorem elm_ml_conj_ee (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Parseval for a trigonometric polynomial -/
theorem elm_ml_parseval (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ b in (-(1/2):ℝ)..(1/2), ‖∑ m ∈ s, c m * ee ((m:ℝ)*b)‖^2 = ∑ m ∈ s, ‖c m‖^2 := by
  have hexp (b : ℝ) : ((‖∑ m ∈ s, c m * ee ((m:ℝ)*b)‖^2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ m' ∈ s, (c m * (starRingEnd ℂ) (c m')) * ee ((((m:ℤ) - (m':ℤ) : ℤ) : ℝ) * b) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro m' _
    have h1 : ee ((m:ℝ)*b) * ee (-((m':ℝ)*b)) = ee ((((m:ℤ) - (m':ℤ) : ℤ) : ℝ) * b) := by
      rw [← ee_add]; congr 1; push_cast; ring
    have h2 : (starRingEnd ℂ) (c m' * ee ((m':ℝ)*b)) =
        (starRingEnd ℂ) (c m') * ee (-((m':ℝ)*b)) := by
      rw [map_mul, elm_ml_conj_ee]
    rw [h2, ← h1]
    ring
  have hint : ((∫ b in (-(1/2):ℝ)..(1/2), ‖∑ m ∈ s, c m * ee ((m:ℝ)*b)‖^2 : ℝ) : ℂ) =
      ((∑ m ∈ s, ‖c m‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, ee_orth]
        have e2 (m' : ℕ) : ((m:ℤ) - (m':ℤ) = 0) ↔ m' = m := by omega
        simp only [e2, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq' s m, ite_eq_left hm, Complex.mul_conj', Complex.ofReal_pow]
      · intro m' _
        apply Continuous.intervalIntegrable
        exact continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))
    · intro m _
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun m' _ =>
        continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))
  exact Complex.ofReal_injective hint

/-- the main term as a trigonometric polynomial -/
theorem elm_ml_Pq (n q : ℕ) (b : ℝ) : Pq n q b = ∑ m ∈ Finset.Icc 1 n,
    (Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) +
      ((rho (pU n) (pA0 n) (pB3 n) n q m : ℝ) : ℂ)) * ee ((m:ℝ)*b) := by
  unfold Pq geo NN
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [add_mul]

/-- the coefficients of the elementary main term are at most `kap` -/
theorem elm_ml_rho (U A1 A2 n q m : ℕ) : |rho U A1 A2 n q m| ≤ kap U (n/A1) q := by
  unfold rho kap
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact le_of_eq (by rw [abs_mul, abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k))])
  · rw [abs_zero]
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k)) (abs_nonneg _)

/-- the coefficients of the main term are at most `Kq` -/
theorem elm_ml_coef (n q m : ℕ) :
    ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) +
      ((rho (pU n) (pA0 n) (pB3 n) n q m : ℝ) : ℂ)‖ ≤ Kq n q := by
  unfold Kq
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h := elm_ml_rho (pU n) (pA0 n) (pB3 n) n q m
  linarith

/-- INTERFACE (main term, mean square) -/
theorem main_L2 (n q : ℕ) (hn : 1 ≤ n) {ξ : ℝ} (hξ : ξ ≤ 1/2) :
    ∫ b in Icc (-ξ) ξ, ‖Pq n q b‖^2 ≤ n * (Kq n q)^2 := by
  have _hn := hn
  have hc : Continuous (fun b => ‖Pq n q b‖^2) := (Pq_cont n q).norm.pow 2
  have hsub : Icc (-ξ) ξ ⊆ Icc (-(1/2):ℝ) (1/2) := by
    intro b hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have h1 : ∫ b in Icc (-ξ) ξ, ‖Pq n q b‖^2 ≤ ∫ b in Icc (-(1/2):ℝ) (1/2), ‖Pq n q b‖^2 := by
    apply setIntegral_mono_set
    · exact hc.integrableOn_Icc
    · exact Eventually.of_forall fun b => sq_nonneg _
    · exact Eventually.of_forall hsub
  have h2 : ∫ b in Icc (-(1/2):ℝ) (1/2), ‖Pq n q b‖^2 =
      ∑ m ∈ Finset.Icc 1 n, ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) +
        ((rho (pU n) (pA0 n) (pB3 n) n q m : ℝ) : ℂ)‖^2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [elm_ml_Pq]
    exact elm_ml_parseval (Finset.Icc 1 n) (fun m => Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) +
      ((rho (pU n) (pA0 n) (pB3 n) n q m : ℝ) : ℂ))
  have h3 : ∑ m ∈ Finset.Icc 1 n, ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) +
        ((rho (pU n) (pA0 n) (pB3 n) n q m : ℝ) : ℂ)‖^2 ≤ n * (Kq n q)^2 := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 n, (Kq n q)^2 :=
        Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (elm_ml_coef n q m) 2
      _ = n * (Kq n q)^2 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [h2] at h1
  exact h1.trans h3

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- mean square of the sum over the divisor range `(L, Q]` around the fractions of denominator `q`, with the
correction for the small cofactors kept explicit (after `HalfW.true_energy` of pipeyume, without its size
condition on `U` and `Q`) -/
theorem enI_energy_gen (hGRH : GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q U L Q : ℕ) (ξ τ : ℝ), 2 ≤ n → 0 < q → q ≤ n → Q^2 ≤ n → 1/(n:ℝ) ≤ ξ → ξ ≤ 1/2 →
      1 ≤ τ → (∀ a, a ≤ n → (a.divisors.card:ℝ) ≤ τ) →
      ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ENNReal.ofReal (‖ST U L Q n ((h:ℝ)/q + b) - Dq q Q (betaT U L Q) * geo n b‖^2) ≤
      ENNReal.ofReal (C * τ^4 * (n:ℝ)^(1+8*η) * ((Q+q)*ξ) + 4*(((Q:ℝ)+1)*(τ*((U:ℝ)+1)^2))^2*q*ξ) := by
  classical
  obtain ⟨C, hC, hsh⟩ := sharp_energy hGRH hη hη'
  refine ⟨2*C, by positivity, ?_⟩
  intro n q U L Q ξ τ hn2 hq hqn hQn hξ hξ1 hτ1 hdivs
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hτ : 0 ≤ τ := by linarith
  have hQle : Q ≤ n := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · omega
    · nlinarith
  let β := betaT U L Q
  let D := Dq q Q β
  have hβ (a : ℕ) : ‖β a‖ ≤ τ := by
    by_cases ha : a ≤ Q
    · exact (betaT_norm U L Q a).trans (hdivs a (ha.trans hQle))
    · have : β a = 0 := by
        dsimp only [β, betaT]
        exact ite_eq_right (fun h => ha h.2)
      rw [this, norm_zero]; exact hτ
  have hβ0 : β 0 = 0 := by dsimp only [β, betaT]; exact ite_eq_right (fun h => Nat.not_lt_zero _ h.1)
  have hβN (a : ℕ) (ha : Q < a) : β a = 0 := by
    dsimp only [β, betaT]; exact ite_eq_right (fun h => absurd h.2 (not_le.mpr ha))
  have hs := hsh n q Q ξ τ β hn2 hq hqn hQn hξ hξ1 hτ hβ0 hβN hβ
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let Rf := fun (h : ℕ) (b : ℝ) => ∑ m ∈ Finset.range (n+1), (w1 Q β m * ee ((h:ℝ)*m/q) - if m = 0 then 0 else D) * ee ((m:ℝ)*b)
  let dl := ((Q:ℝ)+1)*(τ*(U+1)^2)
  have hgeo (b : ℝ) : ∑ m ∈ Finset.range (n+1), (if m = 0 then 0 else D) * ee ((m:ℝ)*b) = D * geo n b := by
    unfold geo
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_mul, add_zero]
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n+1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro m _
    rw [add_comm 1 m]
  have hdiff (h : ℕ) (b : ℝ) : ‖ST U L Q n ((h:ℝ)/q + b) - D * geo n b - Rf h b‖ ≤ dl := by
    have e : ST U L Q n ((h:ℝ)/q + b) - D * geo n b - Rf h b =
        ∑ m ∈ Finset.range (n+1), (((wT U L Q m : ℝ) : ℂ) - w1 Q β m) * ee ((m:ℝ)*((h:ℝ)/q + b)) := by
      rw [← hgeo]
      dsimp only [Rf, HalfW.ST]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have e1 : ee ((m:ℝ)*((h:ℝ)/q + b)) = ee ((h:ℝ)*m/q) * ee ((m:ℝ)*b) := by
        rw [← ee_add]; congr 1; ring
      rw [e1]; ring
    rw [e]
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (w_diff U L Q n hτ hβ)
    rw [norm_mul, ee_norm, mul_one]
  have hone (h : ℕ) (b : ℝ) : ENNReal.ofReal (‖ST U L Q n ((h:ℝ)/q + b) - D * geo n b‖^2) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (‖Rf h b‖^2) + ENNReal.ofReal (2*dl^2) := by
    rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := norm_add_le (ST U L Q n ((h:ℝ)/q + b) - D * geo n b - Rf h b) (Rf h b)
    rw [sub_add_cancel] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add (hdiff h b) le_rfl)) 2
    nlinarith only [h2, sq_nonneg (dl - ‖Rf h b‖)]
  have hpt (b : ℝ) : ∑ h ∈ Hs, ENNReal.ofReal (‖ST U L Q n ((h:ℝ)/q + b) - D * geo n b‖^2) ≤
      ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖Rf h b‖^2) + ENNReal.ofReal (2*dl^2*q) := by
    calc
      _ ≤ ∑ h ∈ Hs, (ENNReal.ofReal 2 * ENNReal.ofReal (‖Rf h b‖^2) + ENNReal.ofReal (2*dl^2)) :=
        Finset.sum_le_sum fun h _ => hone h b
      _ = ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖Rf h b‖^2) + Hs.card * ENNReal.ofReal (2*dl^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hcard : (Hs.card:ℝ) ≤ q := by
          have : Hs.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
          exact_mod_cast this
        nlinarith [sq_nonneg dl]
  apply (lintegral_mono hpt).trans
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc]
  apply (add_le_add (mul_le_mul_right hs _) le_rfl).trans
  rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by
    apply mul_nonneg (by positivity); linarith)]
  apply ENNReal.ofReal_le_ofReal
  have hdq : (q.divisors.card:ℝ) ≤ τ := hdivs q hqn
  have hp8 : 0 ≤ (n:ℝ)^(1+8*η) := Real.rpow_nonneg hn0.le _
  calc
    _ ≤ 2*(C*τ^2*τ^2*(n:ℝ)^(1+8*η)*((Q+q)*ξ)) + 2*dl^2*q*(2*ξ) := by
      apply add_le_add
      · gcongr
      · exact le_of_eq (by ring)
    _ = _ := by dsimp only [dl]; ring

/-- INTERFACE (R-bound for a ≤ n^(1/2)): GRH mean square around the fractions of denominator `q` -/
theorem energy_I (hGRH : GRHyp) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q → q ≤ pB2 n →
    ∀ ξ : ℝ, 1/(n:ℝ) ≤ ξ → ξ ≤ 1/2 →
    ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ENNReal.ofReal (‖ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) -
        Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n)) * geo n b‖^2) ≤
    ENNReal.ofReal (C * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * ξ) := by
  classical
  obtain ⟨C, hC, hen⟩ := enI_energy_gen hGRH (η := 1/1000) (by norm_num) (by norm_num)
  obtain ⟨Cd, hCd1, hCd⟩ := divisorPower 1000 (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge Cd
  refine ⟨C + 256, by positivity, max N₁ 2, fun n hnN q hq hqB ξ hξ hξ1 => ?_⟩
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN
  have g1 : Cd ≤ (n:ℝ) := hN₁.trans (by exact_mod_cast hnN1)
  have hx2 : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  -- sizes
  have hQle : ((pA0 n : ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) := Nat.floor_le (hp _).le
  have hUle : ((pU n : ℕ):ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
  have hBle : ((pB2 n : ℕ):ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have h12 : 1 ≤ (n:ℝ)^(1/2:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h116 : 1 ≤ (n:ℝ)^(1/16:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqr : (q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := le_trans (by exact_mod_cast hqB) hBle
  have hqn : q ≤ n := by
    have h1 : (q:ℝ) ≤ (n:ℝ) := by
      calc
        (q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := hqr
        _ ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
        _ = (n:ℝ) := Real.rpow_one (n:ℝ)
    exact_mod_cast h1
  have hQn : (pA0 n)^2 ≤ n := by
    have h1 : ((pA0 n : ℕ):ℝ)^2 ≤ (n:ℝ) := by
      calc
        ((pA0 n : ℕ):ℝ)^2 ≤ ((n:ℝ)^(1/2:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQle 2
        _ = (n:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    exact_mod_cast h1
  -- divisor bound
  let τ := (n:ℝ)^(1/500:ℝ)
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hx1 (by norm_num)
  have hdiv (a : ℕ) (ha : a ≤ n) : (a.divisors.card:ℝ) ≤ τ := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h]; simp; linarith
    · have h1 := hCd a h
      have h2 : (a.divisors.card:ℝ)^1000 ≤ (n:ℝ)^2 := by
        calc
          _ ≤ Cd*a := h1
          _ ≤ (n:ℝ)*(n:ℝ) := mul_le_mul g1 (by exact_mod_cast ha) (Nat.cast_nonneg _) hx0.le
          _ = _ := by ring
      have h3 : τ^1000 = (n:ℝ)^2 := by
        dsimp only [τ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
        norm_num
      rw [← h3] at h2
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by linarith) (by norm_num)).mp h2
  have hτ4 : τ^4 = (n:ℝ)^(1/125:ℝ) := by
    dsimp only [τ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hτ2 : τ^2 = (n:ℝ)^(1/250:ℝ) := by
    dsimp only [τ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have he := hen n q (pU n) (pB2 n) (pA0 n) ξ τ hn2 (by omega) hqn hQn hξ hξ1 hτ1 hdiv
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the part of the mean square
  have t1 : C * τ^4 * (n:ℝ)^(1+8*(1/1000):ℝ) * ((((pA0 n : ℕ):ℝ) + q)*ξ) ≤
      C * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * ξ := by
    have e1 : τ^4 * (n:ℝ)^(1+8*(1/1000):ℝ) = (n:ℝ)^(127/125:ℝ) := by
      rw [hτ4, ← Real.rpow_add hx0]; norm_num
    have e2 : (n:ℝ)^(127/125:ℝ) * ((pA0 n : ℕ):ℝ) ≤ (n:ℝ)^(38/25:ℝ) := by
      calc
        _ ≤ (n:ℝ)^(127/125:ℝ) * (n:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_left hQle (hp _).le
        _ = (n:ℝ)^(127/125+1/2:ℝ) := by rw [← Real.rpow_add hx0]
        _ ≤ _ := hmono (by norm_num)
    have e3 : (n:ℝ)^(127/125:ℝ) * (q:ℝ) ≤ (n:ℝ)^(63/50:ℝ) * q :=
      mul_le_mul_of_nonneg_right (hmono (by norm_num)) hq0.le
    have e4 : C * τ^4 * (n:ℝ)^(1+8*(1/1000):ℝ) * ((((pA0 n : ℕ):ℝ) + q)*ξ) =
        C * ((τ^4 * (n:ℝ)^(1+8*(1/1000):ℝ)) * ((pA0 n : ℕ):ℝ) + (τ^4 * (n:ℝ)^(1+8*(1/1000):ℝ)) * q) * ξ := by ring
    rw [e4, e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add e2 e3) hC.le) hξ0.le
  -- the part of the small cofactors
  have t2 : 4*((((pA0 n : ℕ):ℝ)+1)*(τ*(((pU n : ℕ):ℝ)+1)^2))^2*q*ξ ≤
      256 * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * ξ := by
    have h2 : ((pA0 n : ℕ):ℝ)+1 ≤ 2*(n:ℝ)^(1/2:ℝ) := by linarith
    have h3 : ((pU n : ℕ):ℝ)+1 ≤ 2*(n:ℝ)^(1/16:ℝ) := by linarith
    have a1 : (2*(n:ℝ)^(1/2:ℝ))^2 = 4*(n:ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/2:ℝ)), ← Real.rpow_mul hx0.le]; norm_num
    have a2 : (2*(n:ℝ)^(1/16:ℝ))^4 = 16*(n:ℝ)^(1/4:ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/16:ℝ)), ← Real.rpow_mul hx0.le]; norm_num
    have a3 : (4*(n:ℝ)) * ((n:ℝ)^(1/250:ℝ) * (16*(n:ℝ)^(1/4:ℝ))) = 64*(n:ℝ)^(1+1/250+1/4:ℝ) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]; ring
    have h4 : ((((pA0 n : ℕ):ℝ)+1)*(τ*(((pU n : ℕ):ℝ)+1)^2))^2 ≤ 64*(n:ℝ)^(63/50:ℝ) := by
      calc
        _ = (((pA0 n : ℕ):ℝ)+1)^2 * (τ^2 * (((pU n : ℕ):ℝ)+1)^4) := by ring
        _ ≤ (2*(n:ℝ)^(1/2:ℝ))^2 * (τ^2 * (2*(n:ℝ)^(1/16:ℝ))^4) := by gcongr
        _ = 64*(n:ℝ)^(1+1/250+1/4:ℝ) := by rw [a1, a2, hτ2, a3]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono (by norm_num)) (by norm_num)
    have h5 := hp (38/25)
    have h6 : 64*(n:ℝ)^(63/50:ℝ)*q ≤ 64*((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) := by linarith
    calc
      _ = 4*(((((pA0 n : ℕ):ℝ)+1)*(τ*(((pU n : ℕ):ℝ)+1)^2))^2*q)*ξ := by ring
      _ ≤ 4*(64*((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q))*ξ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right h4 hq0.le).trans h6) (by norm_num)) hξ0.le
      _ = _ := by ring
  calc
    _ ≤ C * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * ξ + 256 * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * ξ :=
      (add_le_add t1 t2)
    _ = _ := by ring

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the inner sum over the divisor `a` at a fixed cofactor `k` and a fixed `d` -/
noncomputable def tyI_X (A1 A2 n k d : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Ioc A1 A2, if a*k ≤ n ∧ d ∣ a then ee (((a*k : ℕ) : ℝ)*t) else 0

/-- the exponential sum over the range of the main term at a fixed cofactor `k` -/
noncomputable def tyI_J (A1 A2 n k : ℕ) (b : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n, if A1*k < m ∧ m ≤ A2*k then ee ((m:ℝ)*b) else 0

/-- the bound for one pair `(k, d)`: at resonance and off resonance -/
noncomputable def tyI_bnd (p c k : ℕ) : ℝ :=
  if p ∣ k then 4 else (p:ℝ)/(((c*k) % p : ℕ) : ℝ) + (p:ℝ)/((p:ℝ) - (((c*k) % p : ℕ) : ℝ))

/-- the divisors above `U` against the divisors up to `U` -/
theorem tyI_mu_sum (U a : ℕ) (ha : 2 ≤ a) :
    ∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ) =
      -∑ d ∈ Finset.Icc 1 U, if d ∣ a then (((moebius : ℕ → ℤ) d : ℤ) : ℝ) else 0 := by
  have h1 : ∑ d ∈ a.divisors, (moebius : ℕ → ℤ) d = 0 := by
    have h := coe_mul_zeta_apply (f := (moebius : ArithmeticFunction ℤ)) (x := a)
    rw [moebius_mul_coe_zeta, one_apply_ne (show a ≠ 1 by omega)] at h
    exact h.symm
  have h0 : ∑ d ∈ a.divisors, (((moebius : ℕ → ℤ) d : ℤ) : ℝ) = 0 := by
    rw [← Int.cast_sum, h1, Int.cast_zero]
  have h3 := Finset.sum_filter_add_sum_filter_not a.divisors (fun d => U < d)
    (fun d => (((moebius : ℕ → ℤ) d : ℤ) : ℝ))
  have h4 : a.divisors.filter (fun d => ¬ U < d) = (Finset.Icc 1 U).filter (fun d => d ∣ a) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h5, _⟩, h7⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h5 (by omega), by omega⟩, h5⟩
    · rintro ⟨⟨_, h6⟩, h7⟩
      exact ⟨⟨h7, by omega⟩, by omega⟩
  have h5 : ∑ d ∈ Finset.Icc 1 U, (if d ∣ a then (((moebius : ℕ → ℤ) d : ℤ) : ℝ) else 0) =
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ a), (((moebius : ℕ → ℤ) d : ℤ) : ℝ) :=
    (Finset.sum_filter _ _).symm
  rw [h5, ← h4]
  rw [h0] at h3
  linarith

theorem tyI_mu_sumC (U a : ℕ) (ha : 2 ≤ a) :
    ((∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℝ) : ℂ) =
      -∑ d ∈ Finset.Icc 1 U, if d ∣ a then ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) else 0 := by
  rw [tyI_mu_sum U a ha, Complex.ofReal_neg, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∣ a
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd, Complex.ofReal_zero]

/-- the weight as a sum over factorisations `m = a*k` -/
theorem tyI_wT_eq (U A1 A2 n m : ℕ) (hA1 : 1 ≤ A1) (hm : m ≤ n) :
    wT U A1 A2 m = ∑ k ∈ Finset.Ioc U (n/A1), ∑ a ∈ Finset.Ioc A1 A2,
      if a*k = m then (∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ)) *
        (vonMangoldt : ℕ → ℝ) k else 0 := by
  rw [Finset.sum_comm]
  have hin : ∀ a ∈ Finset.Ioc A1 A2,
      (∑ k ∈ Finset.Ioc U (n/A1), if a*k = m then
        (∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ)) * (vonMangoldt : ℕ → ℝ) k else 0) =
      if a ∣ m ∧ U < m/a then
        (∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ)) * (vonMangoldt : ℕ → ℝ) (m/a)
      else 0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Ioc.mp ha
    have ha0 : 0 < a := by omega
    by_cases hc : a ∣ m ∧ U < m/a
    · rw [ite_eq_left hc]
      have hmem : m/a ∈ Finset.Ioc U (n/A1) := by
        refine Finset.mem_Ioc.mpr ⟨hc.2, ?_⟩
        exact (Nat.div_le_div_right hm).trans (Nat.div_le_div_left ha1.le (by omega))
      rw [Finset.sum_eq_single_of_mem (m/a) hmem]
      · rw [ite_eq_left (Nat.mul_div_cancel' hc.1)]
      · intro k _ hk
        apply ite_eq_right
        intro h
        apply hk
        rw [← h, Nat.mul_div_cancel_left k ha0]
    · rw [ite_eq_right hc]
      apply Finset.sum_eq_zero
      intro k hk
      apply ite_eq_right
      intro h
      apply hc
      refine ⟨Dvd.intro k h, ?_⟩
      rw [← h, Nat.mul_div_cancel_left k ha0]
      exact (Finset.mem_Ioc.mp hk).1
  rw [Finset.sum_congr rfl hin, ← Finset.sum_filter]
  unfold wT
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4, h5⟩
    exact ⟨⟨h3, h4⟩, h1, h5⟩
  · rintro ⟨⟨h3, h4⟩, h1, h5⟩
    refine ⟨⟨h1, ?_⟩, h3, h4, h5⟩
    intro h0
    rw [h0, Nat.zero_div] at h5
    omega

/-- the sum `ST` as a sum over the cofactor `k` and the divisor `a` -/
theorem tyI_ST_eq1 (U A1 A2 n : ℕ) (hA1 : 1 ≤ A1) (t : ℝ) :
    ST U A1 A2 n t = ∑ k ∈ Finset.Ioc U (n/A1), ∑ a ∈ Finset.Ioc A1 A2,
      if a*k ≤ n then ((∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℝ) : ℂ) *
        ((vonMangoldt k : ℝ) : ℂ) * ee (((a*k : ℕ) : ℝ)*t) else 0 := by
  unfold HalfW.ST
  have h1 : ∀ m ∈ Finset.range (n+1), ((wT U A1 A2 m : ℝ) : ℂ) * ee ((m:ℝ)*t) =
      ∑ k ∈ Finset.Ioc U (n/A1), ∑ a ∈ Finset.Ioc A1 A2,
        if a*k = m then ((∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℝ) : ℂ) *
          ((vonMangoldt k : ℝ) : ℂ) * ee ((m:ℝ)*t) else 0 := by
    intro m hm
    rw [tyI_wT_eq U A1 A2 n m hA1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Complex.ofReal_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a*k = m
    · rw [ite_eq_left h, ite_eq_left h, Complex.ofReal_mul]
    · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  by_cases h : a*k ≤ n
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  · rw [ite_eq_right h, ite_eq_right (fun hmem => h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)))]

/-- the sum `ST` as a sum over the cofactor `k` and the small divisor `d` -/
theorem tyI_ST_eq (U A1 A2 n : ℕ) (hA1 : 1 ≤ A1) (t : ℝ) :
    ST U A1 A2 n t = -∑ k ∈ Finset.Ioc U (n/A1), ∑ d ∈ Finset.Icc 1 U,
      ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) * tyI_X A1 A2 n k d t := by
  unfold tyI_X
  rw [tyI_ST_eq1 U A1 A2 n hA1 t, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h2 : ∀ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
      (∑ a ∈ Finset.Ioc A1 A2, if a*k ≤ n ∧ d ∣ a then ee (((a*k : ℕ) : ℝ)*t) else 0) =
      ∑ a ∈ Finset.Ioc A1 A2, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
        (if a*k ≤ n ∧ d ∣ a then ee (((a*k : ℕ) : ℝ)*t) else 0) := fun d _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl h2, Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have ha2 : 2 ≤ a := by
    have := (Finset.mem_Ioc.mp ha).1
    omega
  by_cases h : a*k ≤ n
  · rw [ite_eq_left h, tyI_mu_sumC U a ha2, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ a
    · rw [ite_eq_left hd, ite_eq_left (And.intro h hd)]
      ring
    · rw [ite_eq_right hd, ite_eq_right (fun hc => hd hc.2)]
      ring
  · rw [ite_eq_right h]
    symm
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro d _
    rw [ite_eq_right (fun hc => h hc.1), mul_zero]

/-- the main term as a sum over the cofactor `k` and the small divisor `d` -/
theorem tyI_NN_eq (U A1 A2 n q : ℕ) (b : ℝ) :
    NN U A1 A2 n q b = -∑ k ∈ Finset.Ioc U (n/A1), ∑ d ∈ Finset.Icc 1 U,
      ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
        (if q ∣ d*k then tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ)) else 0) := by
  unfold NN rho tyI_J
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      (((∑ k ∈ Finset.Ioc U (n/A1), if A1*k < m ∧ m ≤ A2*k then vonMangoldt k / k * Ecoef U q k else 0 : ℝ) : ℝ) : ℂ) *
        ee ((m:ℝ)*b) =
      ∑ k ∈ Finset.Ioc U (n/A1), ((vonMangoldt k / k * Ecoef U q k : ℝ) : ℂ) *
        (if A1*k < m ∧ m ≤ A2*k then ee ((m:ℝ)*b) else 0) := by
    intro m _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hc : A1*k < m ∧ m ≤ A2*k
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  generalize (∑ m ∈ Finset.Icc 1 n, if A1*k < m ∧ m ≤ A2*k then ee ((m:ℝ)*b) else 0) = J
  unfold Ecoef
  have h2 : ∀ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
      (if q ∣ d*k then J / ((d:ℂ)*(k:ℂ)) else 0) =
      if q ∣ d*k then ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
        (J / ((d:ℂ)*(k:ℂ))) else 0 := by
    intro d _
    by_cases hc : q ∣ d*k
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum,
    mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  ring

/-- multiples of `d` in an interval -/
theorem tyI_mult (A1 A2 n d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (G : ℕ → ℂ) :
    (∑ a ∈ Finset.Ioc A1 A2, if a*k ≤ n ∧ d ∣ a then G a else 0) =
      ∑ f ∈ Finset.Ioc (A1/d) (min A2 (n/k) / d), G (d*f) := by
  have hd0 : 0 < d := hd
  have hk0 : 0 < k := hk
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun a => a/d) (fun f => d*f)
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ha
    obtain ⟨h4, h5⟩ := Finset.mem_Ioc.mp h1
    show a/d ∈ Finset.Ioc (A1/d) (min A2 (n/k) / d)
    obtain ⟨e, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left e hd0]
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul hd0).mpr
      rw [Nat.mul_comm]
      exact h4
    · apply (Nat.le_div_iff_mul_le hd0).mpr
      rw [Nat.mul_comm]
      exact le_min h5 ((Nat.le_div_iff_mul_le hk0).mpr h2)
  · intro f hf
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hf
    have h3 : A1 < f*d := (Nat.div_lt_iff_lt_mul hd0).mp h1
    have h4 : f*d ≤ min A2 (n/k) := (Nat.le_div_iff_mul_le hd0).mp h2
    have h5 : f*d ≤ A2 := h4.trans (min_le_left _ _)
    have h6 : f*d*k ≤ n := (Nat.le_div_iff_mul_le hk0).mp (h4.trans (min_le_right _ _))
    show d*f ∈ (Finset.Ioc A1 A2).filter (fun a => a*k ≤ n ∧ d ∣ a)
    rw [Nat.mul_comm d f]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h3, h5⟩, h6, Nat.dvd_mul_left d f⟩
  · intro a ha
    show d*(a/d) = a
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.2
  · intro f _
    show d*f/d = f
    exact Nat.mul_div_cancel_left f hd0
  · intro a ha
    show G a = G (d*(a/d))
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.2]

theorem tyI_Xf (A1 A2 n k d : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (t : ℝ) :
    tyI_X A1 A2 n k d t = ∑ f ∈ Finset.Ioc (A1/d) (min A2 (n/k) / d), ee (((d*f*k : ℕ) : ℝ)*t) := by
  unfold tyI_X
  exact tyI_mult A1 A2 n d k hd hk (fun a => ee (((a*k : ℕ) : ℝ)*t))

theorem tyI_ee_shift (m : ℕ) (x : ℝ) (j : ℤ) : ee ((m:ℝ)*(x + j)) = ee ((m:ℝ)*x) := by
  have h := ee_int ((m:ℤ)*j)
  rw [Int.cast_mul, Int.cast_natCast] at h
  rw [mul_add, ee_add, h, mul_one]

/-- a geometric sum is bounded by the reciprocal of the distance of the step to the integers -/
theorem tyI_geom (θ δ : ℝ) (hδ : 0 < δ) (hθ : ∀ j : ℤ, δ ≤ |θ - j|) (F1 F2 : ℕ) :
    ‖∑ f ∈ Finset.Ioc F1 F2, ee ((f:ℝ)*θ)‖ ≤ 1/(2*δ) := by
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = θ - round θ := ⟨_, rfl⟩
  have h1 : |θ'| ≤ 1/2 := by
    rw [hθ']
    exact abs_sub_round θ
  have h2 : δ ≤ |θ'| := by
    rw [hθ']
    exact hθ (round θ)
  have h3 : θ' ≠ 0 := by
    intro h
    rw [h, abs_zero] at h2
    linarith
  have h4 : ∀ f : ℕ, ee ((f:ℝ)*θ) = ee ((f:ℝ)*θ') := by
    intro f
    have e : (f:ℝ)*θ = (f:ℝ)*(θ' + ((round θ : ℤ) : ℝ)) := by
      rw [hθ']
      ring
    rw [e, tyI_ee_shift]
  have h5 : ∑ f ∈ Finset.Ioc F1 F2, ee ((f:ℝ)*θ) = ee ((F1:ℝ)*θ') * geo (F2 - F1) θ' := by
    unfold geo
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun f => f - F1) (fun m => F1 + m)
    · intro f hf
      have := Finset.mem_Ioc.mp hf
      show f - F1 ∈ Finset.Icc 1 (F2 - F1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have := Finset.mem_Icc.mp hm
      show F1 + m ∈ Finset.Ioc F1 F2
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro f hf
      have := Finset.mem_Ioc.mp hf
      show F1 + (f - F1) = f
      omega
    · intro m _
      show F1 + m - F1 = m
      omega
    · intro f hf
      have hf1 := (Finset.mem_Ioc.mp hf).1
      show ee ((f:ℝ)*θ) = ee ((F1:ℝ)*θ') * ee (((f - F1 : ℕ):ℝ)*θ')
      rw [h4, ← ee_add, Nat.cast_sub hf1.le]
      congr 1
      ring
  rw [h5, norm_mul, ee_norm, one_mul]
  apply (geo_decay _ h3 h1).trans
  apply one_div_le_one_div_of_le (mul_pos two_pos hδ)
  linarith

/-- off resonance: the inner sum is bounded -/
theorem tyI_offres (p c k : ℕ) (hp : 1 ≤ p) (hc : c.Coprime p) (hk : ¬ p ∣ k) (θ β : ℝ)
    (hβ : |β| ≤ 1/(2*(p:ℝ))) (hθ : θ = ((c*k : ℕ) : ℝ)/p + β) (F1 F2 : ℕ) :
    ‖∑ f ∈ Finset.Ioc F1 F2, ee ((f:ℝ)*θ)‖ ≤ tyI_bnd p c k := by
  unfold tyI_bnd
  rw [ite_eq_right hk]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (c*k) % p := ⟨_, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, j0 = (c*k) / p := ⟨_, rfl⟩
  rw [← hr]
  have hdm : p * j0 + r = c*k := by
    rw [hr, hj0]
    exact Nat.div_add_mod _ _
  have hrlt : r < p := by
    rw [hr]
    exact Nat.mod_lt _ hp
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      apply hk
      have h1 : p ∣ c*k := by
        rw [← hdm, h, Nat.add_zero]
        exact Nat.dvd_mul_right p j0
      exact (Nat.Coprime.symm hc).dvd_of_dvd_mul_left h1
    · exact h
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr0
  have hrp : (r:ℝ) + 1 ≤ p := by exact_mod_cast hrlt
  have hck : ((c*k : ℕ) : ℝ) = (p:ℝ) * j0 + r := by exact_mod_cast hdm.symm
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r:ℝ)/p := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/(2*(p:ℝ)) := ⟨_, rfl⟩
  have hxp : x * p = r := by
    rw [hx]
    exact div_mul_cancel₀ _ hp0.ne'
  have hεp : 2 * ε * p = 1 := by
    rw [hε]
    have h2p : (2*(p:ℝ)) ≠ 0 := (mul_pos two_pos hp0).ne'
    calc 2 * (1/(2*(p:ℝ))) * p = (2*(p:ℝ)) / (2*(p:ℝ)) := by ring
      _ = 1 := div_self h2p
  have hx1 : 2*ε ≤ x := by
    apply le_of_mul_le_mul_right _ hp0
    rw [hεp, hxp]
    exact hr1
  have hx2 : x ≤ 1 - 2*ε := by
    apply le_of_mul_le_mul_right _ hp0
    rw [sub_mul, one_mul, hεp, hxp]
    linarith
  have hθ2 : θ = (j0:ℝ) + x + β := by
    rw [hθ, hck, hx, add_div, mul_div_cancel_left₀ _ hp0.ne']
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = x*(1-x)/2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact one_div_pos.mpr (mul_pos two_pos hp0)
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos (mul_pos hx0 h1x) two_pos
  have hδ1 : δ ≤ x/2 := by
    rw [hδ]
    nlinarith [sq_nonneg x]
  have hδ2 : δ ≤ (1-x)/2 := by
    rw [hδ]
    nlinarith [sq_nonneg (1-x)]
  have hβ1 := (abs_le.mp hβ).1
  have hβ2 := (abs_le.mp hβ).2
  rw [← hε] at hβ1 hβ2
  have hall : ∀ j : ℤ, δ ≤ |θ - j| := by
    intro j
    rcases le_or_gt j (j0:ℤ) with hj | hj
    · have h1 : (j:ℝ) ≤ (j0:ℝ) := by exact_mod_cast hj
      have h2 : δ ≤ θ - j := by
        rw [hθ2]
        linarith
      exact h2.trans (le_abs_self _)
    · have h1' : (j0:ℤ) + 1 ≤ j := Int.add_one_le_iff.mpr hj
      have h1 : (j0:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast h1'
      have h2 : δ ≤ -(θ - j) := by
        rw [hθ2]
        linarith
      exact h2.trans (neg_le_abs _)
  apply (tyI_geom θ δ hδ0 hall F1 F2).trans
  have e1 : (p:ℝ)/r = 1/x := by rw [hx, one_div_div]
  have e2 : (p:ℝ)/((p:ℝ) - r) = 1/(1-x) := by
    have e3 : 1 - x = ((p:ℝ) - r)/p := by rw [hx, sub_div, div_self hp0.ne']
    rw [e3, one_div_div]
  have e4 : 2*(x*(1-x)/2) = x*(1-x) := by ring
  rw [e1, e2, hδ, e4, div_add_div _ _ hx0.ne' h1x.ne']
  apply le_of_eq
  congr 1
  ring

/-- blocks of length `g` -/
theorem tyI_block_aux (g : ℕ) (b : ℝ) (F1 N : ℕ) :
    ∑ m ∈ Finset.Ico (g*(F1+1)) (g*(F1+N+1)), ee ((m:ℝ)*b) =
      (∑ f ∈ Finset.Ioc F1 (F1+N), ee (((g*f : ℕ):ℝ)*b)) * ∑ j ∈ Finset.range g, ee ((j:ℝ)*b) := by
  induction N with
  | zero =>
    show ∑ m ∈ Finset.Ico (g*(F1+1)) (g*(F1+1)), ee ((m:ℝ)*b) =
      (∑ f ∈ Finset.Ioc F1 F1, ee (((g*f : ℕ):ℝ)*b)) * ∑ j ∈ Finset.range g, ee ((j:ℝ)*b)
    rw [Finset.Ico_self, Finset.Ioc_self, Finset.sum_empty, Finset.sum_empty, zero_mul]
  | succ N ih =>
    have h1 : g*(F1+1) ≤ g*(F1+N+1) := Nat.mul_le_mul_left g (by omega)
    have h2 : g*(F1+N+1) ≤ g*(F1+N+1+1) := Nat.mul_le_mul_left g (by omega)
    have h3 : g*(F1+N+1+1) - g*(F1+N+1) = g := by
      rw [Nat.mul_add_one g (F1+N+1), Nat.add_sub_cancel_left]
    show ∑ m ∈ Finset.Ico (g*(F1+1)) (g*(F1+N+1+1)), ee ((m:ℝ)*b) =
      (∑ f ∈ Finset.Ioc F1 (F1+N+1), ee (((g*f : ℕ):ℝ)*b)) * ∑ j ∈ Finset.range g, ee ((j:ℝ)*b)
    rw [← Finset.sum_Ico_consecutive _ h1 h2, ih, Finset.sum_Ioc_succ_top (by omega : F1 ≤ F1 + N), add_mul]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, h3, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ee_add]
    congr 1
    push_cast
    ring

theorem tyI_block (g : ℕ) (b : ℝ) (F1 F2 : ℕ) :
    ∑ m ∈ Finset.Ico (g*(F1+1)) (g*(F2+1)), ee ((m:ℝ)*b) =
      (∑ f ∈ Finset.Ioc F1 F2, ee (((g*f : ℕ):ℝ)*b)) * ∑ j ∈ Finset.range g, ee ((j:ℝ)*b) := by
  rcases le_or_gt F2 F1 with hF | hF
  · rw [Finset.Ioc_eq_empty_of_le hF, Finset.sum_empty, zero_mul,
      Finset.Ico_eq_empty_of_le (Nat.mul_le_mul_left g (Nat.add_le_add_right hF 1)), Finset.sum_empty]
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hF.le
    exact tyI_block_aux g b F1 N

theorem tyI_ee_sub_one (x : ℝ) : ‖ee x - 1‖ ≤ 2*Real.pi*|x| := by
  unfold ee
  rw [mul_comm ((2*Real.pi*x : ℝ) : ℂ) I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*x)).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]

theorem tyI_gauss (g : ℕ) : ∑ j ∈ Finset.range g, (j:ℝ) ≤ (g:ℝ)^2/2 := by
  induction g with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ g ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

/-- the average of the phases over a block is close to one -/
theorem tyI_avg (g : ℕ) (b : ℝ) :
    ‖(g:ℂ) - ∑ j ∈ Finset.range g, ee ((j:ℝ)*b)‖ ≤ Real.pi*|b| * (g:ℝ)^2 := by
  have h1 : (g:ℂ) - ∑ j ∈ Finset.range g, ee ((j:ℝ)*b) = ∑ j ∈ Finset.range g, (1 - ee ((j:ℝ)*b)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [h1]
  apply (norm_sum_le _ _).trans
  have h2 : ∀ j ∈ Finset.range g, ‖1 - ee ((j:ℝ)*b)‖ ≤ 2*Real.pi*|b| * (j:ℝ) := by
    intro j _
    rw [norm_sub_rev]
    apply (tyI_ee_sub_one _).trans
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
    apply le_of_eq
    ring
  apply (Finset.sum_le_sum h2).trans
  rw [← Finset.mul_sum]
  have h3 := tyI_gauss g
  have h4 : 0 ≤ 2*Real.pi*|b| := by positivity
  calc 2*Real.pi*|b| * ∑ j ∈ Finset.range g, (j:ℝ) ≤ 2*Real.pi*|b| * ((g:ℝ)^2/2) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = Real.pi*|b| * (g:ℝ)^2 := by ring

/-- two sums of unimodular terms differ by at most the size of the symmetric difference -/
theorem tyI_sum_diff (S T : Finset ℕ) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) :
    ‖∑ m ∈ S, F m - ∑ m ∈ T, F m‖ ≤ ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by
  have hc : ∀ X : Finset ℕ, ‖∑ m ∈ X, F m‖ ≤ (X.card : ℝ) := by
    intro X
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun m _ => hF m)).trans
    apply le_of_eq
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  exact (norm_sub_le _ _).trans (add_le_add (hc _) (hc _))

/-- at resonance: the inner sum against the main term -/
theorem tyI_res (A1 A2 n d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (b : ℝ) (hb : ((d*k : ℕ):ℝ)*|b| ≤ 1/2) :
    ‖(∑ f ∈ Finset.Ioc (A1/d) (min A2 (n/k) / d), ee (((d*k*f : ℕ):ℝ)*b)) -
      tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ))‖ ≤ 4 := by
  have hd0 : 0 < d := hd
  have hk0 : 0 < k := hk
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = d*k := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = min A2 (n/k) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℕ, F1 = A1/d := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℕ, F2 = M/d := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by
    rw [hg]
    exact Nat.mul_pos hd0 hk0
  have hgr : (1:ℝ) ≤ g := by exact_mod_cast hg1
  have hg0 : (0:ℝ) < g := by linarith
  have hgc : ((d:ℂ)*(k:ℂ)) = (g:ℂ) := by rw [hg, Nat.cast_mul]
  have hgne : (g:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hM, ← hF2, ← hF1, hgc, ← hg]
  rw [← hg] at hb
  -- the positions of the blocks
  have hN1 : g*F1 ≤ A1*k := by
    calc g*F1 = (d*(A1/d))*k := by rw [hg, hF1]; ring
      _ ≤ A1*k := Nat.mul_le_mul_right k (Nat.mul_div_le A1 d)
  have hN2 : A1*k < g*F1 + g := by
    calc A1*k < (d*(A1/d+1))*k := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ A1 hd0) hk0
      _ = g*F1 + g := by rw [hg, hF1]; ring
  have hMA : M*k ≤ A2*k := by
    apply Nat.mul_le_mul_right k
    rw [hM]
    exact min_le_left _ _
  have hMn : M*k ≤ n := by
    have h1 : M ≤ n/k := by
      rw [hM]
      exact min_le_right _ _
    calc M*k ≤ (n/k)*k := Nat.mul_le_mul_right k h1
      _ ≤ n := Nat.div_mul_le_self n k
  have hN3 : g*F2 ≤ M*k := by
    calc g*F2 = (d*(M/d))*k := by rw [hg, hF2]; ring
      _ ≤ M*k := Nat.mul_le_mul_right k (Nat.mul_div_le M d)
  have hN4 : (M+1)*k ≤ g*F2 + g := by
    calc (M+1)*k ≤ (d*(M/d+1))*k := Nat.mul_le_mul_right k (Nat.lt_mul_div_succ M hd0)
      _ = g*F2 + g := by rw [hg, hF2]; ring
  have hN5 : ∀ m : ℕ, m ≤ A2*k → m ≤ n → m < (M+1)*k := by
    intro m hm1 hm2
    rcases min_choice A2 (n/k) with h | h
    · have hM' : M = A2 := by rw [hM, h]
      rw [hM']
      calc m ≤ A2*k := hm1
        _ < (A2+1)*k := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one A2) hk0
    · have hM' : M = n/k := by rw [hM, h]
      rw [hM']
      calc m ≤ n := hm2
        _ < k*(n/k+1) := Nat.lt_mul_div_succ n hk0
        _ = (n/k+1)*k := Nat.mul_comm _ _
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = ∑ f ∈ Finset.Ioc F1 F2, ee (((g*f : ℕ):ℝ)*b) := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ Sg : ℂ, Sg = ∑ j ∈ Finset.range g, ee ((j:ℝ)*b) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.Icc 1 n).filter (fun m => A1*k < m ∧ m ≤ A2*k) := ⟨_, rfl⟩
  have hTm : ∀ m, m ∈ T ↔ (1 ≤ m ∧ m ≤ n) ∧ A1*k < m ∧ m ≤ A2*k := by
    intro m
    rw [hT, Finset.mem_filter, Finset.mem_Icc]
  have hJ : tyI_J A1 A2 n k b = ∑ m ∈ T, ee ((m:ℝ)*b) := by
    unfold tyI_J
    rw [hT, Finset.sum_filter]
  have hblock : ∑ m ∈ Finset.Ico (g*F1+g) (g*F2+g), ee ((m:ℝ)*b) = V * Sg := by
    rw [hV, hSg, ← Nat.mul_add_one, ← Nat.mul_add_one]
    exact tyI_block g b F1 F2
  rw [← hV, hJ]
  have halg : V - (∑ m ∈ T, ee ((m:ℝ)*b)) / (g:ℂ) =
      (V * ((g:ℂ) - Sg) + (∑ m ∈ Finset.Ico (g*F1+g) (g*F2+g), ee ((m:ℝ)*b) - ∑ m ∈ T, ee ((m:ℝ)*b))) /
        (g:ℂ) := by
    rw [hblock, eq_div_iff hgne, sub_mul, div_mul_cancel₀ _ hgne]
    ring
  rw [halg, norm_div, Complex.norm_natCast, div_le_iff₀ hg0]
  -- the smoothing term
  have hA : ‖V * ((g:ℂ) - Sg)‖ ≤ 2*(g:ℝ) := by
    rw [norm_mul]
    have h1 : ‖(g:ℂ) - Sg‖ ≤ Real.pi*|b| * (g:ℝ)^2 := by
      rw [hSg]
      exact tyI_avg g b
    have h2 : ‖V‖ * (2*((g:ℝ)*|b|)) ≤ 1 := by
      rcases eq_or_ne b 0 with hb0 | hb0
      · have hz : (g:ℝ)*|b| = 0 := by rw [hb0, abs_zero, mul_zero]
        rw [hz, mul_zero, mul_zero]
        exact zero_le_one
      · have hδ : 0 < (g:ℝ)*|b| := mul_pos hg0 (abs_pos.mpr hb0)
        have habs : |(g:ℝ)*b| = (g:ℝ)*|b| := by rw [abs_mul, abs_of_pos hg0]
        have hall : ∀ j : ℤ, (g:ℝ)*|b| ≤ |(g:ℝ)*b - j| := by
          intro j
          rcases eq_or_ne j 0 with hj | hj
          · rw [hj, Int.cast_zero, sub_zero, habs]
          · have h3 : (1:ℝ) ≤ |(j:ℝ)| := by
              have h3' : (1:ℤ) ≤ |j| := Int.one_le_abs hj
              exact_mod_cast h3'
            have h4 : |(j:ℝ)| - |(g:ℝ)*b| ≤ |(g:ℝ)*b - j| := by
              rw [abs_sub_comm]
              exact abs_sub_abs_le_abs_sub _ _
            rw [habs] at h4
            linarith
        have h5 := tyI_geom ((g:ℝ)*b) ((g:ℝ)*|b|) hδ hall F1 F2
        have h6 : V = ∑ f ∈ Finset.Ioc F1 F2, ee ((f:ℝ)*((g:ℝ)*b)) := by
          rw [hV]
          apply Finset.sum_congr rfl
          intro f _
          congr 1
          push_cast
          ring
        rw [← h6] at h5
        exact (le_div_iff₀ (mul_pos two_pos hδ)).mp h5
    have h7 : Real.pi*(g:ℝ) ≤ 4*(g:ℝ) := mul_le_mul_of_nonneg_right Real.pi_le_four hg0.le
    have h8 : (0:ℝ) ≤ Real.pi*(g:ℝ)/2 := by positivity
    calc ‖V‖ * ‖(g:ℂ) - Sg‖ ≤ ‖V‖ * (Real.pi*|b| * (g:ℝ)^2) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖V‖ * (2*((g:ℝ)*|b|))) * (Real.pi*(g:ℝ)/2) := by ring
      _ ≤ 1 * (Real.pi*(g:ℝ)/2) := mul_le_mul_of_nonneg_right h2 h8
      _ ≤ 2*(g:ℝ) := by linarith
  -- the two ends
  have hB : ‖∑ m ∈ Finset.Ico (g*F1+g) (g*F2+g), ee ((m:ℝ)*b) - ∑ m ∈ T, ee ((m:ℝ)*b)‖ ≤ 2*(g:ℝ) := by
    apply (tyI_sum_diff _ _ (fun m => ee ((m:ℝ)*b)) (fun m => (ee_norm _).le)).trans
    have hS : Finset.Ico (g*F1+g) (g*F2+g) \ T ⊆ Finset.Ico (g*F2) (g*F2+g) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hm3, hm4⟩ := Finset.mem_Ico.mp hm1
      refine Finset.mem_Ico.mpr ⟨?_, hm4⟩
      by_contra hlt
      apply hm2
      rw [hTm]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have hS' : T \ Finset.Ico (g*F1+g) (g*F2+g) ⊆ Finset.Ico (A1*k) (A1*k+g) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨⟨hm3, hm4⟩, hm5, hm6⟩ := (hTm m).mp hm1
      have hm7 := hN5 m hm6 hm4
      refine Finset.mem_Ico.mpr ⟨hm5.le, ?_⟩
      by_contra hlt
      apply hm2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hc1 : (Finset.Ico (g*F1+g) (g*F2+g) \ T).card ≤ g := by
      apply (Finset.card_le_card hS).trans
      rw [Nat.card_Ico]
      omega
    have hc2 : (T \ Finset.Ico (g*F1+g) (g*F2+g)).card ≤ g := by
      apply (Finset.card_le_card hS').trans
      rw [Nat.card_Ico]
      omega
    have hc1' : ((Finset.Ico (g*F1+g) (g*F2+g) \ T).card : ℝ) ≤ g := by exact_mod_cast hc1
    have hc2' : ((T \ Finset.Ico (g*F1+g) (g*F2+g)).card : ℝ) ≤ g := by exact_mod_cast hc2
    linarith
  calc _ ≤ ‖V * ((g:ℂ) - Sg)‖ +
        ‖∑ m ∈ Finset.Ico (g*F1+g) (g*F2+g), ee ((m:ℝ)*b) - ∑ m ∈ T, ee ((m:ℝ)*b)‖ := norm_add_le _ _
    _ ≤ 2*(g:ℝ) + 2*(g:ℝ) := add_le_add hA hB
    _ = 4*(g:ℝ) := by ring

/-- a function of the residue summed over full periods -/
theorem tyI_periodic_sum (Φ : ℕ → ℝ) (p M : ℕ) :
    ∑ k ∈ Finset.range (p*M), Φ (k % p) = M * ∑ s ∈ Finset.range p, Φ s := by
  induction M with
  | zero => rw [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
  | succ M ih =>
    have h : ∀ x ∈ Finset.range p, Φ ((p*M + x) % p) = Φ x := by
      intro x hx
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    rw [Nat.mul_add_one, Finset.sum_range_add, ih, Finset.sum_congr rfl h]
    push_cast
    ring

/-- a sum over the image of an injective self-map of `[1, p)` -/
theorem tyI_inj_sum (p : ℕ) (σ : ℕ → ℕ) (hmaps : ∀ s ∈ Finset.Ico 1 p, σ s ∈ Finset.Ico 1 p)
    (hinj : ∀ s ∈ Finset.Ico 1 p, ∀ s' ∈ Finset.Ico 1 p, σ s = σ s' → s = s') (G : ℕ → ℝ)
    (hG : ∀ r, 0 ≤ G r) :
    ∑ s ∈ Finset.Ico 1 p, G (σ s) ≤ ∑ r ∈ Finset.Ico 1 p, G r := by
  have h1 : ∑ r ∈ (Finset.Ico 1 p).image σ, G r = ∑ s ∈ Finset.Ico 1 p, G (σ s) :=
    Finset.sum_image (fun a ha c hc hac => hinj a (Finset.mem_coe.mp ha) c (Finset.mem_coe.mp hc) hac)
  rw [← h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    exact hmaps s hs
  · intro r _ _
    exact hG r

/-- the sum of the bounds over the cofactor `k` -/
theorem tyI_block_bound (p c U K : ℕ) (hp : 1 ≤ p) (hc : c.Coprime p) :
    ∑ k ∈ Finset.Ioc U K, tyI_bnd p c k ≤ 6*((K:ℝ) + p)*(1 + Real.log p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hppos : 0 < p := hp
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ s, Φ s = if s = 0 then (4:ℝ) else
      (p:ℝ)/(((c*s) % p : ℕ) : ℝ) + (p:ℝ)/((p:ℝ) - (((c*s) % p : ℕ) : ℝ)) :=
    ⟨fun s => if s = 0 then (4:ℝ) else
      (p:ℝ)/(((c*s) % p : ℕ) : ℝ) + (p:ℝ)/((p:ℝ) - (((c*s) % p : ℕ) : ℝ)), fun s => rfl⟩
  have hΦ0 : ∀ s, 0 ≤ Φ s := by
    intro s
    rw [hΦ]
    by_cases h0 : s = 0
    · rw [ite_eq_left h0]
      norm_num
    · rw [ite_eq_right h0]
      have h1 : (((c*s) % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt (c*s) hppos
      have h2 : (0:ℝ) ≤ (((c*s) % p : ℕ) : ℝ) := Nat.cast_nonneg _
      exact add_nonneg (div_nonneg hp0.le h2) (div_nonneg hp0.le (by linarith))
  have hterm : ∀ k ∈ Finset.Ioc U K, tyI_bnd p c k = Φ (k % p) := by
    intro k _
    unfold tyI_bnd
    rw [hΦ]
    have hmod : (c*(k % p)) % p = (c*k) % p := Nat.ModEq.mul_left c (Nat.mod_modEq k p)
    by_cases hd : p ∣ k
    · rw [ite_eq_left hd, ite_eq_left (Nat.mod_eq_zero_of_dvd hd)]
    · rw [ite_eq_right hd, ite_eq_right (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)), hmod]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.Ioc U K ⊆ Finset.range (p*(K/p+1)) := by
    intro k hk
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Ioc.mp hk).2 (Nat.lt_mul_div_succ K hppos))
  have hstep : ∑ k ∈ Finset.Ioc U K, Φ (k % p) ≤ ∑ k ∈ Finset.range (p*(K/p+1)), Φ (k % p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hΦ0 _)
  rw [tyI_periodic_sum Φ p (K/p+1)] at hstep
  -- the residues are permuted
  have hσ1 : ∀ s ∈ Finset.Ico 1 p, (c*s) % p ∈ Finset.Ico 1 p := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
    have hlt : (c*s) % p < p := Nat.mod_lt _ hppos
    have hne : (c*s) % p ≠ 0 := by
      intro h0
      have h1 : p ∣ c*s := Nat.dvd_of_mod_eq_zero h0
      have h2 : p ∣ s := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left h1
      have h3 := Nat.le_of_dvd (by omega) h2
      omega
    exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
  have hinj1 : ∀ s ∈ Finset.Ico 1 p, ∀ s' ∈ Finset.Ico 1 p, (c*s) % p = (c*s') % p → s = s' := by
    intro s hs s' hs' h
    have h1 : Nat.ModEq p s s' := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hc) h
    exact Nat.ModEq.eq_of_lt_of_lt h1 (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs').2
  have hσ2 : ∀ s ∈ Finset.Ico 1 p, p - (c*s) % p ∈ Finset.Ico 1 p := by
    intro s hs
    have := Finset.mem_Ico.mp (hσ1 s hs)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hinj2 : ∀ s ∈ Finset.Ico 1 p, ∀ s' ∈ Finset.Ico 1 p,
      p - (c*s) % p = p - (c*s') % p → s = s' := by
    intro s hs s' hs' h
    have h1 := Finset.mem_Ico.mp (hσ1 s hs)
    have h2 := Finset.mem_Ico.mp (hσ1 s' hs')
    exact hinj1 s hs s' hs' (by omega)
  have hG : ∀ r : ℕ, 0 ≤ (p:ℝ)/(r:ℝ) := fun r => div_nonneg hp0.le (Nat.cast_nonneg r)
  have hs1 : ∑ s ∈ Finset.Ico 1 p, (p:ℝ)/(((c*s) % p : ℕ) : ℝ) ≤ ∑ r ∈ Finset.Ico 1 p, (p:ℝ)/(r:ℝ) :=
    tyI_inj_sum p (fun s => (c*s) % p) hσ1 hinj1 (fun r => (p:ℝ)/(r:ℝ)) hG
  have hs2 : ∑ s ∈ Finset.Ico 1 p, (p:ℝ)/((p - (c*s) % p : ℕ) : ℝ) ≤ ∑ r ∈ Finset.Ico 1 p, (p:ℝ)/(r:ℝ) :=
    tyI_inj_sum p (fun s => p - (c*s) % p) hσ2 hinj2 (fun r => (p:ℝ)/(r:ℝ)) hG
  have hharm : ∑ r ∈ Finset.Ico 1 p, (p:ℝ)/(r:ℝ) ≤ p*(1 + Real.log p) := by
    have hI : Finset.Ico 1 p = Finset.Icc 1 (p-1) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have h2 := harm_Icc (p-1)
    have hcast : (((p-1 : ℕ) : ℝ)) + 1 = p := by
      rw [Nat.cast_sub hp, Nat.cast_one]
      ring
    rw [hcast] at h2
    have h3 : ∑ r ∈ Finset.Icc 1 (p-1), (p:ℝ)/(r:ℝ) = p * ∑ r ∈ Finset.Icc 1 (p-1), (r:ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [div_eq_mul_inv]
    rw [hI, h3]
    exact mul_le_mul_of_nonneg_left h2 hp0.le
  have hrange : ∑ s ∈ Finset.range p, Φ s ≤ 4 + 2*p*(1 + Real.log p) := by
    have h1 : ∀ s ∈ Finset.Ico 1 p,
        Φ s = (p:ℝ)/(((c*s) % p : ℕ) : ℝ) + (p:ℝ)/((p - (c*s) % p : ℕ) : ℝ) := by
      intro s hs
      have hs0 : ¬ s = 0 := by
        have := (Finset.mem_Ico.mp hs).1
        omega
      have hle : (c*s) % p ≤ p := (Nat.mod_lt (c*s) hppos).le
      rw [hΦ, ite_eq_right hs0, Nat.cast_sub hle]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hppos, hΦ 0, ite_eq_left rfl, Nat.zero_add,
      Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    linarith
  have hM : ((K/p+1 : ℕ) : ℝ) * p ≤ K + p := by
    have h : (K/p+1)*p ≤ K + p := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self K p) p
    exact_mod_cast h
  have hM2 : ((K/p+1 : ℕ) : ℝ) ≤ K + p := by
    have h : K/p + 1 ≤ K + p := by
      have := Nat.div_le_self K p
      omega
    exact_mod_cast h
  have hM0 : (0:ℝ) ≤ ((K/p+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ 1 + Real.log p := by linarith
  have hKp : 0 ≤ (K:ℝ) + p := by positivity
  calc ∑ k ∈ Finset.Ioc U K, Φ (k % p) ≤ ((K/p+1 : ℕ) : ℝ) * ∑ s ∈ Finset.range p, Φ s := hstep
    _ ≤ ((K/p+1 : ℕ) : ℝ) * (4 + 2*p*(1 + Real.log p)) := mul_le_mul_of_nonneg_left hrange hM0
    _ = 4*((K/p+1 : ℕ) : ℝ) + 2*(((K/p+1 : ℕ) : ℝ)*p*(1 + Real.log p)) := by ring
    _ ≤ 4*((K:ℝ)+p) + 2*(((K:ℝ)+p)*(1 + Real.log p)) := by
      have h2 := mul_le_mul_of_nonneg_right hM hL
      linarith
    _ ≤ 6*((K:ℝ)+p)*(1 + Real.log p) := by
      have h3 := mul_nonneg hKp hlog
      linarith

/-- the bound for one pair `(k, d)` -/
theorem tyI_pair (n A1 A2 q h d k g p d' : ℕ) (b : ℝ) (hh : h.Coprime q) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hg : 1 ≤ g) (hp : 1 ≤ p) (hqp : q = g*p) (hdd : d = g*d') (hcop : Nat.Coprime d' p)
    (hb : ((d*k : ℕ):ℝ)*|b| ≤ 1/(2*(q:ℝ))) :
    ‖tyI_X A1 A2 n k d ((h:ℝ)/q + b) -
      (if q ∣ d*k then tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ)) else 0)‖ ≤ tyI_bnd p (d'*h) k := by
  have hg0' : 0 < g := hg
  have hp0' : 0 < p := hp
  have hq1 : 1 ≤ q := by
    rw [hqp]
    exact Nat.mul_pos hg0' hp0'
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0:ℝ) < q := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hgr : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0:ℝ) < g := by linarith
  have hqc : (q:ℝ) = (g:ℝ)*p := by rw [hqp, Nat.cast_mul]
  have hcp : Nat.Coprime (d'*h) p :=
    Nat.Coprime.mul_left hcop (hh.coprime_dvd_right (Dvd.intro_left g hqp.symm))
  have hres : q ∣ d*k ↔ p ∣ k := by
    rw [hqp, hdd, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hg0']
    exact (Nat.Coprime.symm hcop).dvd_mul_left
  rw [tyI_Xf A1 A2 n k d hd hk]
  by_cases hpk : p ∣ k
  · have hqdk : q ∣ d*k := hres.mpr hpk
    unfold tyI_bnd
    rw [ite_eq_left hqdk, ite_eq_left hpk]
    obtain ⟨e, he⟩ := hqdk
    have hdk : (d:ℝ)*k = (q:ℝ)*e := by exact_mod_cast he
    have hterm : ∀ f ∈ Finset.Ioc (A1/d) (min A2 (n/k) / d),
        ee (((d*f*k : ℕ) : ℝ)*((h:ℝ)/q + b)) = ee (((d*k*f : ℕ):ℝ)*b) := by
      intro f _
      have e2 : (d:ℝ)*f*k*((h:ℝ)/q) = ((f*e*h : ℕ) : ℝ) := by
        have e3 : (d:ℝ)*f*k*((h:ℝ)/q) = ((d:ℝ)*k)*((f:ℝ)*h)/q := by ring
        rw [e3, hdk, mul_assoc, mul_div_cancel_left₀ _ hq0.ne']
        push_cast
        ring
      have e1 : ((d*f*k : ℕ) : ℝ)*((h:ℝ)/q + b) = ((f*e*h : ℕ) : ℝ) + ((d*k*f : ℕ):ℝ)*b := by
        rw [← e2]
        push_cast
        ring
      have e4 := ee_int ((f*e*h : ℕ) : ℤ)
      rw [Int.cast_natCast] at e4
      rw [e1, ee_add, e4, one_mul]
    rw [Finset.sum_congr rfl hterm]
    have hb' : ((d*k : ℕ):ℝ)*|b| ≤ 1/2 :=
      hb.trans (one_div_le_one_div_of_le two_pos (by linarith))
    exact tyI_res A1 A2 n d k hd hk b hb'
  · have hqdk : ¬ q ∣ d*k := fun h' => hpk (hres.mp h')
    rw [ite_eq_right hqdk, sub_zero]
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((d*k : ℕ):ℝ)*((h:ℝ)/q + b) := ⟨_, rfl⟩
    have hterm : ∀ f ∈ Finset.Ioc (A1/d) (min A2 (n/k) / d),
        ee (((d*f*k : ℕ) : ℝ)*((h:ℝ)/q + b)) = ee ((f:ℝ)*θ) := by
      intro f _
      rw [hθ]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm]
    refine tyI_offres p (d'*h) k hp hcp hpk θ (((d*k : ℕ):ℝ)*b) ?_ ?_ _ _
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d*k))]
      apply hb.trans
      apply one_div_le_one_div_of_le (mul_pos two_pos hp0)
      have hpq : (p:ℝ) ≤ q := by
        rw [hqc]
        exact le_mul_of_one_le_left hp0.le hgr
      linarith
    · rw [hθ, mul_add]
      congr 1
      have hdc : ((d*k : ℕ):ℝ) = (g:ℝ)*((d':ℝ)*k) := by
        rw [hdd, Nat.cast_mul, Nat.cast_mul]
        ring
      have e5 : (((d'*h)*k : ℕ) : ℝ) = (d':ℝ)*h*k := by rw [Nat.cast_mul, Nat.cast_mul]
      have e6 : (g:ℝ)*((d':ℝ)*k)*((h:ℝ)/((g:ℝ)*p)) = (g:ℝ)*((d':ℝ)*h*k)/((g:ℝ)*p) := by ring
      rw [hdc, hqc, e5, e6, mul_div_mul_left _ _ hg0.ne']

/-- INTERFACE (elementary evaluation): the sum over the divisor range `(A1, A2]` near `h/q` -/
theorem typeI_eval (n U A1 A2 q h : ℕ) (b : ℝ) (hn : 2 ≤ n) (hA1 : 1 ≤ A1) (hq : 1 ≤ q) (hh : h.Coprime q)
    (hb : (U:ℝ) * ((n/A1 : ℕ):ℝ) * |b| ≤ 1/(2*q)) :
    ‖ST U A1 A2 n ((h:ℝ)/q + b) - NN U A1 A2 n q b‖ ≤
      7 * U * (((n/A1 : ℕ):ℝ) + q) * Real.log n * (1 + Real.log q) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n/A1 := ⟨_, rfl⟩
  rw [tyI_ST_eq U A1 A2 n hA1, tyI_NN_eq U A1 A2 n q b, ← hK]
  rw [← hK] at hb
  have hKn : K ≤ n := by
    rw [hK]
    exact Nat.div_le_self n A1
  have hq0' : 0 < q := hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  -- one pair
  have hpair : ∀ k ∈ Finset.Ioc U K, ∀ d ∈ Finset.Icc 1 U,
      ‖tyI_X A1 A2 n k d ((h:ℝ)/q + b) -
        (if q ∣ d*k then tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ)) else 0)‖ ≤
      tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k := by
    intro k hk d hd
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    have hgpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_right d hq0'
    have hqp : q = Nat.gcd d q * (q / Nat.gcd d q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)).symm
    have hdd : d = Nat.gcd d q * (d / Nat.gcd d q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)).symm
    have hp : 1 ≤ q / Nat.gcd d q := Nat.div_pos (Nat.le_of_dvd hq0' (Nat.gcd_dvd_right d q)) hgpos
    have hcop : Nat.Coprime (d / Nat.gcd d q) (q / Nat.gcd d q) := Nat.coprime_div_gcd_div_gcd hgpos
    have hbk : ((d*k : ℕ):ℝ)*|b| ≤ 1/(2*(q:ℝ)) := by
      refine le_trans ?_ hb
      have h1 : ((d*k : ℕ):ℝ) ≤ (U:ℝ)*(K:ℝ) := by
        have h2 : d*k ≤ U*K := Nat.mul_le_mul hd2 hk2
        exact_mod_cast h2
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
    exact tyI_pair n A1 A2 q h d k (Nat.gcd d q) (q / Nat.gcd d q) (d / Nat.gcd d q) b hh hd1 (by omega)
      hgpos hp hqp hdd hcop hbk
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  -- one cofactor
  have hkb : ∀ k ∈ Finset.Ioc U K,
      ‖(∑ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
          (if q ∣ d*k then tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ)) else 0)) -
        ∑ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
          tyI_X A1 A2 n k d ((h:ℝ)/q + b)‖ ≤
      ∑ d ∈ Finset.Icc 1 U, Real.log n * tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [← mul_sub, norm_mul, norm_mul, norm_sub_rev]
    have h1 : ‖((vonMangoldt k : ℝ) : ℂ)‖ ≤ Real.log n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      apply vonMangoldt_le_log.trans
      apply Real.log_le_log
      · exact_mod_cast (by omega : 0 < k)
      · exact_mod_cast hk2.trans hKn
    have h2 : ‖((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast abs_moebius_le_one (n := d)
    have h3 := hpair k hk d hd
    calc _ ≤ Real.log n * 1 * tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hlogn) h3 (norm_nonneg _)
            (mul_nonneg hlogn zero_le_one)
      _ = _ := by ring
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hkb).trans
  rw [Finset.sum_comm]
  -- one small divisor
  have hdb : ∀ d ∈ Finset.Icc 1 U,
      ∑ k ∈ Finset.Ioc U K, Real.log n * tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k ≤
        Real.log n * (6*((K:ℝ)+q)*(1 + Real.log q)) := by
    intro d _
    have hgpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_right d hq0'
    have hp : 1 ≤ q / Nat.gcd d q := Nat.div_pos (Nat.le_of_dvd hq0' (Nat.gcd_dvd_right d q)) hgpos
    have hcop : Nat.Coprime (d / Nat.gcd d q) (q / Nat.gcd d q) := Nat.coprime_div_gcd_div_gcd hgpos
    have hhp : Nat.Coprime h (q / Nat.gcd d q) :=
      hh.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d q))
    have hc : Nat.Coprime (d / Nat.gcd d q * h) (q / Nat.gcd d q) := Nat.Coprime.mul_left hcop hhp
    have hple : q / Nat.gcd d q ≤ q := Nat.div_le_self q _
    have h1 := tyI_block_bound (q / Nat.gcd d q) (d / Nat.gcd d q * h) U K hp hc
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hlogn
    apply h1.trans
    have hpr : ((q / Nat.gcd d q : ℕ):ℝ) ≤ q := by exact_mod_cast hple
    have hp1 : (1:ℝ) ≤ ((q / Nat.gcd d q : ℕ):ℝ) := by exact_mod_cast hp
    have hlp : Real.log ((q / Nat.gcd d q : ℕ):ℝ) ≤ Real.log q := Real.log_le_log (by linarith) hpr
    have hlp0 : 0 ≤ Real.log ((q / Nat.gcd d q : ℕ):ℝ) := Real.log_nonneg hp1
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : ((K:ℝ) + ((q / Nat.gcd d q : ℕ):ℝ))*(1 + Real.log ((q / Nat.gcd d q : ℕ):ℝ)) ≤
        ((K:ℝ) + q)*(1 + Real.log q) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  apply (Finset.sum_le_sum hdb).trans
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hU0 : (0:ℝ) ≤ U := Nat.cast_nonneg U
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hpos : 0 ≤ (U:ℝ) * (((K:ℝ) + q) * Real.log n * (1 + Real.log q)) :=
    mul_nonneg hU0 (mul_nonneg (mul_nonneg (by linarith) hlogn) (by linarith))
  linarith

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

theorem ea_wT_split (U L M Q m : ℕ) (hLM : L ≤ M) (hMQ : M ≤ Q) :
    wT U L Q m = wT U L M m + wT U M Q m := by
  unfold wT
  rw [← Finset.sum_filter_add_sum_filter_not (m.divisors.filter (fun a => L < a ∧ a ≤ Q ∧ U < m / a))
    (fun a => a ≤ M)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h5, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, by omega, h4⟩, h3⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h5, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by omega, h3, h4⟩, h2⟩

theorem ea_ST_split (U L M Q n : ℕ) (hLM : L ≤ M) (hMQ : M ≤ Q) (t : ℝ) :
    HalfW.ST U L Q n t = HalfW.ST U L M n t + HalfW.ST U M Q n t := by
  unfold HalfW.ST
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [ea_wT_split U L M Q m hLM hMQ]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- R-bound, both ranges -/
theorem energy_arc (hGRH : GRHyp) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q → q ≤ pB2 n →
    ∫⁻ b in Icc (-(pr n/q)) (pr n/q), ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ENNReal.ofReal (‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q + b) - Pq n q b‖^2) ≤
    ENNReal.ofReal (C * ((n:ℝ)^(87/100:ℝ)/q + (n:ℝ)^(61/100:ℝ))) := by
  classical
  obtain ⟨CI, hCI, NI, hEI⟩ := energy_I hGRH
  refine ⟨2*CI + 1764, by positivity, ?_⟩
  -- eventual inequalities
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlogpow : ∀ c : ℝ, ∀ᶠ x : ℝ in atTop, c*Real.log x ≤ x^(1/400:ℝ) := by
    intro c
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/400 by norm_num)).bound (show 0 < 1/(|c|+1) by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hx
    have h2 : (|c|+1)*Real.log x ≤ x^(1/400:ℝ) := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ |c|+1 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    have h3 : c*Real.log x ≤ (|c|+1)*Real.log x := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hl
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 64, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h1 := pow_le_pow_left₀ (by positivity) hx 2
    have h2 : (x^(1/400:ℝ))^2 = x^(1/200:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h2] at h1
    have h3 : x^(1/200:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    nlinarith
  have ev3 : ∀ᶠ x : ℝ in atTop, 1 + Real.log x ≤ x^(1/400:ℝ) := by
    filter_upwards [hlogpow 2, eventually_ge_atTop 3] with x hx hx3
    have hl : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have ev5 : ∀ᶠ x : ℝ in atTop, (100:ℝ) ≤ x^(1/4:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev6 : ∀ᶠ x : ℝ in atTop, (4:ℝ) ≤ x^(9/100:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev : ∀ᶠ x : ℝ in atTop, 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) ∧ 1 + Real.log x ≤ x^(1/400:ℝ) ∧
      (100:ℝ) ≤ x^(1/4:ℝ) ∧ (4:ℝ) ≤ x^(9/100:ℝ) ∧ 10 ≤ x :=
    ev2.and (ev3.and (ev5.and (ev6.and (eventually_ge_atTop 10))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨max N₀ NI, fun n hnN q hq hqQ => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hnNI : NI ≤ n := le_trans (le_max_right _ _) hnN
  obtain ⟨g2, g3, g5, g6, g7⟩ := hN₀ n hnN0
  have hx10 : (10:ℝ) ≤ n := g7
  have hn10 : 10 ≤ n := by exact_mod_cast hx10
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hlogn0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hx1
  have hlogn : Real.log (n:ℝ) ≤ (n:ℝ)^(1/400:ℝ) := by linarith
  -- sizes
  let Q := pB2 n
  let r := pr n
  have hQle : (Q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have h13 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using h13)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ1
  let lg := Nat.log 2 (n+2)
  have hlg1 : 1 ≤ lg := Nat.log_pos (by norm_num) (by omega)
  have hlg : (lg:ℝ) ≤ 4*Real.log (n:ℝ) := by
    have h1 : 2^lg ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ)^lg ≤ (n:ℝ)+2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log ((n:ℝ)+2) ≤ 2*Real.log (n:ℝ) := by
      have h5 : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
      have h6 := Real.log_le_log (by linarith) h5
      rwa [Real.log_pow] at h6
    have := Real.log_two_gt_d9
    have hl0 : (0:ℝ) ≤ lg := Nat.cast_nonneg _
    nlinarith
  let H : ℝ := ((256*Q*lg^2 : ℕ):ℝ)
  have hHeq : H = 256*Q*(lg:ℝ)^2 := by dsimp only [H]; push_cast; ring
  have hHQ : (Q:ℝ) ≤ H := by
    have : (1:ℝ) ≤ lg := by exact_mod_cast hlg1
    have h2 : (1:ℝ) ≤ (lg:ℝ)^2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) Q)
    rw [hHeq]; linarith
  have hHle : H ≤ Q*(n:ℝ)^(1/100:ℝ) := by
    have h1 : (lg:ℝ)^2 ≤ (4*Real.log (n:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlg 2
    rw [hHeq]
    calc
      _ = Q*(256*(lg:ℝ)^2) := by ring
      _ ≤ Q*(256*(4*Real.log (n:ℝ))^2) := by gcongr
      _ ≤ _ := by gcongr
  have hH0 : 0 < H := by linarith
  have hrdef : r = H/(n:ℝ) := rfl
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hHX : H ≤ (n:ℝ)^(1/3+1/100:ℝ) := by
    rw [Real.rpow_add hx0]
    exact hHle.trans (mul_le_mul_of_nonneg_right hQle (hp _).le)
  have hr' : r ≤ (n:ℝ)^(1/3+1/100-1:ℝ) := by
    rw [hrdef, div_le_iff₀ hx0, ← Real.rpow_add_one hx0.ne']
    refine hHX.trans (hmono (by norm_num))
  have hr2 : r ≤ 1/2 := by
    have h1 : (n:ℝ)^(1/3+1/100-1:ℝ) ≤ (n:ℝ)^(-(9/100):ℝ) := hmono (by norm_num)
    have h2 : (n:ℝ)^(-(9/100):ℝ) ≤ 1/4 := by
      rw [Real.rpow_neg hx0.le, inv_le_comm₀ (hp _) (by norm_num)]
      linarith
    linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqQr : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqn : (q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := hqQr.trans hQle
  have hξ1 : 1/(n:ℝ) ≤ r/q := by
    rw [hrdef, div_div, div_le_div_iff₀ hx0 (by positivity)]
    have h1 : (q:ℝ) ≤ H := hqQr.trans hHQ
    change 1*((n:ℝ)*q) ≤ H*(n:ℝ)
    nlinarith
  have hξ2 : r/q ≤ 1/2 := (div_le_self hr0.le hq1).trans hr2
  -- the other parameters
  have hn2 : 2 ≤ n := by omega
  have hUle : ((pU n : ℕ):ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
  have hA0gt : (n:ℝ)^(1/2:ℝ) < ((pA0 n : ℕ):ℝ) + 1 := Nat.lt_floor_add_one _
  have h12 : (2:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    have h1 : (n:ℝ)^(1/4:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := hmono (by norm_num)
    linarith
  have hA0half : (n:ℝ)^(1/2:ℝ) ≤ 2 * ((pA0 n : ℕ):ℝ) := by linarith
  have hA0r : (0:ℝ) < ((pA0 n : ℕ):ℝ) := by linarith
  have hA01 : 1 ≤ pA0 n := by exact_mod_cast hA0r
  have hB2A0 : pB2 n ≤ pA0 n := Nat.floor_le_floor (hmono (by norm_num))
  have hA0B3 : pA0 n ≤ pB3 n := Nat.floor_le_floor (hmono (by norm_num))
  have hK : ((n / pA0 n : ℕ):ℝ) ≤ 2 * (n:ℝ)^(1/2:ℝ) := by
    have h1 : ((n / pA0 n : ℕ):ℝ) ≤ (n:ℝ)/((pA0 n : ℕ):ℝ) := Nat.cast_div_le
    have h2 : (n:ℝ)/((pA0 n : ℕ):ℝ) ≤ 2 * (n:ℝ)^(1/2:ℝ) := by
      rw [div_le_iff₀ hA0r]
      have h3 : (n:ℝ) = (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/2:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      have h4 := hp (1/2)
      nlinarith
    linarith
  have hK0 : (0:ℝ) ≤ ((n / pA0 n : ℕ):ℝ) := Nat.cast_nonneg _
  have hU0 : (0:ℝ) ≤ ((pU n : ℕ):ℝ) := Nat.cast_nonneg _
  -- the elementary error
  let e2 : ℝ := 7 * ((pU n : ℕ):ℝ) * (((n / pA0 n : ℕ):ℝ) + q) * Real.log n * (1 + Real.log q)
  have hlogq0 : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg hq1
  have hlogq : 1 + Real.log (q:ℝ) ≤ (n:ℝ)^(1/400:ℝ) := by
    have h1 : Real.log (q:ℝ) ≤ Real.log (n:ℝ) := by
      apply Real.log_le_log hq0
      have h2 : (n:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    linarith
  have he20 : 0 ≤ e2 := by dsimp only [e2]; positivity
  have he2 : e2 ≤ 21 * (n:ℝ)^(227/400:ℝ) := by
    have h1 : ((n / pA0 n : ℕ):ℝ) + q ≤ 3 * (n:ℝ)^(1/2:ℝ) := by
      have h2 : (n:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := hmono (by norm_num)
      linarith
    calc e2 ≤ 7 * (n:ℝ)^(1/16:ℝ) * (3 * (n:ℝ)^(1/2:ℝ)) * (n:ℝ)^(1/400:ℝ) * (n:ℝ)^(1/400:ℝ) := by
          dsimp only [e2]
          gcongr
      _ = 21 * ((n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/400:ℝ) * (n:ℝ)^(1/400:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
  have he2sq : e2^2 ≤ 441 * (n:ℝ)^(227/200:ℝ) := by
    have h1 := pow_le_pow_left₀ he20 he2 2
    have h3 : ((n:ℝ)^(227/400:ℝ))^2 = (n:ℝ)^(227/200:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have h2 : (21 * (n:ℝ)^(227/400:ℝ))^2 = 441 * (n:ℝ)^(227/200:ℝ) := by
      rw [mul_pow, h3]; norm_num
    linarith
  -- the condition of the elementary evaluation
  have hbcond : ∀ b : ℝ, |b| ≤ r/q → ((pU n : ℕ):ℝ) * ((n / pA0 n : ℕ):ℝ) * |b| ≤ 1/(2*q) := by
    intro b hb
    have h1 : ((pU n : ℕ):ℝ) * ((n / pA0 n : ℕ):ℝ) ≤ (n:ℝ)^(1/16:ℝ) * (2 * (n:ℝ)^(1/2:ℝ)) :=
      mul_le_mul hUle hK hK0 (hp _).le
    have h2 : ((pU n : ℕ):ℝ) * ((n / pA0 n : ℕ):ℝ) * |b| ≤ (n:ℝ)^(1/16:ℝ) * (2 * (n:ℝ)^(1/2:ℝ)) * (r/q) :=
      mul_le_mul h1 hb (abs_nonneg _) (by positivity)
    apply h2.trans
    have h3 : (n:ℝ)^(1/16:ℝ) * (2 * (n:ℝ)^(1/2:ℝ)) * (r/q) = (2 * ((n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/2:ℝ) * r)) / q := by ring
    rw [h3, div_le_div_iff₀ hq0 (by positivity)]
    have h4 : (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/2:ℝ) * r ≤ 1/4 := by
      calc _ ≤ (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/3+1/100-1:ℝ) := by gcongr
        _ = (n:ℝ)^(1/16+1/2+(1/3+1/100-1):ℝ) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ (n:ℝ)^(-(9/100):ℝ) := hmono (by norm_num)
        _ ≤ 1/4 := by
          rw [Real.rpow_neg hx0.le, inv_le_comm₀ (hp _) (by norm_num)]
          linarith
    nlinarith
  -- pointwise
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let D := Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n))
  have hI := hEI n hnNI q hq hqQ (r/q) hξ1 hξ2
  have hpt : ∀ b ∈ Icc (-(r/q)) (r/q),
      ∑ h ∈ Hs, ENNReal.ofReal (‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q + b) - Pq n q b‖^2) ≤
      ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b‖^2)
        + ENNReal.ofReal (2*e2^2*q) := by
    intro b hb
    have hbabs : |b| ≤ r/q := abs_le.mpr ⟨hb.1, hb.2⟩
    have hone : ∀ h ∈ Hs, ENNReal.ofReal (‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q + b) - Pq n q b‖^2) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (‖ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b‖^2)
          + ENNReal.ofReal (2*e2^2) := by
      intro h hh
      have hcop : h.Coprime q := (Finset.mem_filter.mp hh).2
      have hT : ‖ST (pU n) (pA0 n) (pB3 n) n ((h:ℝ)/q + b) - NN (pU n) (pA0 n) (pB3 n) n q b‖ ≤ e2 :=
        typeI_eval n (pU n) (pA0 n) (pB3 n) q h b hn2 hA01 hq hcop (hbcond b hbabs)
      rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e : ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q + b) - Pq n q b =
          (ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b) +
          (ST (pU n) (pA0 n) (pB3 n) n ((h:ℝ)/q + b) - NN (pU n) (pA0 n) (pB3 n) n q b) := by
        rw [ea_ST_split _ _ _ _ _ hB2A0 hA0B3]
        unfold Pq
        ring
      rw [e]
      have h1 := norm_add_le (ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b)
        (ST (pU n) (pA0 n) (pB3 n) n ((h:ℝ)/q + b) - NN (pU n) (pA0 n) (pB3 n) n q b)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add le_rfl hT)) 2
      nlinarith only [h2, sq_nonneg (‖ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b‖ - e2)]
    calc
      _ ≤ ∑ h ∈ Hs, (ENNReal.ofReal 2 * ENNReal.ofReal (‖ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b‖^2)
            + ENNReal.ofReal (2*e2^2)) := Finset.sum_le_sum hone
      _ = ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖ST (pU n) (pB2 n) (pA0 n) n ((h:ℝ)/q + b) - D * geo n b‖^2)
            + Hs.card * ENNReal.ofReal (2*e2^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hcard : (Hs.card:ℝ) ≤ q := by
          have : Hs.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
          exact_mod_cast this
        nlinarith [sq_nonneg e2]
  change ∫⁻ b in Icc (-(r/q)) (r/q), ∑ h ∈ Hs,
      ENNReal.ofReal (‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q + b) - Pq n q b‖^2) ≤ _
  apply (setLIntegral_mono' measurableSet_Icc hpt).trans
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
    Real.volume_Icc]
  apply (add_le_add (mul_le_mul_right hI _) le_rfl).trans
  rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by
      apply mul_nonneg (by positivity)
      have := hξ2
      have hrq : 0 ≤ r/q := by positivity
      linarith)]
  apply ENNReal.ofReal_le_ofReal
  -- the real inequality
  have a1 : CI * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * (r/q) ≤ CI * ((n:ℝ)^(87/100:ℝ)/q + (n:ℝ)^(61/100:ℝ)) := by
    have e : CI * ((n:ℝ)^(38/25:ℝ) + (n:ℝ)^(63/50:ℝ)*q) * (r/q) =
        CI * (((n:ℝ)^(38/25:ℝ) * r)/q + (n:ℝ)^(63/50:ℝ) * r) := by
      field_simp
    rw [e]
    have b1 : (n:ℝ)^(38/25:ℝ) * r ≤ (n:ℝ)^(87/100:ℝ) := by
      calc _ ≤ (n:ℝ)^(38/25:ℝ) * (n:ℝ)^(1/3+1/100-1:ℝ) := by gcongr
        _ = (n:ℝ)^(38/25+(1/3+1/100-1):ℝ) := by rw [← Real.rpow_add hx0]
        _ ≤ _ := hmono (by norm_num)
    have b2 : (n:ℝ)^(63/50:ℝ) * r ≤ (n:ℝ)^(61/100:ℝ) := by
      calc _ ≤ (n:ℝ)^(63/50:ℝ) * (n:ℝ)^(1/3+1/100-1:ℝ) := by gcongr
        _ = (n:ℝ)^(63/50+(1/3+1/100-1):ℝ) := by rw [← Real.rpow_add hx0]
        _ ≤ _ := hmono (by norm_num)
    gcongr
  have a2 : 2*e2^2*q * (r/q - -(r/q)) ≤ 1764 * (n:ℝ)^(61/100:ℝ) := by
    have e : 2*e2^2*q * (r/q - -(r/q)) = 4 * e2^2 * r := by
      field_simp
      ring
    rw [e]
    calc 4 * e2^2 * r ≤ 4 * (441 * (n:ℝ)^(227/200:ℝ)) * (n:ℝ)^(1/3+1/100-1:ℝ) := by gcongr
      _ = 1764 * ((n:ℝ)^(227/200:ℝ) * (n:ℝ)^(1/3+1/100-1:ℝ)) := by ring
      _ = 1764 * (n:ℝ)^(227/200+(1/3+1/100-1):ℝ) := by rw [← Real.rpow_add hx0]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hmono (by norm_num)
  have a3 : 0 ≤ (n:ℝ)^(87/100:ℝ)/q := by positivity
  nlinarith [hp (61/100)]

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the amplitude attached to a reduced denominator -/
noncomputable def kq_rho (m : ℕ) : ℝ := ((moebius m : ℤ) : ℝ) / (m.totient : ℝ)

theorem kq_mu_abs (d : ℕ) : |((moebius d : ℤ) : ℝ)| ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := d)
  have h' : ((|moebius d| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  simpa [Int.cast_abs] using h'

theorem kq_rho_abs (m : ℕ) : |kq_rho m| ≤ 1 := by
  unfold kq_rho
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, Nat.totient_zero, Nat.cast_zero, div_zero, abs_zero]
    exact zero_le_one
  · have hφ : (1:ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr h
    rw [abs_div, abs_of_pos (show (0:ℝ) < (m.totient : ℝ) by linarith), div_le_one (by linarith)]
    exact (kq_mu_abs m).trans hφ

/-- the sum of the Moebius function over the divisors -/
theorem kq_sum_mu (b : ℕ) : ∑ d ∈ b.divisors, ((moebius d : ℤ) : ℝ) = if b = 1 then 1 else 0 := by
  have h : ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  have h2 := congrArg (fun f : ArithmeticFunction ℝ => f b) h
  simp only [coe_mul_zeta_apply, intCoe_apply] at h2
  exact h2.trans ArithmeticFunction.one_apply

/-- the amplitude of the module as a sum over the divisor variable -/
theorem kq_Dq_sum {q N : ℕ} (hq : 0 < q) (β : ℕ → ℂ) (hN : ∀ a, N < a → β a = 0) :
    Dq q N β = ∑ b ∈ Finset.range (N+1), β b / (b:ℂ) * ((kq_rho (q / Nat.gcd b q) : ℝ) : ℂ) := by
  have h := gcd_split (q := q) (N := N) hq (fun b => β b / (b:ℂ) * ((kq_rho (q / Nat.gcd b q) : ℝ) : ℂ))
    (by simp) (fun a ha => by simp [hN a ha])
  refine Eq.trans ?_ h.symm
  unfold Dq mainC
  apply Finset.sum_congr rfl
  intro g hg
  have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgq hq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold gam
  split_ifs with hc
  · have hgcd : Nat.gcd (g*a) q = g := by
      obtain ⟨k, hk⟩ := hgq
      have hkq : q/g = k := by rw [hk]; exact Nat.mul_div_cancel_left k hg0
      rw [hkq] at hc
      rw [hk, Nat.gcd_mul_left, hc, mul_one]
    simp only [hgcd]
    unfold kq_rho
    push_cast
    ring
  · simp

/-- the coefficients on the divisor range, as a sum over small divisors -/
theorem kq_beta_eq (U L Q b : ℕ) (hL : 1 ≤ L) (hb1 : L < b) (hb2 : b ≤ Q) :
    betaT U L Q b = ((-(∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ b), ((moebius d : ℤ) : ℝ)) : ℝ) : ℂ) := by
  have hb0 : b ≠ 0 := by omega
  have hbne : b ≠ 1 := by omega
  have htot : ∑ d ∈ b.divisors, ((moebius d : ℤ) : ℝ) = 0 := by
    rw [kq_sum_mu, ite_eq_right hbne]
  have hsplit := Finset.sum_filter_add_sum_filter_not b.divisors (fun d => U < d) (fun d => ((moebius d : ℤ) : ℝ))
  have hset : b.divisors.filter (fun d => ¬ U < d) = (Finset.Icc 1 U).filter (fun d => d ∣ b) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨⟨h1, hb0⟩, h2⟩
  rw [hset, htot] at hsplit
  unfold betaT
  rw [ite_eq_left ⟨hb1, hb2⟩]
  congr 1
  linarith

/-- exchange of a sum over a set with a sum over a filtered set -/
theorem kq_swap (I J : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (m w : ℕ → ℝ) :
    ∑ b ∈ I, (∑ d ∈ J.filter (fun d => P d b), m d) * w b =
      ∑ d ∈ J, m d * ∑ b ∈ I.filter (fun b => P d b), w b := by
  have h1 : ∀ b ∈ I, (∑ d ∈ J.filter (fun d => P d b), m d) * w b = ∑ d ∈ J, if P d b then m d * w b else 0 := by
    intro b _
    rw [Finset.sum_mul, Finset.sum_filter]
  have h2 : ∀ d ∈ J, m d * ∑ b ∈ I.filter (fun b => P d b), w b = ∑ b ∈ I, if P d b then m d * w b else 0 := by
    intro d _
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  exact Finset.sum_comm

/-- the amplitude of the module for the Vaughan coefficients, as a real double sum -/
theorem kq_Dq_real {q : ℕ} (hq : 0 < q) (U L Q : ℕ) (hL : 1 ≤ L) :
    Dq q Q (betaT U L Q) = ((-(∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℝ) *
      ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ)) : ℝ) : ℂ) := by
  have hN : ∀ a, Q < a → betaT U L Q a = 0 := by
    intro a ha
    unfold betaT
    rw [ite_eq_right (by omega)]
  have hsub : Finset.Ioc L Q ⊆ Finset.range (Q+1) := by
    intro b hb
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hb).2)
  have hsw := kq_swap (Finset.Ioc L Q) (Finset.Icc 1 U) (fun d b => d ∣ b) (fun d => ((moebius d : ℤ) : ℝ))
    (fun b => kq_rho (q / Nat.gcd b q) / (b:ℝ))
  have hreal : -(∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℝ) *
      ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ)) =
      ∑ b ∈ Finset.Ioc L Q, -((∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ b), ((moebius d : ℤ) : ℝ)) *
        (kq_rho (q / Nat.gcd b q) / (b:ℝ))) := by
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg hsw.symm
  rw [kq_Dq_sum hq (betaT U L Q) hN, ← Finset.sum_subset hsub]
  · rw [hreal, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ioc.mp hb
    rw [kq_beta_eq U L Q b hL hb1 hb2]
    push_cast
    ring
  · intro b _ hnb
    have hcond : ¬ (L < b ∧ b ≤ Q) := fun h => hnb (Finset.mem_Ioc.mpr h)
    unfold betaT
    rw [ite_eq_right hcond, zero_div, zero_mul]

theorem kq_gcd_red_aux (t d1 q1 f : ℕ) (ht : 0 < t) (hcop : Nat.Coprime d1 q1) :
    (t*q1) / Nat.gcd (t*d1*f) (t*q1) = q1 / Nat.gcd f q1 := by
  rw [mul_assoc, Nat.gcd_mul_left, Nat.Coprime.gcd_mul_left_cancel f hcop, Nat.mul_div_mul_left _ _ ht]

/-- the reduced denominator of a multiple of `d` -/
theorem kq_gcd_red (q d f : ℕ) (hd : 0 < d) :
    q / Nat.gcd (d*f) q = (q / Nat.gcd d q) / Nat.gcd f (q / Nat.gcd d q) := by
  have ht0 : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd
  have hcop : Nat.Coprime (d / Nat.gcd d q) (q / Nat.gcd d q) := Nat.coprime_div_gcd_div_gcd ht0
  have hd' : Nat.gcd d q * (d / Nat.gcd d q) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
  have hq' : Nat.gcd d q * (q / Nat.gcd d q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have h := kq_gcd_red_aux (Nat.gcd d q) (d / Nat.gcd d q) (q / Nat.gcd d q) f ht0 hcop
  rw [hd', hq'] at h
  exact h

theorem kq_q1_iff (q d : ℕ) (hq : 0 < q) : q / Nat.gcd d q = 1 ↔ q ∣ d := by
  constructor
  · intro h
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right d q)
    rw [h, one_mul] at h1
    have h2 := Nat.gcd_dvd_left d q
    rw [h1] at h2
    exact h2
  · intro h
    rw [Nat.gcd_eq_right h, Nat.div_self hq]

/-- the amplitude as a function of the divisor, for a fixed denominator -/
noncomputable def kq_F (q : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun g => kq_rho (q / g), by
    change kq_rho (q / 0) = 0
    rw [Nat.div_zero]
    unfold kq_rho
    rw [Nat.totient_zero, Nat.cast_zero, div_zero]⟩

/-- the Moebius function with real values -/
noncomputable def kq_mu : ArithmeticFunction ℝ := ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

/-- the coefficients of the divisor expansion of the amplitude -/
noncomputable def kq_coef (q : ℕ) : ArithmeticFunction ℝ := kq_F q * kq_mu

/-- the totient with real values -/
noncomputable def kq_phi : ArithmeticFunction ℝ :=
  ⟨fun m => ((m.totient : ℕ) : ℝ), by
    change ((Nat.totient 0 : ℕ) : ℝ) = 0
    rw [Nat.totient_zero, Nat.cast_zero]⟩

/-- the identity with real values -/
noncomputable def kq_id : ArithmeticFunction ℝ := ⟨fun m => (m : ℝ), Nat.cast_zero⟩

theorem kq_phi_zeta : kq_phi * (zeta : ArithmeticFunction ℝ) = kq_id := by
  ext m
  rw [coe_mul_zeta_apply]
  change ∑ i ∈ m.divisors, ((i.totient : ℕ) : ℝ) = (m : ℝ)
  exact_mod_cast Nat.sum_totient m

theorem kq_mu_id : kq_mu * kq_id = kq_phi := by
  have h : kq_mu * (zeta : ArithmeticFunction ℝ) = 1 := coe_moebius_mul_coe_zeta
  rw [← kq_phi_zeta, mul_comm kq_phi, ← mul_assoc, h, one_mul]

/-- the divisor expansion of the amplitude -/
theorem kq_rho_expand (q f : ℕ) (hq : 0 < q) (hf : 0 < f) :
    kq_rho (q / Nat.gcd f q) = ∑ e ∈ q.divisors.filter (fun e => e ∣ f), kq_coef q e := by
  have hset : q.divisors.filter (fun e => e ∣ f) = (Nat.gcd f q).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨Nat.dvd_gcd h2 h1, (Nat.gcd_pos_of_pos_left q hf).ne'⟩
    · rintro ⟨h1, _⟩
      exact ⟨⟨h1.trans (Nat.gcd_dvd_right f q), hq.ne'⟩, h1.trans (Nat.gcd_dvd_left f q)⟩
  have h1 : kq_coef q * (zeta : ArithmeticFunction ℝ) = kq_F q := by
    have h : kq_mu * (zeta : ArithmeticFunction ℝ) = 1 := coe_moebius_mul_coe_zeta
    unfold kq_coef
    rw [mul_assoc, h, mul_one]
  have h2 := congrArg (fun F : ArithmeticFunction ℝ => F (Nat.gcd f q)) h1
  simp only [coe_mul_zeta_apply] at h2
  rw [hset, h2]
  rfl

/-- the mean value of the divisor expansion -/
theorem kq_coef_mean (q : ℕ) (hq : 0 < q) :
    ∑ e ∈ q.divisors, kq_coef q e / (e : ℝ) = if q = 1 then 1 else 0 := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (kq_coef q * kq_id) q = if q = 1 then 1 else 0 := by
    unfold kq_coef
    rw [mul_assoc, kq_mu_id, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun g m => kq_F q g * kq_phi m), ← kq_sum_mu q]
    apply Finset.sum_congr rfl
    intro m hm
    have hmq : m ∣ q := (Nat.mem_divisors.mp hm).1
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmq hq
    have e1 : q / (q / m) = m := Nat.div_div_self hmq hq.ne'
    have hφ : ((m.totient : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
    change kq_rho (q / (q / m)) * ((m.totient : ℕ) : ℝ) = _
    rw [e1]
    unfold kq_rho
    exact div_mul_cancel₀ _ hφ
  have h2 : (kq_coef q * kq_id) q = (q:ℝ) * ∑ e ∈ q.divisors, kq_coef q e / (e : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun e m => kq_coef q e * kq_id m),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have heq : e ∣ q := (Nat.mem_divisors.mp he).1
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos heq hq
    have he' : (e:ℝ) ≠ 0 := by exact_mod_cast he0.ne'
    change kq_coef q e * ((q / e : ℕ) : ℝ) = _
    rw [Nat.cast_div heq he']
    ring
  rw [h2] at h1
  by_cases hq1 : q = 1
  · rw [ite_eq_left hq1] at h1 ⊢
    have hc : (q:ℝ) = 1 := by exact_mod_cast hq1
    rw [hc, one_mul] at h1
    exact h1
  · rw [ite_eq_right hq1] at h1 ⊢
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hq0
    · exact h

theorem kq_coef_abs (q e : ℕ) : |kq_coef q e| ≤ (e.divisors.card : ℝ) := by
  unfold kq_coef
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun g c => kq_F q g * kq_mu c)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc ∑ g ∈ e.divisors, |kq_F q g * kq_mu (e / g)| ≤ ∑ g ∈ e.divisors, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro g _
        rw [abs_mul]
        have h1 : |kq_F q g| ≤ 1 := kq_rho_abs (q / g)
        have h2 : |kq_mu (e / g)| ≤ 1 := kq_mu_abs (e / g)
        have h3 := abs_nonneg (kq_F q g)
        have h4 := abs_nonneg (kq_mu (e / g))
        nlinarith
    _ = (e.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- the sum over the multiples of `d`, expanded over the divisors of the reduced modulus -/
theorem kq_inner (q d L Q : ℕ) (hq : 0 < q) (hd : 0 < d) :
    ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ) =
      ∑ e ∈ (q / Nat.gcd d q).divisors, kq_coef (q / Nat.gcd d q) e *
        ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d*e ∣ b), (1:ℝ) / (b:ℝ) := by
  have hq1 : 0 < q / Nat.gcd d q :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right d q)) (Nat.gcd_pos_of_pos_left q hd)
  have hpt : ∀ b ∈ Finset.Ioc L Q, (if d ∣ b then kq_rho (q / Nat.gcd b q) / (b:ℝ) else 0) =
      (∑ e ∈ (q / Nat.gcd d q).divisors.filter (fun e => d*e ∣ b), kq_coef (q / Nat.gcd d q) e) *
        ((1:ℝ) / (b:ℝ)) := by
    intro b hb
    have hb0 : 0 < b := lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp hb).1
    split_ifs with hdb
    · obtain ⟨f, rfl⟩ := hdb
      have hf0 : 0 < f := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hb0; exact lt_irrefl 0 hb0)
      have hset : (q / Nat.gcd d q).divisors.filter (fun e => e ∣ f) =
          (q / Nat.gcd d q).divisors.filter (fun e => d*e ∣ d*f) := by
        apply Finset.filter_congr
        intro e _
        exact (Nat.mul_dvd_mul_iff_left hd).symm
      rw [kq_gcd_red q d f hd, kq_rho_expand _ f hq1 hf0, hset]
      ring
    · have hset : (q / Nat.gcd d q).divisors.filter (fun e => d*e ∣ b) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e _ h
        exact hdb ((dvd_mul_right d e).trans h)
      rw [hset, Finset.sum_empty, zero_mul]
  calc ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ)
      = ∑ b ∈ Finset.Ioc L Q, if d ∣ b then kq_rho (q / Nat.gcd b q) / (b:ℝ) else 0 := Finset.sum_filter _ _
    _ = ∑ b ∈ Finset.Ioc L Q, (∑ e ∈ (q / Nat.gcd d q).divisors.filter (fun e => d*e ∣ b),
          kq_coef (q / Nat.gcd d q) e) * ((1:ℝ) / (b:ℝ)) := Finset.sum_congr rfl hpt
    _ = ∑ e ∈ (q / Nat.gcd d q).divisors, kq_coef (q / Nat.gcd d q) e *
          ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d*e ∣ b), (1:ℝ) / (b:ℝ) :=
        kq_swap (Finset.Ioc L Q) (q / Nat.gcd d q).divisors (fun e b => d*e ∣ b) (kq_coef (q / Nat.gcd d q))
          (fun b => (1:ℝ) / (b:ℝ))

/-- harmonic sums between two integers, upper bound -/
theorem kq_harm_up (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ j ∈ Finset.Ioc A B, (1:ℝ) / (j:ℝ) ≤ Real.log (B:ℝ) - Real.log (A:ℝ) := by
  induction B, hAB using Nat.le_induction with
  | base => rw [Finset.Ioc_self, Finset.sum_empty, sub_self]
  | succ B hB ih =>
    rw [Finset.sum_Ioc_succ_top hB]
    have hB0 : (0:ℝ) < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB1 : (0:ℝ) < (B:ℝ) + 1 := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hB1 hB0)
    rw [Real.log_div hB1.ne' hB0.ne', inv_div] at h2
    have h3 : 1 - (B:ℝ)/((B:ℝ)+1) = 1/((B:ℝ)+1) := by
      rw [eq_div_iff hB1.ne', sub_mul, div_mul_cancel₀ _ hB1.ne']
      ring
    push_cast
    linarith

/-- harmonic sums between two integers, lower bound -/
theorem kq_harm_low (A B : ℕ) (hAB : A ≤ B) :
    Real.log ((B:ℝ)+1) - Real.log ((A:ℝ)+1) ≤ ∑ j ∈ Finset.Ioc A B, (1:ℝ) / (j:ℝ) := by
  induction B, hAB using Nat.le_induction with
  | base => rw [Finset.Ioc_self, Finset.sum_empty, sub_self]
  | succ B hB ih =>
    rw [Finset.sum_Ioc_succ_top hB]
    have hB1 : (0:ℝ) < (B:ℝ) + 1 := by positivity
    have hB2 : (0:ℝ) < (B:ℝ) + 1 + 1 := by linarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos hB2 hB1)
    rw [Real.log_div hB2.ne' hB1.ne'] at h2
    have h3 : ((B:ℝ)+1+1)/((B:ℝ)+1) - 1 = 1/((B:ℝ)+1) := by
      rw [div_sub_one hB1.ne']
      congr 1
      ring
    push_cast
    linarith

/-- the sum of the reciprocals of the multiples of `m` in an interval -/
theorem kq_mult_sum (m L Q : ℕ) (hm : 0 < m) :
    ∑ b ∈ (Finset.Ioc L Q).filter (fun b => m ∣ b), (1:ℝ) / (b:ℝ) =
      (1 / (m:ℝ)) * ∑ j ∈ Finset.Ioc (L/m) (Q/m), (1:ℝ) / (j:ℝ) := by
  have hset : (Finset.Ioc L Q).filter (fun b => m ∣ b) = (Finset.Ioc (L/m) (Q/m)).image (fun j => m * j) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.div_lt_iff_lt_mul hm, mul_comm]
        exact h1
      · rw [Nat.le_div_iff_mul_le hm, mul_comm]
        exact h2
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      rw [Nat.div_lt_iff_lt_mul hm, mul_comm] at h1
      rw [Nat.le_div_iff_mul_le hm, mul_comm] at h2
      exact ⟨⟨h1, h2⟩, dvd_mul_right m j⟩
  rw [hset, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hm h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_mul, one_div, one_div, one_div, mul_inv]

/-- the reciprocals of the multiples of `m` in an interval sum to the logarithm of the ratio over `m` -/
theorem kq_mult_harm (m L Q : ℕ) (hm : 0 < m) (h2 : 2*m ≤ L) (hLQ : L ≤ Q) :
    |∑ b ∈ (Finset.Ioc L Q).filter (fun b => m ∣ b), (1:ℝ) / (b:ℝ) - Real.log ((Q:ℝ)/(L:ℝ)) / (m:ℝ)| ≤
      2/(L:ℝ) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hL0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hQ0 : (0:ℝ) < Q := lt_of_lt_of_le hL0 (by exact_mod_cast hLQ)
  have h2r : 2*(m:ℝ) ≤ L := by exact_mod_cast h2
  have hA2 : 2 ≤ L/m := (Nat.le_div_iff_mul_le hm).mpr h2
  have hAB : L/m ≤ Q/m := Nat.div_le_div_right hLQ
  have hup := kq_harm_up (L/m) (Q/m) (by omega) hAB
  have hlow := kq_harm_low (L/m) (Q/m) hAB
  have a1 : ((L/m : ℕ):ℝ) * m ≤ L := by exact_mod_cast Nat.div_mul_le_self L m
  have a2 : (L:ℝ) < ((L/m : ℕ):ℝ) * m + m := by exact_mod_cast Nat.lt_div_mul_add hm (a := L)
  have b1 : ((Q/m : ℕ):ℝ) * m ≤ Q := by exact_mod_cast Nat.div_mul_le_self Q m
  have b2 : (Q:ℝ) < ((Q/m : ℕ):ℝ) * m + m := by exact_mod_cast Nat.lt_div_mul_add hm (a := Q)
  have hA0 : (0:ℝ) < ((L/m : ℕ):ℝ) := by exact_mod_cast (show 0 < L/m by omega)
  have hB0 : (0:ℝ) < ((Q/m : ℕ):ℝ) := lt_of_lt_of_le hA0 (by exact_mod_cast hAB)
  have hLm : (0:ℝ) < (L:ℝ) - m := by linarith
  have hLpm : (0:ℝ) < (L:ℝ) + m := by linarith
  have l1 : Real.log ((Q/m : ℕ):ℝ) ≤ Real.log (Q:ℝ) - Real.log (m:ℝ) := by
    rw [← Real.log_div hQ0.ne' hmr.ne']
    apply Real.log_le_log hB0
    rw [le_div_iff₀ hmr]
    exact b1
  have l2 : Real.log ((L:ℝ) - m) - Real.log (m:ℝ) ≤ Real.log ((L/m : ℕ):ℝ) := by
    rw [← Real.log_div hLm.ne' hmr.ne']
    apply Real.log_le_log (div_pos hLm hmr)
    rw [div_le_iff₀ hmr]
    linarith
  have l3 : Real.log (Q:ℝ) - Real.log (m:ℝ) ≤ Real.log (((Q/m : ℕ):ℝ) + 1) := by
    rw [← Real.log_div hQ0.ne' hmr.ne']
    apply Real.log_le_log (div_pos hQ0 hmr)
    rw [div_le_iff₀ hmr]
    linarith
  have l4 : Real.log (((L/m : ℕ):ℝ) + 1) ≤ Real.log ((L:ℝ) + m) - Real.log (m:ℝ) := by
    rw [← Real.log_div hLpm.ne' hmr.ne']
    apply Real.log_le_log (by linarith)
    rw [le_div_iff₀ hmr]
    linarith
  have l5 : Real.log (L:ℝ) - Real.log ((L:ℝ) - m) ≤ 2*((m:ℝ)/L) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL0 hLm)
    rw [Real.log_div hL0.ne' hLm.ne'] at h
    have h' : (L:ℝ)/((L:ℝ) - m) - 1 ≤ 2*((m:ℝ)/L) := by
      rw [div_sub_one hLm.ne', mul_div_assoc', div_le_div_iff₀ hLm hL0]
      nlinarith [mul_nonneg hmr.le (sub_nonneg.mpr h2r)]
    linarith
  have l6 : Real.log ((L:ℝ) + m) - Real.log (L:ℝ) ≤ (m:ℝ)/L := by
    have h := Real.log_le_sub_one_of_pos (div_pos hLpm hL0)
    rw [Real.log_div hLpm.ne' hL0.ne'] at h
    have h' : ((L:ℝ) + m)/L - 1 = (m:ℝ)/L := by
      rw [div_sub_one hL0.ne']
      congr 1
      ring
    linarith
  have hLam : Real.log ((Q:ℝ)/(L:ℝ)) = Real.log (Q:ℝ) - Real.log (L:ℝ) := Real.log_div hQ0.ne' hL0.ne'
  have ht0 : 0 ≤ (m:ℝ)/L := div_nonneg hmr.le hL0.le
  have u : ∑ j ∈ Finset.Ioc (L/m) (Q/m), (1:ℝ) / (j:ℝ) ≤ Real.log (Q:ℝ) - Real.log (L:ℝ) + 2*((m:ℝ)/L) := by
    linarith
  have v : Real.log (Q:ℝ) - Real.log (L:ℝ) - (m:ℝ)/L ≤ ∑ j ∈ Finset.Ioc (L/m) (Q/m), (1:ℝ) / (j:ℝ) := by
    linarith
  have e1 : 1/(m:ℝ) * ∑ j ∈ Finset.Ioc (L/m) (Q/m), (1:ℝ) / (j:ℝ) - (Real.log (Q:ℝ) - Real.log (L:ℝ))/(m:ℝ) =
      (∑ j ∈ Finset.Ioc (L/m) (Q/m), (1:ℝ) / (j:ℝ) - (Real.log (Q:ℝ) - Real.log (L:ℝ)))/(m:ℝ) := by ring
  have e2 : (2:ℝ)/L * m = 2*((m:ℝ)/L) := by ring
  rw [kq_mult_sum m L Q hm, hLam, abs_le, e1]
  constructor
  · rw [le_div_iff₀ hmr]
    linarith
  · rw [div_le_iff₀ hmr]
    linarith

/-- the sum over the multiples of `d` is the logarithm times the indicator of `q ∣ d`, up to a small error -/
theorem kq_per_d {q : ℕ} (hq : 0 < q) (d L Q : ℕ) (hd : 0 < d) (hLQ : L ≤ Q) (hdq : 2*(d*q) ≤ L) :
    |∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ)
      - Real.log ((Q:ℝ)/(L:ℝ)) * (if q ∣ d then 1/(d:ℝ) else 0)| ≤ 2*(q.divisors.card:ℝ)^2/(L:ℝ) := by
  rw [kq_inner q d L Q hq hd]
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q / Nat.gcd d q := ⟨_, rfl⟩
  rw [← hq1]
  have hq1q : q1 ∣ q := by rw [hq1]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d q)
  have hq1pos : 0 < q1 := Nat.pos_of_dvd_of_pos hq1q hq
  have hiff : q1 = 1 ↔ q ∣ d := by rw [hq1]; exact kq_q1_iff q d hq
  have hmain : Real.log ((Q:ℝ)/(L:ℝ)) * (if q ∣ d then 1/(d:ℝ) else 0) =
      ∑ e ∈ q1.divisors, kq_coef q1 e * (Real.log ((Q:ℝ)/(L:ℝ)) / ((d*e : ℕ):ℝ)) := by
    have hmean := kq_coef_mean q1 hq1pos
    have e1 : ∑ e ∈ q1.divisors, kq_coef q1 e * (Real.log ((Q:ℝ)/(L:ℝ)) / ((d*e : ℕ):ℝ)) =
        Real.log ((Q:ℝ)/(L:ℝ))/(d:ℝ) * ∑ e ∈ q1.divisors, kq_coef q1 e / (e:ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Nat.cast_mul]
      ring
    rw [e1, hmean]
    by_cases hqd : q ∣ d
    · rw [ite_eq_left hqd, ite_eq_left (hiff.mpr hqd)]
      ring
    · rw [ite_eq_right hqd, ite_eq_right (fun h => hqd (hiff.mp h))]
      ring
  rw [hmain, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hcard1 : (q1.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' hq1q)
  calc ∑ e ∈ q1.divisors, |kq_coef q1 e * ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d*e ∣ b), (1:ℝ) / (b:ℝ)
        - kq_coef q1 e * (Real.log ((Q:ℝ)/(L:ℝ)) / ((d*e : ℕ):ℝ))|
      ≤ ∑ e ∈ q1.divisors, (q.divisors.card:ℝ) * (2/(L:ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        have heq1 : e ∣ q1 := (Nat.mem_divisors.mp he).1
        have he0 : 0 < e := Nat.pos_of_dvd_of_pos heq1 hq1pos
        have hele : e ≤ q := Nat.le_of_dvd hq (heq1.trans hq1q)
        have hde : 2*(d*e) ≤ L := le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hele)) hdq
        have h1 := kq_mult_harm (d*e) L Q (Nat.mul_pos hd he0) hde hLQ
        have h2 : |kq_coef q1 e| ≤ (q.divisors.card:ℝ) := by
          apply (kq_coef_abs q1 e).trans
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' (heq1.trans hq1q))
        rw [← mul_sub, abs_mul]
        exact mul_le_mul h2 h1 (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (q1.divisors.card:ℝ) * ((q.divisors.card:ℝ) * (2/(L:ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.divisors.card:ℝ) * ((q.divisors.card:ℝ) * (2/(L:ℝ))) := by
        apply mul_le_mul_of_nonneg_right hcard1
        positivity
    _ = 2*(q.divisors.card:ℝ)^2/(L:ℝ) := by ring

/-- the amplitude is the logarithm times the resonance coefficient, up to a small error -/
theorem kq_Dq_est {q : ℕ} (hq : 0 < q) (U L Q : ℕ) (hL : 1 ≤ L) (hLQ : L ≤ Q) (hUq : 2*(U*q) ≤ L) :
    ‖Dq q Q (betaT U L Q)‖ ≤ Real.log ((Q:ℝ)/(L:ℝ)) * |Ecoef U q 1| +
      (U:ℝ)*(2*(q.divisors.card:ℝ)^2/(L:ℝ)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hLam0 : 0 ≤ Real.log ((Q:ℝ)/(L:ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hL0, one_mul]
    exact_mod_cast hLQ
  rw [kq_Dq_real hq U L Q hL, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hE : -Ecoef U q 1 = ∑ d ∈ Finset.Icc 1 U, if q ∣ d then ((moebius d : ℤ) : ℝ)/(d:ℝ) else 0 := by
    unfold Ecoef
    rw [neg_neg, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_one]
  have hsplit : ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℝ) *
      ∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ) =
      Real.log ((Q:ℝ)/(L:ℝ)) * (-Ecoef U q 1) + ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℝ) *
        (∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ)
          - Real.log ((Q:ℝ)/(L:ℝ)) * (if q ∣ d then 1/(d:ℝ) else 0)) := by
    rw [hE, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_neg, abs_of_nonneg hLam0]
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc ∑ d ∈ Finset.Icc 1 U, |((moebius d : ℤ) : ℝ) *
          (∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b), kq_rho (q / Nat.gcd b q) / (b:ℝ)
            - Real.log ((Q:ℝ)/(L:ℝ)) * (if q ∣ d then 1/(d:ℝ) else 0))|
        ≤ ∑ d ∈ Finset.Icc 1 U, 2*(q.divisors.card:ℝ)^2/(L:ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
          have hdq : 2*(d*q) ≤ L := le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q hd2)) hUq
          have h1 := kq_per_d hq d L Q hd1 hLQ hdq
          have h2 := kq_mu_abs d
          rw [abs_mul]
          calc |((moebius d : ℤ) : ℝ)| * |∑ b ∈ (Finset.Ioc L Q).filter (fun b => d ∣ b),
                  kq_rho (q / Nat.gcd b q) / (b:ℝ) - Real.log ((Q:ℝ)/(L:ℝ)) * (if q ∣ d then 1/(d:ℝ) else 0)|
              ≤ 1 * (2*(q.divisors.card:ℝ)^2/(L:ℝ)) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
            _ = 2*(q.divisors.card:ℝ)^2/(L:ℝ) := one_mul _
      _ = (U:ℝ)*(2*(q.divisors.card:ℝ)^2/(L:ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

theorem kq_zeta_sum (M : ℕ) : ∑ m ∈ Finset.Ioc 0 M, (zeta : ArithmeticFunction ℝ) m = (M : ℝ) := by
  have h : ∀ m ∈ Finset.Ioc 0 M, (zeta : ArithmeticFunction ℝ) m = 1 := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    rw [natCoe_apply, zeta_apply_ne hm0, Nat.cast_one]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.sub_zero]

/-- the logarithm of the factorial as a sum over prime powers -/
theorem kq_log_fact (N : ℕ) :
    ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k * ((N / k : ℕ) : ℝ) = ∑ m ∈ Finset.Ioc 0 N, Real.log (m:ℝ) := by
  have h := sum_Ioc_mul_eq_sum_sum (vonMangoldt : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ) N
  rw [vonMangoldt_mul_zeta] at h
  simp only [kq_zeta_sum] at h
  exact h.symm

theorem kq_sum_log_ge (N : ℕ) : (N:ℝ) * Real.log (N:ℝ) - N ≤ ∑ m ∈ Finset.Ioc 0 N, Real.log (m:ℝ) := by
  induction N with
  | zero =>
    rw [Finset.Ioc_self, Finset.sum_empty]
    norm_num
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Finset.Ioc_self, Finset.sum_empty]
      norm_num
    · have hN : (0:ℝ) < N := by exact_mod_cast h
      have hN1 : (0:ℝ) < (N:ℝ) + 1 := by linarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN1 hN)
      rw [Real.log_div hN1.ne' hN.ne'] at h1
      have h2 : ((N:ℝ)+1)/N - 1 = 1/(N:ℝ) := by
        rw [div_sub_one hN.ne']
        congr 1
        ring
      have h3 : (N:ℝ) * (Real.log ((N:ℝ)+1) - Real.log (N:ℝ)) ≤ 1 := by
        have h4 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hN.le
        rwa [mul_one_div_cancel hN.ne'] at h4
      push_cast
      nlinarith

theorem kq_sum_log_le (N : ℕ) : ∑ m ∈ Finset.Ioc 0 N, Real.log (m:ℝ) ≤ (N:ℝ) * Real.log (N:ℝ) := by
  calc ∑ m ∈ Finset.Ioc 0 N, Real.log (m:ℝ) ≤ ∑ m ∈ Finset.Ioc 0 N, Real.log (N:ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
        exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
    _ = (N:ℝ) * Real.log (N:ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]

/-- Mertens, lower bound -/
theorem kq_mert_low (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N:ℝ) - 1 ≤ ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k / (k:ℝ) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := kq_sum_log_ge N
  rw [← kq_log_fact N] at h1
  have h2 : ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k * ((N / k : ℕ) : ℝ) ≤
      (N:ℝ) * ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k / (k:ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h3 : ((N / k : ℕ) : ℝ) ≤ (N:ℝ) / k := Nat.cast_div_le
    calc vonMangoldt k * ((N / k : ℕ) : ℝ) ≤ vonMangoldt k * ((N:ℝ) / k) :=
          mul_le_mul_of_nonneg_left h3 vonMangoldt_nonneg
      _ = (N:ℝ) * (vonMangoldt k / (k:ℝ)) := by ring
  have h4 : (N:ℝ) * (Real.log (N:ℝ) - 1) ≤ (N:ℝ) * ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k / (k:ℝ) := by
    linarith
  exact le_of_mul_le_mul_left h4 hNr

/-- Mertens, upper bound -/
theorem kq_mert_up (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k / (k:ℝ) ≤ Real.log (N:ℝ) + 6 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := kq_sum_log_le N
  rw [← kq_log_fact N] at h1
  have hpsi : ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ (N:ℝ) from hNr.le)
    unfold Chebyshev.psi at h
    rwa [Nat.floor_natCast] at h
  have h2 : (N:ℝ) * ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k / (k:ℝ) ≤
      ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k * ((N / k : ℕ) : ℝ) + ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 0 < k := (Finset.mem_Ioc.mp hk).1
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have h4 : (N:ℝ) < ((N / k : ℕ) : ℝ) * k + k := by exact_mod_cast Nat.lt_div_mul_add hk1 (a := N)
    have h3 : (N:ℝ) / k ≤ ((N / k : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hk0]
      linarith
    calc (N:ℝ) * (vonMangoldt k / (k:ℝ)) = vonMangoldt k * ((N:ℝ) / k) := by ring
      _ ≤ vonMangoldt k * (((N / k : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left h3 vonMangoldt_nonneg
      _ = vonMangoldt k * ((N / k : ℕ) : ℝ) + vonMangoldt k := by ring
  have hlog4 : Real.log 4 ≤ 2 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have h5 : (N:ℝ) * ∑ k ∈ Finset.Ioc 0 N, vonMangoldt k / (k:ℝ) ≤ (N:ℝ) * (Real.log (N:ℝ) + 6) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog4) hNr.le]
  exact le_of_mul_le_mul_left h5 hNr

theorem kq_mert_diff (U K : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K) :
    Real.log (K:ℝ) - Real.log (U:ℝ) - 7 ≤ ∑ k ∈ Finset.Ioc U K, vonMangoldt k / (k:ℝ) := by
  have h1 := kq_mert_low K (hU.trans hUK)
  have h2 := kq_mert_up U hU
  have h3 : (∑ k ∈ Finset.Ioc 0 U, vonMangoldt k / (k:ℝ)) + ∑ k ∈ Finset.Ioc U K, vonMangoldt k / (k:ℝ) =
      ∑ k ∈ Finset.Ioc 0 K, vonMangoldt k / (k:ℝ) := Finset.sum_Ioc_consecutive _ (Nat.zero_le U) hUK
  linarith

/-- the prime powers which are not coprime to `q` -/
theorem kq_noncop (q U K : ℕ) (hq : 0 < q) (hU : 1 ≤ U) (hUK : U ≤ K) :
    ∑ k ∈ (Finset.Ioc U K).filter (fun k => ¬ k.Coprime q), vonMangoldt k / (k:ℝ) ≤
      Real.log (q:ℝ) / Real.log 2 * Real.log (K:ℝ) / (U:ℝ) := by
  have hUr : (0:ℝ) < U := by exact_mod_cast hU
  have hK : 0 < K := by omega
  have h1 := GoldbachDensityProgression.sum_vonMangoldt_not_coprime_le_logs q K hq hK
  have hsub : (Finset.Ioc U K).filter (fun k => ¬ k.Coprime q) ⊆
      (Finset.range (K+1)).filter (fun k => ¬ k.Coprime q) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hk1).2), hk2⟩
  have h2 : ∑ k ∈ (Finset.Ioc U K).filter (fun k => ¬ k.Coprime q), vonMangoldt k ≤
      ∑ k ∈ (Finset.range (K+1)).filter (fun k => ¬ k.Coprime q), vonMangoldt k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => vonMangoldt_nonneg)
  have h3 : ∑ k ∈ (Finset.Ioc U K).filter (fun k => ¬ k.Coprime q), vonMangoldt k / (k:ℝ) ≤
      (∑ k ∈ (Finset.Ioc U K).filter (fun k => ¬ k.Coprime q), vonMangoldt k) / (U:ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : U < k := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1
    have hk1r : (U:ℝ) ≤ k := by exact_mod_cast hk1.le
    exact div_le_div_of_nonneg_left vonMangoldt_nonneg hUr hk1r
  exact h3.trans (div_le_div_of_nonneg_right (h2.trans h1) hUr.le)

/-- the prime powers coprime to `q` between `U` and `K` -/
theorem kq_cop_sum (q U K : ℕ) (hq : 0 < q) (hU : 1 ≤ U) (hUK : U ≤ K) :
    Real.log (K:ℝ) - Real.log (U:ℝ) - 7 - Real.log (q:ℝ) / Real.log 2 * Real.log (K:ℝ) / (U:ℝ) ≤
      ∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), vonMangoldt k / (k:ℝ) := by
  have h1 := kq_mert_diff U K hU hUK
  have h2 := kq_noncop q U K hq hU hUK
  have h3 : (∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), vonMangoldt k / (k:ℝ)) +
      ∑ k ∈ (Finset.Ioc U K).filter (fun k => ¬ k.Coprime q), vonMangoldt k / (k:ℝ) =
      ∑ k ∈ Finset.Ioc U K, vonMangoldt k / (k:ℝ) :=
    Finset.sum_filter_add_sum_filter_not (Finset.Ioc U K) (fun k => k.Coprime q) (fun k => vonMangoldt k / (k:ℝ))
  linarith

theorem kq_Ecoef_cop (U q k : ℕ) (hk : k.Coprime q) : Ecoef U q k = Ecoef U q 1 := by
  have hset : (Finset.Icc 1 U).filter (fun d => q ∣ d*k) = (Finset.Icc 1 U).filter (fun d => q ∣ d*1) := by
    apply Finset.filter_congr
    intro d _
    rw [mul_one]
    exact Nat.Coprime.dvd_mul_right hk.symm
  unfold Ecoef
  rw [hset]

/-- the main-term coefficient dominates the resonance coefficient at `k = 1` -/
theorem kq_kap_low (U K q : ℕ) :
    |Ecoef U q 1| * ∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), vonMangoldt k / (k:ℝ) ≤
      kap U K q := by
  unfold kap
  rw [Finset.mul_sum]
  calc ∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), |Ecoef U q 1| * (vonMangoldt k / (k:ℝ))
      = ∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), vonMangoldt k / (k:ℝ) * |Ecoef U q k| := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [kq_Ecoef_cop U q k (Finset.mem_filter.mp hk).2, mul_comm]
    _ ≤ ∑ k ∈ Finset.Ioc U K, vonMangoldt k / (k:ℝ) * |Ecoef U q k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => mul_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)) (abs_nonneg _))

/-- the amplitude against the main-term coefficient, with explicit parameters -/
theorem kq_combine {q : ℕ} (hq : 0 < q) (U L Q K : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K) (hL : 1 ≤ L) (hLQ : L ≤ Q)
    (hUq : 2*(U*q) ≤ L) {e : ℝ} (he : (U:ℝ)*(2*(q.divisors.card:ℝ)^2/(L:ℝ)) ≤ e)
    (hlog : Real.log ((Q:ℝ)/(L:ℝ)) ≤ 4*(Real.log (K:ℝ) - Real.log (U:ℝ) - 7 -
      Real.log (q:ℝ) / Real.log 2 * Real.log (K:ℝ) / (U:ℝ))) :
    ‖Dq q Q (betaT U L Q)‖ ≤ 4 * kap U K q + e := by
  have h1 := kq_Dq_est hq U L Q hL hLQ hUq
  have h2 := kq_cop_sum q U K hq hU hUK
  have h3 := kq_kap_low U K q
  have hE : 0 ≤ |Ecoef U q 1| := abs_nonneg _
  have h4 : Real.log ((Q:ℝ)/(L:ℝ)) * |Ecoef U q 1| ≤ 4 * kap U K q := by
    calc Real.log ((Q:ℝ)/(L:ℝ)) * |Ecoef U q 1|
        ≤ (4 * ∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), vonMangoldt k / (k:ℝ)) * |Ecoef U q 1| :=
          mul_le_mul_of_nonneg_right (by linarith) hE
      _ = 4 * (|Ecoef U q 1| * ∑ k ∈ (Finset.Ioc U K).filter (fun k => k.Coprime q), vonMangoldt k / (k:ℝ)) := by
          ring
      _ ≤ 4 * kap U K q := by linarith
  linarith

/-- sizes of the parameters of the cell -/
theorem kq_sizes (n : ℕ) (h3 : (3:ℝ) ≤ (n:ℝ)^(1/16:ℝ)) (hx1 : (1:ℝ) ≤ n) :
    (pU n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) ∧ (n:ℝ)^(1/16:ℝ)/2 ≤ (pU n : ℝ) ∧
    (pB2 n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) ∧ (n:ℝ)^(1/3:ℝ)/2 ≤ (pB2 n : ℝ) ∧ (n:ℝ)^(1/3:ℝ) < (pB2 n : ℝ) + 1 ∧
    (pA0 n : ℝ) ≤ (n:ℝ)^(1/2:ℝ) ∧ pB2 n ≤ pA0 n ∧
    (n:ℝ)^(2/3:ℝ)/2 ≤ ((n / pB2 n : ℕ) : ℝ) ∧ ((n / pB2 n : ℕ) : ℝ) ≤ (n:ℝ) := by
  have hx0 : (0:ℝ) < n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hU_le : (pU n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
  have hU_gt : (n:ℝ)^(1/16:ℝ) < (pU n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_le : (pB2 n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have hL_gt : (n:ℝ)^(1/3:ℝ) < (pB2 n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ_le : (pA0 n : ℝ) ≤ (n:ℝ)^(1/2:ℝ) := Nat.floor_le (hp _).le
  have h3a : (3:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := h3.trans (hmono (by norm_num))
  have hU_half : (n:ℝ)^(1/16:ℝ)/2 ≤ (pU n : ℝ) := by linarith
  have hL_half : (n:ℝ)^(1/3:ℝ)/2 ≤ (pB2 n : ℝ) := by linarith
  have hL0r : (0:ℝ) < (pB2 n : ℝ) := by linarith
  have hL1 : 1 ≤ pB2 n := by exact_mod_cast hL0r
  have hLQ : pB2 n ≤ pA0 n := Nat.floor_le_floor (hmono (by norm_num))
  have hK_le : ((n / pB2 n : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.div_le_self n (pB2 n)
  have hK_gt : (n:ℝ)^(2/3:ℝ) < ((n / pB2 n : ℕ) : ℝ) + 1 := by
    have h1 : (n:ℝ) < ((n / pB2 n : ℕ) : ℝ) * (pB2 n : ℝ) + (pB2 n : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add (show 0 < pB2 n by omega) (a := n)
    have h2 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    by_contra hcon
    have hcon' : ((n / pB2 n : ℕ) : ℝ) + 1 ≤ (n:ℝ)^(2/3:ℝ) := not_lt.mp hcon
    have h4 : (((n / pB2 n : ℕ) : ℝ) + 1) * (pB2 n : ℝ) ≤ (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) :=
      mul_le_mul hcon' hL_le (Nat.cast_nonneg _) (hp _).le
    linarith
  have h23 : (3:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := h3.trans (hmono (by norm_num))
  have hK_half : (n:ℝ)^(2/3:ℝ)/2 ≤ ((n / pB2 n : ℕ) : ℝ) := by linarith
  exact ⟨hU_le, hU_half, hL_le, hL_half, hL_gt, hQ_le, hLQ, hK_half, hK_le⟩

/-- the conditions on the parameters as natural numbers -/
theorem kq_nat_facts (n q : ℕ) (h3 : (3:ℝ) ≤ (n:ℝ)^(1/16:ℝ)) (hx1 : (1:ℝ) ≤ n)
    (hqn : (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ)) :
    1 ≤ pU n ∧ pU n ≤ n / pB2 n ∧ 1 ≤ pB2 n ∧ 2*(pU n * q) ≤ pB2 n := by
  obtain ⟨hU_le, hU_half, hL_le, hL_half, hL_gt, -, -, -, -⟩ := kq_sizes n h3 hx1
  have hx0 : (0:ℝ) < n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have h3a : (3:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := h3.trans (hmono (by norm_num))
  have hU0r : (0:ℝ) < (pU n : ℝ) := by linarith
  have hL0r : (0:ℝ) < (pB2 n : ℝ) := by linarith
  have hU1 : 1 ≤ pU n := by exact_mod_cast hU0r
  have hL1 : 1 ≤ pB2 n := by exact_mod_cast hL0r
  have h980 : (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/20:ℝ) = (n:ℝ)^(9/80:ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hUqr : (pU n : ℝ) * q ≤ (n:ℝ)^(9/80:ℝ) := by
    rw [← h980]
    exact mul_le_mul hU_le hqn (Nat.cast_nonneg _) (hp _).le
  have h53 : (3:ℝ) ≤ (n:ℝ)^(53/240:ℝ) := h3.trans (hmono (by norm_num))
  have h1y : (1:ℝ) ≤ (n:ℝ)^(9/80:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h3y : 3 * (n:ℝ)^(9/80:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    calc 3 * (n:ℝ)^(9/80:ℝ) ≤ (n:ℝ)^(53/240:ℝ) * (n:ℝ)^(9/80:ℝ) := mul_le_mul_of_nonneg_right h53 (hp _).le
      _ = (n:ℝ)^(1/3:ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
  have hUq : 2*(pU n * q) ≤ pB2 n := by
    have h : (2:ℝ)*((pU n : ℝ) * q) < (pB2 n : ℝ) := by linarith
    exact_mod_cast h.le
  have hUK : pU n ≤ n / pB2 n := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h : (pU n : ℝ) * (pB2 n : ℝ) ≤ (n:ℝ) := by
      calc (pU n : ℝ) * (pB2 n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/3:ℝ) :=
            mul_le_mul hU_le hL_le (Nat.cast_nonneg _) (hp _).le
        _ = (n:ℝ)^(19/48:ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
        _ ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
        _ = (n:ℝ) := Real.rpow_one _
    exact_mod_cast h
  exact ⟨hU1, hUK, hL1, hUq⟩

/-- the error term against the power saving -/
theorem kq_err_fact (n q : ℕ) (Cd : ℝ) (hCd : 0 ≤ Cd) (h3 : (3:ℝ) ≤ (n:ℝ)^(1/16:ℝ)) (hx1 : (1:ℝ) ≤ n)
    (g2 : 4*Cd ≤ (n:ℝ)^(1/48:ℝ)) (hd : (q.divisors.card:ℝ)^2 ≤ Cd * q) (hqn : (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ)) :
    (pU n : ℝ)*(2*(q.divisors.card:ℝ)^2/(pB2 n : ℝ)) ≤ (n:ℝ)^(-(1/5):ℝ) := by
  obtain ⟨hU_le, -, -, hL_half, -, -, -, -, -⟩ := kq_sizes n h3 hx1
  have hx0 : (0:ℝ) < n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hL0r : (0:ℝ) < (pB2 n : ℝ) := lt_of_lt_of_le (div_pos (hp _) (by norm_num)) hL_half
  have h980 : (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/20:ℝ) = (n:ℝ)^(9/80:ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hd2 : (q.divisors.card:ℝ)^2 ≤ Cd * (n:ℝ)^(1/20:ℝ) := hd.trans (mul_le_mul_of_nonneg_left hqn hCd)
  rw [← mul_div_assoc, div_le_iff₀ hL0r]
  have t1 : (pU n : ℝ) * (2*(q.divisors.card:ℝ)^2) ≤ (n:ℝ)^(1/16:ℝ) * (2*(Cd*(n:ℝ)^(1/20:ℝ))) :=
    mul_le_mul hU_le (by linarith) (by positivity) (hp _).le
  have t2 : (n:ℝ)^(1/16:ℝ) * (2*(Cd*(n:ℝ)^(1/20:ℝ))) = 2*Cd*(n:ℝ)^(9/80:ℝ) := by
    rw [← h980]
    ring
  have t3 : 4*Cd*(n:ℝ)^(9/80:ℝ) ≤ (n:ℝ)^(2/15:ℝ) := by
    calc 4*Cd*(n:ℝ)^(9/80:ℝ) ≤ (n:ℝ)^(1/48:ℝ)*(n:ℝ)^(9/80:ℝ) := mul_le_mul_of_nonneg_right g2 (hp _).le
      _ = (n:ℝ)^(2/15:ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
  have t4 : (n:ℝ)^(-(1/5):ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(2/15:ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have t5 : (n:ℝ)^(-(1/5):ℝ) * ((n:ℝ)^(1/3:ℝ)/2) ≤ (n:ℝ)^(-(1/5):ℝ) * (pB2 n : ℝ) :=
    mul_le_mul_of_nonneg_left hL_half (hp _).le
  linarith

/-- the logarithm of the divisor range against the logarithmic sum over the prime powers -/
theorem kq_logs (n q : ℕ) (h3 : (3:ℝ) ≤ (n:ℝ)^(1/16:ℝ)) (hx1 : (1:ℝ) ≤ n)
    (g1 : 2*Real.log (n:ℝ) ≤ (n:ℝ)^(1/32:ℝ)) (g4 : (16:ℝ) ≤ Real.log (n:ℝ)) (hq : 1 ≤ q)
    (hqn : (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ)) :
    Real.log ((pA0 n : ℝ)/(pB2 n : ℝ)) ≤ 4*(Real.log ((n / pB2 n : ℕ) : ℝ) - Real.log (pU n : ℝ) - 7 -
      Real.log (q:ℝ) / Real.log 2 * Real.log ((n / pB2 n : ℕ) : ℝ) / (pU n : ℝ)) := by
  obtain ⟨hU_le, hU_half, -, hL_half, -, hQ_le, hLQ, hK_half, hK_le⟩ := kq_sizes n h3 hx1
  have hx0 : (0:ℝ) < n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog2a := Real.log_two_gt_d9
  have hlog2b := Real.log_two_lt_d9
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith
  have hU0r : (0:ℝ) < (pU n : ℝ) := lt_of_lt_of_le (div_pos (hp _) (by norm_num)) hU_half
  have hL0r : (0:ℝ) < (pB2 n : ℝ) := lt_of_lt_of_le (div_pos (hp _) (by norm_num)) hL_half
  have hQ0r : (0:ℝ) < (pA0 n : ℝ) := lt_of_lt_of_le hL0r (by exact_mod_cast hLQ)
  have hK0r : (0:ℝ) < ((n / pB2 n : ℕ) : ℝ) := lt_of_lt_of_le (div_pos (hp _) (by norm_num)) hK_half
  have lQ : Real.log (pA0 n : ℝ) ≤ 1/2 * Real.log (n:ℝ) := by
    have h := Real.log_le_log hQ0r hQ_le
    rwa [Real.log_rpow hx0] at h
  have lL : 1/3 * Real.log (n:ℝ) - Real.log 2 ≤ Real.log (pB2 n : ℝ) := by
    have h := Real.log_le_log (div_pos (hp (1/3)) (by norm_num)) hL_half
    rwa [Real.log_div (hp _).ne' (by norm_num), Real.log_rpow hx0] at h
  have lU : Real.log (pU n : ℝ) ≤ 1/16 * Real.log (n:ℝ) := by
    have h := Real.log_le_log hU0r hU_le
    rwa [Real.log_rpow hx0] at h
  have lK1 : 2/3 * Real.log (n:ℝ) - Real.log 2 ≤ Real.log ((n / pB2 n : ℕ) : ℝ) := by
    have h := Real.log_le_log (div_pos (hp (2/3)) (by norm_num)) hK_half
    rwa [Real.log_div (hp _).ne' (by norm_num), Real.log_rpow hx0] at h
  have lK2 : Real.log ((n / pB2 n : ℕ) : ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log hK0r hK_le
  have lK0 : 0 ≤ Real.log ((n / pB2 n : ℕ) : ℝ) := by linarith
  have lq1 : Real.log (q:ℝ) ≤ Real.log (n:ℝ) := by
    have h1 := Real.log_le_log (by linarith) hqn
    rw [Real.log_rpow hx0] at h1
    linarith
  have h4lx : 4*(Real.log (n:ℝ))^2 ≤ (n:ℝ)^(1/16:ℝ) := by
    have h1 : (2*Real.log (n:ℝ))^2 ≤ ((n:ℝ)^(1/32:ℝ))^2 := pow_le_pow_left₀ (by linarith) g1 2
    have h2 : ((n:ℝ)^(1/32:ℝ))^2 = (n:ℝ)^(1/16:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rw [h2] at h1
    linarith
  have hT : Real.log (q:ℝ) / Real.log 2 * Real.log ((n / pB2 n : ℕ) : ℝ) / (pU n : ℝ) ≤ 1 := by
    rw [div_le_one hU0r]
    have h1 : Real.log (q:ℝ) / Real.log 2 ≤ 2 * Real.log (n:ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      linarith [mul_nonneg (show (0:ℝ) ≤ Real.log (n:ℝ) by linarith) (show (0:ℝ) ≤ 2*Real.log 2 - 1 by linarith)]
    have h2 : Real.log (q:ℝ) / Real.log 2 * Real.log ((n / pB2 n : ℕ) : ℝ) ≤
        2 * Real.log (n:ℝ) * Real.log (n:ℝ) := mul_le_mul h1 lK2 lK0 (by linarith)
    linarith
  rw [Real.log_div hQ0r.ne' hL0r.ne']
  linarith

/-- INTERFACE (main-term coefficients, the GRH amplitude) -/
theorem Dq_small (hGRH : GRHyp) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) →
    ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n))‖ ≤ 4 * kap (pU n) (n/pB2 n) q + (n:ℝ)^(-(1/5):ℝ) := by
  obtain ⟨Cd, hCd1, hCd⟩ := divisorPower 2 (by norm_num)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, 2*Real.log x ≤ x^(1/32:ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/32 by norm_num)).bound (show (0:ℝ) < 1/2 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, 4*Cd ≤ x^(1/48:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev3 : ∀ᶠ x : ℝ in atTop, (3:ℝ) ≤ x^(1/16:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev4 : ∀ᶠ x : ℝ in atTop, (16:ℝ) ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev : ∀ᶠ x : ℝ in atTop, 2*Real.log x ≤ x^(1/32:ℝ) ∧ 4*Cd ≤ x^(1/48:ℝ) ∧ (3:ℝ) ≤ x^(1/16:ℝ) ∧
      (16:ℝ) ≤ Real.log x ∧ 10 ≤ x :=
    ev1.and (ev2.and (ev3.and (ev4.and (eventually_ge_atTop 10))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨N₀, fun n hn q hq hqn => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hN₀ n hn
  have hx1 : (1:ℝ) ≤ n := by linarith
  obtain ⟨hU1, hUK, hL1, hUq⟩ := kq_nat_facts n q g3 hx1 hqn
  obtain ⟨-, -, -, -, -, -, hLQ, -, -⟩ := kq_sizes n g3 hx1
  have hF3 := kq_err_fact n q Cd (by linarith) g3 hx1 g2 (hCd q hq) hqn
  have hF4 := kq_logs n q g3 hx1 g1 g4 hq hqn
  exact kq_combine hq (pU n) (pB2 n) (pA0 n) (n / pB2 n) hU1 hUK hL1 hLQ hUq hF3 hF4

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- INTERFACE (main-term coefficients, assembled) -/
theorem Kq_bound (hGRH : GRHyp) (hRH : RiemannHypothesis) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q → q ≤ pB2 n →
    Kq n q ≤ (n:ℝ)^(1/250:ℝ)/q ∧
    ((q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) → Kq n q ≤ 6/(q*(1 + Real.log n)^4) + (n:ℝ)^(-(1/5):ℝ)) := by
  obtain ⟨Nd, hDs⟩ := Dq_small hGRH
  obtain ⟨Nm, hmob⟩ := kap_mob hRH 4
  obtain ⟨Cd, hCd1, hCd⟩ := divisorPower 4000 (by norm_num)
  obtain ⟨T, hT, htot⟩ := GoldbachDensity.totient_ratio_bound (show (0:ℝ) < 1/2000 by norm_num)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, Cd ≤ x := eventually_ge_atTop _
  have ev2 : ∀ᶠ x : ℝ in atTop, T ≤ x^(1/2000:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev3 : ∀ᶠ x : ℝ in atTop, 3*Real.log x ≤ x^(1/6000:ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/6000 by norm_num)).bound (show (0:ℝ) < 1/3 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith
  have ev4 : ∀ᶠ x : ℝ in atTop, (2:ℝ) ≤ x^(3/2000:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop, (1:ℝ) ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev : ∀ᶠ x : ℝ in atTop, Cd ≤ x ∧ T ≤ x^(1/2000:ℝ) ∧ 3*Real.log x ≤ x^(1/6000:ℝ) ∧
      (2:ℝ) ≤ x^(3/2000:ℝ) ∧ (1:ℝ) ≤ Real.log x ∧ 10 ≤ x :=
    ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (eventually_ge_atTop 10)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨max N₀ (max Nd Nm), fun n hnN q hq hqQ => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hnNd : Nd ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hnNm : Nm ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hN₀ n hnN0
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hn10 : 10 ≤ n := by exact_mod_cast g6
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpow_le {a : ℝ} (ha : a ≤ 1) : (n:ℝ)^a ≤ (n:ℝ) := by
    have h := hmono ha
    rwa [Real.rpow_one] at h
  have hq0 : 0 < q := hq
  have hqr0 : (0:ℝ) < q := by exact_mod_cast hq
  -- sizes
  have hL_le : (pB2 n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have hQ_le : (pA0 n : ℝ) ≤ (n:ℝ)^(1/2:ℝ) := Nat.floor_le (hp _).le
  have hU_le : (pU n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
  have hqn : (q:ℝ) ≤ (n:ℝ) := by
    have h1 : (q:ℝ) ≤ (pB2 n : ℝ) := by exact_mod_cast hqQ
    exact h1.trans (hL_le.trans (hpow_le (by norm_num)))
  have hqn' : q ≤ n := by exact_mod_cast hqn
  have hQnr : (pA0 n : ℝ) ≤ (n:ℝ) := hQ_le.trans (hpow_le (by norm_num))
  have hQn : pA0 n ≤ n := by exact_mod_cast hQnr
  have hUn : pU n ≤ n := by exact_mod_cast hU_le.trans (hpow_le (by norm_num))
  -- the divisor bound
  have hdiv (a : ℕ) (ha : a ≤ n) : (a.divisors.card:ℝ) ≤ (n:ℝ)^(1/2000:ℝ) := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
      exact (hp _).le
    · have h1 := hCd a h
      have h2 : (a.divisors.card:ℝ)^4000 ≤ (n:ℝ)^2 := by
        calc (a.divisors.card:ℝ)^4000 ≤ Cd*a := h1
          _ ≤ (n:ℝ)*(n:ℝ) := mul_le_mul g1 (by exact_mod_cast ha) (Nat.cast_nonneg _) hx0.le
          _ = (n:ℝ)^2 := by ring
      have h3 : ((n:ℝ)^(1/2000:ℝ))^4000 = (n:ℝ)^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
        norm_num
      rw [← h3] at h2
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (hp _).le (by norm_num)).mp h2
  have hdq : (q.divisors.card:ℝ) ≤ (n:ℝ)^(1/2000:ℝ) := hdiv q hqn'
  -- the amplitude of the module, trivial bound
  have hτ0 : (0:ℝ) ≤ (n:ℝ)^(1/2000:ℝ) := (hp _).le
  have hβ : ∀ a, ‖betaT (pU n) (pB2 n) (pA0 n) a‖ ≤ (n:ℝ)^(1/2000:ℝ) := by
    intro a
    by_cases ha : pB2 n < a ∧ a ≤ pA0 n
    · exact (betaT_norm _ _ _ a).trans (hdiv a (ha.2.trans hQn))
    · unfold betaT
      rw [ite_eq_right ha, norm_zero]
      exact hτ0
  have hD := Dq_bound htot hT (show (0:ℝ) < 1/2000 by norm_num) hq0 hτ0 hβ (N := pA0 n)
  have hlog0 : 0 ≤ Real.log ((pA0 n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (pA0 n)])
  have hlog1 : 1 + Real.log ((pA0 n : ℝ) + 1) ≤ (n:ℝ)^(1/2000:ℝ) := by
    have h1 : (pA0 n : ℝ) + 1 ≤ 2*(n:ℝ) := by linarith
    have h2 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (pA0 n)]) h1
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2
    have h3 := Real.log_two_lt_d9
    have h4 : (n:ℝ)^(1/6000:ℝ) ≤ (n:ℝ)^(1/2000:ℝ) := hmono (by norm_num)
    linarith
  have hTq : T*(q:ℝ)^(1/2000:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
    have h1 : (q:ℝ)^(1/2000:ℝ) ≤ (n:ℝ)^(1/2000:ℝ) := Real.rpow_le_rpow hqr0.le hqn (by norm_num)
    calc T*(q:ℝ)^(1/2000:ℝ) ≤ (n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(1/2000:ℝ) :=
          mul_le_mul g2 h1 (Real.rpow_nonneg hqr0.le _) (hp _).le
      _ = (n:ℝ)^(1/1000:ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
  have hDq : ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n))‖ ≤ (n:ℝ)^(1/400:ℝ)/q := by
    apply hD.trans
    have hnn : 0 ≤ (n:ℝ)^(1/2000:ℝ)*(1+Real.log ((pA0 n:ℝ)+1)) := mul_nonneg (hp _).le (by linarith)
    have h1 : T*(q:ℝ)^(1/2000:ℝ)*((n:ℝ)^(1/2000:ℝ)*(1+Real.log ((pA0 n:ℝ)+1))) ≤
        (n:ℝ)^(1/1000:ℝ)*((n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(1/2000:ℝ)) :=
      mul_le_mul hTq (mul_le_mul_of_nonneg_left hlog1 (hp _).le) hnn (hp _).le
    have hnn2 : 0 ≤ T*(q:ℝ)^(1/2000:ℝ)*((n:ℝ)^(1/2000:ℝ)*(1+Real.log ((pA0 n:ℝ)+1)))/q :=
      div_nonneg (mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hqr0.le _)) hnn) hqr0.le
    have h2 : (q.divisors.card:ℝ) * (T*(q:ℝ)^(1/2000:ℝ)*((n:ℝ)^(1/2000:ℝ)*(1+Real.log ((pA0 n:ℝ)+1)))/q) ≤
        (n:ℝ)^(1/2000:ℝ) * ((n:ℝ)^(1/1000:ℝ)*((n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(1/2000:ℝ))/q) :=
      mul_le_mul hdq (div_le_div_of_nonneg_right h1 hqr0.le) hnn2 (hp _).le
    have e : (n:ℝ)^(1/2000:ℝ) * ((n:ℝ)^(1/1000:ℝ)*((n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(1/2000:ℝ))) = (n:ℝ)^(1/400:ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    apply h2.trans_eq
    rw [← mul_div_assoc, e]
  -- the elementary main-term coefficient, trivial bound
  have hLL0 : (0:ℝ) ≤ 1 + Real.log (n:ℝ) := by linarith
  have hLL1 : 1 + Real.log (n:ℝ) ≤ (n:ℝ)^(1/6000:ℝ) := by linarith
  have hLL3 : (1 + Real.log (n:ℝ))^3 ≤ (n:ℝ)^(1/2000:ℝ) := by
    have h1 := pow_le_pow_left₀ hLL0 hLL1 3
    have h2 : ((n:ℝ)^(1/6000:ℝ))^3 = (n:ℝ)^(1/2000:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [h2] at h1
  have hk1 := kap_triv n (pU n) (n / pA0 n) q (by omega) (Nat.div_le_self n (pA0 n)) hUn hq
  have hkap : kap (pU n) (n / pA0 n) q ≤ (n:ℝ)^(1/1000:ℝ)/q := by
    apply hk1.trans
    apply div_le_div_of_nonneg_right _ hqr0.le
    calc (q.divisors.card:ℝ) * (1 + Real.log (n:ℝ))^3 ≤ (n:ℝ)^(1/2000:ℝ) * (n:ℝ)^(1/2000:ℝ) :=
          mul_le_mul hdq hLL3 (pow_nonneg hLL0 3) (hp _).le
      _ = (n:ℝ)^(1/1000:ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
  have hpart1 : Kq n q ≤ (n:ℝ)^(1/250:ℝ)/q := by
    unfold Kq
    have h1 : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1/400:ℝ) := hmono (by norm_num)
    have h2 : 2*(n:ℝ)^(1/400:ℝ) ≤ (n:ℝ)^(1/250:ℝ) := by
      calc 2*(n:ℝ)^(1/400:ℝ) ≤ (n:ℝ)^(3/2000:ℝ)*(n:ℝ)^(1/400:ℝ) := mul_le_mul_of_nonneg_right g4 (hp _).le
        _ = (n:ℝ)^(1/250:ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
    calc ‖Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n))‖ + kap (pU n) (n / pA0 n) q
        ≤ (n:ℝ)^(1/400:ℝ)/q + (n:ℝ)^(1/1000:ℝ)/q := by linarith
      _ = ((n:ℝ)^(1/400:ℝ) + (n:ℝ)^(1/1000:ℝ))/q := by rw [add_div]
      _ ≤ (n:ℝ)^(1/250:ℝ)/q := div_le_div_of_nonneg_right (by linarith) hqr0.le
  refine ⟨hpart1, fun hsmall => ?_⟩
  -- small denominators
  have hd := hDs n hnNd q hq hsmall
  have hm1 := hmob n hnNm q hq hsmall (n / pB2 n) (Nat.div_le_self n (pB2 n))
  have hm2 := hmob n hnNm q hq hsmall (n / pA0 n) (Nat.div_le_self n (pA0 n))
  have hw : (0:ℝ) ≤ 1/((q:ℝ)*(1 + Real.log (n:ℝ))^4) :=
    div_nonneg zero_le_one (mul_nonneg hqr0.le (pow_nonneg hLL0 4))
  have e6 : 6/((q:ℝ)*(1 + Real.log (n:ℝ))^4) = 6*(1/((q:ℝ)*(1 + Real.log (n:ℝ))^4)) := by ring
  unfold Kq
  linarith

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

-- model_small (h_model): uses the two interface lemmas typeI_eval (at b = 0) and kap_mob (with A = 1), no other;
-- this part has to come after both. Route: Parseval modulo W for the class sums, so that only the mean square
-- of the exponential sum over the fractions j/W is needed.

/-- the modulus of the model is positive -/
theorem mdl_W_pos (n : ℕ) : 0 < modelW n := Nat.lcmUpto_pos _

/-- Chebyshev: the least common multiple of the integers up to `x` is at most `8^x` for large `x` -/
theorem mdl_lcm_le (x : ℕ) (hx : 20736 ≤ x) : Real.log (Nat.lcmUpto x) ≤ 3 * Real.log 2 * x := by
  have hx' : (20736:ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hx0 : (0:ℝ) ≤ x := by linarith
  have h1 := Chebyshev.psi_le hx1
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (x:ℝ)^(1/4:ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg hx0 _
  have ht4 : t^4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hlog : Real.log x ≤ 4*t := by
    have h := Real.log_le_rpow_div hx0 (show (0:ℝ) < 1/4 by norm_num)
    rw [← ht] at h
    linarith
  have hsq : Real.sqrt (x:ℝ) = t^2 := by
    rw [← ht4, show t^4 = (t^2)^2 by ring, Real.sqrt_sq (by positivity)]
  have ht12 : 12 ≤ t := by
    by_contra hc
    have hc' : t < 12 := not_le.mp hc
    have h5 : t^4 < 12^4 := pow_lt_pow_left₀ hc' ht0 (by norm_num)
    rw [ht4] at h5
    norm_num at h5
    linarith
  have hl2 := Real.log_two_gt_d9
  rw [hsq, h4] at h1
  have h5 : 2 * t^2 * Real.log x ≤ 2 * t^2 * (4*t) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have h7 : 8 ≤ Real.log 2 * t := by
    have := mul_le_mul hl2.le ht12 (by norm_num) (by linarith)
    linarith
  have h8 : 0 ≤ t^3 := by positivity
  have h9 := mul_le_mul_of_nonneg_right h7 h8
  have h6 : 2 * t^2 * (4*t) ≤ Real.log 2 * x := by
    rw [← ht4]
    linarith
  linarith

/-- the logarithmic parameter of the model is large -/
theorem mdl_log_large (X : ℕ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → X ≤ Nat.log 2 (n+2)/64 := by
  refine ⟨2^(X*64), fun n hn => ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  exact Nat.le_log_of_pow_le (by norm_num) (hn.trans (by omega))

/-- the modulus of the model is at most `n^(1/20)` -/
theorem mdl_W_le : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (modelW n : ℝ) ≤ (n:ℝ)^(1/20:ℝ) := by
  obtain ⟨N1, hN1⟩ := mdl_log_large 20736
  refine ⟨max N1 (2^15), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2^15 ≤ n := le_trans (le_max_right _ _) hn
  have hx := hN1 n hn1
  have h1 : Real.log (modelW n) ≤ 3 * Real.log 2 * ((Nat.log 2 (n+2)/64 : ℕ) : ℝ) := mdl_lcm_le _ hx
  have hn2' : (2:ℝ)^(15:ℕ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) hn2'
  have hWpos : (0:ℝ) < modelW n := by exact_mod_cast mdl_W_pos n
  rw [Real.le_rpow_iff_log_le hWpos hnpos]
  have h2 : ((Nat.log 2 (n+2)/64 : ℕ) : ℝ) ≤ (Nat.log 2 (n+2) : ℝ)/64 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (Nat.log 2 (n+2)) 64
  have h3 : (Nat.log 2 (n+2) : ℝ) * Real.log 2 ≤ Real.log ((n:ℝ)+2) := by
    have h := Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
    have h' : (2:ℝ)^(Nat.log 2 (n+2)) ≤ (n:ℝ)+2 := by exact_mod_cast h
    have h'' := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at h''
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7 : 15 * Real.log 2 ≤ Real.log n := by
    have h8 := Real.log_le_log (by positivity) hn2'
    rw [Real.log_pow] at h8
    push_cast at h8
    exact h8
  have h4 : Real.log ((n:ℝ)+2) ≤ 16/15 * Real.log n := by
    have h5 : (n:ℝ)+2 ≤ 2*n := by
      have : (2:ℝ) ≤ (2:ℝ)^(15:ℕ) := by norm_num
      linarith
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by norm_num) hnpos.ne'] at h6
    linarith
  calc Real.log (modelW n) ≤ 3 * Real.log 2 * ((Nat.log 2 (n+2)/64 : ℕ) : ℝ) := h1
    _ ≤ 3 * Real.log 2 * ((Nat.log 2 (n+2) : ℝ)/64) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 3/64 * ((Nat.log 2 (n+2) : ℝ) * Real.log 2) := by ring
    _ ≤ 3/64 * Real.log ((n:ℝ)+2) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 3/64 * (16/15 * Real.log n) := mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ = 1/20 * Real.log n := by ring

/-- Parseval for the residue classes modulo `W` of a finite sequence -/
theorem mdl_parseval (W N : ℕ) (hW : 0 < W) (v : ℕ → ℝ) :
    ∑ r ∈ Finset.range W, (∑ m ∈ (Finset.range N).filter (fun m => m % W = r), v m)^2 =
      (∑ j ∈ Finset.range W, ‖∑ m ∈ Finset.range N, ((v m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W))‖^2) / W := by
  classical
  have : NeZero W := ⟨hW.ne'⟩
  have hW0 : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  let x : ZMod W → ℂ := fun k => ∑ m ∈ (Finset.range N).filter (fun m : ℕ => (m : ZMod W) = k), ((v m : ℝ) : ℂ)
  have hbij (F : ZMod W → ℝ) : ∑ k : ZMod W, F k = ∑ j ∈ Finset.range W, F (j : ZMod W) := by
    symm
    apply Finset.sum_bij (fun (h : ℕ) _ => (h:ZMod W))
    · intro h _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have := (ZMod.natCast_eq_natCast_iff' a b W).mp hab
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha), Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at this
    · intro y _
      exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
    · intro h _; rfl
  have hchar (j m : ℕ) : (ZMod.stdAddChar ((j:ZMod W)*(m:ZMod W)) : ℂ) = ee ((m:ℝ)*((j:ℝ)/W)) := by
    rw [← Nat.cast_mul, std_nat]
    unfold ee
    congr 1
    push_cast
    ring
  have hin (j : ℕ) : ∑ k : ZMod W, ZMod.stdAddChar ((j:ZMod W)*k) * x k =
      ∑ m ∈ Finset.range N, ((v m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W)) := by
    rw [← Finset.sum_fiberwise (Finset.range N) (fun m : ℕ => (m : ZMod W))
      (fun m => ((v m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W)))]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [x]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmk := (Finset.mem_filter.mp hm).2
    rw [← hmk, hchar]
    ring
  have hx (r : ℕ) (hr : r ∈ Finset.range W) : ‖x (r : ZMod W)‖^2 =
      (∑ m ∈ (Finset.range N).filter (fun m => m % W = r), v m)^2 := by
    have h1 : x (r : ZMod W) = ((∑ m ∈ (Finset.range N).filter (fun m => m % W = r), v m : ℝ) : ℂ) := by
      dsimp only [x]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      apply Finset.filter_congr
      intro m _
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hP := add_parseval x
  have e0 : ∑ h : ZMod W, ‖∑ k : ZMod W, ZMod.stdAddChar (h*k) * x k‖^2 =
      ∑ j ∈ Finset.range W, ‖∑ k : ZMod W, ZMod.stdAddChar ((j:ZMod W)*k) * x k‖^2 := hbij _
  have e1 : ∑ k : ZMod W, ‖x k‖^2 = ∑ j ∈ Finset.range W, ‖x (j : ZMod W)‖^2 := hbij _
  have e2 : ∑ j ∈ Finset.range W, ‖x (j : ZMod W)‖^2 =
      ∑ r ∈ Finset.range W, (∑ m ∈ (Finset.range N).filter (fun m => m % W = r), v m)^2 :=
    Finset.sum_congr rfl hx
  have e3 : ∑ j ∈ Finset.range W, ‖∑ k : ZMod W, ZMod.stdAddChar ((j:ZMod W)*k) * x k‖^2 =
      ∑ j ∈ Finset.range W, ‖∑ m ∈ Finset.range N, ((v m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W))‖^2 :=
    Finset.sum_congr rfl (fun j _ => by rw [hin j])
  rw [e0, e1, e2, e3] at hP
  rw [eq_div_iff hW0, hP]
  ring

/-- the sum of the inverse squares of the reduced denominators of the fractions `j/W` -/
theorem mdl_gcd_sum (W : ℕ) (hW : 0 < W) :
    ∑ j ∈ Finset.range W, 1/(((W / Nat.gcd j W : ℕ) : ℝ))^2 ≤ 1 + Real.log ((W:ℝ)+1) := by
  classical
  have hmaps : ∀ j ∈ Finset.range W, W / Nat.gcd j W ∈ W.divisors := by
    intro j _
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j W), hW.ne'⟩
  have hsplit : ∑ j ∈ Finset.range W, 1/(((W / Nat.gcd j W : ℕ) : ℝ))^2 =
      ∑ q ∈ W.divisors, ∑ j ∈ (Finset.range W).filter (fun j => W / Nat.gcd j W = q),
        1/(((W / Nat.gcd j W : ℕ) : ℝ))^2 :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hsplit]
  have hfib : ∀ q ∈ W.divisors, ∑ j ∈ (Finset.range W).filter (fun j => W / Nat.gcd j W = q),
      1/(((W / Nat.gcd j W : ℕ) : ℝ))^2 ≤ (q:ℝ)⁻¹ := by
    intro q hq
    have hqW : q ∣ W := (Nat.mem_divisors.mp hq).1
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqW hW
    have hq0' : (0:ℝ) < q := by exact_mod_cast hq0
    have hd0 : 0 < W / q := Nat.div_pos (Nat.le_of_dvd hW hqW) hq0
    have hWq : q * (W / q) = W := Nat.mul_div_cancel' hqW
    have hgcd : ∀ j : ℕ, W / Nat.gcd j W = q → W / q = Nat.gcd j W := by
      intro j hj
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right j W)
      rw [hj] at h1
      exact Nat.div_eq_of_eq_mul_left hq0 h1.symm
    have hcard : ((Finset.range W).filter (fun j => W / Nat.gcd j W = q)).card ≤ q := by
      calc ((Finset.range W).filter (fun j => W / Nat.gcd j W = q)).card
          ≤ (Finset.range q).card := by
            apply Finset.card_le_card_of_injOn (fun j => j / (W / q))
            · intro j hj
              have hj' := (Finset.mem_filter.mp hj).1
              refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
              show j / (W / q) < q
              rw [Nat.div_lt_iff_lt_mul hd0, hWq]
              exact Finset.mem_range.mp hj'
            · intro j hj j' hj' h
              have c1 : W / q ∣ j := by
                rw [hgcd j (Finset.mem_filter.mp hj).2]; exact Nat.gcd_dvd_left j W
              have c2 : W / q ∣ j' := by
                rw [hgcd j' (Finset.mem_filter.mp hj').2]; exact Nat.gcd_dvd_left j' W
              dsimp only at h
              rw [← Nat.div_mul_cancel c1, ← Nat.div_mul_cancel c2, h]
        _ = q := Finset.card_range q
    have h1 : ∀ j ∈ (Finset.range W).filter (fun j => W / Nat.gcd j W = q),
        1/(((W / Nat.gcd j W : ℕ) : ℝ))^2 = 1/(q:ℝ)^2 := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hcard' : (((Finset.range W).filter (fun j => W / Nat.gcd j W = q)).card : ℝ) ≤ q := by
      exact_mod_cast hcard
    calc (((Finset.range W).filter (fun j => W / Nat.gcd j W = q)).card : ℝ) * (1/(q:ℝ)^2)
        ≤ (q:ℝ) * (1/(q:ℝ)^2) := mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = (q:ℝ)⁻¹ := by
        rw [sq, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0'.ne', one_mul]
  apply (Finset.sum_le_sum hfib).trans
  refine le_trans ?_ (harm_Icc W)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    have hqW : q ∣ W := (Nat.mem_divisors.mp hq).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hqW hW, Nat.le_of_dvd hW hqW⟩
  · intro q _ _
    positivity

/-- the coefficients of the elementary main term are bounded by `kap` -/
theorem mdl_rho_le (U A1 A2 n q m : ℕ) : |rho U A1 A2 n q m| ≤ kap U (n/A1) q := by
  unfold rho kap
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact le_of_eq (by rw [abs_mul, abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))])
  · rw [abs_zero]
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)) (abs_nonneg _)

/-- the elementary main term is bounded by `n * kap` -/
theorem mdl_NN_le (U A1 A2 n q : ℕ) (b : ℝ) : ‖NN U A1 A2 n q b‖ ≤ n * kap U (n/A1) q := by
  unfold NN
  apply (norm_sum_le _ _).trans
  have h1 : ∀ m ∈ Finset.Icc 1 n, ‖((rho U A1 A2 n q m : ℝ) : ℂ) * ee ((m:ℝ)*b)‖ ≤ kap U (n/A1) q := by
    intro m _
    rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mdl_rho_le U A1 A2 n q m
  apply (Finset.sum_le_sum h1).trans_eq
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

/-- the exponential sum at a fraction with small denominator -/
theorem mdl_point (hRH : RiemannHypothesis) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) → ∀ h : ℕ, h.Coprime q →
    ‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q)‖ ≤ 2*n/(q*(1 + Real.log n)) := by
  obtain ⟨Nk, hk⟩ := kap_mob hRH 1
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, 3*(1 + Real.log x) ≤ x^(1/20:ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).bound (show (0:ℝ) < 1/6 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1,
      (tendsto_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).eventually_ge_atTop 6] with x hx hx1 hx6
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, (2:ℝ) ≤ x^(1/3:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually (ev1.and (ev2.and (eventually_ge_atTop 2))))
  refine ⟨max N₀ Nk, fun n hn q hq hqn h hh => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hkap := hk n (le_trans (le_max_right _ _) hn) q hq hqn (n/pB2 n) (Nat.div_le_self _ _)
  have hx2 : (2:ℝ) ≤ n := g3
  have hn2 : 2 ≤ n := by exact_mod_cast hx2
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hx1
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = 1 + Real.log (n:ℝ) := ⟨_, rfl⟩
  rw [pow_one] at hkap
  rw [← hLL] at g1 hkap ⊢
  have hLL1 : 1 ≤ LL := by linarith
  have hLL0 : 0 < LL := by linarith
  have h13 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hB1 : 1 ≤ pB2 n := Nat.le_floor (by simpa using h13)
  have ht := typeI_eval n (pU n) (pB2 n) (pB3 n) q h 0 hn2 hB1 hq hh (by rw [abs_zero, mul_zero]; positivity)
  rw [add_zero] at ht
  have hNN := mdl_NN_le (pU n) (pB2 n) (pB3 n) n q 0
  have htri : ‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q)‖ ≤ ‖NN (pU n) (pB2 n) (pB3 n) n q 0‖ +
      7 * (pU n) * (((n/pB2 n : ℕ):ℝ) + q) * Real.log n * (1 + Real.log q) := by
    have := norm_add_le (ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q) - NN (pU n) (pB2 n) (pB3 n) n q 0)
      (NN (pU n) (pB2 n) (pB3 n) n q 0)
    rw [sub_add_cancel] at this
    linarith
  have hmain : ‖NN (pU n) (pB2 n) (pB3 n) n q 0‖ ≤ n/(q*LL) := by
    apply hNN.trans
    have h1 : (n:ℝ) * kap (pU n) (n/pB2 n) q ≤ n * (1/(q*LL)) := mul_le_mul_of_nonneg_left hkap hx0.le
    apply h1.trans_eq
    rw [mul_one_div]
  have herr : 7 * (pU n) * (((n/pB2 n : ℕ):ℝ) + q) * Real.log n * (1 + Real.log q) ≤ n/(q*LL) := by
    have hU : ((pU n : ℕ) : ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
    have hfl : (n:ℝ)^(1/3:ℝ) < (pB2 n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hB0 : (0:ℝ) < (pB2 n : ℝ) := by linarith
    have hK : ((n/pB2 n : ℕ):ℝ) ≤ 2*(n:ℝ)^(2/3:ℝ) := by
      apply Nat.cast_div_le.trans
      rw [div_le_iff₀ hB0]
      have e : (n:ℝ) = (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      have h1 := mul_le_mul_of_nonneg_left (show (n:ℝ)^(1/3:ℝ) ≤ 2*(pB2 n : ℝ) by linarith) (hp (2/3)).le
      linarith
    have hqK : (q:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := hqn.trans (hmono (by norm_num))
    have hqn1 : (q:ℝ) ≤ n := hqn.trans ((hmono (show (1/20:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    have hlq : 1 + Real.log q ≤ LL := by
      have := Real.log_le_log hq0 hqn1
      linarith
    have hlq0 : 0 ≤ 1 + Real.log q := by
      have := Real.log_nonneg hq1
      linarith
    have hln : Real.log n ≤ LL := by linarith
    have a1 : 7 * ((pU n : ℕ) : ℝ) ≤ 7 * (n:ℝ)^(1/16:ℝ) := by linarith
    have a2 : ((n/pB2 n : ℕ):ℝ) + q ≤ 3*(n:ℝ)^(2/3:ℝ) := by linarith
    have n1 : (0:ℝ) ≤ ((n/pB2 n : ℕ):ℝ) + q := by positivity
    have n2 : (0:ℝ) ≤ 7 * (n:ℝ)^(1/16:ℝ) := by linarith [hp (1/16)]
    have n4 : (0:ℝ) ≤ 7 * (n:ℝ)^(1/16:ℝ) * (3*(n:ℝ)^(2/3:ℝ)) := mul_nonneg n2 (by linarith [hp (2/3)])
    have n6 : (0:ℝ) ≤ 7 * (n:ℝ)^(1/16:ℝ) * (3*(n:ℝ)^(2/3:ℝ)) * LL := mul_nonneg n4 hLL0.le
    have hE : 7 * (pU n) * (((n/pB2 n : ℕ):ℝ) + q) * Real.log n * (1 + Real.log q) ≤
        7 * (n:ℝ)^(1/16:ℝ) * (3*(n:ℝ)^(2/3:ℝ)) * LL * LL :=
      mul_le_mul (mul_le_mul (mul_le_mul a1 a2 n1 n2) hln hlog0 n4) hlq hlq0 n6
    apply hE.trans
    rw [le_div_iff₀ (mul_pos hq0 hLL0)]
    have h3 : (3*LL)^3 ≤ ((n:ℝ)^(1/20:ℝ))^3 := pow_le_pow_left₀ (by linarith) g1 3
    have h4 : ((n:ℝ)^(1/20:ℝ))^3 = (n:ℝ)^(3/20:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have h5 : 21 * LL^3 ≤ (n:ℝ)^(3/20:ℝ) := by
      have h6 : (0:ℝ) ≤ LL^3 := by positivity
      have h7 : (3*LL)^3 = 27*LL^3 := by ring
      linarith
    have n7 : (0:ℝ) ≤ (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(2/3:ℝ) := mul_nonneg (hp _).le (hp _).le
    calc 7 * (n:ℝ)^(1/16:ℝ) * (3*(n:ℝ)^(2/3:ℝ)) * LL * LL * (q * LL)
        = (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(2/3:ℝ) * (21 * LL^3) * q := by ring
      _ ≤ (n:ℝ)^(1/16:ℝ) * (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(3/20:ℝ) * (n:ℝ)^(1/20:ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 n7) hqn hq0.le (mul_nonneg n7 (hp _).le)
      _ = (n:ℝ)^(223/240:ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      _ ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
      _ = n := Real.rpow_one _
  calc ‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q)‖ ≤ n/(q*LL) + n/(q*LL) := htri.trans (by linarith)
    _ = 2*n/(q*LL) := by ring

/-- every residue class modulo `W` has at least `(n+1)/W` elements below `n` -/
theorem mdl_cls_card (W n r : ℕ) (hW : 0 < W) (hr : r < W) :
    (n+1)/W ≤ ((Finset.range (n+1)).filter (fun m => m % W = r)).card := by
  calc (n+1)/W = (Finset.range ((n+1)/W)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.range (n+1)).filter (fun m => m % W = r)).card := by
      apply Finset.card_le_card_of_injOn (fun i => r + i*W)
      · intro i hi
        have hi' : i + 1 ≤ (n+1)/W := Finset.mem_range.mp hi
        have h1 : (i+1)*W ≤ n+1 := (Nat.le_div_iff_mul_le hW).mp hi'
        rw [add_mul, one_mul] at h1
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
        · show r + i*W < n+1
          omega
        · show (r + i*W) % W = r
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      · intro i _ i' _ h
        dsimp only at h
        exact Nat.eq_of_mul_eq_mul_right hW (Nat.add_left_cancel h)

/-- conjugation of the exponential -/
theorem mdl_ee_conj (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- the exponential sum of the reflected sequence has the same absolute value -/
theorem mdl_reflect (w : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ‖∑ m ∈ Finset.range (n+1), ((w (n - m) : ℝ) : ℂ) * ee ((m:ℝ)*t)‖ =
    ‖∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee ((m:ℝ)*t)‖ := by
  have h1 : ∑ m ∈ Finset.range (n+1), ((w (n - m) : ℝ) : ℂ) * ee ((m:ℝ)*t) =
      ∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee (((n:ℝ) - (m:ℝ))*t) := by
    rw [← Finset.sum_range_reflect (fun m => ((w m : ℝ) : ℂ) * ee (((n:ℝ) - (m:ℝ))*t)) (n+1)]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have e1 : n + 1 - 1 - m = n - m := by omega
    rw [e1, Nat.cast_sub hm', show ((n:ℝ) - ((n:ℝ) - (m:ℝ)))*t = (m:ℝ)*t by ring]
  have h2 : ∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee (((n:ℝ) - (m:ℝ))*t) =
      ee ((n:ℝ)*t) * (starRingEnd ℂ) (∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee ((m:ℝ)*t)) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul, Complex.conj_ofReal, mdl_ee_conj,
      show ((n:ℝ) - (m:ℝ))*t = (n:ℝ)*t + -((m:ℝ)*t) by ring, ee_add]
    ring
  rw [h1, h2, norm_mul, ee_norm, one_mul, Complex.norm_conj]

/-- a product over a large denominator against the two squares -/
theorem mdl_amgm (a b c κ : ℝ) (hκ : 0 < κ) (hc : κ ≤ c) : |a*b/c| ≤ (1/(2*κ)) * (a^2 + b^2) := by
  have hc0 : 0 < c := lt_of_lt_of_le hκ hc
  rw [abs_div, abs_of_pos hc0, abs_mul, div_le_iff₀ hc0]
  have h1 : |a| * |b| ≤ (a^2 + b^2)/2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h2 : 0 ≤ a^2 + b^2 := by positivity
  have h3 : (1/(2*κ)) * (a^2+b^2) * κ = (a^2+b^2)/2 := by
    calc (1/(2*κ)) * (a^2+b^2) * κ = (1/(2*κ) * (2*κ)) * ((a^2+b^2)/2) := by ring
      _ = (a^2+b^2)/2 := by rw [one_div_mul_cancel (by positivity), one_mul]
  have h4 : (1/(2*κ)) * (a^2+b^2) * κ ≤ (1/(2*κ)) * (a^2+b^2) * c :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  linarith

/-- the bilinear sum over classes against the two sums of squares -/
theorem mdl_sum_ineq (I J : Finset ℕ) (hIJ : I ⊆ J) (A A' c : ℕ → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hc : ∀ r ∈ I, κ ≤ c r) :
    |∑ r ∈ I, A r * A' r / c r| ≤ (1/(2*κ)) * (∑ r ∈ J, A r^2 + ∑ r ∈ J, A' r^2) := by
  calc |∑ r ∈ I, A r * A' r / c r| ≤ ∑ r ∈ I, |A r * A' r / c r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ I, (1/(2*κ)) * (A r^2 + A' r^2) :=
        Finset.sum_le_sum fun r hr => mdl_amgm _ _ _ κ hκ (hc r hr)
    _ ≤ ∑ r ∈ J, (1/(2*κ)) * (A r^2 + A' r^2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hIJ
        intro r _ _
        positivity
    _ = (1/(2*κ)) * (∑ r ∈ J, A r^2 + ∑ r ∈ J, A' r^2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- the model term against the mean square of the exponential sum over the fractions `j/W` -/
theorem mdl_abstract (W n : ℕ) (hW : 0 < W) (hn : 0 < n) (h2W : 2*W ≤ n+2) (w : ℕ → ℝ) (B : ℝ)
    (hB : ∑ j ∈ Finset.range W, ‖∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W))‖^2 ≤ B) :
    |∑ r ∈ Finset.image (fun m : ℕ => m % W) (Finset.range (n+1)),
      ((∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w m) *
        ∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w (n - m)) /
        (((Finset.range (n+1)).filter (fun m => m % W = r)).card : ℝ)| ≤ 2*B/n := by
  have hW0 : (0:ℝ) < W := by exact_mod_cast hW
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hP := mdl_parseval W (n+1) hW w
  have hP' := mdl_parseval W (n+1) hW (fun m => w (n - m))
  have hrefl : ∑ j ∈ Finset.range W,
      ‖∑ m ∈ Finset.range (n+1), ((w (n - m) : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W))‖^2 =
      ∑ j ∈ Finset.range W, ‖∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W))‖^2 :=
    Finset.sum_congr rfl fun j _ => by rw [mdl_reflect w n]
  rw [hrefl] at hP'
  have hκ : (0:ℝ) < n/(2*W) := by positivity
  have hsub : Finset.image (fun m : ℕ => m % W) (Finset.range (n+1)) ⊆ Finset.range W := by
    intro r hr
    obtain ⟨m0, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hW)
  have hc0 : (n:ℝ)/(2*W) ≤ (((n+1)/W : ℕ) : ℝ) := by
    have h1 : n + 1 < (n+1)/W*W + W := Nat.lt_div_mul_add hW
    have h1' : (n:ℝ) + 1 < (((n+1)/W : ℕ) : ℝ)*W + W := by exact_mod_cast h1
    have h2' : 2*(W:ℝ) ≤ n + 2 := by exact_mod_cast h2W
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc : ∀ r ∈ Finset.image (fun m : ℕ => m % W) (Finset.range (n+1)),
      (n:ℝ)/(2*W) ≤ (((Finset.range (n+1)).filter (fun m => m % W = r)).card : ℝ) := by
    intro r hr
    have hr' : r < W := Finset.mem_range.mp (hsub hr)
    exact hc0.trans (by exact_mod_cast mdl_cls_card W n r hW hr')
  have h : |∑ r ∈ Finset.image (fun m : ℕ => m % W) (Finset.range (n+1)),
      ((∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w m) *
        ∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w (n - m)) /
        (((Finset.range (n+1)).filter (fun m => m % W = r)).card : ℝ)| ≤
      (1/(2*((n:ℝ)/(2*W)))) *
        (∑ r ∈ Finset.range W, (∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w m)^2 +
          ∑ r ∈ Finset.range W, (∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w (n - m))^2) :=
    mdl_sum_ineq _ _ hsub
      (fun r => ∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w m)
      (fun r => ∑ m ∈ (Finset.range (n+1)).filter (fun m => m % W = r), w (n - m))
      (fun r => (((Finset.range (n+1)).filter (fun m => m % W = r)).card : ℝ)) ((n:ℝ)/(2*W)) hκ hc
  rw [hP, hP'] at h
  apply h.trans
  have h3 : (∑ j ∈ Finset.range W,
      ‖∑ m ∈ Finset.range (n+1), ((w m : ℝ) : ℂ) * ee ((m:ℝ)*((j:ℝ)/W))‖^2)/W ≤ B/W :=
    div_le_div_of_nonneg_right hB hW0.le
  have h4 : (0:ℝ) ≤ 1/(2*((n:ℝ)/(2*W))) := by positivity
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h3) h4
  apply h5.trans_eq
  have e1 : 1/(2*((n:ℝ)/(2*W))) = W/n := by
    rw [mul_div_assoc', mul_div_mul_left _ _ (two_ne_zero), one_div_div]
  have e2 : B/W + B/W = 2*B/W := by ring
  rw [e1, e2, div_mul_div_comm, mul_comm (W:ℝ) (2*B), mul_div_mul_right _ _ hW0.ne']

/-- a square of a quotient with a product in the denominator -/
theorem mdl_sq_split (a L q : ℝ) : (a/(q*L))^2 = (a/L)^2 * (1/q^2) := by
  rw [mul_comm q L, ← div_div, div_pow (a/L), mul_one_div]

/-- INTERFACE (model) -/
theorem model_small (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    |model n| ≤ ε*n := by
  obtain ⟨Np, hNp⟩ := mdl_point hRH
  obtain ⟨Nw, hNw⟩ := mdl_W_le
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, 8/ε ≤ 1 + Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (8/ε)] with x hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, (2:ℝ) ≤ x^(19/20:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually (ev1.and (ev2.and (eventually_ge_atTop 4))))
  refine ⟨max N₀ (max Np Nw), fun n hn => ?_⟩
  have hn0' : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnp : Np ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnw : Nw ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨g1, g2, g3⟩ := hN₀ n hn0'
  have hx4 : (4:ℝ) ≤ n := g3
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hx0
  have hW0 : 0 < modelW n := mdl_W_pos n
  have hWle := hNw n hnw
  have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hx1
  have hLL0 : 0 < 1 + Real.log (n:ℝ) := by linarith
  have h2W : 2*(modelW n : ℝ) ≤ n := by
    have h1 : (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(19/20:ℝ) = n := by rw [← Real.rpow_add hx0]; norm_num
    have h2 : 0 < (n:ℝ)^(1/20:ℝ) := Real.rpow_pos_of_pos hx0 _
    have h3 := mul_le_mul_of_nonneg_left g2 h2.le
    linarith
  have h2W' : 2*modelW n ≤ n+2 := by
    have : 2*modelW n ≤ n := by exact_mod_cast h2W
    omega
  have hpt : ∀ j ∈ Finset.range (modelW n), ‖ST (pU n) (pB2 n) (pB3 n) n ((j:ℝ)/(modelW n))‖^2 ≤
      (2*(n:ℝ)/(1 + Real.log n))^2 * (1/(((modelW n / Nat.gcd j (modelW n) : ℕ) : ℝ))^2) := by
    intro j _
    have hg0 : 0 < Nat.gcd j (modelW n) := Nat.gcd_pos_of_pos_right j hW0
    have hgW : Nat.gcd j (modelW n) ∣ modelW n := Nat.gcd_dvd_right j _
    have hgj : Nat.gcd j (modelW n) ∣ j := Nat.gcd_dvd_left j _
    have hq1 : 1 ≤ modelW n / Nat.gcd j (modelW n) := Nat.div_pos (Nat.le_of_dvd hW0 hgW) hg0
    have hqle : ((modelW n / Nat.gcd j (modelW n) : ℕ) : ℝ) ≤ (n:ℝ)^(1/20:ℝ) :=
      le_trans (by exact_mod_cast Nat.div_le_self _ _) hWle
    have hcop : (j / Nat.gcd j (modelW n)).Coprime (modelW n / Nat.gcd j (modelW n)) :=
      Nat.coprime_div_gcd_div_gcd hg0
    have hg0' : ((Nat.gcd j (modelW n) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hfrac : ((j / Nat.gcd j (modelW n) : ℕ) : ℝ) / ((modelW n / Nat.gcd j (modelW n) : ℕ) : ℝ) =
        (j:ℝ)/(modelW n) := by
      rw [Nat.cast_div hgj hg0', Nat.cast_div hgW hg0', div_div_div_cancel_right₀ hg0']
    have h1 := hNp n hnp _ hq1 hqle _ hcop
    rw [hfrac] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans_eq (mdl_sq_split _ _ _)
  have hB : ∑ j ∈ Finset.range (modelW n), ‖ST (pU n) (pB2 n) (pB3 n) n ((j:ℝ)/(modelW n))‖^2 ≤
      (2*(n:ℝ)/(1 + Real.log n))^2 * (1 + Real.log ((modelW n : ℝ)+1)) := by
    apply (Finset.sum_le_sum hpt).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mdl_gcd_sum _ hW0) (sq_nonneg _)
  have hmod : |model n| ≤ 2*((2*(n:ℝ)/(1 + Real.log n))^2 * (1 + Real.log ((modelW n : ℝ)+1)))/n :=
    mdl_abstract (modelW n) n hW0 hn0 h2W' (wT (pU n) (pB2 n) (pB3 n)) _ hB
  have hlogW : 1 + Real.log ((modelW n : ℝ)+1) ≤ 1 + Real.log (n:ℝ) := by
    have h1 : (modelW n : ℝ)+1 ≤ n := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    linarith
  have h8 : 8 ≤ ε*(1 + Real.log (n:ℝ)) := by
    have := (div_le_iff₀ hε).mp g1
    linarith
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = 1 + Real.log (n:ℝ) := ⟨_, rfl⟩
  rw [← hLL] at hmod hlogW h8 hLL0
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2*(n:ℝ)/LL := ⟨_, rfl⟩
  rw [← hy] at hmod
  have hyL : y * LL = 2*n := by rw [hy]; exact div_mul_cancel₀ _ hLL0.ne'
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) hLL0.le
  have hy2 : 4*y ≤ ε*n := by
    have h9 : 8*y ≤ ε*LL*y := mul_le_mul_of_nonneg_right h8 hy0
    have h10 : ε*LL*y = ε*(2*n) := by rw [← hyL]; ring
    linarith
  apply hmod.trans
  have h11 : y^2 * (1 + Real.log ((modelW n : ℝ)+1)) ≤ y^2 * LL := mul_le_mul_of_nonneg_left hlogW (sq_nonneg _)
  have h12 : y^2*LL = y*(2*n) := by rw [← hyL]; ring
  rw [div_le_iff₀ hx0]
  have h13 := mul_le_mul_of_nonneg_right hy2 hx0.le
  linarith

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the contribution of one denominator, for a general main term (after `HalfW.q_piece` of pipeyume) -/
theorem q_piece_gen (S P : ℝ → ℂ) (hS : Continuous S) (hP : Continuous P) (n q : ℕ) {A : Set ℝ} {ξ E lam : ℝ}
    (hAξ : A ⊆ Icc (-ξ) ξ) (hlam : 0 < lam) (hE : 0 ≤ E)
    (hen : ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ENNReal.ofReal (‖S ((h:ℝ)/q + b) - P b‖^2) ≤ ENNReal.ofReal E) :
    ‖∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q), ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤
      (‖cq q n‖ + q/lam) * (∫ b in A, ‖P b‖^2) + (1+lam)*E := by
  classical
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let R := fun (h : ℕ) (b : ℝ) => S ((h:ℝ)/q + b) - P b
  have hR (h : ℕ) : Continuous (R h) := (hS.comp (continuous_const.add continuous_id)).sub hP
  have hint (f : ℝ → ℂ) (hf : Continuous f) : IntegrableOn f A := (hf.integrableOn_Icc (a := -ξ) (b := ξ)).mono_set hAξ
  have hintr (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f A := (hf.integrableOn_Icc (a := -ξ) (b := ξ)).mono_set hAξ
  have hEreal : ∑ h ∈ Hs, ∫ b in A, ‖R h b‖^2 ≤ E := by
    have h1 : ∫ b in Icc (-ξ) ξ, ∑ h ∈ Hs, ‖R h b‖^2 ≤ E := by
      have hc : Continuous (fun b => ∑ h ∈ Hs, ‖R h b‖^2) := continuous_finsetSum _ fun h _ => (hR h).norm.pow 2
      have h2 := ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc (a := -ξ) (b := ξ) (μ := volume))
        (Eventually.of_forall fun b => Finset.sum_nonneg fun h _ => sq_nonneg (‖R h b‖))
      have h3 : ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (∑ h ∈ Hs, ‖R h b‖^2) ≤ ENNReal.ofReal E := by
        simp_rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => sq_nonneg _)]
        exact hen
      rw [← h2] at h3
      exact (ENNReal.ofReal_le_ofReal_iff hE).mp h3
    have hRi (h : ℕ) : IntegrableOn (fun b => ‖R h b‖^2) A := hintr _ ((hR h).norm.pow 2)
    have hRc : Continuous (fun b => ∑ h ∈ Hs, ‖R h b‖^2) := continuous_finsetSum _ fun h _ => (hR h).norm.pow 2
    rw [← integral_finsetSum _ fun h _ => hRi h]
    apply le_trans _ h1
    apply setIntegral_mono_set
    · exact hRc.integrableOn_Icc
    · exact Eventually.of_forall fun b => Finset.sum_nonneg fun h _ => sq_nonneg _
    · exact Eventually.of_forall hAξ
  let m := ∫ b in A, ‖P b‖^2
  have hm : 0 ≤ m := integral_nonneg fun b => sq_nonneg _
  -- split
  have hsp (h : ℕ) (b : ℝ) : S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) =
      ee (-((n:ℝ)*h/q)) * (P b^2 * ee (-((n:ℝ)*b))) + (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
    have e : ee (-((n:ℝ)*((h:ℝ)/q + b))) = ee (-((n:ℝ)*h/q)) * ee (-((n:ℝ)*b)) := by
      rw [← ee_add]; congr 1; ring
    have e2 : S ((h:ℝ)/q + b) = P b + R h b := by dsimp only [R]; ring
    rw [e, e2]; ring
  have hc1 : Continuous (fun b => P b^2 * ee (-((n:ℝ)*b))) := (hP.pow 2).mul (ee_cont.comp (by fun_prop))
  have hc2 (h : ℕ) : Continuous (fun b => (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b)))) := by
    have := hR h
    exact (((continuous_const.mul hP).mul this).add (this.pow 2)).mul (ee_cont.comp (by fun_prop))
  have hone (h : ℕ) : ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) =
      ee (-((n:ℝ)*h/q)) * (∫ b in A, P b^2 * ee (-((n:ℝ)*b))) + ∫ b in A, (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
    simp_rw [hsp h]
    rw [integral_add ((hint _ hc1).const_mul _) (hint _ (hc2 h)), integral_const_mul]
  have hbd2 (h : ℕ) : ‖∫ b in A, (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤ (1/lam)*m + (1+lam)*∫ b in A, ‖R h b‖^2 := by
    have hb (b : ℝ) : ‖(2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤ (1/lam)*‖P b‖^2 + (1+lam)*‖R h b‖^2 := by
      rw [norm_mul, ee_norm, mul_one]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      have e : (1/lam)*‖P b‖^2 + (1+lam)*‖R h b‖^2 - (2*‖P b‖*‖R h b‖ + ‖R h b‖^2) = (1/lam)*(‖P b‖ - lam*‖R h b‖)^2 := by
        field_simp; ring
      have : 0 ≤ (1/lam)*(‖P b‖ - lam*‖R h b‖)^2 := by positivity
      linarith
    have i1 : IntegrableOn (fun b => (1/lam)*‖P b‖^2) A := (hintr _ (hP.norm.pow 2)).const_mul _
    have i2 : IntegrableOn (fun b => (1+lam)*‖R h b‖^2) A := (hintr _ ((hR h).norm.pow 2)).const_mul _
    have h1 := norm_integral_le_of_norm_le (i1.add i2) (Eventually.of_forall hb)
    apply h1.trans_eq
    have h2 := integral_add i1 i2
    rw [integral_const_mul, integral_const_mul] at h2
    exact h2
  have hmainn : ‖∫ b in A, P b^2 * ee (-((n:ℝ)*b))‖ ≤ m := by
    have hPi : IntegrableOn (fun b => ‖P b‖^2) A := hintr _ (hP.norm.pow 2)
    apply norm_integral_le_of_norm_le hPi
    refine Eventually.of_forall fun b => le_of_eq ?_
    rw [norm_mul, ee_norm, mul_one, norm_pow]
  have hsum : ∑ h ∈ Hs, ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) =
      cq q n * (∫ b in A, P b^2 * ee (-((n:ℝ)*b))) + ∑ h ∈ Hs, ∫ b in A, (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
    simp_rw [hone]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
  change ‖∑ h ∈ Hs, ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤ (‖cq q n‖ + q/lam) * m + (1+lam)*E
  rw [hsum]
  have hcard : (Hs.card:ℝ) ≤ q := by
    have : Hs.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
    exact_mod_cast this
  calc
    _ ≤ ‖cq q n‖*m + ∑ h ∈ Hs, ((1/lam)*m + (1+lam)*∫ b in A, ‖R h b‖^2) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hmainn (norm_nonneg _)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hbd2 h)
    _ = ‖cq q n‖*m + (Hs.card*((1/lam)*m) + (1+lam)*∑ h ∈ Hs, ∫ b in A, ‖R h b‖^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ ‖cq q n‖*m + (q*((1/lam)*m) + (1+lam)*E) := by gcongr
    _ = _ := by ring


end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

set_option maxHeartbeats 4000000 in
/-- the wide-arc integral is small -/
theorem wide_small (hGRH : GRHyp) (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ‖∫ t in (0:ℝ)..1, (wideW (pB2 n) (pr n)).indicator
      (fun t => ST (pU n) (pB2 n) (pB3 n) n t ^ 2 * ee (-(n:ℝ)*t)) t‖ ≤ ε*n := by
  classical
  obtain ⟨Ce, hCe, Ne, hen⟩ := energy_arc hGRH
  obtain ⟨Nk, hKq⟩ := Kq_bound hGRH hRH
  obtain ⟨Cd, hCd1, hCd⟩ := divisorPower 1000 (by norm_num)
  -- eventual inequalities
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, Cd ≤ x := eventually_ge_atTop _
  have hlogpow : ∀ c : ℝ, ∀ᶠ x : ℝ in atTop, c*Real.log x ≤ x^(1/400:ℝ) := by
    intro c
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/400 by norm_num)).bound (show 0 < 1/(|c|+1) by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hx
    have h2 : (|c|+1)*Real.log x ≤ x^(1/400:ℝ) := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ |c|+1 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    have h3 : c*Real.log x ≤ (|c|+1)*Real.log x := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hl
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 64, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h1 := pow_le_pow_left₀ (by positivity) hx 2
    have h2 : (x^(1/400:ℝ))^2 = x^(1/200:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h2] at h1
    have h3 : x^(1/200:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    nlinarith
  have ev3 : ∀ᶠ x : ℝ in atTop, 1+Real.log (2*x+2) ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 10, eventually_ge_atTop 10] with x hx hx1
    have h1 : Real.log (2*x+2) ≤ Real.log x + 2 := by
      have h2 : 2*x+2 ≤ 4*x := by linarith
      have h3 := Real.log_le_log (by linarith) h2
      rw [Real.log_mul (by norm_num) (by linarith)] at h3
      have h4 : Real.log 4 = 2*Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hl : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h3 : x^(1/400:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have ev4 : ∀ᶠ x : ℝ in atTop, (8+8*Ce)/ε ≤ x^(7/1000:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop, (100:ℝ) ≤ x^(1/4:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev6 : ∀ᶠ x : ℝ in atTop, 288/ε ≤ 1 + Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (288/ε)] with x hx
    linarith
  have ev : ∀ᶠ x : ℝ in atTop, Cd ≤ x ∧ 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) ∧ 1+Real.log (2*x+2) ≤ x^(1/100:ℝ) ∧
      (8+8*Ce)/ε ≤ x^(7/1000:ℝ) ∧ (100:ℝ) ≤ x^(1/4:ℝ) ∧ 288/ε ≤ 1 + Real.log x ∧ 10 ≤ x :=
    ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and (eventually_ge_atTop 10))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨max N₀ (max Ne Nk), fun n hnN => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hnNe : Ne ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hnNk : Nk ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hN₀ n hnN0
  have hx10 : (10:ℝ) ≤ n := g7
  have hn10 : 10 ≤ n := by exact_mod_cast hx10
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by omega
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  -- sizes
  let Q := pB2 n
  let r := pr n
  have hQle : (Q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have h13 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using h13)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ0 : (0:ℝ) < Q := by linarith
  let lg := Nat.log 2 (n+2)
  have hlg1 : 1 ≤ lg := Nat.log_pos (by norm_num) (by omega)
  have hlg : (lg:ℝ) ≤ 4*Real.log (n:ℝ) := by
    have h1 : 2^lg ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ)^lg ≤ (n:ℝ)+2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log ((n:ℝ)+2) ≤ 2*Real.log (n:ℝ) := by
      have h5 : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
      have h6 := Real.log_le_log (by linarith) h5
      rwa [Real.log_pow] at h6
    have := Real.log_two_gt_d9
    have hl0 : (0:ℝ) ≤ lg := Nat.cast_nonneg _
    nlinarith
  let H : ℝ := ((256*Q*lg^2 : ℕ):ℝ)
  have hHeq : H = 256*Q*(lg:ℝ)^2 := by dsimp only [H]; push_cast; ring
  have hHQ : (Q:ℝ) ≤ H := by
    have : (1:ℝ) ≤ lg := by exact_mod_cast hlg1
    have h2 : (1:ℝ) ≤ (lg:ℝ)^2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) Q)
    rw [hHeq]; linarith
  have hHle : H ≤ Q*(n:ℝ)^(1/100:ℝ) := by
    have h1 : (lg:ℝ)^2 ≤ (4*Real.log (n:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlg 2
    rw [hHeq]
    calc
      _ = Q*(256*(lg:ℝ)^2) := by ring
      _ ≤ Q*(256*(4*Real.log (n:ℝ))^2) := by gcongr
      _ ≤ _ := by gcongr
  have hH0 : 0 < H := by linarith
  have hrdef : r = H/(n:ℝ) := rfl
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hHX : H ≤ (n:ℝ)^(1/3+1/100:ℝ) := by
    rw [Real.rpow_add hx0]
    exact hHle.trans (mul_le_mul_of_nonneg_right hQle (hp _).le)
  have hsep : 2*((Q:ℝ)+1)*r < 1 := by
    rw [hrdef, mul_div_assoc', div_lt_one hx0]
    have h1 : 2*((Q:ℝ)+1) ≤ 4*(n:ℝ)^(1/3:ℝ) := by linarith
    calc
      _ ≤ 4*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3+1/100:ℝ) := mul_le_mul h1 hHX hH0.le (by positivity)
      _ = 4*(n:ℝ)^(2/3+1/100:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
      _ ≤ 4*(n:ℝ)^(3/4:ℝ) := by
        have := hmono (show (2/3+1/100:ℝ) ≤ 3/4 by norm_num)
        linarith
      _ < 100*(n:ℝ)^(3/4:ℝ) := by
        have := hp (3/4)
        linarith
      _ ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right g5 (hp _).le
      _ = (n:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hr2 : r ≤ 1/2 := by nlinarith
  have h2Qn : 2*Q ≤ n := by
    have h1 : 2*(Q:ℝ) < (n:ℝ) := by
      have h2 : 2*(Q:ℝ) ≤ 2*(n:ℝ)^(3/4:ℝ) := by
        have := hmono (show (1/3:ℝ) ≤ 3/4 by norm_num)
        linarith
      have h3 : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) = (n:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      have := hp (3/4)
      nlinarith
    exact_mod_cast h1.le
  have hr' : r ≤ (n:ℝ)^(1/3+1/100-1:ℝ) := by
    rw [hrdef, div_le_iff₀ hx0, ← Real.rpow_add_one hx0.ne']
    refine hHX.trans (hmono (by norm_num))
  -- divisor bound
  let τ := (n:ℝ)^(1/500:ℝ)
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hx1 (by norm_num)
  have hdiv (a : ℕ) (ha : a ≤ n) : (a.divisors.card:ℝ) ≤ τ := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h]; simp; linarith
    · have h1 := hCd a h
      have h2 : (a.divisors.card:ℝ)^1000 ≤ (n:ℝ)^2 := by
        calc
          _ ≤ Cd*a := h1
          _ ≤ (n:ℝ)*(n:ℝ) := mul_le_mul g1 (by exact_mod_cast ha) (Nat.cast_nonneg _) hx0.le
          _ = _ := by ring
      have h3 : τ^1000 = (n:ℝ)^2 := by
        dsimp only [τ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
        norm_num
      rw [← h3] at h2
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by linarith) (by norm_num)).mp h2
  -- the function
  let S := ST (pU n) (pB2 n) (pB3 n) n
  let G := fun t : ℝ => S t ^ 2 * ee (-(n:ℝ)*t)
  have hSc : Continuous S := ST_cont _ _ _ n
  have hGc : Continuous G := (hSc.pow 2).mul (ee_cont.comp (continuous_const.mul continuous_id))
  have hGper (t : ℝ) : G (t+1) = G t := by
    dsimp only [G, S]
    rw [ST_period]
    congr 1
    rw [mul_add, ee_add, mul_one]
    have h1 := ee_int (-(n:ℤ))
    push_cast at h1
    rw [h1, mul_one]
  change ‖∫ t in (0:ℝ)..1, (wideW Q r).indicator G t‖ ≤ ε*n
  rw [wide_integral hGc hGper hQ1 hr0 hsep]
  let lam := (n:ℝ)^(1/40:ℝ)
  have hlam : 0 < lam := hp _
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hx1 (by norm_num)
  let LL := 1 + Real.log (n:ℝ)
  have hLL1 : 1 ≤ LL := by
    have := Real.log_nonneg hx1
    dsimp only [LL]; linarith
  have hLL0 : 0 < LL := by linarith
  let E := fun q : ℕ => Ce * ((n:ℝ)^(87/100:ℝ)/q + (n:ℝ)^(61/100:ℝ))
  have hE0 (q : ℕ) : 0 ≤ E q := by dsimp only [E]; positivity
  have hK0 (q : ℕ) : 0 ≤ Kq n q := by
    unfold Kq kap
    apply add_nonneg (norm_nonneg _)
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)) (abs_nonneg _)
  -- one denominator
  have hpiece (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) :
      ‖TA G q (Icc (-(r/q)) (r/q))‖ ≤ (‖cq q n‖ + q/lam) * (n * (Kq n q)^2) + (1+lam) * E q := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hξ2 : r/q ≤ 1/2 := (div_le_self hr0.le hq1).trans hr2
    have he := hen n hnNe q hq hqQ
    have hqp := q_piece_gen S (Pq n q) hSc (Pq_cont n q) n q (A := Icc (-(r/q)) (r/q)) (ξ := r/q) (E := E q)
      (lam := lam) (subset_refl _) hlam (hE0 q) he
    have hTA : TA G q (Icc (-(r/q)) (r/q)) = ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ∫ b in Icc (-(r/q)) (r/q), S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
      unfold TA red
      apply Finset.sum_congr rfl
      intro h _
      congr 1
      ext b
      dsimp only [G]
      rw [neg_mul]
    rw [hTA]
    apply hqp.trans
    have hm := main_L2 n q (by omega) hξ2
    have hc0 : 0 ≤ ‖cq q n‖ + q/lam := by positivity
    have := mul_le_mul_of_nonneg_left hm hc0
    linarith
  have hsum : ‖∑ q ∈ Finset.Icc 1 Q, TA G q (Icc (-(r/q)) (r/q))‖ ≤
      ∑ q ∈ Finset.Icc 1 Q, ((‖cq q n‖ + q/lam) * (n * (Kq n q)^2) + (1+lam) * E q) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    exact hpiece q hq1 hqQ
  apply hsum.trans
  have hlogQ1 : 1+Real.log ((Q:ℝ)+1) ≤ (n:ℝ)^(1/100:ℝ) := by
    refine le_trans ?_ g3
    have h3 : (Q:ℝ)+1 ≤ 2*(n:ℝ)+2 := by
      have : (2:ℝ)*Q ≤ (n:ℝ) := by exact_mod_cast h2Qn
      linarith
    have := Real.log_le_log (by positivity) h3
    linarith
  have hharm : ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹ ≤ (n:ℝ)^(1/100:ℝ) := (harm_Icc Q).trans hlogQ1
  -- coefficient bounds
  have hK2 (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) : (Kq n q)^2 ≤ (n:ℝ)^(1/125:ℝ)/(q:ℝ)^2 := by
    have h1 := (hKq n hnNk q hq hqQ).1
    have h2 := pow_le_pow_left₀ (hK0 q) h1 2
    have h3 : ((n:ℝ)^(1/250:ℝ)/q)^2 = (n:ℝ)^(1/125:ℝ)/(q:ℝ)^2 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [h3] at h2; exact h2
  have hterm1 (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) : ‖cq q n‖ * (n * (Kq n q)^2) ≤
      72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) + 2*(n:ℝ)^(13/20:ℝ) + (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q) := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hc0 : 0 ≤ ‖cq q n‖ := norm_nonneg _
    have hcq : ‖cq q n‖ ≤ q := cq_le q n
    by_cases hsmall : (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ)
    · have h1 := (hKq n hnNk q hq hqQ).2 hsmall
      have h2 : (Kq n q)^2 ≤ 72/((q:ℝ)^2*LL^8) + 2*(n:ℝ)^(-(2/5):ℝ) := by
        have h3 := pow_le_pow_left₀ (hK0 q) h1 2
        have h4 : (6/(q*LL^4) + (n:ℝ)^(-(1/5):ℝ))^2 ≤ 2*(6/(q*LL^4))^2 + 2*((n:ℝ)^(-(1/5):ℝ))^2 := by
          nlinarith [sq_nonneg (6/(q*LL^4) - (n:ℝ)^(-(1/5):ℝ))]
        have h5 : (6/(q*LL^4))^2 = 36/((q:ℝ)^2*LL^8) := by
          rw [div_pow, mul_pow, ← pow_mul]; norm_num
        have h6 : ((n:ℝ)^(-(1/5):ℝ))^2 = (n:ℝ)^(-(2/5):ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        rw [h5, h6] at h4
        have h7 : 2*(36/((q:ℝ)^2*LL^8)) = 72/((q:ℝ)^2*LL^8) := by ring
        linarith
      have h8 : ‖cq q n‖ * (n * (Kq n q)^2) ≤ ‖cq q n‖ * (n * (72/((q:ℝ)^2*LL^8) + 2*(n:ℝ)^(-(2/5):ℝ))) := by gcongr
      have h9 : ‖cq q n‖ * (n * (72/((q:ℝ)^2*LL^8) + 2*(n:ℝ)^(-(2/5):ℝ))) =
          72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) + 2*(‖cq q n‖*((n:ℝ)*(n:ℝ)^(-(2/5):ℝ))) := by
        field_simp
      have h10 : ‖cq q n‖*((n:ℝ)*(n:ℝ)^(-(2/5):ℝ)) ≤ (n:ℝ)^(13/20:ℝ) := by
        have e1 : (n:ℝ)*(n:ℝ)^(-(2/5):ℝ) = (n:ℝ)^(3/5:ℝ) := by
          rw [← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
        rw [e1]
        calc
          _ ≤ (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(3/5:ℝ) := mul_le_mul_of_nonneg_right (hcq.trans hsmall) (hp _).le
          _ = _ := by rw [← Real.rpow_add hx0]; norm_num
      have h11 : 0 ≤ (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q) := by positivity
      linarith
    · have hbig : (n:ℝ)^(1/20:ℝ) < q := not_le.mp hsmall
      have h2 := hK2 q hq hqQ
      have h3 : ‖cq q n‖ * (n * (Kq n q)^2) ≤ ‖cq q n‖ * (n * ((n:ℝ)^(1/125:ℝ)/(q:ℝ)^2)) := by gcongr
      have h4 : ‖cq q n‖ * (n * ((n:ℝ)^(1/125:ℝ)/(q:ℝ)^2)) = ((n:ℝ)*(n:ℝ)^(1/125:ℝ)/q) * (‖cq q n‖/q) := by
        field_simp
      have h5 : (n:ℝ)*(n:ℝ)^(1/125:ℝ)/q ≤ (n:ℝ)^(958/1000:ℝ) := by
        rw [div_le_iff₀ hq0]
        calc
          _ = (n:ℝ)^(1+1/125:ℝ) := by rw [Real.rpow_add hx0, Real.rpow_one]
          _ = (n:ℝ)^(958/1000:ℝ) * (n:ℝ)^(1/20:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hbig.le (hp _).le
      have h6 : 0 ≤ ‖cq q n‖/q := by positivity
      have h7 := mul_le_mul_of_nonneg_right h5 h6
      have h8 : 0 ≤ 72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) := by positivity
      have h9 : 0 ≤ 2*(n:ℝ)^(13/20:ℝ) := by positivity
      linarith
  have hsplit : ∑ q ∈ Finset.Icc 1 Q, ((‖cq q n‖ + q/lam) * (n * (Kq n q)^2) + (1+lam) * E q) ≤
      ∑ q ∈ Finset.Icc 1 Q, (72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) + 2*(n:ℝ)^(13/20:ℝ) + (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q)
        + (n:ℝ)^(983/1000:ℝ) * (q:ℝ)⁻¹ + 2*lam*E q) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
    have a1 := hterm1 q hq1 hqQ
    have a2 : q/lam * (n * (Kq n q)^2) ≤ (n:ℝ)^(983/1000:ℝ) * (q:ℝ)⁻¹ := by
      have h2 := hK2 q hq1 hqQ
      calc
        _ ≤ q/lam * (n * ((n:ℝ)^(1/125:ℝ)/(q:ℝ)^2)) := by gcongr
        _ = ((n:ℝ)*(n:ℝ)^(1/125:ℝ)/lam) * (q:ℝ)⁻¹ := by field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hlam]
          dsimp only [lam]
          rw [← Real.rpow_one_add' hx0.le (by norm_num), ← Real.rpow_add hx0]
          exact hmono (by norm_num)
    have a3 : (1+lam) * E q ≤ 2*lam*E q := by
      have := hE0 q
      nlinarith
    have e : (‖cq q n‖ + q/lam) * (n * (Kq n q)^2) = ‖cq q n‖ * (n * (Kq n q)^2) + q/lam * (n * (Kq n q)^2) := by ring
    rw [e]
    linarith
  apply hsplit.trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the five sums
  have s1 : ∑ q ∈ Finset.Icc 1 Q, 72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) ≤ ε/2*n := by
    rw [← Finset.mul_sum]
    have h1 := cq_sum_sq hn0 Q
    have h2 : 72*(n:ℝ)/LL^8 * (∑ q ∈ Finset.Icc 1 Q, ‖cq q n‖/(q:ℝ)^2) ≤ 72*(n:ℝ)/LL^8 * (2*LL) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    apply h2.trans
    have h3 : 288 ≤ ε*LL := by
      have := (div_le_iff₀ hε).mp g6
      linarith
    have h4 : LL ≤ LL^7 := by
      calc LL = LL^1 := (pow_one _).symm
        _ ≤ LL^7 := pow_le_pow_right₀ hLL1 (by norm_num)
    have h5 : 72*(n:ℝ)/LL^8 * (2*LL) = 144*(n:ℝ)/LL^7 := by
      field_simp
      norm_num
    rw [h5, div_le_iff₀ (by positivity)]
    have h6 : 288 ≤ ε*LL^7 := h3.trans (mul_le_mul_of_nonneg_left h4 hε.le)
    nlinarith
  have s2 : ∑ q ∈ Finset.Icc 1 Q, 2*(n:ℝ)^(13/20:ℝ) ≤ 2*(n:ℝ)^(993/1000:ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    calc
      _ ≤ (n:ℝ)^(1/3:ℝ) * (2*(n:ℝ)^(13/20:ℝ)) := mul_le_mul_of_nonneg_right hQle (by positivity)
      _ = 2*((n:ℝ)^(1/3:ℝ) * (n:ℝ)^(13/20:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hmono (by norm_num)
  have s3 : ∑ q ∈ Finset.Icc 1 Q, (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q) ≤ (n:ℝ)^(993/1000:ℝ) := by
    rw [← Finset.mul_sum]
    have h1 : ∑ q ∈ Finset.Icc 1 Q, ‖cq q n‖/q ≤ τ*(n:ℝ)^(1/100:ℝ) := by
      apply (cq_sum hn0 Q).trans
      exact mul_le_mul (hdiv n le_rfl) hlogQ1
        (by have := Real.log_nonneg (show (1:ℝ) ≤ (Q:ℝ)+1 by linarith); linarith) (by linarith)
    calc
      _ ≤ (n:ℝ)^(958/1000:ℝ) * (τ*(n:ℝ)^(1/100:ℝ)) := mul_le_mul_of_nonneg_left h1 (hp _).le
      _ ≤ _ := by
        dsimp only [τ]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        exact hmono (by norm_num)
  have s4 : ∑ q ∈ Finset.Icc 1 Q, (n:ℝ)^(983/1000:ℝ) * (q:ℝ)⁻¹ ≤ (n:ℝ)^(993/1000:ℝ) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ (n:ℝ)^(983/1000:ℝ) * (n:ℝ)^(1/100:ℝ) := mul_le_mul_of_nonneg_left hharm (hp _).le
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have s5 : ∑ q ∈ Finset.Icc 1 Q, 2*lam*E q ≤ 4*Ce*(n:ℝ)^(993/1000:ℝ) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, 2*lam*E q =
        2*lam*Ce*((n:ℝ)^(87/100:ℝ) * ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹) + 2*lam*Ce*(Q*(n:ℝ)^(61/100:ℝ)) := by
      have h2 : ∀ q ∈ Finset.Icc 1 Q, 2*lam*E q = 2*lam*Ce*(n:ℝ)^(87/100:ℝ)*(q:ℝ)⁻¹ + 2*lam*Ce*(n:ℝ)^(61/100:ℝ) := by
        intro q _
        dsimp only [E]
        rw [div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    rw [h1]
    have t1 : 2*lam*Ce*((n:ℝ)^(87/100:ℝ) * ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹) ≤ 2*Ce*(n:ℝ)^(993/1000:ℝ) := by
      calc
        _ ≤ 2*lam*Ce*((n:ℝ)^(87/100:ℝ) * (n:ℝ)^(1/100:ℝ)) := by gcongr
        _ = 2*Ce*(lam*(n:ℝ)^(87/100:ℝ) * (n:ℝ)^(1/100:ℝ)) := by ring
        _ ≤ _ := by
          dsimp only [lam]
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hmono (by norm_num)
    have t2 : 2*lam*Ce*(Q*(n:ℝ)^(61/100:ℝ)) ≤ 2*Ce*(n:ℝ)^(993/1000:ℝ) := by
      calc
        _ ≤ 2*lam*Ce*((n:ℝ)^(1/3:ℝ)*(n:ℝ)^(61/100:ℝ)) := by gcongr
        _ = 2*Ce*(lam*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(61/100:ℝ)) := by ring
        _ ≤ _ := by
          dsimp only [lam]
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hmono (by norm_num)
    linarith
  have hfin : (4+4*Ce)*(n:ℝ)^(993/1000:ℝ) ≤ ε/2*(n:ℝ) := by
    have h1 : 8+8*Ce ≤ ε*(n:ℝ)^(7/1000:ℝ) := (div_le_iff₀ hε).mp g4 |>.trans_eq (mul_comm _ _)
    calc
      _ ≤ (ε/2*(n:ℝ)^(7/1000:ℝ))*(n:ℝ)^(993/1000:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (hp _).le
        linarith
      _ = ε/2*((n:ℝ)^(7/1000:ℝ)*(n:ℝ)^(993/1000:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hp993 := hp (993/1000)
  nlinarith [mul_pos hCe hp993]

end T33

end
section

namespace T33

open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW
open scoped Topology Interval ENNReal

/-- the statement of the task, from GRH -/
theorem final_489 (hGRH : GRHyp) (hRH : RiemannHypothesis) : have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) =>   have x3 : ℝ → ℕ := fun (x3 : ℝ) => ⌊(↑x1 : ℝ) ^ x3⌋₊;   ∑ x4 ∈ x2.divisors with x3 (1 / 3 : ℝ) < x4 ∧ x4 ≤ x3 (2 / 3 : ℝ) ∧ x3 (1 / 16 : ℝ) < x2 / x4, (∑ x5 ∈ x4.divisors with x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x2 / x4); have x2 : ℕ → ℕ := fun (x2 : ℕ) => (Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x2 + (2 : ℕ)) / (64 : ℕ))).lcm id; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.range (x3 + (1 : ℕ)) | x5.mod (x2 x3) = x4}; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.image (fun (x5 : ℕ) => x5.mod (x2 x4)) (Finset.range (x4 + (1 : ℕ))); have x5 : ℝ → ℂ := fun (x5 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x5) : ℂ) * Complex.I); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) =>   have x7 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x7 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x9 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ x10 ≥ x9,         Even x10 →           (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x10).indicator (fun (x14 : ℝ) => (∑ x15 ∈ Finset.range (x10 + (1 : ℕ)), (↑(x1 x10 x15) : ℂ) * x5 ((↑x15 : ℝ) * x14)) ^ (2 : ℕ) * x5 (-(↑x10 : ℝ) * x14)) x13).re ≤             (∑ x13 ∈ x4 x10,                 have x14 : Finset ℕ := x3 x10 x13;                 ((∑ x15 ∈ x14, x1 x10 x15) * ∑ x15 ∈ x14, x1 x10 (x10 - x15)) / (↑x14.card : ℝ)) +               x7 * (↑x10 : ℝ) := by
  classical
  intro x1 x2 x3 x4 x5 x6 ε hε
  obtain ⟨N1, hN1⟩ := wide_small hGRH hRH (ε/2) (by positivity)
  obtain ⟨N2, hN2⟩ := model_small hRH (ε/2) (by positivity)
  refine ⟨max N1 (max N2 1), fun n hn _ => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn0 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hw := hN1 n hn1
  have hm := hN2 n hn2
  have hW : x6 n = wideW (pB2 n) (pr n) := by
    ext t
    have hrad (q : ℕ) : ((256*pB2 n*Nat.log 2 (n+2)^2 : ℕ):ℝ)/((q:ℝ)*(n:ℝ)) = pr n/q := by
      unfold pr; rw [div_div, mul_comm (q:ℝ)]
    simp only [wideW, mem_ofPred_eq]
    change (∃ q a : ℕ, 1 ≤ q ∧ q ≤ pB2 n ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ ((256*pB2 n*Nat.log 2 (n+2)^2 : ℕ):ℝ)/((q:ℝ)*(n:ℝ))) ↔ _
    simp only [hrad]
  have hI : (fun (x14 : ℝ) => (∑ x15 ∈ Finset.range (n + (1 : ℕ)), (↑(x1 n x15) : ℂ) * x5 ((↑x15 : ℝ) * x14)) ^ (2 : ℕ) * x5 (-(↑n : ℝ) * x14)) =
      (fun t => ST (pU n) (pB2 n) (pB3 n) n t ^ 2 * ee (-(n:ℝ)*t)) := rfl
  have hM : (∑ x13 ∈ x4 n, have x14 : Finset ℕ := x3 n x13; ((∑ x15 ∈ x14, x1 n x15) * ∑ x15 ∈ x14, x1 n (n - x15)) / (↑x14.card : ℝ)) = model n := rfl
  rw [hW, hI, hM]
  have h1 := (Complex.re_le_norm _).trans hw
  have h2 := (abs_le.mp hm).1
  linarith

end T33

end

theorem Conjectures.Cuts.Task489a40c6a852ca12aefaa364 : (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) =>   have x3 : ℝ → ℕ := fun (x3 : ℝ) => ⌊(↑x1 : ℝ) ^ x3⌋₊;   ∑ x4 ∈ x2.divisors with x3 (1 / 3 : ℝ) < x4 ∧ x4 ≤ x3 (2 / 3 : ℝ) ∧ x3 (1 / 16 : ℝ) < x2 / x4, (∑ x5 ∈ x4.divisors with x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x2 / x4); have x2 : ℕ → ℕ := fun (x2 : ℕ) => (Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x2 + (2 : ℕ)) / (64 : ℕ))).lcm id; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.range (x3 + (1 : ℕ)) | x5.mod (x2 x3) = x4}; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.image (fun (x5 : ℕ) => x5.mod (x2 x4)) (Finset.range (x4 + (1 : ℕ))); have x5 : ℝ → ℂ := fun (x5 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x5) : ℂ) * Complex.I); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) =>   have x7 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x7 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x9 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ x10 ≥ x9,         Even x10 →           (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x10).indicator (fun (x14 : ℝ) => (∑ x15 ∈ Finset.range (x10 + (1 : ℕ)), (↑(x1 x10 x15) : ℂ) * x5 ((↑x15 : ℝ) * x14)) ^ (2 : ℕ) * x5 (-(↑x10 : ℝ) * x14)) x13).re ≤             (∑ x13 ∈ x4 x10,                 have x14 : Finset ℕ := x3 x10 x13;                 ((∑ x15 ∈ x14, x1 x10 x15) * ∑ x15 ∈ x14, x1 x10 (x10 - x15)) / (↑x14.card : ℝ)) +               x7 * (↑x10 : ℝ)) := by
  classical
  exact T33.final_489 LFunction_eq_zero_re riemannHypothesis
