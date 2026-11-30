import Mathlib
import Main
import Conjectures.Cuts.Task880472fb0b5daadb04b588fa

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

namespace Cell

open BalancedGoldbach.MajorKernel (phase norm_phase)
open BalancedShortMajor (arithmeticAmplitude primeExp profile kernel)
open BalancedShiftedResidues (residueWindow)
open BalancedShiftedFixedSharp (polePrimitive)
open GoldbachBalancedLinear (primeWeight)

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma root_at_rat
theorem root_at_rat {q : ℕ} (hq : 0<q) (a : ℕ) : (phase ((a:ℝ)/q))^q=1 := by
  have h : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  rw [←BalancedShortMajor.phase_nat,show (q:ℝ)*((a:ℝ)/q)=(a:ℝ) by field_simp]
  simpa only [Int.cast_natCast] using BalancedShortMajor.phase_integer (a:ℤ)

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma ramanujan_positive
theorem ramanujan_positive {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) :
    (∑ v ∈ (univ : Finset (ZMod q)).filter IsUnit, (phase ((a:ℝ)/q))^v.val) =
      ((ArithmeticFunction.moebius q : ℤ):ℂ) := by
  let P := (univ : Finset (ZMod q)).filter IsUnit
  have hP : P.image ZMod.val=(range q).filter (fun j => j.Coprime q) := by
    ext j
    simp only [mem_image,mem_filter,mem_range,mem_univ,true_and,P]
    constructor
    · rintro ⟨v,hu,rfl⟩
      refine ⟨ZMod.val_lt v,?_⟩
      apply (ZMod.isUnit_iff_coprime _ _).mp
      rwa [ZMod.natCast_zmod_val]
    · rintro ⟨hj,hc⟩
      exact ⟨(j:ZMod q),(ZMod.isUnit_iff_coprime _ _).mpr hc,ZMod.val_natCast_of_lt hj⟩
  have hphase (v : ℕ) :
      (phase ((a:ℝ)/q))^v=(starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v) := by
    have he : (starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)=
        Complex.exp (2*Real.pi*Complex.I*a*v/q) := by
      rw [GoldbachDensity.rationalPhase,←Complex.exp_conj]
      simp only [map_div₀,map_mul,map_neg,map_ofNat,map_natCast,Complex.conj_I,Complex.conj_ofReal]
      congr 1
      ring
    rw [←BalancedShortMajor.phase_nat]
    change phase ((v:ℝ)*((a:ℝ)/q))=(starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)
    rw [he,phase]
    congr 1
    push_cast
    ring
  change (∑ v∈P,(phase ((a:ℝ)/q))^v.val)=_
  rw [←sum_image (f:=fun v => (phase ((a:ℝ)/q))^v) (ZMod.val_injective q).injOn,hP]
  simp_rw [hphase]
  rw [←map_sum,GoldbachDensity.coprime_ramanujan_eq_moebius (NeZero.pos q) ha]
  exact map_intCast (starRingEnd ℂ) _

/-- The twisted prime window minus its pole term. -/
def twWin (q a : ℕ) (T : ℝ) (y u : ℕ) : ℂ :=
  (∑ n ∈ Ioc y (y+u), (primeWeight n:ℂ) * (phase ((a:ℝ)/q))^n * (n:ℂ)^((T:ℂ)*Complex.I)) -
    arithmeticAmplitude q * (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)

-- the proof follows prime_prefix_at_rational of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), with a general twist and in square norm
theorem twWin_sq_le {q a : ℕ} [NeZero q] (ha : a.Coprime q) (T : ℝ) {y u : ℕ} (hq : q ≤ y)
    (hu : u^2 ≤ 16*y) :
    ‖twWin q a T y u‖^2 ≤ 2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) +
      2*(((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u))^2 := by
  set w := phase ((a:ℝ)/q) with hwdef
  have hw : ‖w‖=1 := norm_phase _
  have hwq : w^q = 1 := root_at_rat (NeZero.pos q) a
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let f := fun n : ℕ => if IsUnit (n:ZMod q) then w^n * (n:ℂ)^((T:ℂ)*Complex.I) else 0
  have hf (n : ℕ) (hn : n∈Ioc y (y+u)) : ‖f n‖≤1 := by
    have hnp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_le y).trans_lt (mem_Ioc.mp hn).1
    unfold f
    split
    · rw [norm_mul,norm_pow,hw,one_pow,one_mul,
        show ‖(n:ℂ)^((T:ℂ)*Complex.I)‖=1 by
          simpa only [Complex.ofReal_natCast] using BalancedShiftedFixedSharp.norm_phase hnp T]
    · simp
  have hθ : (∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*w^n*(n:ℂ)^((T:ℂ)*Complex.I)) =
      ∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n := by
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hUnit : IsUnit (n:ZMod q) := by
        rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp]
        intro hDiv
        exact (not_le.mpr (hq.trans_lt (mem_Ioc.mp hn).1)) (Nat.le_of_dvd (NeZero.pos q) hDiv)
      simp only [f,hUnit,ite_true,mul_assoc]
    · simp only [primeWeight,hp,ite_false,Complex.ofReal_zero,zero_mul]
  set A := polePrimitive T ((y:ℝ)+u) - polePrimitive T y with hA
  have hΛ : (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) =
      ∑ v∈P,(residueWindow q T y u v + A/(q.totient:ℂ))*w^v.val := by
    have h := BalancedGoldbach.mellin_rational_prefix_decompose y u T hwq
    change _ = ∑ v∈P,_
    rw [← h, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hu : IsUnit (n:ZMod q)
    · simp only [f,hu,ite_true]; ring
    · simp only [f,hu,ite_false,mul_zero]
  have hc : (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) - arithmeticAmplitude q * A =
      ∑ v∈P, residueWindow q T y u v * w^v.val := by
    rw [hΛ]
    simp only [add_mul,sum_add_distrib,←mul_sum]
    rw [ramanujan_positive ha]
    unfold arithmeticAmplitude
    ring
  have hPow := BalancedLocalPowers.prime_weight_error y u hu f hf
  have hsplit : twWin q a T y u = ((∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)) +
      ∑ v∈P, residueWindow q T y u v * w^v.val := by
    rw [← hc, twWin, hθ]; ring
  have hLc : ‖(∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)‖ ≤
      ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
    rw [norm_sub_rev]; exact hPow
  have hR : ‖∑ v∈P, residueWindow q T y u v * w^v.val‖ ≤ ∑ v∈P, ‖residueWindow q T y u v‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro v _
    rw [norm_mul,norm_pow,hw,one_pow,mul_one]
  have hCS : (∑ v∈P, ‖residueWindow q T y u v‖)^2 ≤
      (q:ℝ) * ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := P) (f := fun v => ‖residueWindow q T y u v‖)
    have hcard : (P.card:ℝ) ≤ q := by
      exact_mod_cast (card_filter_le _ _).trans_eq (ZMod.card q)
    have h2 : (∑ v∈P, ‖residueWindow q T y u v‖^2) ≤ ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    calc _ ≤ (P.card:ℝ) * ∑ v∈P, ‖residueWindow q T y u v‖^2 := h1
      _ ≤ (q:ℝ) * ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 :=
          mul_le_mul hcard h2 (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [hsplit]
  have hn := norm_add_le ((∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n))
      (∑ v∈P, residueWindow q T y u v * w^v.val)
  have hLc0 := (norm_nonneg _).trans hLc
  have hR0 : 0 ≤ ∑ v∈P, ‖residueWindow q T y u v‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h3 := hn.trans (add_le_add hLc hR)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg ((((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u)) -
    ∑ v∈P, ‖residueWindow q T y u v‖), hCS, h4]

theorem twWin_variance (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ) [NeZero q] (T : ℝ) (X u : ℕ),
    a.Coprime q → 3 ≤ X → q ≤ X → |T| ≤ (X:ℝ)^2 → 1 ≤ u → 3*u ≤ X → u^2 ≤ 16*X →
    (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2) ≤
      2*(q:ℝ)*(2*(C*(u:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 := by
  obtain ⟨C, hC, hmean⟩ := BalancedGoldbach.discrete_residue_mellin_mean hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ T X u ha hX hqX hT hu1 hu3 hu16
  have hu3' : (u:ℝ) ≤ (X:ℝ)/3 := by
    have : (3:ℝ)*(u:ℝ) ≤ X := by exact_mod_cast hu3
    linarith
  have hm := hmean q T X u (by omega) hqX hT hu1 hu3'
  have hpoint : ∀ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2 ≤
      2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) + 2*(70*(Real.log X)^2)^2 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_Ico.mp hy
    have h1 := twWin_sq_le ha T (y := y) (u := u) (hqX.trans hy1) (hu16.trans (by omega))
    have hlog := BalancedGoldbach.log_power_cost X (y+u) hX (by omega)
    have hlog' : ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) ≤ 70*(Real.log X)^2 := by
      simpa only [Nat.cast_add] using hlog
    have h0 : 0 ≤ ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
      have : (0:ℝ) ≤ Real.log ((y:ℝ)+(u:ℝ)) := by
        rw [← Nat.cast_add]; exact Real.log_natCast_nonneg _
      positivity
    have h2 := pow_le_pow_left₀ h0 hlog' 2
    linarith
  have hre : (∑ y ∈ Ico X (2*X), ∑ v : ZMod q, ‖residueWindow q T y u v‖^2) =
      ∑ v : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u v‖^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [Finset.sum_Ico_eq_sum_range, show 2*X - X = X by omega]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add]
  calc (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2)
      ≤ ∑ y ∈ Ico X (2*X), (2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) +
          2*(70*(Real.log X)^2)^2) := sum_le_sum hpoint
    _ = 2*(q:ℝ)*(∑ v : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u v‖^2) +
          2*(X:ℝ)*(70*(Real.log X)^2)^2 := by
        rw [sum_add_distrib, ← mul_sum, hre, sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2*X - X = X by omega]
        ring
    _ ≤ _ := by
        have hq0 : (0:ℝ) ≤ 2*(q:ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hm hq0]

theorem norm_expI_sub (A B : ℝ) :
    ‖Complex.exp ((A:ℂ)*Complex.I) - Complex.exp ((B:ℂ)*Complex.I)‖ ≤ |A - B| := by
  have h : Complex.exp ((A:ℂ)*Complex.I) - Complex.exp ((B:ℂ)*Complex.I) =
      Complex.exp ((B:ℂ)*Complex.I) * (Complex.exp (Complex.I * ((A - B : ℝ):ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem cpow_eq_exp {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (x:ℂ)^((T:ℂ)*Complex.I) = Complex.exp (((T*Real.log x : ℝ):ℂ)*Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1
  push_cast; ring

theorem cpow_step {m : ℝ} (hm : 1 ≤ m) (T : ℝ) :
    ‖((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I) - (polePrimitive T (m+1) - polePrimitive T m)‖ ≤ |T|/m := by
  rw [← BalancedShiftedFixedSharp.integral_phase_eq]
  have hconst : (((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I)) =
      ∫ _t in m..(m+1), (((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I)) := by
    rw [intervalIntegral.integral_const]; simp
  rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_cpow' (by simp))]
  have hb : ∀ t ∈ Set.uIoc m (m+1),
      ‖((m+1:ℝ):ℂ)^((T:ℂ)*Complex.I) - (t:ℂ)^((T:ℂ)*Complex.I)‖ ≤ |T|/m := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [cpow_eq_exp (by linarith) T, cpow_eq_exp ht0 T]
    refine (norm_expI_sub _ _).trans ?_
    rw [← mul_sub, abs_mul]
    have hlog : |Real.log (m+1) - Real.log t| ≤ 1/m := by
      have h1 : Real.log t ≤ Real.log (m+1) := Real.log_le_log ht0 ht.2
      rw [abs_of_nonneg (by linarith)]
      have h2 : Real.log (m+1) - Real.log t = Real.log ((m+1)/t) := by
        rw [Real.log_div (by linarith) ht0.ne']
      rw [h2]
      have h3 : Real.log ((m+1)/t) ≤ (m+1)/t - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h4 : (m+1)/t - 1 ≤ 1/m := by
        rw [div_sub_one ht0.ne', div_le_div_iff₀ ht0 (by linarith)]
        nlinarith [ht.1, ht.2]
      linarith
    calc |T| * |Real.log (m+1) - Real.log t| ≤ |T| * (1/m) :=
          mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ = |T|/m := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using h

theorem pole_sum_error (T : ℝ) (y u : ℕ) (hy : 1 ≤ y) :
    ‖(∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
      (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)‖ ≤ (u:ℝ)*(|T|/y) := by
  have hy0 : (0:ℝ) < y := by exact_mod_cast hy
  induction u with
  | zero =>
    rw [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty]
    simp
  | succ u ih =>
    rw [show y + (u+1) = (y+u)+1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have hstep := cpow_step (m := (y:ℝ)+u) (by
      have : (1:ℝ) ≤ y := by exact_mod_cast hy
      have : (0:ℝ) ≤ u := Nat.cast_nonneg _
      linarith) T
    have hle : |T|/((y:ℝ)+u) ≤ |T|/y :=
      div_le_div_of_nonneg_left (abs_nonneg _) hy0 (by
        have : (0:ℝ) ≤ u := Nat.cast_nonneg _
        linarith)
    have hcast : (((y+u+1:ℕ)):ℂ) = (((y:ℝ)+u+1:ℝ):ℂ) := by push_cast; ring
    have hcast2 : ((y:ℝ)+((u+1:ℕ):ℝ)) = (y:ℝ)+u+1 := by push_cast; ring
    rw [hcast, hcast2]
    have e : (∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) + (((y:ℝ)+u+1:ℝ):ℂ)^((T:ℂ)*Complex.I) -
        (polePrimitive T ((y:ℝ)+u+1) - polePrimitive T y) =
        ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
          (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)) +
        ((((y:ℝ)+u+1:ℝ):ℂ)^((T:ℂ)*Complex.I) -
          (polePrimitive T ((y:ℝ)+u+1) - polePrimitive T ((y:ℝ)+u))) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ih (hstep.trans hle)).trans (le_of_eq ?_))
    push_cast
    ring

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma sum_window_range
theorem sum_window_range' (x t : ℕ) (f : ℕ→ℂ) :
    (∑ n∈Ioc x (x+t),f n)=∑ i∈range t,f (x+1+i) := by
  rw [show Ioc x (x+t)=Ico (x+1) (x+t+1) by ext j; simp only [mem_Ioc,mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [show x+t+1-(x+1)=t by omega,add_comm]

-- the summation-by-parts identity inside follows abel_translated of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran)
/-- Summation by parts in square norm. -/
theorem abel_sq (c g : ℕ → ℂ) (y h : ℕ) {d : ℝ}
    (hg1 : ‖g (y+1+h)‖ ≤ 1)
    (hgd : ∀ j < h, ‖g (y+1+j) - g (y+1+(j+1))‖ ≤ d) :
    ‖∑ n ∈ Ioc y (y+h), c n * g n‖^2 ≤
      2*‖∑ n ∈ Ioc y (y+h), c n‖^2 +
        2*d^2*(h:ℝ)*∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), c n‖^2 := by
  let a := fun i : ℕ => c (y+1+i)
  let v := fun i : ℕ => g (y+1+i)
  let b := fun u => ∑ j∈range u,a j
  have hb (u : ℕ) : b u = ∑ n ∈ Ioc y (y+u), c n := by
    dsimp only [b,a]; rw [←sum_window_range']
  have hId (u : ℕ) : (∑ j∈range u,a j*v j)=b u*v u+∑ j∈range u,b (j+1)*(v j-v (j+1)) := by
    induction u with
    | zero => simp [b]
    | succ u ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      have h : b (u+1)=b u+a u := sum_range_succ _ _
      rw [h]
      ring
  rw [sum_window_range']
  change ‖∑ j∈range h,a j*v j‖^2 ≤ _
  rw [hId]
  have hFirst : ‖b h*v h‖≤‖b h‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hg1
  have hSecond : ‖∑ j∈range h,b (j+1)*(v j-v (j+1))‖ ≤ d*∑ j∈range h,‖b (j+1)‖ := by
    refine (norm_sum_le ..).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgd j (mem_range.mp hj)) (norm_nonneg _)
  have hCS : (∑ j∈range h,‖b (j+1)‖)^2 ≤ (h:ℝ)*∑ j∈range h,‖b (j+1)‖^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun j => ‖b (j+1)‖)
    simpa only [card_range] using this
  have hB0 : 0 ≤ ∑ j∈range h,‖b (j+1)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 := (norm_add_le (b h*v h) (∑ j∈range h,b (j+1)*(v j-v (j+1)))).trans
    (add_le_add hFirst hSecond)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖b h‖ + d*∑ j∈range h,‖b (j+1)‖)^2 ≤
      2*‖b h‖^2 + 2*d^2*(∑ j∈range h,‖b (j+1)‖)^2 := by
    nlinarith [sq_nonneg (‖b h‖ - d*∑ j∈range h,‖b (j+1)‖)]
  have h4 : 2*d^2*(∑ j∈range h,‖b (j+1)‖)^2 ≤ 2*d^2*((h:ℝ)*∑ j∈range h,‖b (j+1)‖^2) :=
    mul_le_mul_of_nonneg_left hCS (by positivity)
  have e : (∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), c n‖^2) = ∑ j∈range h,‖b (j+1)‖^2 := by
    apply sum_congr rfl
    intro j _
    rw [hb]
  rw [← hb h, e]
  linarith

/-- The slowly varying phase that remains after the Mellin twist is removed. -/
def gph (η T : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2*Real.pi*η*(n:ℝ) - T*Real.log (n:ℝ) : ℝ):ℂ)*Complex.I)

theorem norm_gph (η T : ℝ) (n : ℕ) : ‖gph η T n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_pow_eq (η T : ℝ) {n : ℕ} (hn : 0 < n) :
    (phase η)^n = (n:ℂ)^((T:ℂ)*Complex.I) * gph η T n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← BalancedShortMajor.phase_nat, ← Complex.ofReal_natCast n, cpow_eq_exp hn0 T, gph,
    ← Complex.exp_add]
  unfold phase
  congr 1
  push_cast; ring

theorem gph_step (η : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : x₀ ≤ n) :
    ‖gph η (2*Real.pi*η*x₀) n - gph η (2*Real.pi*η*x₀) (n+1)‖ ≤
      2*Real.pi*|η| *(((n:ℝ)+1-x₀)/x₀) := by
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le hx₀ hn
  unfold gph
  refine (norm_expI_sub _ _).trans ?_
  have hL1 : Real.log ((n:ℝ)+1) - Real.log n ≤ 1/(n:ℝ) := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have e : ((n:ℝ)+1)/n - 1 = 1/(n:ℝ) := by field_simp; ring
    linarith
  have hL2 : 1/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have e : 1 - (((n:ℝ)+1)/n)⁻¹ = 1/((n:ℝ)+1) := by field_simp; ring
    linarith
  have hcast : ((n+1:ℕ):ℝ) = (n:ℝ)+1 := by push_cast; ring
  rw [hcast]
  set L := Real.log ((n:ℝ)+1) - Real.log n with hL
  have e : (2*Real.pi*η*(n:ℝ) - 2*Real.pi*η*x₀*Real.log (n:ℝ)) -
      (2*Real.pi*η*((n:ℝ)+1) - 2*Real.pi*η*x₀*Real.log ((n:ℝ)+1)) = -(2*Real.pi*η*(1 - x₀*L)) := by
    rw [hL]; ring
  rw [e, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos Real.pi_pos]
  have h1 : 0 ≤ 1 - x₀*L := by
    have h2 : x₀*L ≤ x₀*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left hL1 hx₀.le
    have h3 : x₀*(1/(n:ℝ)) ≤ 1 := by rw [mul_one_div, div_le_one hn0]; exact hn
    linarith
  have h2 : 1 - x₀*L ≤ ((n:ℝ)+1-x₀)/x₀ := by
    have h3 : x₀*(1/((n:ℝ)+1)) ≤ x₀*L := mul_le_mul_of_nonneg_left hL2 hx₀.le
    have h4 : 1 - x₀*(1/((n:ℝ)+1)) = ((n:ℝ)+1-x₀)/((n:ℝ)+1) := by field_simp
    have h5 : ((n:ℝ)+1-x₀)/((n:ℝ)+1) ≤ ((n:ℝ)+1-x₀)/x₀ :=
      div_le_div_of_nonneg_left (by linarith) hx₀ (by linarith)
    linarith
  rw [abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The coefficient sequence on the fixed interval after the model is removed. -/
def coef (q a : ℕ) (n : ℕ) : ℂ :=
  (primeWeight n:ℂ) * (phase ((a:ℝ)/q))^n - arithmeticAmplitude q

def cTw (q a : ℕ) (T : ℝ) (n : ℕ) : ℂ := coef q a n * (n:ℂ)^((T:ℂ)*Complex.I)

theorem cTw_sum (q a : ℕ) (T : ℝ) (y u : ℕ) :
    (∑ n ∈ Ioc y (y+u), cTw q a T n) = twWin q a T y u -
      arithmeticAmplitude q * ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
        (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)) := by
  unfold cTw coef twWin
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

theorem cTw_sum_sq {q a : ℕ} [NeZero q] (T : ℝ) {y u : ℕ} (hy : 1 ≤ y) :
    ‖∑ n ∈ Ioc y (y+u), cTw q a T n‖^2 ≤ 2*‖twWin q a T y u‖^2 + 2*((u:ℝ)*(|T|/y))^2 := by
  rw [cTw_sum]
  have h1 := pole_sum_error T y u hy
  have h2 : ‖arithmeticAmplitude q * ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
      (polePrimitive T ((y:ℝ)+u) - polePrimitive T y))‖ ≤ (u:ℝ)*(|T|/y) := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖(∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
          (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)‖ :=
          mul_le_mul_of_nonneg_right BalancedShortMajor.norm_amplitude_le_one (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  have h3 := norm_sub_le (twWin q a T y u) (arithmeticAmplitude q *
      ((∑ n ∈ Ioc y (y+u), (n:ℂ)^((T:ℂ)*Complex.I)) -
        (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans (add_le_add le_rfl h2)) 2
  nlinarith [sq_nonneg (‖twWin q a T y u‖ - (u:ℝ)*(|T|/y))]

def bseq (q a x H : ℕ) (η : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc x (x+H) then coef q a n * (phase η)^n else 0

theorem window_inside {q a : ℕ} {x H h y : ℕ} (η : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hyh : y + h ≤ x + H) :
    ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2 ≤
      2*‖∑ n ∈ Ioc y (y+h), cTw q a (2*Real.pi*η*x) n‖^2 +
      2*(2*Real.pi*|η| *(((H:ℝ)+1)/x))^2*(h:ℝ)*
        ∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), cTw q a (2*Real.pi*η*x) n‖^2 := by
  set T := 2*Real.pi*η*(x:ℝ) with hT
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx
  have e : (∑ n ∈ Ioc y (y+h), bseq q a x H η n) =
      ∑ n ∈ Ioc y (y+h), cTw q a T n * gph η T n := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    have hmem : n ∈ Ioc x (x+H) := mem_Ioc.mpr ⟨by omega, by omega⟩
    rw [bseq, if_pos hmem, cTw, phase_pow_eq η T (by omega : 0 < n)]
    ring
  rw [e]
  apply abel_sq
  · rw [norm_gph]
  · intro j hj
    have hn : (x:ℝ) ≤ ((y+1+j:ℕ):ℝ) := by exact_mod_cast (by omega : x ≤ y+1+j)
    have hs := gph_step η hx0 hn
    rw [show y+1+(j+1) = (y+1+j)+1 by ring]
    refine hs.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hx0.le
    have h5 : ((y+1+j:ℕ):ℝ) ≤ (x:ℝ) + H := by exact_mod_cast (by omega : y+1+j ≤ x+H)
    linarith

theorem moving_energy (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q a : ℕ) [NeZero q] (X x H h : ℕ) (η : ℝ),
    a.Coprime q → 3 ≤ X → q ≤ X → 1 ≤ h → 3*h ≤ X → h^2 ≤ 16*X → X + h ≤ x → x + H < 2*X →
    2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 →
    (∑ y ∈ Ico X (2*X), ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2) ≤
      (2 + 2*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        (2*(2*(q:ℝ)*(2*(C*(h:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
          2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      ((H:ℝ)+1)*((4 + 4*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        ((h:ℝ)*(2*Real.pi*|η|))^2) +
      2*(h:ℝ)*((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
  obtain ⟨C, hC, hvar⟩ := twWin_variance hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ X x H h η ha hX hqX hh1 hh3 hh16 hXx hxH hTX
  set T := 2*Real.pi*η*(x:ℝ) with hT
  have hTabs : |T| = 2*Real.pi*|η| * (x:ℝ) := by
    rw [hT, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos Real.pi_pos,
      abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ (x:ℝ))]
  have hTX' : |T| ≤ (X:ℝ)^2 := by rw [hTabs]; exact hTX
  set d := 2*Real.pi*|η| * (((H:ℝ)+1)/x) with hd
  set ε := (h:ℝ)*(2*Real.pi*|η|) with hε
  set Vb := 2*(q:ℝ)*(2*(C*(h:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
          2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 with hVb
  have hXpos : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hx1 : 1 ≤ x := by omega
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx1
  have hV : ∀ u, 1 ≤ u → u ≤ h → (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2) ≤ Vb := by
    intro u hu1 huh
    have h1 := hvar q a T X u ha hX hqX hTX' hu1 (by omega) ((Nat.pow_le_pow_left huh 2).trans hh16)
    refine h1.trans ?_
    rw [hVb]
    have hu' : (u:ℝ) ≤ h := by exact_mod_cast huh
    gcongr
  have hlogX : 0 ≤ Real.log (3*(X:ℝ)) + 1 := by
    have h3 : (3:ℝ) ≤ X := by exact_mod_cast hX
    have : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
    linarith
  let F₁ : ℕ → ℝ := fun y => 2*(2*‖twWin q a T y h‖^2) +
    2*d^2*(h:ℝ)*∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2)
  let F₂ : ℕ → ℝ := fun y => if (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h) then
    ((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 else 0
  let F₃ : ℕ → ℝ := fun y => if x ≤ y ∧ y + h ≤ x + H then (4 + 4*(d*(h:ℝ))^2)*ε^2 else 0
  have hF₁ : ∀ y, 0 ≤ F₁ y := fun y => by dsimp only [F₁]; positivity
  have hF₂ : ∀ y, 0 ≤ F₂ y := fun y => by dsimp only [F₂]; split_ifs <;> positivity
  have hF₃ : ∀ y, 0 ≤ F₃ y := fun y => by dsimp only [F₃]; split_ifs <;> positivity
  have hpt : ∀ y ∈ Ico X (2*X),
      ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2 ≤ F₁ y + F₃ y + F₂ y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_Ico.mp hy
    by_cases hin : x ≤ y ∧ y + h ≤ x + H
    · have hw := window_inside (q := q) (a := a) η hx1 hin.1 hin.2
      have hpre : ∀ u, u ≤ h → ‖∑ n ∈ Ioc y (y+u), cTw q a T n‖^2 ≤
          2*‖twWin q a T y u‖^2 + 2*ε^2 := by
        intro u hu
        have h1 := cTw_sum_sq (q := q) (a := a) T (y := y) (u := u) (by omega)
        refine h1.trans ?_
        have hy0 : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
        have hxy : (x:ℝ) ≤ y := by exact_mod_cast hin.1
        have h2 : (u:ℝ)*(|T|/y) ≤ ε := by
          rw [hε]
          apply mul_le_mul (by exact_mod_cast hu) _ (by positivity) (Nat.cast_nonneg _)
          rw [hTabs, div_le_iff₀ hy0]
          exact mul_le_mul_of_nonneg_left hxy (by positivity)
        have h3 : 0 ≤ (u:ℝ)*(|T|/y) := by positivity
        nlinarith [pow_le_pow_left₀ h3 h2 2]
      refine hw.trans ?_
      have e1 := hpre h le_rfl
      have e2 : (∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), cTw q a T n‖^2) ≤
          ∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2 + 2*ε^2) :=
        sum_le_sum fun j hj => hpre (j+1) (by have := mem_range.mp hj; omega)
      have e3 : 2*d^2*(h:ℝ)*(∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), cTw q a T n‖^2) ≤
          2*d^2*(h:ℝ)*∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2 + 2*ε^2) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      have e4 : (∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2 + 2*ε^2)) =
          (∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2)) + (h:ℝ)*(2*ε^2) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have e5 : F₃ y = (4 + 4*(d*(h:ℝ))^2)*ε^2 := by
        dsimp only [F₃]; rw [if_pos hin]
      have := hF₂ y
      rw [e4] at e3
      rw [e5]
      dsimp only [F₁]
      nlinarith [e1, e3]
    · by_cases hout : y + h ≤ x ∨ x + H ≤ y
      · have hz : (∑ n ∈ Ioc y (y+h), bseq q a x H η n) = 0 := by
          apply sum_eq_zero
          intro n hn
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
          have hno : n ∉ Ioc x (x+H) := by
            intro hm
            obtain ⟨h3, h4⟩ := mem_Ioc.mp hm
            omega
          simp only [bseq, hno, if_false]
        rw [hz, norm_zero]
        have h1 := hF₁ y
        have h2 := hF₂ y
        have h4 := hF₃ y
        have h3 : (0:ℝ)^2 = 0 := by norm_num
        linarith
      · have hstr : (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h) := by omega
        have hb : ∀ n ∈ Ioc y (y+h), ‖bseq q a x H η n‖ ≤ Real.log (3*(X:ℝ)) + 1 := by
          intro n hn
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
          unfold bseq
          split_ifs
          · rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one, coef]
            refine (norm_sub_le _ _).trans
              (add_le_add ?_ BalancedShortMajor.norm_amplitude_le_one)
            rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one]
            refine (BalancedLocalPowers.norm_prime_weight n).trans ?_
            apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
            exact_mod_cast (by omega : n ≤ 3*X)
          · rw [norm_zero]; exact hlogX
        have hs : ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖ ≤ (h:ℝ)*(Real.log (3*(X:ℝ))+1) := by
          refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans (le_of_eq ?_))
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
          simp
        have h1 := hF₁ y
        have h4 := hF₃ y
        have h5 := pow_le_pow_left₀ (norm_nonneg _) hs 2
        have h6 : F₂ y = ((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
          dsimp only [F₂]; rw [if_pos hstr]
        linarith
  have hcol : ∀ u, 1 ≤ u → u ≤ h →
      (∑ y ∈ Ico X (2*X), (2*‖twWin q a T y u‖^2)) ≤ 2*Vb := by
    intro u hu1 huh
    rw [← mul_sum]
    have := hV u hu1 huh
    linarith
  have hsum1 : (∑ y ∈ Ico X (2*X), F₁ y) ≤ (2 + 2*(d*(h:ℝ))^2)*(2*Vb) := by
    have hA : (∑ y ∈ Ico X (2*X), 2*(2*‖twWin q a T y h‖^2)) ≤ 2*(2*Vb) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol h hh1 le_rfl) (by norm_num)
    have hB : (∑ y ∈ Ico X (2*X), 2*d^2*(h:ℝ)*∑ j ∈ range h, (2*‖twWin q a T y (j+1)‖^2)) ≤
        2*d^2*(h:ℝ)*((h:ℝ)*(2*Vb)) := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (∑ j ∈ range h, ∑ y ∈ Ico X (2*X), (2*‖twWin q a T y (j+1)‖^2))
          ≤ ∑ _j ∈ range h, (2*Vb) :=
            sum_le_sum fun j hj => hcol (j+1) (by omega) (by have := mem_range.mp hj; omega)
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    dsimp only [F₁]
    rw [sum_add_distrib]
    calc _ ≤ 2*(2*Vb) + 2*d^2*(h:ℝ)*((h:ℝ)*(2*Vb)) := add_le_add hA hB
      _ = _ := by ring
  have hsum2 : (∑ y ∈ Ico X (2*X), F₂ y) ≤ 2*(h:ℝ)*((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
    dsimp only [F₂]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hsub : (Ico X (2*X)).filter (fun y => (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h)) ⊆
        Ico (x - h) x ∪ Ico (x + H - h) (x + H) := by
      intro y hy
      obtain ⟨_, hy'⟩ := mem_filter.mp hy
      rcases hy' with h1 | h1
      · exact mem_union_left _ (mem_Ico.mpr ⟨by omega, h1.1⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, h1.1⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.card_Ico] at hc
    have hc2 : ((Ico X (2*X)).filter
        (fun y => (y < x ∧ x < y + h) ∨ (y < x + H ∧ x + H < y + h))).card ≤ 2*h := by omega
    exact_mod_cast hc2
  have hsum3 : (∑ y ∈ Ico X (2*X), F₃ y) ≤ ((H:ℝ)+1)*((4 + 4*(d*(h:ℝ))^2)*ε^2) := by
    dsimp only [F₃]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hsub : (Ico X (2*X)).filter (fun y => x ≤ y ∧ y + h ≤ x + H) ⊆ Icc x (x + H) := by
      intro y hy
      obtain ⟨_, hy'⟩ := mem_filter.mp hy
      exact mem_Icc.mpr ⟨hy'.1, by omega⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc2 : ((Ico X (2*X)).filter (fun y => x ≤ y ∧ y + h ≤ x + H)).card ≤ H + 1 := by omega
    exact_mod_cast hc2
  calc (∑ y ∈ Ico X (2*X), ‖∑ n ∈ Ioc y (y+h), bseq q a x H η n‖^2)
      ≤ ∑ y ∈ Ico X (2*X), (F₁ y + F₃ y + F₂ y) := sum_le_sum hpt
    _ = (∑ y ∈ Ico X (2*X), F₁ y) + (∑ y ∈ Ico X (2*X), F₃ y) + ∑ y ∈ Ico X (2*X), F₂ y := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add hsum1 hsum3) hsum2

-- copied from Conjectures.Goldbach.WindowPowerException (zhu-chen), lemma WindowGrhArc.interior_energy
theorem interior_energy (X h : ℕ) (b : ℕ → ℂ) (hsmall : h≤X)
    (supp : ∀ n, n≤X+h ∨ 2*X≤n → b n=0) :
    (∑ m∈range (4*X+1+h), ‖Vcr.moving (4*X+1) h b m‖^2) =
      ∑ y∈Ico X (2*X), ‖∑ n∈Ioc y (y+h), b n‖^2 := by
  let S := (Ico X (2*X)).image (fun y => y+h)
  have sub : S ⊆ range (4*X+1+h) := by
    intro m hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    have := (mem_Ico.mp hy).2
    exact mem_range.mpr (by omega)
  have z (m : ℕ) (hm : m ∉ S) : Vcr.moving (4*X+1) h b m=0 := by
    rw [Vcr.V21l]; apply sum_eq_zero
    intro n hn
    obtain ⟨_,nl,nu⟩ := mem_filter.mp hn
    apply supp
    by_contra! out
    apply hm
    apply mem_image.mpr ⟨m-h,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [←sum_subset sub (by intro m _ hm; simp [z m hm])]
  unfold S
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)]
  apply sum_congr rfl
  intro y hy
  rw [Vcr.V21l]
  have e : (range (4*X+1)).filter (fun n => y+h+1-h≤n ∧ n≤y+h) = Ioc y (y+h) := by
    ext n; simp only [mem_filter,mem_range,mem_Ioc]; have t := (mem_Ico.mp hy).2; omega
  rw [e]

theorem poly_eq (q a x H X : ℕ) (η s : ℝ) (hX : x + H < 4*X + 1) :
    Vcr.poly (4*X+1) (bseq q a x H η) s =
      primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s) := by
  unfold Vcr.poly
  rw [primeExp, profile, BalancedShortMajor.kernel_eq_sum, mul_sum, ← sum_sub_distrib]
  have hsub : Ioc x (x+H) ⊆ range (4*X+1) := by
    intro n hn; exact mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro n hn
    rw [bseq, if_pos hn, coef]
    have h1 : V31.phase ((n:ℝ)*s) = (phase s)^n := BalancedShortMajor.phase_nat n s
    rw [h1, BalancedShortMajor.phase_additive (η+s), BalancedShortMajor.phase_additive η s,
      mul_pow, mul_pow]
    ring
  · intro n _ hn
    rw [bseq, if_neg hn, zero_mul]

/-- The difference between the prime sum and its model, integrated over a short arc around a/q+η. -/
theorem cellA (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q a : ℕ) [NeZero q] (X x H h : ℕ) (η δ : ℝ),
    a.Coprime q → 3 ≤ X → q ≤ X → 1 ≤ h → 3*h ≤ X → h^2 ≤ 16*X → X + h ≤ x → x + H < 2*X →
    2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 → 0 ≤ δ → 6*(h:ℝ)*δ ≤ 1 →
    (h:ℝ)^2/4*(∫ s in (-δ)..δ, ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2) ≤
      (2 + 2*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        (2*(2*(q:ℝ)*(2*(C*(h:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
          2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      ((H:ℝ)+1)*((4 + 4*((2*Real.pi*|η| * (((H:ℝ)+1)/x))*(h:ℝ))^2) *
        ((h:ℝ)*(2*Real.pi*|η|))^2) +
      2*(h:ℝ)*((h:ℝ)*(Real.log (3*(X:ℝ))+1))^2 := by
  obtain ⟨C, hC, hen⟩ := moving_energy hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ X x H h η δ ha hX hqX hh1 hh3 hh16 hXx hxH hTX hδ hw
  have g := Vcr.V1zo (4*X+1) h (bseq q a x H η) δ hh1 hδ hw
  have supp : ∀ n, n≤X+h ∨ 2*X≤n → bseq q a x H η n = 0 := by
    intro n hn
    have hno : n ∉ Ioc x (x+H) := by
      intro hm
      obtain ⟨h3, h4⟩ := mem_Ioc.mp hm
      omega
    simp only [bseq, hno, if_false]
  rw [interior_energy X h _ (by omega) supp] at g
  have e : (fun s => ‖Vcr.poly (4*X+1) (bseq q a x H η) s‖^2) =
      fun s => ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2 := by
    funext s
    rw [poly_eq q a x H X η s (by omega)]
  rw [e] at g
  exact g.trans (hen q a X x H h η ha hX hqX hh1 hh3 hh16 hXx hxH hTX)

end Cell

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

namespace Cell

open BalancedGoldbach.MajorKernel (phase norm_phase window)
open BalancedShortMajor (arithmeticAmplitude primeExp profile kernel majorSet)
open MeasureTheory

theorem norm_window_neg (lo hi : ℕ) (β : ℝ) : ‖window lo hi (-β)‖ = ‖window lo hi β‖ := by
  have hp : phase (-β) = (starRingEnd ℂ) (phase β) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hw : window lo hi (-β) = (starRingEnd ℂ) (window lo hi β) := by
    unfold window
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [hp, map_pow]
  rw [hw, Complex.norm_conj]

theorem tail_integral (lo hi : ℕ) {ω b₁ b₂ : ℝ} (hω : 0 < ω) (hω2 : ω ≤ 1/2)
    (hb₁ : -(1/2) ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1/2) :
    (∫ β in b₁..b₂, (if ω < |β| then ‖window lo hi β‖^2 else 0)) ≤ 1/(2*ω) := by
  set G : ℝ → ℝ := fun β => if ω < |β| then ‖window lo hi β‖^2 else 0 with hG
  have hC : Continuous (fun β => ‖window lo hi β‖^2) := by
    have hc : Continuous (window lo hi) := by unfold window phase; fun_prop
    exact (hc.norm.pow 2)
  have hS : MeasurableSet {β : ℝ | ω < |β|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hGi : G = Set.indicator {β : ℝ | ω < |β|} (fun β => ‖window lo hi β‖^2) := by
    funext β
    simp only [hG, Set.indicator, Set.mem_setOf_eq]
  have hint : ∀ a b : ℝ, IntervalIntegrable G volume a b := by
    intro a b
    rw [hGi]
    exact ⟨(hC.intervalIntegrable a b).1.indicator hS, (hC.intervalIntegrable a b).2.indicator hS⟩
  have hG0 : ∀ β, 0 ≤ G β := by
    intro β
    simp only [hG]
    split_ifs
    · positivity
    · exact le_rfl
  have hGle : ∀ β, G β ≤ ‖window lo hi β‖^2 := by
    intro β
    simp only [hG]
    split_ifs
    · exact le_rfl
    · positivity
  have h1 : (∫ β in b₁..b₂, G β) ≤ ∫ β in (-(1/2:ℝ))..(1/2), G β :=
    intervalIntegral.integral_mono_interval hb₁ hb hb₂ (Filter.Eventually.of_forall hG0) (hint _ _)
  have h2 : (∫ β in (-(1/2:ℝ))..(1/2), G β) =
      (∫ β in (-(1/2:ℝ))..0, G β) + ∫ β in (0:ℝ)..(1/2), G β :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hpos : (∫ β in (0:ℝ)..(1/2), G β) ≤ 1/(4*ω) := by
    have h3 : (∫ β in (0:ℝ)..(1/2), G β) = (∫ β in (0:ℝ)..ω, G β) + ∫ β in ω..(1/2), G β :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have h4 : (∫ β in (0:ℝ)..ω, G β) = 0 := by
      have hz : ∀ β ∈ Set.uIcc (0:ℝ) ω, G β = (fun _ => (0:ℝ)) β := by
        intro β hβ
        rw [Set.uIcc_of_le hω.le] at hβ
        simp only [hG]
        rw [if_neg]
        rw [abs_of_nonneg hβ.1]; exact not_lt.mpr hβ.2
      rw [intervalIntegral.integral_congr hz]
      simp
    have h5 : (∫ β in ω..(1/2), G β) ≤ ∫ β in ω..(1/2), ‖window lo hi β‖^2 :=
      intervalIntegral.integral_mono_on hω2 (hint _ _) (hC.intervalIntegrable _ _)
        (fun β _ => hGle β)
    have h6 := BalancedGoldbach.MajorKernel.positive_tail_square lo hi hω hω2
    linarith
  have hneg : (∫ β in (-(1/2:ℝ))..0, G β) ≤ 1/(4*ω) := by
    have h3 : (∫ β in (-(1/2:ℝ))..0, G β) = ∫ β in (0:ℝ)..(1/2), G (-β) := by
      rw [intervalIntegral.integral_comp_neg (fun β => G β)]
      simp
    have h4 : ∀ β, G (-β) = G β := by
      intro β
      simp only [hG, abs_neg, norm_window_neg]
    rw [h3]
    simp only [h4]
    exact hpos
  have e : 1/(2*ω) = 1/(4*ω) + 1/(4*ω) := by field_simp; ring
  linarith

theorem kernel_parseval (x H : ℕ) : (∫ β in (-(1/2:ℝ))..(1/2), ‖kernel x H β‖^2) = H := by
  have h := ShortAPAdditive.parseval (Ioc x (x+H)) (fun _ => (1:ℂ)) (-(1/2:ℝ))
  have e : ∀ β : ℝ, kernel x H β = ∑ k ∈ Ioc x (x+H), (1:ℂ) * ShortAPAdditive.Ex ((k:ℝ)*β) := by
    intro β
    rw [BalancedShortMajor.kernel_eq_sum]
    apply sum_congr rfl
    intro k _
    rw [one_mul]
    exact (BalancedShortMajor.phase_nat k β).symm
  simp only [e]
  have e2 : (-(1/2:ℝ)+1) = 1/2 := by norm_num
  rw [e2] at h
  rw [h]
  simp

theorem amp_sq_le (q : ℕ) (hq : 0 < q) : ‖arithmeticAmplitude q‖^2 ≤ 4/(q:ℝ) := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : ‖arithmeticAmplitude q‖ ≤ 1/(q.totient:ℝ) := by
    unfold arithmeticAmplitude
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (GoldbachDensity.norm_moebius_le q) hφ.le
  have h2 := ThinRamanujan.sqrt_le_twice_totient q
  have h3 : (q:ℝ) ≤ 4*(q.totient:ℝ)^2 := by
    have h5 := Real.sq_sqrt hq0.le
    nlinarith [Real.sqrt_nonneg (q:ℝ)]
  have h4 : ‖arithmeticAmplitude q‖^2 ≤ (1/(q.totient:ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h4.trans ?_
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hq0]
  linarith

theorem indicator_shift_integrable (W : Set ℝ) (hW : MeasurableSet W) (F : ℝ → ℝ)
    (hF : Continuous F) (c a b : ℝ) :
    IntervalIntegrable (fun s => W.indicator F (c + s)) volume a b := by
  have hm : Measurable (fun s : ℝ => c + s) := (continuous_const.add continuous_id).measurable
  have hpre : MeasurableSet ((fun s : ℝ => c + s) ⁻¹' W) := hW.preimage hm
  have e : (fun s => W.indicator F (c + s)) =
      ((fun s : ℝ => c + s) ⁻¹' W).indicator (fun s => F (c + s)) := by
    funext s
    by_cases h : c + s ∈ W
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show s ∈ (fun s : ℝ => c + s) ⁻¹' W from h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show s ∉ (fun s : ℝ => c + s) ⁻¹' W from h)]
  rw [e]
  have hc : Continuous (fun s => F (c + s)) := hF.comp (continuous_const.add continuous_id)
  exact ⟨(hc.intervalIntegrable a b).1.indicator hpre, (hc.intervalIntegrable a b).2.indicator hpre⟩

/-- A short arc around a/q+η: the minor part of the prime sum is controlled by the difference to
the model and by the tail of the model. -/
theorem cell_model_bound (x H Q : ℕ) (hH : 0 < H) (hQ : 0 < Q) (hsmall : 2*(Q:ℝ)*Q < H)
    (q a : ℕ) (hq : 0 < q) (η δ : ℝ) (hδ : 0 ≤ δ) (hrange : |η| + δ ≤ 1/2) :
    (∫ t in ((a:ℝ)/q + η - δ)..((a:ℝ)/q + η + δ),
        (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) t) ≤
      2*(∫ s in (-δ)..δ, ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2) +
        8*(H:ℝ)/Q := by
  have hWm : MeasurableSet (majorSet H Q)ᶜ := (BalancedShortMajor.majorSet_measurable H Q).compl
  set c := (a:ℝ)/q + η with hc
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hPE : Continuous (fun u => primeExp x H u) := by unfold primeExp phase; fun_prop
  have hwin : Continuous (window (x+1) (x+H)) := by unfold window phase; fun_prop
  have hker : Continuous (fun β => kernel x H β) := hwin
  have hprof : Continuous (fun β => profile x H q β) := by
    unfold profile; exact continuous_const.mul hker
  have hF : Continuous (fun u => ‖primeExp x H u‖^2) := hPE.norm.pow 2
  set Dn : ℝ → ℝ := fun s => ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖^2
    with hDn
  have hDc : Continuous Dn := by
    have h1 : Continuous (fun s : ℝ => primeExp x H ((η + s) + (a:ℝ)/q)) :=
      hPE.comp ((continuous_const.add continuous_id).add continuous_const)
    have h2 : Continuous (fun s : ℝ => profile x H q (η + s)) :=
      hprof.comp (continuous_const.add continuous_id)
    exact ((h1.sub h2).norm.pow 2)
  set ω := (Q:ℝ)/((q:ℝ)*H) with hω
  have hG : Continuous (fun β => ‖window (x+1) (x+H) β‖^2) := hwin.norm.pow 2
  set M : ℝ → ℝ := fun β => if q ≤ Q then (if ω < |β| then ‖window (x+1) (x+H) β‖^2 else 0)
    else ‖window (x+1) (x+H) β‖^2 with hM
  have hM0 : ∀ β, 0 ≤ M β := by
    intro β
    simp only [hM]
    split_ifs
    · positivity
    · exact le_rfl
    · positivity
  have hMshift : IntervalIntegrable (fun s => M (η + s)) volume (-δ) δ := by
    by_cases h1 : q ≤ Q
    · have hS : MeasurableSet {β : ℝ | ω < |β|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hMi : M = Set.indicator {β : ℝ | ω < |β|} (fun β => ‖window (x+1) (x+H) β‖^2) := by
        funext β
        simp only [hM, h1, if_true, Set.indicator, Set.mem_setOf_eq]
      rw [hMi]
      exact indicator_shift_integrable _ hS _ hG η _ _
    · have hMi : M = fun β => ‖window (x+1) (x+H) β‖^2 := by
        funext β
        simp only [hM, h1, if_false]
      rw [hMi]
      exact (hG.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hsub : (∫ t in (c - δ)..(c + δ), (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) t) =
      ∫ s in (-δ)..δ, (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) (c + s) := by
    rw [intervalIntegral.integral_comp_add_left
      (fun t => (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) t) c, ← sub_eq_add_neg]
  have hpt : ∀ s : ℝ, (majorSet H Q)ᶜ.indicator (fun u => ‖primeExp x H u‖^2) (c + s) ≤
      2*Dn s + 2*(‖arithmeticAmplitude q‖^2 * M (η + s)) := by
    intro s
    have hDn0 : 0 ≤ Dn s := by simp only [hDn]; positivity
    have hAM : 0 ≤ ‖arithmeticAmplitude q‖^2 * M (η + s) := mul_nonneg (sq_nonneg _) (hM0 _)
    by_cases ht : c + s ∈ majorSet H Q
    · rw [Set.indicator_of_notMem (show c + s ∉ (majorSet H Q)ᶜ from fun h => h ht)]
      linarith
    · rw [Set.indicator_of_mem (show c + s ∈ (majorSet H Q)ᶜ from ht)]
      have hcs : c + s = (η + s) + (a:ℝ)/q := by rw [hc]; ring
      have hn : ‖primeExp x H (c + s)‖ ≤
          ‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖ + ‖profile x H q (η + s)‖ := by
        rw [hcs]
        have e : primeExp x H ((η + s) + (a:ℝ)/q) =
            (primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)) + profile x H q (η + s) := by
          ring
        calc ‖primeExp x H ((η + s) + (a:ℝ)/q)‖
            = ‖(primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)) +
                profile x H q (η + s)‖ := by rw [← e]
          _ ≤ _ := norm_add_le _ _
      have hprofn : ‖profile x H q (η + s)‖^2 ≤ ‖arithmeticAmplitude q‖^2 * M (η + s) := by
        unfold profile kernel
        rw [norm_mul, mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simp only [hM]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply ht
          apply BalancedShortMajor.onMajor_subset hH hQ hsmall
          refine ⟨(a:ℤ), q, hq, by exact_mod_cast h1, ?_⟩
          have e : (q:ℝ)*(c+s) - ((a:ℤ):ℝ) = (q:ℝ)*(η+s) := by
            rw [hc]; push_cast; field_simp; ring
          rw [e, abs_mul, abs_of_pos hqr]
          have h3 : |η + s| ≤ ω := not_lt.mp h2
          calc (q:ℝ) * |η+s| ≤ (q:ℝ)*ω := mul_le_mul_of_nonneg_left h3 hqr.le
            _ = (Q:ℝ)/H := by rw [hω]; field_simp
        · exact le_rfl
      have h5 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      simp only [hDn]
      nlinarith [sq_nonneg (‖primeExp x H ((η + s) + (a:ℝ)/q) - profile x H q (η + s)‖ -
        ‖profile x H q (η + s)‖)]
  have hMbound : ‖arithmeticAmplitude q‖^2 * (∫ β in (η - δ)..(η + δ), M β) ≤ 4*(H:ℝ)/Q := by
    have hamp := amp_sq_le q hq
    have habs := abs_le.mp (show |η| ≤ 1/2 - δ by linarith)
    by_cases h1 : q ≤ Q
    · have hω0 : 0 < ω := by rw [hω]; positivity
      have hω2 : ω ≤ 1/2 := by
        rw [hω, div_le_iff₀ (by positivity)]
        have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
        have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
        nlinarith
      have ht := tail_integral (x+1) (x+H) hω0 hω2 (show -(1/2) ≤ η - δ by linarith [habs.1])
        (show η - δ ≤ η + δ by linarith) (show η + δ ≤ 1/2 by linarith [habs.2])
      have hMe : (∫ β in (η - δ)..(η + δ), M β) = ∫ β in (η - δ)..(η + δ),
          (if ω < |β| then ‖window (x+1) (x+H) β‖^2 else 0) := by
        apply intervalIntegral.integral_congr
        intro β _
        simp only [hM, h1, if_true]
      rw [hMe]
      have h0 : 0 ≤ ∫ β in (η - δ)..(η + δ),
          (if ω < |β| then ‖window (x+1) (x+H) β‖^2 else 0) := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro β _
        split_ifs
        · positivity
        · exact le_rfl
      calc _ ≤ (4/(q:ℝ)) * (1/(2*ω)) := mul_le_mul hamp ht h0 (by positivity)
        _ = 2*(H:ℝ)/Q := by rw [hω]; field_simp; ring
        _ ≤ 4*(H:ℝ)/Q := by
            apply div_le_div_of_nonneg_right _ hQr.le
            linarith
    · have hMe : (∫ β in (η - δ)..(η + δ), M β) = ∫ β in (η - δ)..(η + δ), ‖kernel x H β‖^2 := by
        apply intervalIntegral.integral_congr
        intro β _
        simp only [hM, h1, if_false, kernel]
      rw [hMe]
      have hkc : Continuous (fun β => ‖kernel x H β‖^2) := hker.norm.pow 2
      have hmono : (∫ β in (η - δ)..(η + δ), ‖kernel x H β‖^2) ≤
          ∫ β in (-(1/2:ℝ))..(1/2), ‖kernel x H β‖^2 :=
        intervalIntegral.integral_mono_interval (by linarith [habs.1]) (by linarith)
          (by linarith [habs.2]) (Filter.Eventually.of_forall fun β => sq_nonneg _)
          (hkc.intervalIntegrable _ _)
      rw [kernel_parseval] at hmono
      have h0 : 0 ≤ ∫ β in (η - δ)..(η + δ), ‖kernel x H β‖^2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun β _ => sq_nonneg _)
      have hqQ : (Q:ℝ) < q := by exact_mod_cast (not_le.mp h1)
      calc _ ≤ (4/(q:ℝ)) * (H:ℝ) := mul_le_mul hamp hmono h0 (by positivity)
        _ ≤ 4*(H:ℝ)/Q := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hqr hQr]
            nlinarith
  rw [hsub]
  have hint1 := indicator_shift_integrable _ hWm _ hF c (-δ) δ
  have hint2 : IntervalIntegrable (fun s => 2*Dn s + 2*(‖arithmeticAmplitude q‖^2 * M (η + s)))
      volume (-δ) δ :=
    ((hDc.intervalIntegrable _ _).const_mul 2).add ((hMshift.const_mul _).const_mul 2)
  have hmono := intervalIntegral.integral_mono_on (by linarith : -δ ≤ δ) hint1 hint2
    (fun s _ => hpt s)
  have hsplit : (∫ s in (-δ)..δ, (2*Dn s + 2*(‖arithmeticAmplitude q‖^2 * M (η + s)))) =
      2*(∫ s in (-δ)..δ, Dn s) + 2*(‖arithmeticAmplitude q‖^2 * ∫ β in (η - δ)..(η + δ), M β) := by
    rw [intervalIntegral.integral_add ((hDc.intervalIntegrable _ _).const_mul 2)
      ((hMshift.const_mul _).const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun β => M β) η, ← sub_eq_add_neg]
  rw [hsplit] at hmono
  have e8 : 8*(H:ℝ)/Q = 2*(4*(H:ℝ)/Q) := by ring
  rw [e8]
  linarith

/-- The arithmetic behind the cell bound, with the powers of N kept abstract. -/
theorem num_final {Nr s P τ R hr qr gr xr Hr ηa Vb lg ID p : ℝ}
    (hs : 0 < s) (hss : s*s = Nr) (hP : 1 ≤ P) (hτ : 0 < τ) (hR : 1 ≤ R)
    (hh0 : 0 < hr) (hq1 : 1 ≤ qr) (hg0 : 0 < gr) (hg1 : gr ≤ 2*s/3) (hg2 : s ≤ 7*gr)
    (hx : 3*Nr/8 ≤ xr) (hH1 : Hr + 1 ≤ 9*hr) (hH0 : 0 ≤ Hr)
    (hη0 : 0 ≤ ηa) (hηq : ηa*qr ≤ τ)
    (hVb : Vb ≤ qr*gr*Nr*P) (hlg : lg ≤ P)
    (h32 : 32*hr*τ ≤ s*R) (hp0 : 0 < p) (hp2 : p^2 ≤ 10)
    (hB : gr^2/4*ID ≤ (2 + 2*((2*p*ηa*((Hr+1)/xr))*gr)^2)*(2*Vb) +
      (Hr+1)*((4 + 4*((2*p*ηa*((Hr+1)/xr))*gr)^2)*(gr*(2*p*ηa))^2) + 2*gr*(gr^2*lg)) :
    2*ID ≤ 224*s*P*qr + 71680*(P*τ*R)*hr + 126720*hr*(R*R*τ*τ) + 11*s*P := by
  have hN : 0 < Nr := by rw [← hss]; positivity
  have hx0 : 0 < xr := by linarith
  have hfr0 : 0 ≤ (Hr+1)/xr := div_nonneg (by linarith) hx0.le
  set dg := (2*p*ηa*((Hr+1)/xr))*gr with hdg
  have hdg0 : 0 ≤ dg := by
    rw [hdg]
    exact mul_nonneg (mul_nonneg (by positivity) hfr0) hg0.le
  set E := 32*p*τ*hr/s with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfrac : (Hr+1)/xr ≤ 24*hr/Nr := by
    rw [div_le_div_iff₀ hx0 hN]
    have h1 := mul_le_mul_of_nonneg_right hH1 hN.le
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 24*hr)
    linarith
  have hdgq : dg*qr ≤ E := by
    have h1 : dg*qr = 2*p*(ηa*qr)*((Hr+1)/xr)*gr := by rw [hdg]; ring
    rw [h1]
    have h2 : 2*p*(ηa*qr)*((Hr+1)/xr)*gr ≤ 2*p*τ*(24*hr/Nr)*(2*s/3) := by
      apply mul_le_mul _ hg1 hg0.le (by positivity)
      apply mul_le_mul _ hfrac hfr0 (by positivity)
      exact mul_le_mul_of_nonneg_left hηq (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hE, ← hss]
    field_simp
    ring
  have hEp : E ≤ p*R := by
    rw [hE, div_le_iff₀ hs]
    have h1 := mul_le_mul_of_nonneg_left h32 hp0.le
    linarith
  have hdgE : dg ≤ E := by
    have h0 := mul_nonneg hdg0 (sub_nonneg.mpr hq1)
    linarith
  have hdg2 : dg^2 ≤ E^2 := pow_le_pow_left₀ hdg0 hdgE 2
  have hdg2q : dg^2*qr ≤ E^2 := by
    have h1 : dg^2*qr ≤ (dg*qr)^2 := by
      have h0 := mul_nonneg (mul_nonneg (sq_nonneg dg) (by linarith : (0:ℝ) ≤ qr))
        (sub_nonneg.mpr hq1)
      linarith
    have h2 : (dg*qr)^2 ≤ E^2 := pow_le_pow_left₀ (by positivity) hdgq 2
    linarith
  have hA1 : (2 + 2*dg^2)*(2*Vb) ≤ 4*gr*Nr*P*(qr + E^2) := by
    have h1 : (2 + 2*dg^2)*(2*Vb) ≤ (2 + 2*dg^2)*(2*(qr*gr*Nr*P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 + 2*dg^2)*(2*(qr*gr*Nr*P)) = 4*gr*Nr*P*(qr + dg^2*qr) := by ring
    have h3 : 4*gr*Nr*P*(qr + dg^2*qr) ≤ 4*gr*Nr*P*(qr + E^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hηaτ : ηa ≤ τ := by
    have h0 := mul_nonneg hη0 (sub_nonneg.mpr hq1)
    linarith
  have hA2 : (Hr+1)*((4 + 4*dg^2)*(gr*(2*p*ηa))^2) ≤ 9*hr*((4 + 4*E^2)*(gr^2*(40*τ^2))) := by
    apply mul_le_mul hH1 _ (by positivity) (by positivity)
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    have h1 : (gr*(2*p*ηa))^2 = gr^2*(4*p^2*ηa^2) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : ηa^2 ≤ τ^2 := pow_le_pow_left₀ hη0 hηaτ 2
    have h3 : p^2*ηa^2 ≤ 10*τ^2 := mul_le_mul hp2 h2 (sq_nonneg ηa) (by norm_num)
    linarith
  have hB2 : gr^2/4*ID ≤ 4*gr*Nr*P*(qr + E^2) + 9*hr*((4 + 4*E^2)*(gr^2*(40*τ^2))) +
      2*gr*(gr^2*P) := by
    have h3 : 2*gr*(gr^2*lg) ≤ 2*gr*(gr^2*P) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
    linarith
  have hID2 : 2*ID ≤ 32*Nr*P*(qr + E^2)/gr + 11520*hr*(1 + E^2)*τ^2 + 16*gr*P := by
    have hg2pos : 0 < gr^2/4 := by positivity
    have h5 : gr^2/4*(2*ID) ≤
        gr^2/4*(32*Nr*P*(qr + E^2)/gr + 11520*hr*(1 + E^2)*τ^2 + 16*gr*P) := by
      have e : gr^2/4*(32*Nr*P*(qr + E^2)/gr + 11520*hr*(1 + E^2)*τ^2 + 16*gr*P) =
          2*(4*gr*Nr*P*(qr + E^2) + 9*hr*((4 + 4*E^2)*(gr^2*(40*τ^2))) + 2*gr*(gr^2*P)) := by
        field_simp
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h5 hg2pos
  have hNg : 32*Nr*P*(qr + E^2)/gr ≤ 224*s*P*(qr + E^2) := by
    rw [div_le_iff₀ hg0]
    have h1 : Nr ≤ 7*s*gr := by
      rw [← hss]
      have h0 := mul_le_mul_of_nonneg_left hg2 hs.le
      linarith
    have h2 : 0 ≤ P*(qr + E^2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith
  have hE2a : E^2 ≤ 320*τ*hr*R/s := by
    have h1 : E^2 ≤ E*(p*R) := by
      have h0 := mul_le_mul_of_nonneg_left hEp hE0
      linarith
    have h2 : E*(p*R) = 32*p^2*τ*hr*R/s := by rw [hE]; field_simp
    have h3 : 32*p^2*τ*hr*R/s ≤ 320*τ*hr*R/s := by
      apply div_le_div_of_nonneg_right _ hs.le
      have h0 := mul_le_mul_of_nonneg_right hp2 (by positivity : 0 ≤ τ*hr*R)
      linarith
    linarith
  have hE2b : E^2 ≤ 10*R^2 := by
    have h1 : E^2 ≤ (p*R)^2 := pow_le_pow_left₀ hE0 hEp 2
    have h0 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg R)
    linarith
  have hT2 : 224*s*P*E^2 ≤ 71680*(P*τ*R)*hr := by
    have h1 : 224*s*P*E^2 ≤ 224*s*P*(320*τ*hr*R/s) :=
      mul_le_mul_of_nonneg_left hE2a (by positivity)
    have h2 : 224*s*P*(320*τ*hr*R/s) = 71680*(P*τ*R)*hr := by field_simp; ring
    linarith
  have hT3 : 11520*hr*(1 + E^2)*τ^2 ≤ 126720*hr*(R*R*τ*τ) := by
    have h1 : 1 + E^2 ≤ 11*R^2 := by
      have h0 : 1 ≤ R^2 := one_le_pow₀ hR
      linarith
    have h2 : 11520*hr*(1 + E^2)*τ^2 ≤ 11520*hr*(11*R^2)*τ^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg τ)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hT4 : 16*gr*P ≤ 11*s*P := by
    have h0 := mul_le_mul_of_nonneg_right hg1 (by linarith : (0:ℝ) ≤ P)
    have h1 : 0 ≤ s*P := by positivity
    linarith
  have e1 : 224*s*P*(qr + E^2) = 224*s*P*qr + 224*s*P*E^2 := by ring
  linarith

end Cell

set_option maxHeartbeats 4000000 in
/-- Interface 1: cell bound for the prime sum over the fixed interval, near and far regime at once. -/
theorem cell_bound (hGRH : Goldbach.GRH) : ∀ᶠ N : ℕ in atTop, ∀ x h K Q : ℕ,
    K^2 ≤ 4*N → N ≤ 4*K^2 → 3*N ≤ 8*x → 8*(x+8*h) ≤ 5*N →
    (N:ℝ)^(7/10:ℝ) ≤ h → 32*(h:ℝ) ≤ (N:ℝ)^(3/4:ℝ) →
    (N:ℝ)^(1/40:ℝ) ≤ Q → (Q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) →
    ∀ j < K, (∫ t in ((j:ℝ)/K)..(((j:ℝ)+1)/K),
      (BalancedShortMajor.majorSet (8*h) Q)ᶜ.indicator
        (fun u => ‖BalancedShortMajor.primeExp x (8*h) u‖^2) t) ≤ (h:ℝ)*(N:ℝ)^(-(1/50:ℝ)) := by
  obtain ⟨C, hC, hA⟩ := Cell.cellA hGRH
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (10^6:ℕ),
    hn.eventually (ThinBoundary.eventual_log_power 4 (1/100) (36*C+9944) (by norm_num)),
    BalancedGoldbach.const_mul_rpow_eventual (3/20) (1/2) 7 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (1/2) 1 32 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (66/100) (68/100) 1120 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(4/100)) (-(1/50)) 358400 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(1/10)) (-(1/50)) 633600 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (51/100) (68/100) 55 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (-(1/40)) (-(1/50)) 320 (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).comp hn).eventually_ge_atTop 4]
    with N hN hlogP h7 h32s f1 f2 f3 f4 f5 hQ4
  intro x h K Q hK1 hK2 hx1 hx2 hh_ge hh_le hQ_ge hQ_le j hj
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN6 : (10^6:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.rpow_one] at h32s
  change (4:ℝ) ≤ (N:ℝ)^(3/20:ℝ) at hQ4
  set s : ℝ := (N:ℝ)^(1/2:ℝ) with hs
  set P : ℝ := (N:ℝ)^(1/100:ℝ) with hP
  set τ : ℝ := (N:ℝ)^(-(3/20:ℝ)) with hτ
  set R : ℝ := (N:ℝ)^(1/10:ℝ) with hR
  have hspos : 0 < s := Real.rpow_pos_of_pos hNpos _
  have hss : s*s = N := by rw [hs, ← Real.rpow_add hNpos]; norm_num
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num)
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hNpos _
  have hR1 : 1 ≤ R := Real.one_le_rpow hN1 (by norm_num)
  have hs1000 : 1000 ≤ s := by nlinarith [hss, hspos]
  have i7 : τ * (N:ℝ)^(3/20:ℝ) = 1 := by rw [hτ, ← Real.rpow_add hNpos]; norm_num
  have hτ4 : τ ≤ 1/4 := by nlinarith [i7, hQ4, hτpos]
  -- the block length and the Gallagher window
  have hKs : (K:ℝ) ≤ 2*s := by
    have hK' : (K:ℝ)^2 ≤ 4*(N:ℝ) := by exact_mod_cast hK1
    have h2 : (K:ℝ)^2 ≤ (2*s)^2 := by nlinarith [hss]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg K) (by positivity) two_ne_zero).mp h2
  have hsK : s ≤ 2*(K:ℝ) := by
    have hK' : (N:ℝ) ≤ 4*(K:ℝ)^2 := by exact_mod_cast hK2
    have h2 : s^2 ≤ (2*(K:ℝ))^2 := by nlinarith [hss]
    exact (pow_le_pow_iff_left₀ hspos.le (by positivity) two_ne_zero).mp h2
  have hK16 : 16*K ≤ N := by
    have h1 : 16*(K:ℝ) ≤ N := by linarith
    exact_mod_cast h1
  have hK500 : 500 ≤ K := by
    have h1 : (500:ℝ) ≤ K := by linarith
    exact_mod_cast h1
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = K/3 := ⟨_, rfl⟩
  have hg3 : 3*g ≤ K := by omega
  have hg3' : K ≤ 3*g + 2 := by omega
  have hg1 : 1 ≤ g := by omega
  have hgr0 : (0:ℝ) < g := by exact_mod_cast hg1
  have hg4 : (4:ℝ) ≤ g := by exact_mod_cast (by omega : 4 ≤ g)
  have hgr1 : (g:ℝ) ≤ 2*s/3 := by
    have h1 : (3:ℝ)*(g:ℝ) ≤ K := by exact_mod_cast hg3
    linarith
  have hgr2 : s ≤ 7*(g:ℝ) := by
    have h1 : (K:ℝ) ≤ 3*(g:ℝ) + 2 := by exact_mod_cast hg3'
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = N/3 := ⟨_, rfl⟩
  have hX3 : 3*X ≤ N := by omega
  have hX3' : N ≤ 3*X + 2 := by omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX1
  have hXr1 : (X:ℝ) ≤ N := by
    have h1 : (3:ℝ)*(X:ℝ) ≤ N := by exact_mod_cast hX3
    linarith
  have hXr2 : (N:ℝ)/4 ≤ X := by
    have h1 : (N:ℝ) ≤ 3*(X:ℝ) + 2 := by exact_mod_cast hX3'
    linarith
  -- Dirichlet approximation of the cell centre
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : ℕ, Q₀ = ⌊(N:ℝ)^(3/20:ℝ)⌋₊ := ⟨_, rfl⟩
  have hQ₀le : (Q₀:ℝ) ≤ (N:ℝ)^(3/20:ℝ) := by rw [hQ₀]; exact Nat.floor_le (by positivity)
  have hQ₀gt : (N:ℝ)^(3/20:ℝ) < (Q₀:ℝ) + 1 := by rw [hQ₀]; exact Nat.lt_floor_add_one _
  have hQ₀3 : 3 ≤ Q₀ := by
    have h1 : (2:ℝ) < Q₀ := by linarith
    have h2 : 2 < Q₀ := by exact_mod_cast h1
    omega
  set c : ℝ := ((j:ℝ) + 1/2)/K with hc
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le c (n := Q₀) (by omega)
  have hden : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrcast : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := by rw [Rat.cast_def]
  have hcpos : 0 < c := by rw [hc]; positivity
  have hQ₀pos : (0:ℝ) < Q₀ := by exact_mod_cast (by omega : 0 < Q₀)
  have hnum : 0 ≤ r.num := by
    by_contra hneg
    push Not at hneg
    have h1 : (r.num:ℝ) ≤ -1 := by exact_mod_cast (by omega : r.num ≤ -1)
    have h2 : (r:ℝ) ≤ -1/(r.den:ℝ) := by
      rw [hrcast]; exact div_le_div_of_nonneg_right h1 hden.le
    have h3 : 1/(((Q₀:ℝ)+1)*(r.den:ℝ)) < 1/(r.den:ℝ) := by
      apply one_div_lt_one_div_of_lt hden
      nlinarith
    have h4 := (le_abs_self (c - r)).trans hr1
    have h5 : -1/(r.den:ℝ) = -(1/(r.den:ℝ)) := by ring
    linarith
  set q : ℕ := r.den with hq
  set a : ℕ := r.num.toNat with ha
  have hqpos : 0 < q := r.den_pos
  have hacast : (a:ℝ) = (r.num:ℝ) := by
    have h1 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast h1
  have hcop : a.Coprime q := by
    have h1 := r.reduced
    have h2 : r.num.natAbs = r.num.toNat := by omega
    rw [h2] at h1
    exact h1
  have hrq : (r:ℝ) = (a:ℝ)/(q:ℝ) := by rw [hrcast, hacast]
  set η : ℝ := c - (a:ℝ)/q with hη
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hqpos
  have hqpos' : (0:ℝ) < q := by linarith
  have hηabs : |η| ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)) := by rw [hη, ← hrq]; exact hr1
  have hqQ₀ : (q:ℝ) ≤ Q₀ := by exact_mod_cast hr2
  have hηq : |η| * q ≤ τ := by
    have h1 : |η| * q ≤ 1/((Q₀:ℝ)+1) := by
      calc |η| * q ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)) * q := mul_le_mul_of_nonneg_right hηabs hqpos'.le
        _ = 1/((Q₀:ℝ)+1) := by field_simp
    have h2 : 1/((Q₀:ℝ)+1) ≤ τ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [i7, hτpos, hQ₀gt]
    linarith
  have hητ : |η| ≤ τ := by
    have h0 := mul_nonneg (abs_nonneg η) (sub_nonneg.mpr hq1)
    linarith
  haveI : NeZero q := ⟨hqpos.ne'⟩
  have hq' : (q:ℝ) ≤ (N:ℝ)^(3/20:ℝ) := hqQ₀.trans hQ₀le
  have hqX : q ≤ X := by
    have h1 : 32*(q:ℝ) ≤ N := by linarith
    have h2 : 32*q ≤ N := by exact_mod_cast h1
    omega
  have hqg : (q:ℝ) ≤ g := by linarith
  have hg3X : 3*g ≤ X := by omega
  have hg16 : g^2 ≤ 16*X := by
    have h9 : (3*g)^2 ≤ K^2 := Nat.pow_le_pow_left hg3 2
    have h9' : 9*g^2 ≤ K^2 := by
      calc 9*g^2 = (3*g)^2 := by ring
        _ ≤ K^2 := h9
    linarith
  have hXgx : X + g ≤ x := by omega
  have hxH2X : x + 8*h < 2*X := by omega
  have hxN : (x:ℝ) ≤ N := by exact_mod_cast (by omega : x ≤ N)
  have hTX : 2*Real.pi*|η| * (x:ℝ) ≤ (X:ℝ)^2 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h1 : 2*Real.pi*|η| * (x:ℝ) ≤ 2*4*(1/4)*(N:ℝ) := by
      apply mul_le_mul _ hxN (Nat.cast_nonneg _) (by norm_num)
      apply mul_le_mul _ (hητ.trans hτ4) (abs_nonneg _) (by norm_num)
      linarith [Real.pi_pos]
    have h2 : 2*4*(1/4)*(N:ℝ) ≤ (X:ℝ)^2 := by nlinarith [hXr2, hN6]
    linarith
  set δ : ℝ := 1/(2*(K:ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h6 : 6*(g:ℝ)*δ ≤ 1 := by
    rw [hδ]
    have h1 : (3:ℝ)*(g:ℝ) ≤ K := by exact_mod_cast hg3
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hδ4 : δ ≤ 1/4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (500:ℝ) ≤ K := by exact_mod_cast hK500
    linarith
  have hrange : |η| + δ ≤ 1/2 := by linarith [hητ.trans hτ4]
  have hhpos : (0:ℝ) < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hh_ge
  have hh1 : (1:ℝ) ≤ h := (Real.one_le_rpow hN1 (by norm_num)).trans hh_ge
  have hH : 0 < 8*h := by
    have h0 : 0 < h := by exact_mod_cast hhpos
    omega
  have hQ1 : (1:ℝ) ≤ Q := (Real.one_le_rpow hN1 (by norm_num)).trans hQ_ge
  have hQpos : 0 < Q := by exact_mod_cast (lt_of_lt_of_le one_pos hQ1)
  have hQpos' : (0:ℝ) < Q := by linarith
  have hsmall : 2*(Q:ℝ)*Q < ((8*h:ℕ):ℝ) := by
    have h1 : (Q:ℝ)*Q ≤ (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) :=
      mul_le_mul hQ_le hQ_le (by positivity) (by positivity)
    have h2 : (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) ≤ (N:ℝ)^(7/10:ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    push_cast
    linarith
  have hmodel := Cell.cell_model_bound x (8*h) Q hH hQpos hsmall q a hqpos η δ hδ0 hrange
  have hAq := hA q a X x (8*h) g η δ hcop (by omega) hqX hg1 hg3X hg16 hXgx hxH2X hTX hδ0 h6
  have e1 : (j:ℝ)/K = (a:ℝ)/q + η - δ := by rw [hη, hc, hδ]; field_simp; ring
  have e2 : ((j:ℝ)+1)/K = (a:ℝ)/q + η + δ := by rw [hη, hc, hδ]; field_simp; ring
  rw [e1, e2]
  refine hmodel.trans ?_
  set ID : ℝ := ∫ u in (-δ)..δ, ‖BalancedShortMajor.primeExp x (8*h) ((η + u) + (a:ℝ)/q) -
    BalancedShortMajor.profile x (8*h) q (η + u)‖^2 with hID
  -- logarithms
  set ℓ : ℝ := Real.log (N:ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hℓ24 : ℓ^2 ≤ ℓ^4 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hqN : (q:ℝ) ≤ N := by linarith
  have hXone : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hqX1 : (1:ℝ) ≤ (q:ℝ)*(X:ℝ) := by
    have h0 := mul_le_mul hq1 hXone (by norm_num) hqpos'.le
    linarith only [h0]
  have hL1a : 0 ≤ Real.log (24*(q:ℝ)*(X:ℝ)) := by
    apply Real.log_nonneg
    linarith only [hqX1]
  have hL1b : Real.log (24*(q:ℝ)*(X:ℝ)) ≤ 3*ℓ := by
    have h1 : 24*(q:ℝ)*(X:ℝ) ≤ (N:ℝ)^3 := by
      have h2 : (q:ℝ)*(X:ℝ) ≤ (N:ℝ)*(N:ℝ) := mul_le_mul hqN hXr1 hXpos.le hNpos.le
      have h4 : 24*((N:ℝ)*(N:ℝ)) ≤ (N:ℝ)*((N:ℝ)*(N:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hN6]) (by positivity)
      calc 24*(q:ℝ)*(X:ℝ) = 24*((q:ℝ)*(X:ℝ)) := by ring
        _ ≤ 24*((N:ℝ)*(N:ℝ)) := by linarith only [h2]
        _ ≤ (N:ℝ)*((N:ℝ)*(N:ℝ)) := h4
        _ = (N:ℝ)^3 := by ring
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hL2a : 0 ≤ Real.log (4*(X:ℝ)) := by
    apply Real.log_nonneg
    linarith only [hXone]
  have hL2b : Real.log (4*(X:ℝ)) ≤ 2*ℓ := by
    have h1 : 4*(X:ℝ) ≤ (N:ℝ)^2 := by
      have h0 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ N by linarith only [hN6]) hNpos.le
      have h5 : (N:ℝ)^2 = (N:ℝ)*(N:ℝ) := by ring
      linarith only [h0, h5, hXr1]
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hL3a : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hL3b : Real.log (X:ℝ) ≤ ℓ := Real.log_le_log hXpos hXr1
  have hL1sq : Real.log (24*(q:ℝ)*(X:ℝ))^2 ≤ 9*ℓ^4 := by
    have h1 := pow_le_pow_left₀ hL1a hL1b 2
    have h5 : (3*ℓ)^2 = 9*ℓ^2 := by ring
    linarith only [h1, h5, hℓ24]
  have hL2sq : (2*Real.log (4*(X:ℝ))+2)^2 ≤ 36*ℓ^4 := by
    have h0 : 2*Real.log (4*(X:ℝ))+2 ≤ 6*ℓ := by linarith only [hL2b, hℓ1]
    have h1 := pow_le_pow_left₀ (by linarith only [hL2a]) h0 2
    have h5 : (6*ℓ)^2 = 36*ℓ^2 := by ring
    linarith only [h1, h5, hℓ24]
  have hL3sq : (70*(Real.log X)^2)^2 ≤ 4900*ℓ^4 := by
    have h1 : (Real.log X)^2 ≤ ℓ^2 := pow_le_pow_left₀ hL3a hL3b 2
    have h2 : ((Real.log X)^2)^2 ≤ (ℓ^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h5 : (70*(Real.log X)^2)^2 = 4900*((Real.log X)^2)^2 := by ring
    have h6 : (ℓ^2)^2 = ℓ^4 := by ring
    linarith only [h2, h5, h6]
  have hlg : (Real.log (3*(X:ℝ))+1)^2 ≤ P := by
    have h1 : Real.log (3*(X:ℝ)) ≤ ℓ := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hX3
    have h2 : 0 ≤ Real.log (3*(X:ℝ)) := by
      apply Real.log_nonneg
      linarith only [hXone]
    have h3 := pow_le_pow_left₀ (by linarith only [h2])
      (show Real.log (3*(X:ℝ))+1 ≤ 2*ℓ by linarith only [h1, hℓ1]) 2
    have h4 : 0 ≤ C*ℓ^4 := by positivity
    have h5 : (2*ℓ)^2 = 4*ℓ^2 := by ring
    have h6 : 0 ≤ ℓ^4 := by positivity
    linarith only [h3, h4, h5, h6, hℓ24, hlogP]
  have hVb : 2*(q:ℝ)*(2*(C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
      2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2 ≤
      (q:ℝ)*(g:ℝ)*(N:ℝ)*P := by
    have hℓ4 : 0 ≤ ℓ^4 := by positivity
    have a1 : C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2 ≤ C*(g:ℝ)*(N:ℝ)*(9*ℓ^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXr1 (by positivity)) hL1sq (sq_nonneg _)
        (by positivity)
    have a2 : (q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 ≤ (q:ℝ)*(N:ℝ)*(36*ℓ^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXr1 (by positivity)) hL2sq (sq_nonneg _)
        (by positivity)
    have a3 : (X:ℝ)*(70*(Real.log X)^2)^2 ≤ (N:ℝ)*(4900*ℓ^4) :=
      mul_le_mul hXr1 hL3sq (sq_nonneg _) hNpos.le
    have a4 : (q:ℝ)*((q:ℝ)*(N:ℝ)*(36*ℓ^4)) ≤ (q:ℝ)*((g:ℝ)*(N:ℝ)*(36*ℓ^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqg hNpos.le) (by positivity)
    have a5 : (N:ℝ)*(4900*ℓ^4) ≤ (q:ℝ)*(g:ℝ)*((N:ℝ)*(4900*ℓ^4)) := by
      have h0 := mul_le_mul hq1 (show (1:ℝ) ≤ g by linarith only [hg4]) (by norm_num) hqpos'.le
      have h1 : (1:ℝ) ≤ (q:ℝ)*(g:ℝ) := by linarith only [h0]
      have h2 : 0 ≤ (N:ℝ)*(4900*ℓ^4) := by positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linarith only [h3]
    have a6 : (q:ℝ)*(g:ℝ)*(N:ℝ)*((36*C+9944)*ℓ^4) ≤ (q:ℝ)*(g:ℝ)*(N:ℝ)*P :=
      mul_le_mul_of_nonneg_left hlogP (by positivity)
    have b1 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    have b2 := mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    linarith only [b1, b2, a3, a4, a5, a6]
  have hpi2 : Real.pi^2 ≤ 10 := by
    have h1 : Real.pi*Real.pi ≤ 3.15*3.15 :=
      mul_le_mul Real.pi_lt_d2.le Real.pi_lt_d2.le Real.pi_pos.le (by norm_num)
    have h2 : Real.pi^2 = Real.pi*Real.pi := by ring
    have h3 : (3.15:ℝ)*3.15 ≤ 10 := by norm_num
    linarith only [h1, h2, h3]
  have i6 : (N:ℝ)^(3/4:ℝ)*τ = s*R := by
    rw [hτ, hs, hR, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have h32 : 32*(h:ℝ)*τ ≤ s*R := by
    rw [← i6]
    exact mul_le_mul_of_nonneg_right hh_le hτpos.le
  have hH1 : ((8*h:ℕ):ℝ) + 1 ≤ 9*(h:ℝ) := by push_cast; linarith
  have hxr : 3*(N:ℝ)/8 ≤ x := by
    have h1 : (3:ℝ)*(N:ℝ) ≤ 8*(x:ℝ) := by exact_mod_cast hx1
    linarith
  have hB : (g:ℝ)^2/4*ID ≤ (2 + 2*((2*Real.pi*|η| * ((((8*h:ℕ):ℝ)+1)/x))*(g:ℝ))^2)*
      (2*(2*(q:ℝ)*(2*(C*(g:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
      2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*(70*(Real.log X)^2)^2)) +
      (((8*h:ℕ):ℝ)+1)*((4 + 4*((2*Real.pi*|η| * ((((8*h:ℕ):ℝ)+1)/x))*(g:ℝ))^2)*
        ((g:ℝ)*(2*Real.pi*|η|))^2) + 2*(g:ℝ)*((g:ℝ)^2*(Real.log (3*(X:ℝ))+1)^2) := by
    refine hAq.trans (le_of_eq ?_)
    ring
  have hfin := Cell.num_final hspos hss hP1 hτpos hR1 hhpos hq1 hgr0 hgr1 hgr2 hxr hH1
    (Nat.cast_nonneg _) (abs_nonneg η) hηq hVb hlg h32 Real.pi_pos hpi2 hB
  clear hB hAq hmodel hA hVb
  -- the final comparison of powers
  have hW : (0:ℝ) < (N:ℝ)^(-(1/50:ℝ)) := Real.rpow_pos_of_pos hNpos _
  set W2 : ℝ := (N:ℝ)^(-(1/50:ℝ)) with hW2
  have h68 : (N:ℝ)^(68/100:ℝ) = (N:ℝ)^(7/10:ℝ)*W2 := by
    rw [hW2, ← Real.rpow_add hNpos]; norm_num
  have h68' : (N:ℝ)^(68/100:ℝ) ≤ (h:ℝ)*W2 := by
    rw [h68]; exact mul_le_mul_of_nonneg_right hh_ge hW.le
  have t1 : 224*s*P*(q:ℝ) ≤ (h:ℝ)*W2/5 := by
    have h1 : s*P*(q:ℝ) ≤ s*P*(N:ℝ)^(3/20:ℝ) := mul_le_mul_of_nonneg_left hq' (by positivity)
    have h2 : s*P*(N:ℝ)^(3/20:ℝ) = (N:ℝ)^(66/100:ℝ) := by
      rw [hs, hP, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    linarith only [h1, h2, f1, h68']
  have t2 : 71680*(P*τ*R)*(h:ℝ) ≤ (h:ℝ)*W2/5 := by
    have h2 : P*τ*R = (N:ℝ)^(-(4/100):ℝ) := by
      rw [hP, hτ, hR, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right f2 hhpos.le
    linarith only [h3]
  have t3 : 126720*(h:ℝ)*(R*R*τ*τ) ≤ (h:ℝ)*W2/5 := by
    have h2 : R*R*τ*τ = (N:ℝ)^(-(1/10):ℝ) := by
      rw [hτ, hR, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right f3 hhpos.le
    linarith only [h3]
  have t4 : 11*s*P ≤ (h:ℝ)*W2/5 := by
    have h2 : s*P = (N:ℝ)^(51/100:ℝ) := by
      rw [hs, hP, ← Real.rpow_add hNpos]; norm_num
    have h3 : 11*s*P = 11*(s*P) := by ring
    rw [h3, h2]
    linarith only [f4, h68']
  have t5 : 8*((8*h:ℕ):ℝ)/Q ≤ (h:ℝ)*W2/5 := by
    have h1 : (N:ℝ)^(-(1/40):ℝ) = ((N:ℝ)^(1/40:ℝ))⁻¹ := Real.rpow_neg hNpos.le _
    have h2 : (1:ℝ)/Q ≤ (N:ℝ)^(-(1/40):ℝ) := by
      rw [h1, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hQ_ge
    have h3 : 8*((8*h:ℕ):ℝ)/Q = 64*(h:ℝ)*(1/Q) := by push_cast; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 64*(h:ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right f5 hhpos.le
    linarith only [h4, h5]
  linarith only [hfin, t1, t2, t3, t4, t5]

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

/-- The exceptional property of the target statement. -/
def Bad (n : ℕ) : Prop :=
  Even n ∧ ¬∃ (p : ℕ) (q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p.dist q ^ (4 : ℕ) ≤ n ^ (3 : ℕ)

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

/-- Powers of a root of unity depend only on the residue of the exponent. -/
theorem mjf_pow_mod {q : ℕ} {w : ℂ} (hw : w ^ q = 1) (n : ℕ) : w ^ n = w ^ (n % q) := by
  conv_lhs => rw [← Nat.mod_add_div n q]
  rw [pow_add, pow_mul, hw, one_pow, mul_one]

theorem mjf_coprime_mod (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  show Nat.gcd (n % q) q = 1 ↔ Nat.gcd n q = 1
  rw [Nat.gcd_comm n q, Nat.gcd_rec q n]

/-- A sum over the integers prime to q against a q-th root of unity, split by residue classes. -/
theorem mjf_residue_split {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : w ^ q = 1) (s : Finset ℕ)
    (g : ℕ → ℂ) :
    (∑ n ∈ s, if n.Coprime q then g n * w ^ n else 0) =
      ∑ r ∈ (range q).filter (fun r => r.Coprime q),
        (∑ n ∈ s.filter (fun n => n % q = r % q), g n) * w ^ r := by
  have hinner : ∀ n ∈ s, (if n.Coprime q then g n * w ^ n else 0) =
      ∑ r ∈ (range q).filter (fun r => r.Coprime q),
        if n % q = r % q then g n * w ^ r else 0 := by
    intro n _
    by_cases hc : n.Coprime q
    · have hmem : n % q ∈ (range q).filter (fun r => r.Coprime q) :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hq), (mjf_coprime_mod n q).mpr hc⟩
      rw [ite_eq_left hc, sum_eq_single_of_mem (n % q) hmem]
      · rw [Nat.mod_mod, ite_eq_left rfl, ← mjf_pow_mod hw n]
      · intro r hr hne
        have hrlt : r < q := mem_range.mp (mem_filter.mp hr).1
        have hne' : ¬ (n % q = r % q) := by
          rw [Nat.mod_eq_of_lt hrlt]
          exact fun hh => hne hh.symm
        rw [ite_eq_right hne']
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro r hr
      have hrlt : r < q := mem_range.mp (mem_filter.mp hr).1
      have hrc : r.Coprime q := (mem_filter.mp hr).2
      have hne' : ¬ (n % q = r % q) := by
        rw [Nat.mod_eq_of_lt hrlt]
        intro hh
        exact hc ((mjf_coprime_mod n q).mp (by rw [hh]; exact hrc))
      rw [ite_eq_right hne']
  refine (sum_congr rfl hinner).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_filter, sum_mul]
  apply sum_congr rfl
  intro n _
  by_cases hh : n % q = r % q <;> simp [hh]

/-- A window sum is a difference of two initial sums. -/
theorem mjf_window_split (g : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (x u : ℕ) :
    (∑ n ∈ (Ioc x (x+u)).filter P, g n) =
      (∑ k ∈ (range (x+u+1)).filter P, g k) - ∑ k ∈ (range (x+1)).filter P, g k := by
  have hle : x + 1 ≤ x + u + 1 := Nat.add_le_add_right (Nat.le_add_right x u) 1
  rw [sum_filter, sum_filter, sum_filter, ← sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  congr 1
  ext n
  simp only [mem_Ico, mem_Ioc]
  omega

-- mjf_ramanujan: copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (author wangxuanran), second half of ramanujan_positive.
theorem mjf_ramanujan {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    (∑ r ∈ (range q).filter (fun r => r.Coprime q),
      (BalancedGoldbach.MajorKernel.phase ((a:ℝ)/q)) ^ r) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have hphase (v : ℕ) : (BalancedGoldbach.MajorKernel.phase ((a:ℝ)/q)) ^ v =
      (starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v) := by
    have he : (starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v) =
        Complex.exp (2*Real.pi*Complex.I*a*v/q) := by
      rw [GoldbachDensity.rationalPhase, ← Complex.exp_conj]
      simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I,
        Complex.conj_ofReal]
      congr 1
      ring
    rw [← BalancedShortMajor.phase_nat, he, BalancedGoldbach.MajorKernel.phase]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [← map_sum, GoldbachDensity.coprime_ramanujan_eq_moebius hq ha]
  exact map_intCast (starRingEnd ℂ) _

/-- Prime powers in a window of any length: the cost is at most the Chebyshev difference. -/
theorem mjf_pp_error (x t : ℕ) (hxt : 1 ≤ x + t) (w : ℕ → ℂ)
    (hw : ∀ n ∈ Ioc x (x+t), ‖w n‖ ≤ 1) :
    ‖(∑ n ∈ Ioc x (x+t), (ArithmeticFunction.vonMangoldt n : ℂ) * w n) -
      (∑ n ∈ Ioc x (x+t), (GoldbachBalancedLinear.primeWeight n : ℂ) * w n)‖ ≤
      2 * Real.sqrt ((x+t:ℕ):ℝ) * Real.log ((x+t:ℕ):ℝ) := by
  have h1 : (1:ℝ) ≤ ((x+t:ℕ):ℝ) := by exact_mod_cast hxt
  have hd : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * w n -
      (GoldbachBalancedLinear.primeWeight n : ℂ) * w n =
      (((if n.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) * w n := by
    intro n
    by_cases hp : n.Prime
    · simp [GoldbachBalancedLinear.primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [GoldbachBalancedLinear.primeWeight, hp]
  have hnn : ∀ n : ℕ, (0:ℝ) ≤ (if n.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt n) := by
    intro n
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  rw [← sum_sub_distrib]
  calc ‖∑ n ∈ Ioc x (x+t), ((ArithmeticFunction.vonMangoldt n : ℂ) * w n -
          (GoldbachBalancedLinear.primeWeight n : ℂ) * w n)‖
      ≤ ∑ n ∈ Ioc x (x+t), ‖(ArithmeticFunction.vonMangoldt n : ℂ) * w n -
          (GoldbachBalancedLinear.primeWeight n : ℂ) * w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc x (x+t), (if n.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt n) := by
        apply sum_le_sum
        intro n hn
        rw [hd n, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn n)]
        exact mul_le_of_le_one_right (hnn n) (hw n hn)
    _ ≤ ∑ n ∈ Ioc 0 (x+t), (if n.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt n) :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le x) le_rfl)
          (fun n _ _ => hnn n)
    _ = Chebyshev.psi ((x+t:ℕ):ℝ) - Chebyshev.theta ((x+t:ℕ):ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
        apply sum_congr rfl
        intro n _
        by_cases hp : n.Prime <;> simp [hp]
    _ ≤ 2 * Real.sqrt ((x+t:ℕ):ℝ) * Real.log ((x+t:ℕ):ℝ) := Chebyshev.psi_sub_theta_le h1

/-- Initial sums of the prime weight against a q-th root of unity, from the window error of the
von Mangoldt function in the reduced classes. -/
theorem mjf_window_root {q x u : ℕ} (hq : 0 < q) (hqx : q ≤ x) (hx : 1 ≤ x) {w : ℂ}
    (hw1 : ‖w‖ = 1) (hwq : w ^ q = 1) {m : ℂ}
    (hram : (∑ r ∈ (range q).filter (fun r => r.Coprime q), w ^ r) = m)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ r ∈ (range q).filter (fun r => r.Coprime q),
      |(∑ n ∈ (Ioc x (x+u)).filter (fun n => n % q = r % q), ArithmeticFunction.vonMangoldt n) -
        (u:ℝ)/(q.totient:ℝ)| ≤ E) :
    ‖(∑ n ∈ Ioc x (x+u), (GoldbachBalancedLinear.primeWeight n : ℂ) * w ^ n) -
        (u:ℂ) * (m / (q.totient:ℂ))‖ ≤
      (q:ℝ) * E + 2 * Real.sqrt ((x+u:ℕ):ℝ) * Real.log ((x+u:ℕ):ℝ) := by
  have hf : ∀ n ∈ Ioc x (x+u), ‖(if n.Coprime q then w ^ n else 0 : ℂ)‖ ≤ 1 := by
    intro n _
    split_ifs
    · rw [norm_pow, hw1, one_pow]
    · rw [norm_zero]; exact zero_le_one
  have hθ : (∑ n ∈ Ioc x (x+u), (GoldbachBalancedLinear.primeWeight n : ℂ) * w ^ n) =
      ∑ n ∈ Ioc x (x+u), (GoldbachBalancedLinear.primeWeight n : ℂ) *
        (if n.Coprime q then w ^ n else 0) := by
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hcop : n.Coprime q := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        have h1 := Nat.le_of_dvd hq hdvd
        have h2 := (mem_Ioc.mp hn).1
        omega
      rw [ite_eq_left hcop]
    · simp only [GoldbachBalancedLinear.primeWeight, hp, ite_false, Complex.ofReal_zero, zero_mul]
  have hPow : ‖(∑ n ∈ Ioc x (x+u), (GoldbachBalancedLinear.primeWeight n : ℂ) *
        (if n.Coprime q then w ^ n else 0)) -
      ∑ n ∈ Ioc x (x+u), (ArithmeticFunction.vonMangoldt n : ℂ) *
        (if n.Coprime q then w ^ n else 0)‖ ≤
      2 * Real.sqrt ((x+u:ℕ):ℝ) * Real.log ((x+u:ℕ):ℝ) := by
    rw [norm_sub_rev]
    exact mjf_pp_error x u (by omega) (fun n => if n.Coprime q then w ^ n else 0) hf
  have hΛ : (∑ n ∈ Ioc x (x+u), (ArithmeticFunction.vonMangoldt n : ℂ) *
        (if n.Coprime q then w ^ n else 0)) =
      ∑ r ∈ (range q).filter (fun r => r.Coprime q),
        (((∑ n ∈ (Ioc x (x+u)).filter (fun n => n % q = r % q),
          ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) * w ^ r := by
    have h0 : (∑ n ∈ Ioc x (x+u), (ArithmeticFunction.vonMangoldt n : ℂ) *
          (if n.Coprime q then w ^ n else 0)) =
        ∑ n ∈ Ioc x (x+u), if n.Coprime q then
          (ArithmeticFunction.vonMangoldt n : ℂ) * w ^ n else 0 := by
      apply sum_congr rfl
      intro n _
      rw [mul_ite, mul_zero]
    refine h0.trans ((mjf_residue_split hq hwq (Ioc x (x+u))
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))).trans ?_)
    apply sum_congr rfl
    intro r _
    congr 1
    exact (Complex.ofReal_sum _ _).symm
  have hsumm : (u:ℂ) * (m / (q.totient:ℂ)) =
      ∑ r ∈ (range q).filter (fun r => r.Coprime q),
        (((u:ℝ)/(q.totient:ℝ) : ℝ) : ℂ) * w ^ r := by
    rw [← mul_sum, hram]
    push_cast
    ring
  have hmain : (∑ n ∈ Ioc x (x+u), (ArithmeticFunction.vonMangoldt n : ℂ) *
        (if n.Coprime q then w ^ n else 0)) - (u:ℂ) * (m / (q.totient:ℂ)) =
      ∑ r ∈ (range q).filter (fun r => r.Coprime q),
        (((∑ n ∈ (Ioc x (x+u)).filter (fun n => n % q = r % q),
          ArithmeticFunction.vonMangoldt n) - (u:ℝ)/(q.totient:ℝ) : ℝ) : ℂ) * w ^ r := by
    rw [hΛ, hsumm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    push_cast
    ring
  have hnorm : ‖∑ r ∈ (range q).filter (fun r => r.Coprime q),
        (((∑ n ∈ (Ioc x (x+u)).filter (fun n => n % q = r % q),
          ArithmeticFunction.vonMangoldt n) - (u:ℝ)/(q.totient:ℝ) : ℝ) : ℂ) * w ^ r‖ ≤
      (q:ℝ) * E := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ (range q).filter (fun r => r.Coprime q),
          ‖(((∑ n ∈ (Ioc x (x+u)).filter (fun n => n % q = r % q),
            ArithmeticFunction.vonMangoldt n) - (u:ℝ)/(q.totient:ℝ) : ℝ) : ℂ) * w ^ r‖
        ≤ ∑ _r ∈ (range q).filter (fun r => r.Coprime q), E := by
          apply sum_le_sum
          intro r hr
          rw [norm_mul, norm_pow, hw1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hE r hr
      _ ≤ (q:ℝ) * E := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hE0
          exact_mod_cast (card_filter_le _ _).trans_eq (card_range q)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑ n ∈ Ioc x (x+u), (GoldbachBalancedLinear.primeWeight n : ℂ) *
      (if n.Coprime q then w ^ n else 0))
    (∑ n ∈ Ioc x (x+u), (ArithmeticFunction.vonMangoldt n : ℂ) *
      (if n.Coprime q then w ^ n else 0))
    ((u:ℂ) * (m / (q.totient:ℂ)))
  rw [hmain] at htri
  rw [hθ]
  exact htri.trans (((add_le_add hPow hnorm)).trans_eq (add_comm _ _))

/-- The window error in one class from the two initial errors. -/
theorem mjf_progression_window {q x u r : ℕ} {B₁ B₂ : ℝ}
    (h1 : |(∑ k ∈ (range (x+u+1)).filter (fun k => k % q = r % q),
        ArithmeticFunction.vonMangoldt k) - ((x+u:ℕ):ℝ)/(q.totient:ℝ)| ≤ B₁)
    (h2 : |(∑ k ∈ (range (x+1)).filter (fun k => k % q = r % q),
        ArithmeticFunction.vonMangoldt k) - (x:ℝ)/(q.totient:ℝ)| ≤ B₂) :
    |(∑ n ∈ (Ioc x (x+u)).filter (fun n => n % q = r % q), ArithmeticFunction.vonMangoldt n) -
      (u:ℝ)/(q.totient:ℝ)| ≤ B₁ + B₂ := by
  rw [mjf_window_split]
  have hcast : ((x+u:ℕ):ℝ)/(q.totient:ℝ) = (x:ℝ)/(q.totient:ℝ) + (u:ℝ)/(q.totient:ℝ) := by
    push_cast
    ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hcast]

theorem mjf_log_bound {N q M : ℕ} (hN : 2 ≤ N) (hq : 0 < q) (hqN : q ≤ N) (hM : 0 < M)
    (hMN : M ≤ N) : Real.log (2 * (q:ℝ) * (M:ℝ)) ≤ 3 * Real.log N := by
  have h1 : (2:ℝ) * q * M ≤ (N:ℝ)^3 := by
    have hh : 2 * q * M ≤ N^3 := by
      calc 2 * q * M ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hN hqN) hMN
        _ = N^3 := by ring
    exact_mod_cast hh
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : (0:ℝ) < 2 * q * M := mul_pos (mul_pos two_pos hq') hM'
  calc Real.log (2 * (q:ℝ) * (M:ℝ)) ≤ Real.log ((N:ℝ)^3) := Real.log_le_log h0 h1
    _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num

/-- All the error terms of one rational point in terms of the scale N. -/
theorem mjf_window_cost {C₀ : ℝ} (hC₀ : 0 < C₀) {N q x u : ℕ} (hN : 4 ≤ N) (hq : 0 < q)
    (hqN : q ≤ N) (hx : 2 ≤ x) (hxu : x + u ≤ N) :
    (q:ℝ) * (C₀ * Real.sqrt ((x+u:ℕ):ℝ) * (Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)))^2 +
        C₀ * Real.sqrt (x:ℝ) * (Real.log (2 * (q:ℝ) * (x:ℝ)))^2) +
      2 * Real.sqrt ((x+u:ℕ):ℝ) * Real.log ((x+u:ℕ):ℝ) ≤
    (q:ℝ) * ((18*C₀+2) * Real.sqrt N * (Real.log N)^2) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : (1:ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ N by omega))
  have hs0 : 0 ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt ((x+u:ℕ):ℝ) ≤ Real.sqrt (N:ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hxu)
  have hs2 : Real.sqrt (x:ℝ) ≤ Real.sqrt (N:ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show x ≤ N by omega))
  have hl1 : Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)) ≤ 3 * Real.log N :=
    mjf_log_bound (by omega) hq hqN (by omega) hxu
  have hl2 : Real.log (2 * (q:ℝ) * (x:ℝ)) ≤ 3 * Real.log N :=
    mjf_log_bound (by omega) hq hqN (by omega) (by omega)
  have h2q : (1:ℝ) ≤ 2 * (q:ℝ) := by linarith
  have hl1' : 0 ≤ Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)) := by
    apply Real.log_nonneg
    have hh : (1:ℝ) ≤ ((x+u:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ x+u by omega)
    exact one_le_mul_of_one_le_of_one_le h2q hh
  have hl2' : 0 ≤ Real.log (2 * (q:ℝ) * (x:ℝ)) := by
    apply Real.log_nonneg
    have hh : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    exact one_le_mul_of_one_le_of_one_le h2q hh
  have hb1 : Real.sqrt ((x+u:ℕ):ℝ) * (Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)))^2 ≤
      Real.sqrt (N:ℝ) * (9 * (Real.log N)^2) := by
    apply mul_le_mul hs1 ?_ (sq_nonneg _) hs0
    calc (Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)))^2 ≤ (3 * Real.log N)^2 :=
          pow_le_pow_left₀ hl1' hl1 2
      _ = 9 * (Real.log N)^2 := by ring
  have hb2 : Real.sqrt (x:ℝ) * (Real.log (2 * (q:ℝ) * (x:ℝ)))^2 ≤
      Real.sqrt (N:ℝ) * (9 * (Real.log N)^2) := by
    apply mul_le_mul hs2 ?_ (sq_nonneg _) hs0
    calc (Real.log (2 * (q:ℝ) * (x:ℝ)))^2 ≤ (3 * Real.log N)^2 :=
          pow_le_pow_left₀ hl2' hl2 2
      _ = 9 * (Real.log N)^2 := by ring
  have hl3 : Real.log ((x+u:ℕ):ℝ) ≤ (Real.log N)^2 := by
    have hh : Real.log ((x+u:ℕ):ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (show 0 < x+u by omega)) (by exact_mod_cast hxu)
    nlinarith [hL1]
  have hl3' : 0 ≤ Real.log ((x+u:ℕ):ℝ) := Real.log_natCast_nonneg _
  have hb3 : Real.sqrt ((x+u:ℕ):ℝ) * Real.log ((x+u:ℕ):ℝ) ≤
      Real.sqrt (N:ℝ) * (Real.log N)^2 := mul_le_mul hs1 hl3 hl3' hs0
  have hinner : C₀ * Real.sqrt ((x+u:ℕ):ℝ) * (Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)))^2 +
        C₀ * Real.sqrt (x:ℝ) * (Real.log (2 * (q:ℝ) * (x:ℝ)))^2 ≤
      18 * C₀ * (Real.sqrt (N:ℝ) * (Real.log N)^2) := by
    linarith [mul_le_mul_of_nonneg_left hb1 hC₀.le, mul_le_mul_of_nonneg_left hb2 hC₀.le]
  have hT : 0 ≤ 2 * (Real.sqrt (N:ℝ) * (Real.log N)^2) := by positivity
  have h3 : 2 * Real.sqrt ((x+u:ℕ):ℝ) * Real.log ((x+u:ℕ):ℝ) ≤
      (q:ℝ) * (2 * (Real.sqrt (N:ℝ) * (Real.log N)^2)) := by
    have hh := le_mul_of_one_le_left hT hq1
    linarith [hb3]
  have h4 := mul_le_mul_of_nonneg_left hinner (show (0:ℝ) ≤ (q:ℝ) by positivity)
  linarith [h3, h4]

/-- Under GRH: the initial sums of the prime exponential sum at a reduced rational point, for a
window of any length inside [2, N]. -/
theorem mjf_rational_window (hGRH : Goldbach.GRH) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ N q x u a : ℕ, 4 ≤ N → 0 < q → q ≤ N → q ≤ x → 2 ≤ x → x + u ≤ N → a.Coprime q →
    ‖BalancedShortMajor.primeExp x u ((a:ℝ)/q) -
        (u:ℂ) * BalancedShortMajor.arithmeticAmplitude q‖ ≤
      (q:ℝ) * ((18*C₀+2) * Real.sqrt N * (Real.log N)^2) := by
  obtain ⟨C₀, hC₀, hProg⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C₀, hC₀, ?_⟩
  intro N q x u a hN hq hqN hqx hx hxu ha
  -- hwq: copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (author wangxuanran), root_at_rat.
  have hwq : (BalancedGoldbach.MajorKernel.phase ((a:ℝ)/q)) ^ q = 1 := by
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [← BalancedShortMajor.phase_nat, show (q:ℝ)*((a:ℝ)/q) = (a:ℝ) by field_simp]
    simpa only [Int.cast_natCast] using BalancedShortMajor.phase_integer (a:ℤ)
  have hE0 : 0 ≤ C₀ * Real.sqrt ((x+u:ℕ):ℝ) * (Real.log (2 * (q:ℝ) * ((x+u:ℕ):ℝ)))^2 +
      C₀ * Real.sqrt (x:ℝ) * (Real.log (2 * (q:ℝ) * (x:ℝ)))^2 :=
    (add_nonneg (mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg _)) (sq_nonneg _)))
  have hroot := mjf_window_root hq hqx (by omega) (BalancedGoldbach.MajorKernel.norm_phase ((a:ℝ)/q))
    hwq (mjf_ramanujan hq ha) hE0
    (fun r hr => mjf_progression_window (hProg q r (x+u) hq (mem_filter.mp hr).2 (by omega))
      (hProg q r x hq (mem_filter.mp hr).2 hx))
  have hcost := mjf_window_cost hC₀ hN hq hqN hx hxu
  exact hroot.trans hcost

-- major_floor: the body follows power_major of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (author wangxuanran); the sampled windows are replaced by mjf_rational_window.
/-- Interface 2: major-arc floor for the weight on the fixed interval. -/
theorem major_floor (hGRH : Goldbach.GRH) : ∀ᶠ N : ℕ in atTop, ∀ x h Q : ℕ,
    3*N ≤ 8*x → 8*(x+8*h) ≤ 5*N →
    (N:ℝ)^(7/10:ℝ) ≤ h →
    (N:ℝ)^(1/40:ℝ) ≤ Q → (Q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) →
    ∀ n : ℕ, Even n → 2*x+4*h+1 ≤ n → n ≤ 2*x+12*h+1 →
      (h:ℝ) ≤ (BalancedGoldbach.arcCoeff (BalancedShortMajor.majorSet (8*h) Q)
        (BalancedGoldbach.weightedWindow (x+1) (x+8*h)) (x+8*h) n).re := by
  obtain ⟨C₀, hC₀, hRat⟩ := mjf_rational_window hGRH
  let ε : ℝ := 1/512
  have heps : 0 < ε := by norm_num [ε]
  obtain ⟨C, hC, hModel⟩ := BalancedShortMajor.model_coeff_error heps
  obtain ⟨Q₀, hPos⟩ := BalancedGoldbach.truncated_singular_positive_wide
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (4:ℕ),
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/40 by norm_num)).comp hcast).eventually_ge_atTop (Q₀:ℝ),
    BalancedGoldbach.const_mul_rpow_eventual 1 (64/40) 4 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (1/16) (7/10) 4 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual (3/32) (1/10) 1920 (by norm_num),
    BalancedGoldbach.const_mul_rpow_eventual ε (1/80) (16*C*(4:ℝ)^ε) (by norm_num [ε]),
    BalancedGoldbach.const_mul_rpow_eventual (1/32) 1 8 (by norm_num),
    hcast.eventually (ThinBoundary.eventual_log_power 2 (1/10) (18*C₀+2) (by norm_num))]
    with N hN hQ0 hnMax hDisj hEscale hTail hQbig hErr
  intro x h Q hx1 hx2 hlo hQlo hQhi n hn hnlo hnhi
  obtain ⟨H, hH8⟩ : ∃ H : ℕ, H = 8*h := ⟨_, rfl⟩
  rw [← hH8]
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hhpos : (0:ℝ) < h := (Real.rpow_pos_of_pos hNpos _).trans_le hlo
  have hHr : (H:ℝ) = 8*(h:ℝ) := by rw [hH8]; push_cast; ring
  have hHP : (0:ℝ) < H := by rw [hHr]; positivity
  have hH : 0 < H := Nat.cast_pos.mp hHP
  have hloH : (N:ℝ)^(7/10:ℝ) ≤ H := by rw [hHr]; linarith
  have hQ1 : 1 ≤ (Q:ℝ) := (Real.one_le_rpow hN1 (by norm_num : (0:ℝ) ≤ 1/40)).trans hQlo
  have hQP := zero_lt_one.trans_le hQ1
  have hQ : 0 < Q := Nat.cast_pos.mp hQP
  have h8Q : 8*Q ≤ N := by
    have hh : 8*(Q:ℝ) ≤ N := by
      have h' := mul_le_mul_of_nonneg_left hQhi (show (0:ℝ) ≤ 8 by norm_num)
      rw [Real.rpow_one] at hQbig
      linarith
    exact_mod_cast hh
  have hx2' : 2 ≤ x := by omega
  have hnx : x+H ≤ n := by omega
  have hnp : 0 < n := by omega
  have hn4 : n ≤ 4*N := by omega
  have hDisj' : 2*(Q:ℝ)*Q < H := by
    have h' := pow_le_pow_left₀ hQP.le hQhi 2
    rw [← Real.rpow_natCast ((N:ℝ)^(1/32:ℝ)) 2, ← Real.rpow_mul hNpos.le,
      show (1/32:ℝ)*(↑(2:ℕ):ℝ) = 1/16 by norm_num] at h'
    nlinarith only [h', hDisj, hloH, hHP]
  let A := (H:ℝ)/(N:ℝ)^(1/10:ℝ)
  have hA : 0 < A := div_pos hHP (Real.rpow_pos_of_pos hNpos _)
  have hErr' : (18*C₀+2) * Real.sqrt N * (Real.log N)^2 ≤ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)).mpr
    have hs : Real.sqrt (N:ℝ) = (N:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow N
    have h1 : (18*C₀+2) * Real.sqrt N * (Real.log N)^2 ≤ (N:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/10:ℝ) := by
      rw [hs]
      calc (18*C₀+2) * (N:ℝ)^(1/2:ℝ) * (Real.log N)^2
          = (N:ℝ)^(1/2:ℝ) * ((18*C₀+2) * (Real.log N)^2) := by ring
        _ ≤ (N:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/10:ℝ) :=
          mul_le_mul_of_nonneg_left hErr (Real.rpow_nonneg hNpos.le _)
    have h2 : (N:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/10:ℝ) * (N:ℝ)^(1/10:ℝ) = (N:ℝ)^(7/10:ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      norm_num
    calc (18*C₀+2) * Real.sqrt N * (Real.log N)^2 * (N:ℝ)^(1/10:ℝ)
        ≤ (N:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/10:ℝ) * (N:ℝ)^(1/10:ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = (N:ℝ)^(7/10:ℝ) := h2
      _ ≤ H := hloH
  let W := 20*(Q:ℝ)*A
  have hW : 0 ≤ W := by positivity
  have hPoint : ∀ i ∈ GoldbachDensityCircle.majorArcIndices Q, ∀ β : ℝ,
      |β| ≤ GoldbachDensityCircle.arcWidth (H:ℝ) (Q:ℝ) i.1 →
      ‖BalancedShortMajor.primeExp x H (β + GoldbachDensityCircle.arcCenter i) -
        BalancedShortMajor.profile x H i.1 β‖ ≤ W := by
    intro i hi β hβ
    obtain ⟨hqi, hqQ, _, hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
    have hqx : i.1 ≤ x := by omega
    have hqN : i.1 ≤ N := by omega
    have hqp : 0 < (i.1:ℝ) := Nat.cast_pos.mpr hqi
    have hPfx : ∀ u ≤ H, ‖BalancedShortMajor.primeExp x u ((i.2:ℝ)/(i.1:ℝ)) -
        (u:ℂ) * BalancedShortMajor.arithmeticAmplitude i.1‖ ≤ 2*(i.1:ℝ)*A := by
      intro u hu
      have hc := hRat N i.1 x u i.2 hN hqi hqN hqx hx2' (by omega) hcop
      refine hc.trans ?_
      linarith [mul_le_mul_of_nonneg_left hErr' hqp.le, mul_nonneg hqp.le hA.le]
    have hApprox := BalancedShortMajor.prime_exp_approx (q := i.1) (a := i.2) (B := 2*(i.1:ℝ)*A)
      (mul_nonneg (mul_nonneg (by norm_num) hqp.le) hA.le) β hPfx
    refine hApprox.trans ?_
    have hβ' : (H:ℝ)*|β| ≤ (Q:ℝ)/(i.1:ℝ) := calc
      _ ≤ (H:ℝ)*((Q:ℝ)/((i.1:ℝ)*H)) := mul_le_mul_of_nonneg_left hβ hHP.le
      _ = _ := by field_simp
    have hR1 : (1:ℝ) ≤ (Q:ℝ)/(i.1:ℝ) := (one_le_div hqp).mpr (Nat.cast_le.mpr hqQ)
    have hR : 1+2*Real.pi*H*|β| ≤ 9*((Q:ℝ)/(i.1:ℝ)) := by
      have h' := mul_le_mul_of_nonneg_left hβ' (show 0 ≤ 2*Real.pi by positivity)
      have h'' := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
        (div_nonneg hQP.le hqp.le)
      nlinarith only [h', h'', hR1]
    calc
      _ ≤ (2*(i.1:ℝ)*A)*(9*((Q:ℝ)/(i.1:ℝ))) :=
        mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg (by norm_num) hqp.le) hA.le)
      _ = 18*(Q:ℝ)*A := by field_simp; ring
      _ ≤ _ := by dsimp only [W]; nlinarith only [mul_nonneg hQP.le hA.le]
  have hQ3 : (Q:ℝ)^3 ≤ (N:ℝ)^(3/32:ℝ) := by
    refine (pow_le_pow_left₀ hQP.le hQhi 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hE : 1920*(Q:ℝ)^3 ≤ (N:ℝ)^(1/10:ℝ) :=
    (mul_le_mul_of_nonneg_left hQ3 (by norm_num)).trans hEscale
  have hWsmall : W ≤ H := by
    dsimp only [W, A]
    rw [← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    have h' := (show (Q:ℝ) ≤ (Q:ℝ)^3 from le_self_pow₀ hQ1 (by decide : 3 ≠ 0))
    have h'' : 20*(Q:ℝ) ≤ 1920*(Q:ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ (20:ℝ) by norm_num),
        pow_nonneg hQP.le 3]
    nlinarith only [mul_le_mul_of_nonneg_right (h''.trans hE) hHP.le]
  have hDiff := BalancedShortMajor.major_coeff_approx (x := x) (n := n) hH hDisj' hW hPoint
  have hErrA : (W*(2*(H:ℝ)+W))*(2*(Q:ℝ)^2/H) ≤ H/16 := calc
    _ ≤ (W*(3*(H:ℝ)))*(2*(Q:ℝ)^2/H) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hWsmall]) hW)
        (by positivity)
    _ = 120*(Q:ℝ)^3*(H:ℝ)/(N:ℝ)^(1/10:ℝ) := by dsimp only [W, A]; field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hE hHP.le]
  have hSqrt : (N:ℝ)^(1/80:ℝ) ≤ Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow]
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le (1/40)) hQlo
      (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← Real.rpow_mul hNpos.le, show (1/40:ℝ)*(1/2) = 1/80 by norm_num] at h'
    exact h'
  have hTail' : (H:ℝ)/Real.sqrt Q*(C*(n:ℝ)^ε) ≤ H/16 := by
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn4 : (n:ℝ) ≤ 4*N)
      heps.le
    rw [Real.mul_rpow (by norm_num) hNpos.le] at hh
    have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16*C by positivity)
    have Ht : 16*C*(n:ℝ)^ε ≤ Real.sqrt Q := calc
      _ ≤ (16*C)*((4:ℝ)^ε*(N:ℝ)^ε) := h'
      _ = (16*C*(4:ℝ)^ε)*(N:ℝ)^ε := by ring
      _ ≤ (N:ℝ)^(1/80:ℝ) := hTail
      _ ≤ _ := hSqrt
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hQP)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left Ht hHP.le]
  have hNn : n ≤ Q^64 := by
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le (1/40)) hQlo 64
    rw [← Real.rpow_natCast ((N:ℝ)^(1/40:ℝ)) 64, ← Real.rpow_mul hNpos.le,
      show (1/40:ℝ)*(↑(64:ℕ):ℝ) = 64/40 by norm_num] at ht
    have hN' : (n:ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hn4
    exact_mod_cast (hN'.trans (by simpa only [Real.rpow_one] using hnMax) |>.trans ht)
  have hQ0' : Q₀ ≤ Q := Nat.cast_le.mp (hQ0.trans hQlo)
  have hPos' := hPos Q hQ0' n hnp hNn hn
  have hKernel := BalancedShortMajor.kernelCount_center x h n hnlo hnhi
  rw [← hH8] at hKernel
  have hMain : (H:ℝ)/4 ≤ GoldbachDensity.truncatedSingular n Q *
      BalancedShortMajor.kernelCount x H n := by
    have he := mul_le_mul hPos' hKernel (by positivity) (by linarith only [hPos'])
    rw [hHr]
    linarith only [he]
  have hAnal := (hModel hH hQ hnp hnx (by nlinarith only [hDisj'])).trans hTail'
  have h1 := (Complex.abs_re_le_norm _).trans hAnal
  have h2 := (Complex.abs_re_le_norm _).trans (hDiff.trans hErrA)
  simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2
  linarith only [hMain, (abs_le.mp h1).1, (abs_le.mp h2).1, hHr]

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

-- ctw_variation_on_cell to ctw_sample_series: copied from Conjectures.Goldbach.ThreeQuartersExceptionalDirichletWindows (author Ziyu Yin, account 34245621), names re-based.
theorem ctw_variation_on_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x y : ℝ} (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) :
    F x ≤ F y + ∫ u in l..r, |D u| := by
  have step {a b : ℝ} (ha : l≤a) (hab : a≤b) (hb : b≤r) :
      |F b-F a| ≤ ∫ u in l..r, |D u| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (cD.intervalIntegrable ..)]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_interval ha hab hb
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (cD.abs.intervalIntegrable ..))
  rcases le_total y x with h|h
  · linarith [(le_abs_self (F x-F y)).trans (step hy.1 h hx.2)]
  · linarith [(neg_le_abs (F y-F x)).trans (step hx.1 h hy.2)]

theorem ctw_scaled_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x : ℝ} (hx : x ∈ Set.Icc l r) :
    (r-l)*F x ≤ (∫ u in l..r, F u) + (r-l)*(∫ u in l..r, |D u|) := by
  let V := ∫ u in l..r, |D u|
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (hx.1.trans hx.2)
    (f:=fun _ : ℝ => F x) (g:=fun y => F y+V)
    (continuous_const.intervalIntegrable ..) ((hF.add continuous_const).intervalIntegrable ..)
    (fun _ hy => ctw_variation_on_cell dF cD hx hy)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (hF.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const] at h
  exact h

theorem ctw_sample_mesh {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {n : ℕ} (hn : 0<n) (t : ℕ→ℝ)
    (h : ∀ j<n, t j ∈ Set.Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n,F (t j)) ≤ (n:ℝ)*(∫ x in (0:ℝ)..1,F x) + ∫ x in (0:ℝ)..1, |D x| := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let b := fun j : ℕ => (j:ℝ)/n
  have width (j : ℕ) : b (j+1)-b j = 1/(n:ℝ) := by dsimp [b];push_cast;ring
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have cell (j : ℕ) (hj : j∈range n) :
      F (t j) ≤ (n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x| := by
    have mem : t j ∈ Set.Icc (b j) (b (j+1)) := by simpa [b] using h j (mem_range.mp hj)
    have z := ctw_scaled_cell dF cD mem
    rw [width] at z
    have zz := mul_le_mul_of_nonneg_left z hn0.le
    field_simp at zz
    linarith
  calc
    _ ≤ ∑ j ∈ range n, ((n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x|) :=
      sum_le_sum cell
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hF.intervalIntegrable ..),
        intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => cD.abs.intervalIntegrable ..)]
      simp [b,hn0.ne']

def ctw_c : ℂ := (2*Real.pi:ℝ)*Complex.I
def ctw_wave (k : ℕ) (t : ℝ) : ℂ := Complex.exp (ctw_c * k * (t : ℂ))
def ctw_series (n : ℕ) (w : ℕ→ℝ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), (w k : ℂ)*ctw_wave k t

theorem ctw_wave_eq (k : ℕ) (t : ℝ) :
    ctw_wave k t = Complex.exp ((((2*Real.pi*((k:ℝ)*t):ℝ):ℂ))*Complex.I) := by
  unfold ctw_wave ctw_c
  apply congrArg Complex.exp
  push_cast
  ring

theorem ctw_energy (n : ℕ) (w : ℕ→ℝ) :
    (∫ t in (0:ℝ)..1, ‖ctw_series n w t‖^2) = ∑ k ∈ range (n+1), (w k)^2 := by
  simpa only [ctw_series,ctw_wave_eq] using Conjectures.Goldbach.ContinuousParseval n w

theorem ctw_wave_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (ctw_wave k) (ctw_wave k t * (ctw_c*k)) t := by
  let C := ctw_c*(k:ℂ)
  have hd := (Complex.hasDerivAt_exp (C*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul C)
  change HasDerivAt (fun x : ℝ => Complex.exp (C*(x:ℂ))) (Complex.exp (C*(t:ℂ))*C) t
  simpa [C] using! hd.comp_ofReal

theorem ctw_series_deriv (n : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    HasDerivAt (ctw_series n w) (ctw_c * ctw_series n (fun k => k*w k) t) t := by
  have h := HasDerivAt.fun_sum (u:=range (n+1)) (fun k _ => (ctw_wave_deriv k t).const_mul (w k:ℂ))
  apply h.congr_deriv
  unfold ctw_series
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem ctw_series_cont (n : ℕ) (w : ℕ→ℝ) : Continuous (ctw_series n w) :=
  continuous_iff_continuousAt.mpr (fun t => (ctw_series_deriv n w t).continuousAt)

theorem ctw_energy_deriv_abs (n : ℕ) (w : ℕ→ℝ) (hn : 0<n) :
    (∫ t in (0:ℝ)..1, |2 * inner ℝ (ctw_series n w t) (ctw_c*ctw_series n (fun k => k*w k) t)|) ≤
      (4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  let F := ctw_series n w
  let G := ctw_series n (fun k => k*w k)
  have cF : Continuous F := ctw_series_cont ..
  have cG : Continuous G := ctw_series_cont ..
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖ctw_c‖ = 2*Real.pi := by simp [ctw_c]
  have major (t : ℝ) : |2 * inner ℝ (F t) (ctw_c*G t)| ≤
      (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hv := abs_real_inner_le_norm (F t) (ctw_c*G t)
    rw [norm_mul,hc] at hv
    have key : 2*‖F t‖*‖G t‖ ≤ (n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2 := by
      apply (mul_le_mul_iff_right₀ hn0).mp
      field_simp
      nlinarith [sq_nonneg ((n:ℝ)*‖F t‖-‖G t‖)]
    nlinarith only [hv,mul_le_mul_of_nonneg_left key (show (0:ℝ)≤Real.pi by positivity)]
  have ci : Continuous (fun t => |2 * inner ℝ (F t) (ctw_c*G t)|) := by fun_prop
  have cj : Continuous (fun t => (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2)) := by fun_prop
  have ii := intervalIntegral.integral_mono (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ)≤1)
    (ci.intervalIntegrable ..) (cj.intervalIntegrable ..) major
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by exact (continuous_const.mul (cF.norm.pow 2)).intervalIntegrable ..)
    (by exact (continuous_const.mul (cG.norm.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ii
  dsimp only [F,G] at ii
  rw [ctw_energy,ctw_energy] at ii
  have edge : (∑ k ∈ range (n+1), ((k:ℝ)*w k)^2) ≤ (n:ℝ)^2 * ∑ k ∈ range (n+1),(w k)^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by have := mem_range.mp hk;omega)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (sq_nonneg _)
  apply ii.trans
  have e := mul_le_mul_of_nonneg_left edge (show 0≤1/(n:ℝ) by positivity)
  have simpN : 1/(n:ℝ)*((n:ℝ)^2*(∑ k ∈ range (n+1),(w k)^2)) = n*(∑ k ∈ range (n+1),(w k)^2) := by field_simp
  rw [simpN] at e
  nlinarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le]

theorem ctw_sample_series {n : ℕ} (hn : 0<n) (w : ℕ→ℝ) (t : ℕ→ℝ)
    (h : ∀ j<n,t j ∈ Set.Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n, ‖ctw_series n w (t j)‖^2) ≤
      (1+4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  have cF := ctw_series_cont n w
  have cG := ctw_series_cont n (fun k => k*w k)
  have ht := ctw_sample_mesh (fun x => (ctw_series_deriv n w x).norm_sq)
    (by fun_prop) hn t h
  rw [ctw_energy] at ht
  linarith only [ht,ctw_energy_deriv_abs n w hn]

-- ctw_poly to ctw_masked_square_window_bessel: copied from Conjectures.Goldbach.WindowPowerException, LocalBessel block (author zhu-chen), names re-based.
def ctw_poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), a k * ctw_wave k t

theorem ctw_poly_cont (N : ℕ) (a : ℕ → ℂ) : Continuous (ctw_poly N a) := by
  unfold ctw_poly ctw_wave
  fun_prop

theorem ctw_poly_decompose (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ctw_poly N a t = ctw_series N (fun k => (a k).re) t +
      Complex.I * ctw_series N (fun k => (a k).im) t := by
  unfold ctw_poly ctw_series
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  conv_lhs => rw [← Complex.re_add_im (a k)]
  ring

theorem ctw_poly_norm_sq_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖ctw_poly N a t‖ ^ 2 ≤
      2 * (‖ctw_series N (fun k => (a k).re) t‖ ^ 2 +
        ‖ctw_series N (fun k => (a k).im) t‖ ^ 2) := by
  rw [ctw_poly_decompose]
  have h := norm_add_le (ctw_series N (fun k => (a k).re) t)
    (Complex.I * ctw_series N (fun k => (a k).im) t)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖ctw_series N (fun k => (a k).re) t‖ -
    ‖ctw_series N (fun k => (a k).im) t‖)]

theorem ctw_sample_poly {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Set.Icc ((j : ℝ)/N) (((j : ℝ)+1)/N)) :
    (∑ j ∈ range N, ‖ctw_poly N a (t j)‖ ^ 2) ≤
      2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
  have hr := ctw_sample_series hN (fun k => (a k).re) t ht
  have hi := ctw_sample_series hN (fun k => (a k).im) t ht
  have hsum := Finset.sum_le_sum (s := range N) (fun j _ => ctw_poly_norm_sq_le N a (t j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hnorm : (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (∑ k ∈ range (N+1), (a k).im ^ 2) =
      ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (a k)).symm
  calc
    _ ≤ 2 * ((∑ j ∈ range N,
        ‖ctw_series N (fun k => (a k).re) (t j)‖ ^ 2) +
      (∑ j ∈ range N,
        ‖ctw_series N (fun k => (a k).im) (t j)‖ ^ 2)) := hsum
    _ ≤ 2 * ((1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).im ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hi) (by norm_num)
    _ = _ := by rw [← mul_add, hnorm]; ring

theorem ctw_weighted_poly_energy {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ)
    (w : ℝ → ℝ) (E : ℝ) (hw : ∀ t, 0 ≤ w t) (hE : 0 ≤ E)
    (hwi : ∀ l r : ℝ, IntervalIntegrable w MeasureTheory.volume l r)
    (hloc : ∀ j < N, (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w t) ≤ E) :
    (∫ t in (0 : ℝ)..1, w t * ‖ctw_poly N a t‖ ^ 2) ≤
      E * (2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := (ctw_poly_cont N a).norm.pow 2
  have hmax (j : ℕ) : ∃ t ∈ Set.Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
      ∀ u ∈ Set.Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
        ‖ctw_poly N a u‖ ^ 2 ≤ ‖ctw_poly N a t‖ ^ 2 := by
    have hab : (j : ℝ)/N ≤ ((j : ℝ)+1)/N :=
      div_le_div_of_nonneg_right (by linarith) hNr.le
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hab) hp.continuousOn
    exact ⟨t, ht, isMaxOn_iff.mp hm⟩
  choose t ht hbest using hmax
  have hi (l r : ℝ) : IntervalIntegrable (fun u => w u * ‖ctw_poly N a u‖ ^ 2)
      MeasureTheory.volume l r := (hwi l r).mul_continuousOn hp.continuousOn
  have hcell (j : ℕ) (hj : j ∈ range N) :
      (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖ctw_poly N a u‖ ^ 2) ≤
      E * ‖ctw_poly N a (t j)‖ ^ 2 := by
    calc
      _ ≤ ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖ctw_poly N a (t j)‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by linarith) hNr.le)
          (hi _ _) ((hwi _ _).mul_const _)
        intro u hu
        exact mul_le_mul_of_nonneg_left (hbest j u hu) (hw u)
      _ = (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u) *
          ‖ctw_poly N a (t j)‖ ^ 2 := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hloc j (mem_range.mp hj)) (sq_nonneg _)
  have hsplit : (∫ u in (0 : ℝ)..1, w u * ‖ctw_poly N a u‖ ^ 2) =
      ∑ j ∈ range N, ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N),
        w u * ‖ctw_poly N a u‖ ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ)/N) (n := N) (fun _ _ => hi _ _)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hNr.ne'] using h.symm
  rw [hsplit]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ctw_sample_poly hN a t (fun j _ => ht j)) hE

def ctw_coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (ctw_wave k t)

theorem ctw_coefficient_duality (N : ℕ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (ctw_poly N (ctw_coeff f) t)) =
      ((∑ k ∈ range (N+1), ‖ctw_coeff f k‖ ^ 2 : ℝ) : ℂ) := by
  have hw (k : ℕ) : Continuous (ctw_wave k) := by
    unfold ctw_wave
    fun_prop
  have hint (k : ℕ) : IntervalIntegrable
      (fun t => f t * (starRingEnd ℂ) (ctw_wave k t)) MeasureTheory.volume 0 1 :=
    hf.mul_continuousOn (Complex.continuous_conj.comp (hw k)).continuousOn
  have hpoint (t : ℝ) : f t * (starRingEnd ℂ) (ctw_poly N (ctw_coeff f) t) =
      ∑ k ∈ range (N+1), (starRingEnd ℂ) (ctw_coeff f k) *
        (f t * (starRingEnd ℂ) (ctw_wave k t)) := by
    simp only [ctw_poly, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul ((starRingEnd ℂ) (ctw_coeff f k))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change (starRingEnd ℂ) (ctw_coeff f k) * ctw_coeff f k = _
  rw [mul_comm, Complex.mul_conj']
  norm_cast

theorem ctw_local_bessel {N : ℕ} (hN : 0 < N) (f : ℝ → ℂ)
    (hf : ∀ l r : ℝ, IntervalIntegrable f MeasureTheory.volume l r)
    (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), ‖f t‖) ≤ E) :
    (∑ k ∈ range (N+1), ‖ctw_coeff f k‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) * (∫ t in (0 : ℝ)..1, ‖f t‖) := by
  let A : ℝ := ∑ k ∈ range (N+1), ‖ctw_coeff f k‖ ^ 2
  let D : ℝ := 2 * (1+4*Real.pi) * (N : ℝ) * E
  let T := ctw_poly N (ctw_coeff f)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hTc : Continuous T := ctw_poly_cont ..
  have hw (l r : ℝ) : IntervalIntegrable (fun t => ‖f t‖) MeasureTheory.volume l r := (hf l r).norm
  have hwT : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖) MeasureTheory.volume 0 1 :=
    (hw 0 1).mul_continuousOn hTc.norm.continuousOn
  have hwT2 : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hw 0 1).mul_continuousOn (hTc.norm.pow 2).continuousOn
  have hfirst : A ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ := by
    have hd := ctw_coefficient_duality N f (hf 0 1)
    have he : ‖((A : ℝ) : ℂ)‖ = A := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    calc
      A = ‖((A : ℝ) : ℂ)‖ := he.symm
      _ = ‖∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (T t)‖ := by rw [hd]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f t * (starRingEnd ℂ) (T t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = _ := by simp only [norm_mul, Complex.norm_conj]
  have hweighted : (∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ ^ 2) ≤ D * A := by
    have h := ctw_weighted_poly_energy hN (ctw_coeff f) (fun t => ‖f t‖) E
      (fun _ => norm_nonneg _) hE.le hw hloc
    exact h.trans_eq (by dsimp [D,A]; ring)
  have hpoint (t : ℝ) : 2*D*(‖f t‖*‖T t‖) ≤
      D^2*‖f t‖ + ‖f t‖*‖T t‖^2 := by
    have h := mul_nonneg (norm_nonneg (f t)) (sq_nonneg (D-‖T t‖))
    nlinarith only [h]
  have hyoung := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hwT.const_mul (2*D))
    (((hw 0 1).const_mul (D^2)).add hwT2) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hw 0 1).const_mul (D^2)) hwT2,
    intervalIntegral.integral_const_mul] at hyoung
  have h2 := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2*D)
  have hfinal : D * A ≤ D * (D * (∫ t in (0 : ℝ)..1, ‖f t‖)) := by
    nlinarith only [h2, hyoung, hweighted]
  exact (mul_le_mul_iff_right₀ hD).mp hfinal

theorem ctw_wave_norm (n : ℕ) (t : ℝ) : ‖ctw_wave n t‖ = 1 := by
  rw [ctw_wave_eq, Complex.norm_exp]
  simp

theorem ctw_wave_add (m n : ℕ) (t : ℝ) :
    ctw_wave (m+n) t = ctw_wave m t * ctw_wave n t := by
  unfold ctw_wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ctw_conj_wave (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (ctw_wave n t) =
      Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
  rw [ctw_wave_eq, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def ctw_maskedCoeff (W : Set ℝ) (P : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, W.indicator
    (fun u => P u * (starRingEnd ℂ) (ctw_wave n u)) t

def ctw_shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) : ℂ :=
  W.indicator P t * (starRingEnd ℂ) (ctw_wave y t)

theorem ctw_shiftedMask_norm (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) :
    ‖ctw_shiftedMask W P y t‖ = W.indicator (fun u => ‖P u‖) t := by
  simp only [ctw_shiftedMask, norm_mul, Complex.norm_conj, ctw_wave_norm, mul_one]
  by_cases ht : t ∈ W <;> simp [ht]

theorem ctw_coeff_shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y k : ℕ) :
    ctw_coeff (ctw_shiftedMask W P y) k = ctw_maskedCoeff W P (y+k) := by
  unfold ctw_coeff ctw_maskedCoeff
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ W
  · simp only [ctw_shiftedMask, Set.indicator_of_mem ht, ctw_wave_add, map_mul]
    ring
  · simp [ctw_shiftedMask, ht]

theorem ctw_shiftedMask_integrable (W : Set ℝ) (hW : MeasurableSet W)
    (P : ℝ → ℂ) (hP : Continuous P) (y : ℕ) (a b : ℝ) :
    IntervalIntegrable (ctw_shiftedMask W P y) MeasureTheory.volume a b := by
  have hi := hP.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hm : IntervalIntegrable (W.indicator P) MeasureTheory.volume a b :=
    ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  apply hm.mul_continuousOn
  apply Continuous.continuousOn
  unfold ctw_wave
  fun_prop

theorem ctw_masked_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (P : ℝ → ℂ) (hP : Continuous P) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖P u‖) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y+N), ‖ctw_maskedCoeff W P n‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) *
        (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) := by
  have h := ctw_local_bessel hN (ctw_shiftedMask W P y)
    (ctw_shiftedMask_integrable W hW P hP y) E hE (by
      simpa only [ctw_shiftedMask_norm] using hloc)
  simp only [ctw_shiftedMask_norm, ctw_coeff_shiftedMask] at h
  have hsum : (∑ n ∈ Finset.Icc y (y+N), ‖ctw_maskedCoeff W P n‖ ^ 2) =
      ∑ k ∈ Finset.range (N+1), ‖ctw_maskedCoeff W P (y+k)‖ ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show y + N + 1 - y = N + 1 by omega]
  rw [hsum]
  exact h

theorem ctw_masked_square_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (S : ℝ → ℂ) (hS : Continuous S) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖S u‖ ^ 2) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y+N), ‖ctw_maskedCoeff W (fun t => (S t)^2) n‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) *
        (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖S u‖ ^ 2) t) := by
  let P : ℝ → ℂ := fun t => (S t)^2
  have hnorm : (fun u => ‖P u‖) = (fun u => ‖S u‖^2) := by
    funext u
    exact norm_pow (S u) 2
  have hlocal : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖P u‖) t) ≤ E := by
    rw [hnorm]
    exact hloc
  have h := ctw_masked_window_bessel N y hN W hW P (hS.pow 2) E hE hlocal
  rw [hnorm] at h
  exact h

-- Glue to the definitions of the skeleton: arc coefficient, exponential sum, energy of the window weight.
theorem ctw_exponentSum_cont (U : ℕ) (w : ℕ → ℝ) :
    Continuous (BalancedGoldbach.exponentSum U w) := by
  have h : BalancedGoldbach.exponentSum U w = fun t : ℝ =>
      ∑ k ∈ range (U+1), (w k:ℂ)*Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I) := rfl
  rw [h]
  fun_prop

theorem ctw_arcCoeff_eq (W : Set ℝ) (w : ℕ → ℝ) (U n : ℕ) :
    BalancedGoldbach.arcCoeff W w U n =
      ctw_maskedCoeff W (fun t => (BalancedGoldbach.exponentSum U w t)^2) n := by
  have h : BalancedGoldbach.arcCoeff W w U n =
      ∫ t in (0:ℝ)..1, W.indicator (fun t => (BalancedGoldbach.exponentSum U w t)^2 *
        Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I)) t := rfl
  rw [h]
  unfold ctw_maskedCoeff
  simp only [ctw_conj_wave]

theorem ctw_masked_energy_le (W : Set ℝ) (hW : MeasurableSet W) (U : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, W.indicator (fun u => ‖BalancedGoldbach.exponentSum U w u‖^2) t) ≤
      ∑ k ∈ range (U+1), (w k)^2 := by
  have hc : Continuous (fun u => ‖BalancedGoldbach.exponentSum U w u‖^2) :=
    (ctw_exponentSum_cont U w).norm.pow 2
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hm : IntervalIntegrable (W.indicator (fun u => ‖BalancedGoldbach.exponentSum U w u‖^2))
      MeasureTheory.volume 0 1 := ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one hm hi
    (fun t _ => Set.indicator_le_self' (fun _ _ => sq_nonneg _) t)
  exact hle.trans_eq (Conjectures.Goldbach.ContinuousParseval U w)

theorem ctw_weight_energy (x H : ℕ) :
    (∑ k ∈ range (x+H+1), (BalancedGoldbach.weightedWindow (x+1) (x+H) k)^2) ≤
      (H:ℝ)*(Real.log ((x+H:ℕ):ℝ))^2 := by
  have hterm : ∀ k ∈ range (x+H+1), (BalancedGoldbach.weightedWindow (x+1) (x+H) k)^2 ≤
      if k ∈ Icc (x+1) (x+H) then (Real.log ((x+H:ℕ):ℝ))^2 else 0 := by
    intro k _
    unfold BalancedGoldbach.weightedWindow
    by_cases hk : k ∈ Icc (x+1) (x+H)
    · by_cases hp : k.Prime
      · simp only [hk, hp, and_self, ite_true]
        obtain ⟨h1, h2⟩ := mem_Icc.mp hk
        have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hle : Real.log (k:ℝ) ≤ Real.log ((x+H:ℕ):ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast h2)
        exact pow_le_pow_left₀ (Real.log_nonneg hk1) hle 2
      · simp only [hk, hp, and_false, ite_false, ite_true]
        exact (by norm_num : (0:ℝ)^2 = 0).le.trans (sq_nonneg _)
    · simp only [hk, false_and, ite_false]
      norm_num
  calc (∑ k ∈ range (x+H+1), (BalancedGoldbach.weightedWindow (x+1) (x+H) k)^2)
      ≤ ∑ k ∈ range (x+H+1),
          (if k ∈ Icc (x+1) (x+H) then (Real.log ((x+H:ℕ):ℝ))^2 else 0) := sum_le_sum hterm
    _ = (((range (x+H+1)).filter (fun k => k ∈ Icc (x+1) (x+H))).card : ℝ) *
          (Real.log ((x+H:ℕ):ℝ))^2 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (H:ℝ) * (Real.log ((x+H:ℕ):ℝ))^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hsub : (range (x+H+1)).filter (fun k => k ∈ Icc (x+1) (x+H)) ⊆ Icc (x+1) (x+H) :=
          fun k hk => (mem_filter.mp hk).2
        have hc := card_le_card hsub
        rw [Nat.card_Icc, show x + H + 1 - (x + 1) = H by omega] at hc
        exact_mod_cast hc

/-- Interface 3: cells to window. -/
theorem cells_to_window (K y x H : ℕ) (hK : 0 < K) (W : Set ℝ) (hW : MeasurableSet W) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < K, (∫ t in ((j:ℝ)/K)..(((j:ℝ)+1)/K),
        W.indicator (fun u => ‖BalancedShortMajor.primeExp x H u‖^2) t) ≤ E) :
    (∑ n ∈ Icc y (y+K), ‖BalancedGoldbach.arcCoeff W
        (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n‖^2) ≤
      (2*(1+4*Real.pi)*(K:ℝ)*E) * ((H:ℝ)*(Real.log ((x+H:ℕ):ℝ))^2) := by
  have hSeq : BalancedGoldbach.exponentSum (x+H) (BalancedGoldbach.weightedWindow (x+1) (x+H)) =
      BalancedShortMajor.primeExp x H := funext (BalancedShortMajor.primeExp_compat x H)
  have hScont := ctw_exponentSum_cont (x+H) (BalancedGoldbach.weightedWindow (x+1) (x+H))
  have hloc' : ∀ j < K, (∫ t in ((j:ℝ)/K)..(((j:ℝ)+1)/K),
      W.indicator (fun u => ‖BalancedGoldbach.exponentSum (x+H)
        (BalancedGoldbach.weightedWindow (x+1) (x+H)) u‖^2) t) ≤ E := by
    rw [hSeq]
    exact hloc
  have hB := ctw_masked_square_window_bessel K y hK W hW _ hScont E hE hloc'
  have hcoef : (∑ n ∈ Icc y (y+K), ‖BalancedGoldbach.arcCoeff W
      (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n‖^2) =
      ∑ n ∈ Icc y (y+K), ‖ctw_maskedCoeff W (fun t => (BalancedGoldbach.exponentSum (x+H)
        (BalancedGoldbach.weightedWindow (x+1) (x+H)) t)^2) n‖^2 :=
    sum_congr rfl (fun n _ => by rw [ctw_arcCoeff_eq])
  rw [hcoef]
  refine hB.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (ctw_masked_energy_le W hW (x+H) _).trans (ctw_weight_energy x H)

end

end MovingCenter

namespace MovingCenter

open Finset Filter
open scoped Classical

noncomputable section

theorem arcCoeff_eq (A : Set ℝ) (w : ℕ → ℝ) (U n : ℕ) :
    BalancedGoldbach.arcCoeff A w U n =
      ∫ t in (0:ℝ)..1, A.indicator (fun t => (BalancedGoldbach.exponentSum U w t)^2 *
        Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I)) t := rfl

theorem exponentSum_eq (U : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    BalancedGoldbach.exponentSum U w t =
      ∑ k ∈ range (U+1), (w k:ℂ)*Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I) := rfl

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma exponentSum_pad
theorem exponentSum_pad' {lo hi n : ℕ} (h : hi ≤ n) (t : ℝ) :
    BalancedGoldbach.exponentSum hi (BalancedGoldbach.weightedWindow lo hi) t =
      BalancedGoldbach.exponentSum n (BalancedGoldbach.weightedWindow lo hi) t := by
  rw [exponentSum_eq, exponentSum_eq]
  apply sum_subset (range_subset_range.mpr (Nat.add_le_add_right h 1))
  intro k hk hnot
  have hk' : hi < k := by simpa [mem_range,not_lt,Nat.succ_le_iff] using hnot
  have hNo : k ∉ Icc lo hi := fun hh => (not_le.mpr hk') (mem_Icc.mp hh).2
  simp [BalancedGoldbach.weightedWindow,hNo]

-- adapted from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma weight_conv_zero
theorem conv_zero_of_bad {x H n : ℕ} (hH : H^4 ≤ n^3) (hbad : Bad n) :
    (∑ p ∈ range (n+1), BalancedGoldbach.weightedWindow (x+1) (x+H) p *
      BalancedGoldbach.weightedWindow (x+1) (x+H) (n-p)) = 0 := by
  apply sum_eq_zero
  intro p hp
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  by_cases h₁ : p ∈ Icc (x+1) (x+H) ∧ p.Prime
  · by_cases h₂ : n-p ∈ Icc (x+1) (x+H) ∧ (n-p).Prime
    · have h1 := mem_Icc.mp h₁.1
      have h2 := mem_Icc.mp h₂.1
      have hd : p.dist (n-p) ≤ H := by
        unfold Nat.dist
        omega
      exact (hbad.2 ⟨p, n-p, h₁.2, h₂.2, by omega, (Nat.pow_le_pow_left hd 4).trans hH⟩).elim
    · have hh : BalancedGoldbach.weightedWindow (x+1) (x+H) (n-p) = 0 := by
        unfold BalancedGoldbach.weightedWindow; rw [if_neg h₂]
      rw [hh, mul_zero]
  · rw [BalancedGoldbach.weightedWindow, if_neg h₁, zero_mul]

-- adapted from the proof of window_exception_bound in Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran)
theorem minor_ge_of_bad {x H n : ℕ} (A : Set ℝ) (hA : MeasurableSet A) (hxn : x + H ≤ n)
    (hH : H^4 ≤ n^3) (hbad : Bad n) {d : ℝ}
    (hmaj : d ≤ (BalancedGoldbach.arcCoeff A
      (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n).re) :
    d ≤ ‖BalancedGoldbach.arcCoeff Aᶜ
      (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n‖ := by
  set w := BalancedGoldbach.weightedWindow (x+1) (x+H) with hw
  have hConv := conv_zero_of_bad (x := x) hH hbad
  have hEq : BalancedGoldbach.arcCoeff A w (x+H) n + BalancedGoldbach.arcCoeff Aᶜ w (x+H) n = 0 := by
    let f : ℝ → ℂ := fun t => (BalancedGoldbach.exponentSum (x+H) w t)^2 *
        Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I)
    have hf : Continuous f := by
      unfold f
      simp only [exponentSum_eq]
      fun_prop
    have h₁ : IntervalIntegrable (A.indicator f) MeasureTheory.volume 0 1 :=
      ⟨(hf.intervalIntegrable _ _).1.indicator hA,(hf.intervalIntegrable _ _).2.indicator hA⟩
    have h₂ : IntervalIntegrable (Aᶜ.indicator f) MeasureTheory.volume 0 1 :=
      ⟨(hf.intervalIntegrable _ _).1.indicator hA.compl,(hf.intervalIntegrable _ _).2.indicator hA.compl⟩
    have hsplit : A.indicator f + Aᶜ.indicator f = f := by
      funext t
      by_cases ht : t∈A <;> simp [ht,Pi.add_apply]
    rw [arcCoeff_eq, arcCoeff_eq]
    change (∫ t in (0:ℝ)..1, A.indicator f t)+(∫ t in (0:ℝ)..1,Aᶜ.indicator f t)=0
    rw [←intervalIntegral.integral_add h₁ h₂]
    have he : (fun t => A.indicator f t + Aᶜ.indicator f t) = f := hsplit
    rw [he]
    have hF : f = fun t => (BalancedGoldbach.exponentSum n w t)^2 *
        Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
      funext t; dsimp only [f]; rw [hw, exponentSum_pad' hxn t]
    rw [hF]
    exact (BalancedGoldbach.circle_coefficient n w).trans (by exact_mod_cast hConv)
  have he := congrArg Complex.re hEq
  simp only [Complex.add_re,Complex.zero_re] at he
  have hr : d ≤ -(BalancedGoldbach.arcCoeff Aᶜ w (x+H) n).re := by linarith
  exact hr.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

/-- Interface 4: every block of length about the square root has few exceptions. -/
theorem block_count (hGRH : Goldbach.GRH) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ K : ℕ, K^2 ≤ 4*N → N ≤ 4*K^2 →
      (((Icc (N-K) N).filter Bad).card : ℝ) ≤ (K:ℝ)*(N:ℝ)^(-(1/100:ℝ)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hev : ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, K^2 ≤ 4*N → N ≤ 4*K^2 →
      (((Icc (N-K) N).filter Bad).card : ℝ) ≤ (K:ℝ)*(N:ℝ)^(-(1/100:ℝ)) := by
    filter_upwards [cell_bound hGRH, major_floor hGRH, eventually_ge_atTop (4096:ℕ),
      BalancedGoldbach.const_mul_rpow_eventual (7/10) (3/4) 64 (by norm_num),
      BalancedGoldbach.const_mul_rpow_eventual (1/40) (1/32) 2 (by norm_num),
      BalancedGoldbach.const_mul_rpow_eventual (1/2) (7/10) 4 (by norm_num),
      BalancedGoldbach.const_mul_rpow_eventual (3/4) 1 2 (by norm_num),
      BalancedGoldbach.const_mul_rpow_eventual (1/2) 1 32 (by norm_num),
      hn.eventually (ThinBoundary.eventual_log_power 2 (1/100) (16*(1+4*Real.pi)) (by norm_num))]
      with N hCell hMajor hN h1 h2 h3 h4 h5 hlog
    intro K hK1 hK2
    have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    rw [Real.rpow_one] at h4 h5
    set h : ℕ := ⌊(N:ℝ)^(3/4:ℝ)/32⌋₊ with hh
    set Q : ℕ := ⌊(N:ℝ)^(1/32:ℝ)⌋₊ with hQ
    have hh_le : 32*(h:ℝ) ≤ (N:ℝ)^(3/4:ℝ) := by
      have := Nat.floor_le (show 0 ≤ (N:ℝ)^(3/4:ℝ)/32 by positivity)
      linarith
    have h7 : (1:ℝ) ≤ (N:ℝ)^(7/10:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hh_ge : (N:ℝ)^(7/10:ℝ) ≤ h := by
      have := Nat.lt_floor_add_one ((N:ℝ)^(3/4:ℝ)/32)
      linarith
    have hQ_le : (Q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
    have hQ_ge : (N:ℝ)^(1/40:ℝ) ≤ Q := by
      have := Nat.lt_floor_add_one ((N:ℝ)^(1/32:ℝ))
      have h8 : (1:ℝ) ≤ (N:ℝ)^(1/40:ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    have hKr : (K:ℝ) ≤ 2*(N:ℝ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hK' : (K:ℝ)^2 ≤ 4*(N:ℝ) := by exact_mod_cast hK1
      have hs : (0:ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
      have hsq : Real.sqrt (N:ℝ)^2 = N := Real.sq_sqrt hNpos.le
      nlinarith [sq_nonneg ((K:ℝ) - 2*Real.sqrt N), Nat.cast_nonneg (α := ℝ) K]
    have hhalf : (1:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hK8 : K + 2 ≤ 8*h := by
      have : ((K:ℝ)) + 2 ≤ 8*(h:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) h]
      exact_mod_cast this
    have hh64 : 64*h ≤ N := by
      have : 64*(h:ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hK16 : 16*K ≤ N := by
      have : 16*(K:ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hKpos : 0 < K := by
      by_contra hK0
      have : K = 0 := by omega
      subst this
      omega
    set x : ℕ := (N-K)/2 - 2*h - 1 with hx
    have hx1 : 3*N ≤ 8*x := by omega
    have hx2 : 8*(x+8*h) ≤ 5*N := by omega
    set A := BalancedShortMajor.majorSet (8*h) Q with hA
    have hAm : MeasurableSet A := BalancedShortMajor.majorSet_measurable _ _
    set w := BalancedGoldbach.weightedWindow (x+1) (x+8*h) with hw
    have hE : 0 < (h:ℝ)*(N:ℝ)^(-(1/50:ℝ)) := by
      have : (0:ℝ) < h := lt_of_lt_of_le (by positivity) hh_ge
      positivity
    have hBessel := cells_to_window K (N-K) x (8*h) hKpos Aᶜ hAm.compl _ hE
      (hCell x h K Q hK1 hK2 hx1 hx2 hh_ge hh_le hQ_ge hQ_le)
    rw [show N - K + K = N by omega] at hBessel
    have hhpos : (0:ℝ) < h := lt_of_lt_of_le (by positivity) hh_ge
    have hbadn : ∀ n ∈ (Icc (N-K) N).filter Bad,
        (h:ℝ) ≤ ‖BalancedGoldbach.arcCoeff Aᶜ w (x+8*h) n‖ := by
      intro n hn
      obtain ⟨hnI, hbad⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hnI
      have hmaj := hMajor x h Q hx1 hx2 hh_ge hQ_ge hQ_le n hbad.1 (by omega) (by omega)
      have hpow : (8*h)^4 ≤ n^3 := by
        have hr : (256:ℝ)*((8*(h:ℝ))^4) ≤ (N:ℝ)^3 := by
          have e : ((N:ℝ)^(3/4:ℝ))^4 = (N:ℝ)^3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
              show (3/4:ℝ)*((4:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          have hq : (32*(h:ℝ))^4 ≤ ((N:ℝ)^(3/4:ℝ))^4 := pow_le_pow_left₀ (by positivity) hh_le 4
          rw [e] at hq
          calc (256:ℝ)*((8*(h:ℝ))^4) = (32*(h:ℝ))^4 := by ring
            _ ≤ _ := hq
        have hr' : 256*(8*h)^4 ≤ N^3 := by exact_mod_cast hr
        have hNn : N ≤ 2*n := by omega
        have h8 : N^3 ≤ (2*n)^3 := Nat.pow_le_pow_left hNn 3
        have h9 : (2*n)^3 = 8*n^3 := by ring
        have h10 : 256*(8*h)^4 ≤ 256*n^3 := by
          calc 256*(8*h)^4 ≤ N^3 := hr'
            _ ≤ (2*n)^3 := h8
            _ = 8*n^3 := h9
            _ ≤ 256*n^3 := Nat.mul_le_mul_right _ (by norm_num)
        exact Nat.le_of_mul_le_mul_left h10 (by norm_num)
      exact minor_ge_of_bad A hAm (by omega) hpow hbad hmaj
    set S := (Icc (N-K) N).filter Bad with hS
    have hsum : (S.card:ℝ)*(h:ℝ)^2 ≤
        ∑ n ∈ Icc (N-K) N, ‖BalancedGoldbach.arcCoeff Aᶜ w (x+8*h) n‖^2 := by
      calc (S.card:ℝ)*(h:ℝ)^2 = ∑ _n ∈ S, (h:ℝ)^2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ n ∈ S, ‖BalancedGoldbach.arcCoeff Aᶜ w (x+8*h) n‖^2 :=
            sum_le_sum fun n hn => pow_le_pow_left₀ hhpos.le (hbadn n hn) 2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hlogN : Real.log ((x+8*h:ℕ):ℝ) ≤ Real.log N := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < x+8*h by omega)
      · exact_mod_cast (show x+8*h ≤ N by omega)
    have hlog0 : 0 ≤ Real.log ((x+8*h:ℕ):ℝ) := Real.log_natCast_nonneg _
    have htot : (S.card:ℝ)*(h:ℝ)^2 ≤ (2*(1+4*Real.pi)*(K:ℝ)*((h:ℝ)*(N:ℝ)^(-(1/50:ℝ)))) *
        (((8*h:ℕ):ℝ)*(Real.log N)^2) := by
      refine (hsum.trans hBessel).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ hlog0 hlogN 2
    have hcard : (S.card:ℝ) ≤ 16*(1+4*Real.pi)*(K:ℝ)*(N:ℝ)^(-(1/50:ℝ))*(Real.log N)^2 := by
      have h2pos : (0:ℝ) < (h:ℝ)^2 := by positivity
      apply le_of_mul_le_mul_right _ h2pos
      calc _ ≤ _ := htot
        _ = _ := by push_cast; ring
    calc (S.card:ℝ) ≤ 16*(1+4*Real.pi)*(K:ℝ)*(N:ℝ)^(-(1/50:ℝ))*(Real.log N)^2 := hcard
      _ = (K:ℝ)*((16*(1+4*Real.pi)*(Real.log N)^2)*(N:ℝ)^(-(1/50:ℝ))) := by ring
      _ ≤ (K:ℝ)*((N:ℝ)^(1/100:ℝ)*(N:ℝ)^(-(1/50:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hNpos.le _)
      _ = (K:ℝ)*(N:ℝ)^(-(1/100:ℝ)) := by
          rw [← Real.rpow_add hNpos]; norm_num
  exact eventually_atTop.mp hev

/-- Interface 5: block summation. -/
theorem cover (f : ℕ → Prop) (c : ℝ) (hc : 0 ≤ c) (M : ℕ)
    (hblock : ∀ N : ℕ, M ≤ N →
      (((Icc (N - Nat.sqrt N) N).filter f).card : ℝ) ≤ (Nat.sqrt N : ℝ) * c) :
    ∀ b a : ℕ, M ≤ a → a ≤ b →
      (((Icc a b).filter f).card : ℝ) ≤ (((b - a : ℕ) : ℝ) + 2 * (Nat.sqrt b : ℝ) + 2) * c := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hMa hab
    by_cases hcase : b - Nat.sqrt b ≤ a
    · have hsub : (Icc a b).filter f ⊆ (Icc (b - Nat.sqrt b) b).filter f :=
        filter_subset_filter _ (Icc_subset_Icc hcase le_rfl)
      have h1 : (((Icc a b).filter f).card : ℝ) ≤ (Nat.sqrt b : ℝ) * c :=
        (Nat.cast_le.mpr (card_le_card hsub)).trans (hblock b (hMa.trans hab))
      have h2 : (0:ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : (0:ℝ) ≤ (Nat.sqrt b : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h2 hc, mul_nonneg h3 hc]
    · push Not at hcase
      set s := Nat.sqrt b with hs
      have hsb : s ≤ b := Nat.sqrt_le_self b
      have hb' : a ≤ b - s - 1 := by omega
      have hlt : b - s - 1 < b := by omega
      have hIH := ih (b - s - 1) hlt a hMa hb'
      have hsub : (Icc a b).filter f ⊆
          (Icc a (b - s - 1)).filter f ∪ (Icc (b - s) b).filter f := by
        intro n hn
        obtain ⟨hnI, hnf⟩ := mem_filter.mp hn
        obtain ⟨h1, h2⟩ := mem_Icc.mp hnI
        by_cases h : n ≤ b - s - 1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h⟩, hnf⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h2⟩, hnf⟩)
      have hcard : (((Icc a b).filter f).card : ℝ) ≤
          (((Icc a (b - s - 1)).filter f).card : ℝ) + (((Icc (b - s) b).filter f).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have hB := hblock b (hMa.trans hab)
      have hsq : (Nat.sqrt (b - s - 1) : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast Nat.sqrt_le_sqrt (by omega : b - s - 1 ≤ b)
      have hcast : (((b - s - 1 - a : ℕ)) : ℝ) + (s : ℝ) + 1 = ((b - a : ℕ) : ℝ) := by
        have : b - s - 1 - a + s + 1 = b - a := by omega
        exact_mod_cast this
      have e1 := mul_le_mul_of_nonneg_right hsq hc
      have e2 : ((b - a : ℕ) : ℝ) * c = (((b - s - 1 - a : ℕ)) : ℝ) * c + (s : ℝ) * c + c := by
        rw [← hcast]; ring
      nlinarith [e1, e2, hIH, hB, hcard]

theorem final_core (A : ℕ) : ∃ (C : ℝ), 0 < C ∧ ∃ (T : ℕ), ∀ (X H : ℕ), T ≤ X → H ≤ X →
    (X:ℝ) ≤ (H:ℝ)^(2:ℕ) →
    (({n : ℕ | n ∈ (↑(Finset.Icc (X - H) X) : Set ℕ) ∧ Even n ∧ ¬∃ (p : ℕ) (q : ℕ),
      Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p.dist q ^ (4:ℕ) ≤ n ^ (3:ℕ)}.ncard : ℝ)) ≤
      C * (H:ℝ) / ((1:ℝ) + Real.log (X:ℝ)) ^ A := by
  have hGRH : Goldbach.GRH := LFunction_eq_zero_re
  obtain ⟨N₀, hblock⟩ := block_count hGRH
  refine ⟨7, by norm_num, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hev : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, H ≤ X → (X:ℝ) ≤ (H:ℝ)^(2:ℕ) →
      (((Icc (X - H) X).filter Bad).card : ℝ) ≤ 7 * (H:ℝ) / ((1:ℝ) + Real.log (X:ℝ)) ^ A := by
    filter_upwards [eventually_ge_atTop (max (N₀^2+1) 100),
      hn.eventually (ThinBoundary.eventual_log_power A (1/300) (2^A) (by norm_num))] with X hX hlog
    intro H hHX hXH
    have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX
    have hXN : N₀^2 + 1 ≤ X := le_trans (le_max_left _ _) hX
    set M := Nat.sqrt X with hM
    have hMN : N₀ ≤ M := by
      rw [hM, Nat.le_sqrt']
      omega
    have hM10 : 10 ≤ M := by
      rw [hM, Nat.le_sqrt']
      omega
    have hMsq : M^2 ≤ X := Nat.sqrt_le' X
    have hMlt : X < (M+1)^2 := Nat.lt_succ_sqrt' X
    have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    set c : ℝ := (M:ℝ)^(-(1/100:ℝ)) with hc
    have hcpos : 0 < c := Real.rpow_pos_of_pos hMpos _
    have hblockM : ∀ N : ℕ, M ≤ N →
        (((Icc (N - Nat.sqrt N) N).filter Bad).card : ℝ) ≤ (Nat.sqrt N : ℝ) * c := by
      intro N hN
      have hNpos : 0 < N := by omega
      have hs1 : 1 ≤ Nat.sqrt N := by
        rw [Nat.le_sqrt']; omega
      have hk1 : (Nat.sqrt N)^2 ≤ 4*N := (Nat.sqrt_le' N).trans (by omega)
      have hk2 : N ≤ 4*(Nat.sqrt N)^2 := by
        have := Nat.lt_succ_sqrt' N
        nlinarith [hs1]
      refine (hblock N (hMN.trans hN) (Nat.sqrt N) hk1 hk2).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos hMpos (by exact_mod_cast hN) (by norm_num)
    have hcov := cover Bad c hcpos.le M hblockM
    have hHsq : X ≤ H^2 := by exact_mod_cast hXH
    have hMH : M ≤ H := by
      by_contra hlt
      push Not at hlt
      have : H^2 < M^2 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    have hH1 : 1 ≤ H := by omega
    have hHpos : (0:ℝ) < H := by exact_mod_cast hH1
    -- main count: at most 7 H c
    have hcount : (((Icc (X - H) X).filter Bad).card : ℝ) ≤ 7 * (H:ℝ) * c := by
      by_cases hcase : M ≤ X - H
      · have h1 := hcov X (X - H) hcase (Nat.sub_le _ _)
        rw [show X - (X - H) = H by omega] at h1
        have h2 : (M:ℝ) ≤ H := by exact_mod_cast hMH
        have h3 : (1:ℝ) ≤ H := by exact_mod_cast hH1
        nlinarith [hcpos]
      · push Not at hcase
        have h1 := hcov X M le_rfl (hMsq.trans' (by nlinarith [hM10]))
        have hsub : (Icc (X - H) X).filter Bad ⊆ range M ∪ (Icc M X).filter Bad := by
          intro n hn
          obtain ⟨hnI, hnb⟩ := mem_filter.mp hn
          by_cases h : n < M
          · exact mem_union_left _ (mem_range.mpr h)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_Icc.mp hnI).2⟩, hnb⟩)
        have hcard : (((Icc (X - H) X).filter Bad).card : ℝ) ≤ (M:ℝ) + (((Icc M X).filter Bad).card : ℝ) := by
          have := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_range] at this
          exact_mod_cast this
        have h4M : 4*M ≤ X := by nlinarith [hM10, hMsq]
        have hX2H : X ≤ 2*H := by omega
        have hXM : X - M ≤ H := by omega
        have h5 : ((X - M : ℕ) : ℝ) ≤ H := by exact_mod_cast hXM
        have h2 : (M:ℝ) ≤ H := by exact_mod_cast hMH
        have h3 : (1:ℝ) ≤ H := by exact_mod_cast hH1
        -- M ≤ 2 H c
        have hMc : (1:ℝ) ≤ (M:ℝ) * c := by
          rw [hc]
          calc (1:ℝ) ≤ (M:ℝ)^(99/100:ℝ) := Real.one_le_rpow hM1 (by norm_num)
            _ = (M:ℝ)^(1:ℝ) * (M:ℝ)^(-(1/100:ℝ)) := by
                rw [← Real.rpow_add hMpos]; norm_num
            _ = _ := by rw [Real.rpow_one]
        have hM2 : (M:ℝ) ≤ 2 * (H:ℝ) * c := by
          have hMM : (M:ℝ) * (M:ℝ) ≤ X := by
            have : M * M ≤ X := by nlinarith [hMsq]
            exact_mod_cast this
          have hX2 : (X:ℝ) ≤ 2 * H := by exact_mod_cast hX2H
          nlinarith [hcpos, mul_le_mul_of_nonneg_left hMc hMpos.le]
        nlinarith [hcpos, mul_le_mul_of_nonneg_right h5 hcpos.le,
          mul_le_mul_of_nonneg_right h2 hcpos.le, mul_le_mul_of_nonneg_right h3 hcpos.le]
    -- c ≤ 1/(1+log X)^A
    have hlogX : (1:ℝ) ≤ Real.log X := by
      have h3 : (3:ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
      rw [Real.le_log_iff_exp_le hXpos]
      exact Real.exp_one_lt_three.le.trans h3
    have hpow1 : ((1:ℝ) + Real.log X)^A ≤ (M:ℝ)^(1/100:ℝ) := by
      calc ((1:ℝ) + Real.log X)^A ≤ (2*Real.log X)^A :=
            pow_le_pow_left₀ (by linarith) (by linarith) A
        _ = 2^A * Real.log X ^ A := by rw [mul_pow]
        _ ≤ (X:ℝ)^(1/300:ℝ) := hlog
        _ ≤ ((M:ℝ)^(3:ℕ))^(1/300:ℝ) := by
            apply Real.rpow_le_rpow hXpos.le _ (by norm_num)
            have : X ≤ M^3 := by nlinarith [hM10, hMlt]
            exact_mod_cast this
        _ = (M:ℝ)^(1/100:ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    have hden : (0:ℝ) < ((1:ℝ) + Real.log X)^A := by positivity
    have hc2 : c ≤ 1/((1:ℝ) + Real.log X)^A := by
      rw [le_div_iff₀ hden, hc]
      calc (M:ℝ)^(-(1/100:ℝ)) * ((1:ℝ) + Real.log X)^A
          ≤ (M:ℝ)^(-(1/100:ℝ)) * (M:ℝ)^(1/100:ℝ) :=
            mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hMpos.le _)
        _ = 1 := by rw [← Real.rpow_add hMpos]; norm_num
    calc (((Icc (X - H) X).filter Bad).card : ℝ) ≤ 7 * (H:ℝ) * c := hcount
      _ ≤ 7 * (H:ℝ) * (1/((1:ℝ) + Real.log X)^A) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ = _ := by ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨T, fun X H hTX hHX hXH => ?_⟩
  have hset : {n : ℕ | n ∈ (↑(Finset.Icc (X - H) X) : Set ℕ) ∧ Even n ∧ ¬∃ (p : ℕ) (q : ℕ),
      Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p.dist q ^ (4:ℕ) ≤ n ^ (3:ℕ)} =
      (↑((Icc (X - H) X).filter Bad) : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_coe, Bad]
  rw [hset, Set.ncard_coe_finset]
  exact hT X hTX H hHX hXH

end

end MovingCenter

theorem Conjectures.Cuts.Task0bc36a7fc0509e137a59c25d : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ≤ (↑x7 : ℝ) ^ (2 : ℕ) → (↑{x11 : ℕ | x11 ∈ (↑(Finset.Icc (x6 - x7) x6) : Set ℕ) ∧ Even x11 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x11 ∧ x12.dist x13 ^ (4 : ℕ) ≤ x11 ^ (3 : ℕ)}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 _ x3
  exact MovingCenter.final_core x3
