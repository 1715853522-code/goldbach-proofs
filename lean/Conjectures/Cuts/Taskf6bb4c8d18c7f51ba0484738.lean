import Mathlib
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot

open Finset MeasureTheory AddCircle GoldbachPhaseKernel
open scoped ComplexConjugate

namespace TaskSpectral

private theorem primePairs_le_convolution (X n : ℕ) :
    GoldbachSignedArcMask.pairs (Nat.primesLE X) (fun p => Real.log (p : ℝ)) (n : ℤ)
      ≤ ∑ j ∈ range (n+1), ArithmeticFunction.vonMangoldt j *
          ArithmeticFunction.vonMangoldt (n-j) := by
  classical
  let P := Nat.primesLE X
  let g (p q : ℕ) : ℝ := if (p : ℤ) + q = n then Real.log p * Real.log q else 0
  let t (j : ℕ) := ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j)
  have ht (j : ℕ) : 0 ≤ t j :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  change (∑ p ∈ P, ∑ q ∈ P, g p q) ≤ ∑ j ∈ range (n+1), t j
  calc
    _ = ∑ p ∈ P.filter (· ≤ n), ∑ q ∈ P, g p q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp hpf
      have hpn : n < p := by simpa [hp] using hpf
      exact sum_eq_zero fun q _ => ite_eq_right (by omega)
    _ ≤ ∑ p ∈ P.filter (· ≤ n), t p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpP,hpn⟩ := mem_filter.mp hp
      have hterm (q : ℕ) (hq : q ∈ P) : g p q = if q = n-p then t p else 0 := by
        by_cases he : q = n-p
        · have hh : (p : ℤ) + q = n := by omega
          rw [ite_eq_left he,show g p q = _ from ite_eq_left hh]
          dsimp only [t]
          rw [← he,ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hpP),
            ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hq)]
        · rw [ite_eq_right he]
          exact ite_eq_right (by omega)
      rw [sum_congr rfl hterm]
      simp only [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact ht p
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega))
      (fun j _ _ => ht j)

/-- A small total pair weight forces a large minor-arc Fourier coefficient on the same major-arc decomposition. -/
theorem minorSpectrum (X : ℕ) (hX : 0 < X) (M : Set CircleOne) (hM : MeasurableSet M)
    (W : Finset ℕ) (hW : ∀ n ∈ W, Even n ∧ X ≤ 2*n ∧ n ≤ X ∧
       (∑ j ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt j *
         ArithmeticFunction.vonMangoldt (n-j)) ≤ (X:ℝ)/32)
    (major : ∀ n : ℕ, Even n → X ≤ 2*n → n ≤ X →
      (X:ℝ)/16 ≤ (∫ x in M, GoldbachSharpCircle.raw X x^2 *
        (starRingEnd ℂ) (fourier (n:ℤ) x) ∂haarAddCircle).re) :
    ∃ h : CircleOne → ℂ, Integrable h haarAddCircle ∧
      (∀ y, ‖h y‖ ≤ Mᶜ.indicator (fun x => ‖GoldbachSharpCircle.normalized X x‖^2) y) ∧
      (∀ n ∈ W, (1/2:ℝ) ≤ ‖∫ y, h y*fourier (n:ℤ) y ∂haarAddCircle‖) := by
  classical
  let c : ℝ := 16/(X : ℝ)
  let S := GoldbachSharpCircle.raw X
  let f (x : CircleOne) := (c : ℂ) * conj (S x ^ 2)
  have hS : Continuous S := GoldbachSharpCircle.raw_continuous X
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hf : Continuous f := continuous_const.mul (Complex.continuous_conj.comp (hS.pow 2))
  refine ⟨Mᶜ.indicator f, (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator hM.compl, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ Mᶜ
    · simp [Set.indicator_of_mem hy,f,c,S,GoldbachSharpCircle.normalized_sq]
    · simp [Set.indicator_of_notMem hy]
  · intro n hn
    obtain ⟨he,hlo,hhi,hsmall⟩ := hW n hn
    let g (x : CircleOne) := S x^2 * conj (fourier (n:ℤ) x)
    have hg : Continuous g := (hS.pow 2).mul (Complex.continuous_conj.comp (fourier (n:ℤ)).continuous)
    have htotal : (∫ x, g x ∂haarAddCircle) =
        (GoldbachSignedArcMask.pairs (Nat.primesLE X) (fun p => Real.log p) (n : ℤ) : ℂ) :=
      GoldbachSignedArcMask.pair_coeff _ _ _
    have hsplit := congrArg Complex.re ((integral_add_compl (s := M) (f := g) hM
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans htotal)
    simp only [Complex.add_re,Complex.ofReal_re] at hsplit
    have hmaj : (X:ℝ)/16 ≤ (∫ x in M, g x ∂haarAddCircle).re := major n he hlo hhi
    let z := ∫ x in Mᶜ, g x ∂haarAddCircle
    have hneg : (X:ℝ)/32 ≤ -z.re := by
      dsimp only [z]
      linarith only [hsplit,hmaj,(primePairs_le_convolution X n).trans hsmall]
    have hz : (X:ℝ)/32 ≤ ‖z‖ := hneg.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have hpoint (y : CircleOne) : Mᶜ.indicator f y * fourier (n:ℤ) y =
        Mᶜ.indicator (fun x => (c:ℂ)*conj (g x)) y := by
      by_cases hy : y ∈ Mᶜ
      · simp [Set.indicator_of_mem hy,f,g,mul_assoc]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hpoint]
    rw [integral_indicator hM.compl,integral_const_mul,integral_conj,norm_mul,Complex.norm_conj,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    have hxr : (0:ℝ) < X := Nat.cast_pos.mpr hX
    calc
      (1/2:ℝ) = c*((X:ℝ)/32) := by dsimp [c]; field_simp; ring
      _ ≤ c*‖z‖ := mul_le_mul_of_nonneg_left hz hc

end TaskSpectral

open Finset MeasureTheory Filter AddCircle GoldbachPhaseKernel
open GoldbachSpectrumAsymptotic GoldbachGrhConclusion GoldbachSharpCircle
open scoped Classical

namespace TaskSpectral

private theorem slab_logs (b k i : ℕ) (hb : 2 ≤ b) (hi : i ∈ Ico 1 b) :
    let X := (i+1)*b^k
    (k:ℝ)*Real.log b ≤ Real.log (X:ℝ) ∧
      Real.log (X:ℝ) ≤ ((k:ℝ)+1)*Real.log b ∧
      1 + Real.log (2*(X:ℝ)) ≤ ((k:ℝ)+4)*(2+Real.log 2+Real.log b) ∧
      Real.sqrt (X:ℝ) ≤ (b:ℝ)*(Real.sqrt (b:ℝ))^k := by
  intro X
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hib : i+1 ≤ b := by have := (mem_Ico.mp hi).2; omega
  have hbr : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by linarith)
  have hlog : Real.log (X:ℝ) = Real.log ((i:ℝ)+1)+(k:ℝ)*Real.log b := by
    dsimp [X]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hiL := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by linarith only [(Nat.cast_nonneg i : 0 ≤ (i:ℝ))])
  have twoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hiB := Real.log_le_log (by positivity : 0 < (i:ℝ)+1) (by exact_mod_cast hib : (i:ℝ)+1 ≤ b)
  have hx : 0 < (X:ℝ) := by dsimp [X]; positivity
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [Real.log_mul (by norm_num) hx.ne',hlog]
    nlinarith only [hiB, hbr, twoPos, (Nat.cast_nonneg k : 0 ≤ (k:ℝ)),
      mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) twoPos.le]
  · have root (j : ℕ) : Real.sqrt ((b:ℝ)^j) = (Real.sqrt b)^j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    dsimp [X]
    push_cast
    rw [Real.sqrt_mul (by positivity),root]
    gcongr
    have hpos := Real.sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)
    have hib' : (i:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast hib
    nlinarith [sq_nonneg ((b:ℝ)-1),Real.sqrt_nonneg ((i:ℝ)+1)]

private theorem exp_budget (P A L t : ℝ) (d : ℕ) (hP : 1 ≤ P) (hA : 1 ≤ A)
    (hL : 1 ≤ L) (ht : t ≤ Real.exp L*A) (ht₀ : 0 ≤ t) :
    P*t^d ≤ Real.exp ((Real.log P+d*(1+Real.log A)+1)*L^2) := by
  have hp : 0 < P := by linarith
  have ha : 0 < A := by linarith
  have h₁ := Real.log_nonneg hP
  have h₂ := Real.log_nonneg hA
  have hsq : 1 ≤ L^2 := one_le_pow₀ hL
  have hLin : L ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht d) hp.le).trans
  have he : P*(Real.exp L*A)^d = Real.exp (Real.log P+(d:ℝ)*(L+Real.log A)) := by
    rw [Real.exp_add,Real.exp_log hp,Real.exp_nat_mul,Real.exp_add,Real.exp_log ha]
  rw [he]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hsq h₁,mul_le_mul_of_nonneg_left hLin (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hsq (mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) h₂),hsq]


/-- Keep the major-arc set from the normalization in GoldbachSharpCircle.primeArcEstimates_of_raw so it also controls the low-weight frequencies. -/
private theorem dyadicArcEstimates (hraw : RawArcEstimates) (b : ℕ) (hb : 2 ≤ b) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∀ i ∈ Ico 1 b,
      let L := logLength k
      let X := (i+1)*b^k
      ∃ (M : Set CircleOne) (H E : ℝ), MeasurableSet M ∧
        (∀ n : ℕ, Even n → X ≤ 2*n → n ≤ X →
          (X:ℝ)/16 ≤ (∫ x in M, raw X x^2 * (starRingEnd ℂ) (fourier (n:ℤ) x) ∂haarAddCircle).re) ∧
        1 ≤ H ∧ H ≤ Real.exp (C*L^2) ∧ 0 ≤ E ∧ E ≤ Real.exp (-(η*k)) ∧
        (∫ y in Mᶜ, ‖normalized X y‖^2 ∂haarAddCircle) ≤ min H (Real.exp (2*L)/2) ∧
        (∫ y in Mᶜ, ‖normalized X y‖^4 ∂haarAddCircle) ≤ (Real.sqrt (b:ℝ))^k*Real.exp (C*L^2) ∧
        RationalGridBound (Mᶜ.indicator (fun x => ‖normalized X x‖^2)) X H E := by
  obtain ⟨D,η,r,hD,hη,H⟩ := hraw
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 H
  let A := 2+Real.log 2+Real.log b
  let P := 1+16*Real.log 4+256*(b:ℝ)*D
  let C := Real.log P+(r+1:ℕ)*(1+Real.log A)+1
  let γ := η*Real.log (b:ℝ)/2
  have hbr : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hlog : 0 < Real.log (b:ℝ) := Real.log_pos (by linarith)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have twoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hP : 1 ≤ P := by dsimp [P]; linarith only [hlog4,show 0 ≤ 256*(b:ℝ)*D by positivity]
  have hC : 0 < C := by
    dsimp only [C]; positivity [Real.log_nonneg hP,Real.log_nonneg hA]
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨C,γ,hC,hγ,?_⟩
  have grow : Tendsto logLength atTop atTop := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(4:ℝ))))
  have kn : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 2, grow.eventually_ge_atTop 1,
      kn.eventually_ge_atTop (32*Real.log 4*Real.log b),kn.eventually_ge_atTop (Real.log (16*D)/γ)]
    with k hk hk₂ hL hkB hkE
  intro i hi
  let X := (i+1)*b^k
  let t := 1+Real.log (2*(X:ℝ))
  let H := P*t^(r+1)
  have hbb : 0 < b := by omega
  have hx : 0 < X := Nat.mul_pos (by omega) (pow_pos hbb k)
  have hxr : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hkr : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hXn : k ≤ X := by
    have hh : 2^k ≤ b^k := Nat.pow_le_pow_left hb _
    exact (k.lt_two_pow_self.le.trans hh).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨M,hM,hm,h4,hg⟩ := hX₀ X (hk.trans hXn)
  obtain ⟨hxl,hxu,htA,hsx⟩ := slab_logs b k i hb hi
  change (k:ℝ)*Real.log b ≤ Real.log (X:ℝ) at hxl
  change Real.log (X:ℝ) ≤ ((k:ℝ)+1)*Real.log b at hxu
  change t ≤ ((k:ℝ)+4)*A at htA
  change Real.sqrt (X:ℝ) ≤ (b:ℝ)*(Real.sqrt (b:ℝ))^k at hsx
  have ht : 1 ≤ t := by
    dsimp only [t]
    have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hx
    linarith only [Real.log_nonneg (show 1 ≤ 2*(X:ℝ) by linarith)]
  have htX : Real.log (X:ℝ) ≤ t := by
    dsimp only [t]; rw [Real.log_mul (by norm_num) hxr.ne']; linarith
  have hHe : H ≤ Real.exp (C*logLength k^2) := by
    apply exp_budget P A (logLength k) t (r+1) hP hA hL _ (by linarith)
    simpa only [logLength,Real.exp_log (show (0:ℝ)<k+4 by positivity)] using htA
  have htr : t^r ≤ t^(r+1) := pow_le_pow_right₀ ht (by omega)
  have ht1 : t ≤ t^(r+1) := by simpa using pow_le_pow_right₀ ht (show 1 ≤ r+1 by omega)
  have hF : 256*(b:ℝ)*D*t^r ≤ H := by
    have hp' : 256*(b:ℝ)*D ≤ P := by dsimp [P]; linarith
    exact mul_le_mul hp' htr (by positivity) (by linarith)
  have hG : 16*D*t^r ≤ H := by
    have hp' : 16*D ≤ 256*(b:ℝ)*D := by nlinarith only [mul_le_mul_of_nonneg_right hbr hD.le,hD.le]
    exact (mul_le_mul_of_nonneg_right hp' (pow_nonneg (by linarith) r)).trans hF
  refine ⟨M,H,16*(D*(X:ℝ)^(-η)),hM,hm,
    one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ ht),hHe,by positivity,?_,?_,?_,?_⟩
  · have hh := (div_le_iff₀ hγ).mp hkE
    rw [Real.rpow_def_of_pos hxr]
    have he : 16*(D*Real.exp (Real.log (X:ℝ)* -η)) =
        Real.exp (Real.log (16*D)+Real.log (X:ℝ)* -η) := by rw [Real.exp_add,Real.exp_log (by positivity)]; ring
    rw [he]
    apply Real.exp_le_exp.mpr
    dsimp only [γ] at hh ⊢
    nlinarith only [hh,mul_le_mul_of_nonneg_right hxl hη.le]
  · apply (total_on X hx Mᶜ).trans
    apply le_min
    · apply mul_le_mul (b := P) (d := t^(r+1)) _ (htX.trans ht1) (Real.log_nonneg (by exact_mod_cast hx))
        (by linarith)
      dsimp [P]; linarith only [show 0 ≤ 256*(b:ℝ)*D by positivity]
    · have eq : Real.exp (2*logLength k) = ((k:ℝ)+4)^2 := by
        rw [two_mul,Real.exp_add]; simp only [logLength,Real.exp_log (show (0:ℝ)<k+4 by positivity)]; ring
      rw [eq]
      nlinarith only [mul_le_mul_of_nonneg_left hxu (show 0 ≤ 16*Real.log 4 by positivity),
        mul_le_mul_of_nonneg_right hkB (show 0 ≤ (k:ℝ)+1 by positivity),hkr]
  · apply (fourth_on X hx Mᶜ _ h4).trans
    have h₁ := mul_le_mul_of_nonneg_right hsx (show 0 ≤ D*t^r by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (hF.trans hHe) (show 0 ≤ (Real.sqrt (b:ℝ))^k by positivity)
    change 256*(Real.sqrt (X:ℝ)*(D*t^r)) ≤ _
    nlinarith only [h₁,h₂]
  · have grid := grid_on X hx Mᶜ hM.compl _ _ hg
    intro q U hq hU hqu
    apply (grid q U hq hU hqu).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change 16*(D*t^r) ≤ H
    linarith only [hG]

private theorem slab_height {b k i s : ℕ} (hb : 2≤b) (hi : i∈Ico 1 b)
    (hs : 0<s) (A D : ℝ) (hA : 0<A) (hD : 2≤D)
    (hl : 16+A+b≤logLength k) (hsA : (s:ℝ)≤A*logLength k) :
    let L := logLength k
    let X := (i+1)*b^k
    let Y := s*X
    (Y:ℝ)≤Real.exp (D*L^2)*X ∧ Real.log ((16*Y:ℕ):ℝ)≤Real.exp (D*L^2) := by
  intro L X Y
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hb₀ : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hs₀ : (0:ℝ)<s := by exact_mod_cast hs
  have hi₀ : i+1≤b := by have := (mem_Ico.mp hi).2; omega
  have hi' : ((i:ℝ)+1) ≤ b := by exact_mod_cast hi₀
  have hL : 1≤L := by change 16+A+b≤L at hl; linarith
  have hLk : L≤k+4 := Real.log_le_self (by positivity)
  have heL : Real.exp L=k+4 := Real.exp_log (by positivity)
  have hslog := Real.log_le_self hs₀.le
  have hib := (Real.log_le_self (x:=(i:ℝ)+1) (by positivity)).trans hi'
  have hb' := Real.log_le_self hb₀.le
  have he₀ : 2*L ≤ D*L^2 := by
    have hh := mul_le_mul_of_nonneg_right hD (sq_nonneg L)
    nlinarith only [hh,mul_le_mul_of_nonneg_right hL (show 0≤L by linarith)]
  have hC : 16+A+b≤Real.exp L := hl.trans (by linarith only [Real.add_one_le_exp L])
  have hrange : (16+A+b)*(k+4) ≤ Real.exp (D*L^2) := by
    calc
      _ ≤ Real.exp L*(k+4) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = Real.exp (2*L) := by rw [← heL,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr he₀
  have hbound : (s:ℝ) ≤ A*(k+4) := hsA.trans (mul_le_mul_of_nonneg_left hLk hA.le)
  constructor
  · change ((s*X:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_trans _ hrange
    nlinarith only [hbound,mul_nonneg (show 0≤16+(b:ℝ) by positivity) (show 0≤(k:ℝ)+4 by positivity)]
  · dsimp [Y,X]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hs₀.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have h16 := Real.log_le_self (x:=(16:ℝ)) (by norm_num)
    apply le_trans _ hrange
    nlinarith only [h16,hslog,hbound,hib,mul_le_mul_of_nonneg_left hb' hk,hk,hb₀.le]


theorem dyadicSparse (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let X : ℕ := 2 * 2^k;
      (((Ioc (2^k) X).filter (fun n => Even n ∧
        (∑ j ∈ range (n+1), ArithmeticFunction.vonMangoldt j *
          ArithmeticFunction.vonMangoldt (n-j)) ≤ (X:ℝ)/32)).card : ℝ) ≤
          ε * Real.sqrt ((2:ℝ)^k) := by
  classical
  have hraw := rawArcEstimates_of_gridRows LFunction_ne_zero_of_half_lt_re
    (gridRows_of_grh LFunction_ne_zero_of_half_lt_re)
  obtain ⟨C,η,hC,hη,harc⟩ := dyadicArcEstimates hraw 2 (by decide)
  let a := min ε (1/2:ℝ)
  let D := max 2 (max C (-Real.log a))
  have ha : 0 < a := lt_min hε (by norm_num)
  have hD : 2 ≤ D := le_max_left _ _
  have hCD : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have haD : -Real.log a ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hroot : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let c := min η (Real.log (Real.sqrt 2)/2)
  have hc : 0 < c := lt_min hη (by have := Real.log_pos hroot; positivity)
  have hcη : c ≤ η := min_le_left _ _
  have hcb : c ≤ Real.log (Real.sqrt 2)/2 := min_le_right _ _
  have grow : Tendsto logLength atTop atTop := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(4:ℝ))))
  filter_upwards [harc, GoldbachSpectralSparsity.eventually_sparse D c (by linarith) hc,
    grow.eventually_ge_atTop 19] with k hk hexc hL
  intro X
  let L := logLength k
  have hL₁ : 1 ≤ L := by change 19 ≤ L at hL; linarith
  have hsq : 1 ≤ L^2 := one_le_pow₀ hL₁
  have hδ : Real.exp (-D * L^2) ≤ a := by
    rw [← Real.exp_log ha]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ D by linarith),haD]
  have hi : 1 ∈ Ico 1 (2:ℕ) := by decide
  obtain ⟨M,H,E,hM,hmajor,hH,hHD,hE₀,hE,hmass,hfourth,hgrid⟩ := hk 1 hi
  let W := (Ioc (2^k) X).filter (fun n => Even n ∧
    (∑ j ∈ range (n+1), ArithmeticFunction.vonMangoldt j *
      ArithmeticFunction.vonMangoldt (n-j)) ≤ (X:ℝ)/32)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hW (n : ℕ) (hn : n ∈ W) : Even n ∧ X ≤ 2*n ∧ n ≤ X ∧
      (∑ j ∈ range (n+1), ArithmeticFunction.vonMangoldt j *
        ArithmeticFunction.vonMangoldt (n-j)) ≤ (X:ℝ)/32 := by
    obtain ⟨hr,hen,hbad⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact ⟨hen,by dsimp only [X]; omega,hu,hbad⟩
  obtain ⟨h,hh,hdom,hlower⟩ := minorSpectrum X hX M hM W hW hmajor
  have hspectrum (n : ℕ) (hn : n ∈ W) :
      Real.exp (-D*L^2) ≤ ‖∫ y,h y * fourier (n:ℤ) y ∂haarAddCircle‖ :=
    hδ.trans ((min_le_right _ _).trans (hlower n hn))
  have hZ : Real.exp (2*c*k) ≤ (Real.sqrt 2)^k := by
    calc
      _ ≤ Real.exp ((k:ℝ)*Real.log (Real.sqrt 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hcb (Nat.cast_nonneg k)]
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (lt_trans zero_lt_one hroot)]
  have hheight := slab_height (b:=2) (k:=k) (i:=1) (s:=1) (by decide) hi (by decide)
    1 D (by norm_num) hD (by norm_num at hL ⊢; exact hL) (by simpa only [one_mul,Nat.cast_one] using hL₁)
  simp only [one_mul] at hheight
  obtain ⟨hYX,hlogY⟩ := hheight
  have hscale := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD (sq_nonneg L))
  have hE' : E ≤ Real.exp (-(c*k)) := hE.trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcη (Nat.cast_nonneg k))))
  have hw := hexc W X h (normalized X) Mᶜ X H E ((Real.sqrt 2)^k) hX
    (fun n hn => (hW n hn).2.2.1) hZ hlogY hYX
    (normalized_continuous X) hM.compl hh hdom hspectrum (by exact_mod_cast hX)
    hH (hHD.trans hscale) (hmass.trans (min_le_left _ _))
    (hfourth.trans (mul_le_mul_of_nonneg_left hscale (by positivity))) hE₀ hE' hgrid
  have hrootpow (j : ℕ) : Real.sqrt ((2:ℝ)^j) = (Real.sqrt 2)^j := by
    induction j with
    | zero => simp
    | succ k ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [hrootpow k,mul_comm ε]
  exact hw.le.trans (mul_le_mul_of_nonneg_left (hδ.trans (min_le_left _ _)) (by positivity))

end TaskSpectral

open Filter Finset

namespace TaskSpectral

private theorem threshold (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * Real.sqrt n * Real.log n ≤ (n:ℝ)/32 := by
  have H := (isLittleO_log_rpow_atTop (r:=(1:ℝ)/2) (by norm_num)).bound
    (show 0 < 1 / (32*A) by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually H] with n hn
  change ‖Real.log (n:ℝ)‖ ≤ 1 / (32*A) * ‖(n:ℝ)^((1:ℝ)/2)‖ at hn
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have h := (le_abs_self (Real.log (n:ℝ))).trans hn
  have h' : Real.log n ≤ Real.sqrt n / (32*A) := by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  have hh := (le_div_iff₀ (by positivity : 0 < 32*A)).mp h'
  have hm := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg n)
  nlinarith only [hm, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Two consecutive dyadic blocks cover each interval of the form (x, 2x]. -/
private theorem arbitraryWindow (weight : ℕ → ℝ)
    (hdyad : ∀ (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2 * 2^k
      (((Finset.Ioc (2^k) X).filter (fun n => Even n ∧ weight n ≤ (X:ℝ)/32)).card : ℝ)
        ≤ ε * Real.sqrt ((2:ℝ)^k))
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ x ≥ B,
      ({n : ℕ | n ∈ Finset.Ioc x (2*x) ∧ Even n ∧
        weight n ≤ A*Real.sqrt n*Real.log n}.ncard : ℝ) ≤ ε*Real.sqrt x := by
  classical
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hdyad (ε/4) (by positivity))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (threshold A hA)
  refine ⟨max (2^k₀) n₀, ?_⟩
  intro x hx
  let k := Nat.log 2 x
  have hpow : 2^k₀ ≤ x := (le_max_left _ _).trans hx
  have hpos : 0 < x := (pow_pos (by decide : 0 < (2:ℕ)) k₀).trans_le hpow
  have hk : k₀ ≤ k := Nat.le_log_of_pow_le (by decide) hpow
  have hlo : 2^k ≤ x := Nat.pow_log_le_self _ hpos.ne'
  have hhi : x < 2 * 2^k := by
    simpa [k, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  let F (j : ℕ) := (Finset.Ioc (2^j) (2*2^j)).filter
      (fun n => Even n ∧ weight n ≤ ((2 * 2^j : ℕ):ℝ)/32)
  let W := {n : ℕ | n ∈ Finset.Ioc x (2*x) ∧ Even n ∧ weight n ≤ A*Real.sqrt n*Real.log n}
  have hsub : W ⊆ ((F k ∪ F (k+1) : Finset ℕ) : Set ℕ) := by
    intro n hn
    obtain ⟨hi,he,hw⟩ := hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
    have hh := hw.trans (hn₀ n (((le_max_right _ _).trans hx).trans hl.le))
    change n ∈ F k ∪ F (k+1)
    rw [Finset.mem_union]
    by_cases h : n ≤ 2*2^k
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo.trans_lt hl,h⟩,
        he, hh.trans (by gcongr)⟩)
    · apply Or.inr
      have hnext : (2:ℕ)^(k+1) = 2*2^k := by rw [pow_succ, Nat.mul_comm]
      have hupper : n ≤ 2*2^(k+1) := by rw [hnext]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hupper⟩,he,hh.trans ?_⟩
      gcongr
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  have hu := hcard.trans (Finset.card_union_le ..)
  have hc : (W.ncard:ℝ) ≤ (F k).card + ((F (k+1)).card:ℝ) := by exact_mod_cast hu
  have h₁ := hk₀ k hk
  have h₂ := hk₀ (k+1) (by omega)
  change ((F k).card:ℝ) ≤ _ at h₁
  change ((F (k+1)).card:ℝ) ≤ _ at h₂
  have hlo' : (2:ℝ)^k ≤ (x:ℝ) := by exact_mod_cast hlo
  have hs₁ := Real.sqrt_le_sqrt hlo'
  have hroot : Real.sqrt ((2:ℝ)^(k+1)) ≤ 2*Real.sqrt (x:ℝ) := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
    calc
      _ ≤ Real.sqrt x * 2 := mul_le_mul hs₁ (by norm_num) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  change (W.ncard:ℝ) ≤ _
  nlinarith only [hc, h₁, h₂, mul_le_mul_of_nonneg_left hs₁ hε.le,
    mul_le_mul_of_nonneg_left hroot hε.le, mul_nonneg hε.le (Real.sqrt_nonneg x)]

end TaskSpectral

theorem Conjectures.Cuts.Taskf6bb4c8d18c7f51ba0484738 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6) := by
  intro A hA ε hε
  exact TaskSpectral.arbitraryWindow
    (fun n => ∑ j ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt j *
      ArithmeticFunction.vonMangoldt (n-j)) TaskSpectral.dyadicSparse A ε hA hε
