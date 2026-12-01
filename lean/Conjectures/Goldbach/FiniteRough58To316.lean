import Mathlib

open scoped BigOperators

section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace FiniteRoughMean
noncomputable section

def W : ArithmeticFunction ℝ := ⟨fun n => if n=0 then 0 else (2:ℝ)^cardFactors n,by simp⟩
def V : ArithmeticFunction ℝ := W * μ
def K : ArithmeticFunction ℝ := V * μ

theorem W_pos {n:ℕ} (h:n≠0) : W n=(2:ℝ)^n.primeFactorsList.length := by simp [W,h,cardFactors_apply]
theorem W_mult : W.IsMultiplicative := by
  constructor
  · simp [W]
  · intro a b _
    by_cases ha:a=0
    · simp [ha]
    by_cases hb:b=0
    · simp [hb]
    simp [W,ha,hb,cardFactors_mul ha hb,pow_add]

theorem V_mult : V.IsMultiplicative := W_mult.mul isMultiplicative_moebius.intCast
theorem K_mult : K.IsMultiplicative := V_mult.mul isMultiplicative_moebius.intCast
theorem V_zeta : V*ζ=W := by rw [V,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]
theorem K_zeta : K*ζ=V := by rw [K,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

private theorem local_diff (F:ArithmeticFunction ℝ) {p:ℕ} (hp:p.Prime) (j:ℕ) :
    F (p^(j+1)) = (F*ζ) (p^(j+1)) - (F*ζ) (p^j) := by
  simp only [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ _ (j+1)]
  abel
theorem W_pow {p:ℕ} (hp:p.Prime) (j:ℕ) : W (p^j)=(2:ℝ)^j := by
  rw [W_pos (pow_ne_zero _ hp.ne_zero),hp.primeFactorsList_pow,List.length_replicate]

theorem V_pow {p:ℕ} (hp:p.Prime) (j:ℕ) : V (p^(j+1))=(2:ℝ)^j := by
  rw [local_diff V hp,V_zeta,W_pow hp,W_pow hp,pow_succ];ring

theorem K_prime {p:ℕ} (hp:p.Prime) : K p=0 := by
  have h:=local_diff K hp 0
  simp only [zero_add,pow_one,pow_zero,K_zeta,V_mult.map_one] at h
  have h1:=V_pow hp 0
  simp at h1
  linarith only [h,h1]

theorem K_pow {p:ℕ} (hp:p.Prime) (j:ℕ) : K (p^(j+2))=(2:ℝ)^j := by
  rw [local_diff K hp,K_zeta,V_pow hp,V_pow hp,pow_succ];ring

theorem K_nonneg (n:ℕ) : 0 ≤ K n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [K_mult.map_one];norm_num
  | prime_pow p j hp hj =>
    cases j with
    | zero => simp [K_mult.map_one]
    | succ j => cases j with
      | zero => simp [K_prime hp]
      | succ j => rw [K_pow hp];positivity
  | coprime a b _ _ hab ia ib => rw [K_mult.map_mul_of_coprime hab];exact mul_nonneg ia ib

theorem expand (n:ℕ) : W n=∑ d∈n.divisors, K d*(n/d).divisors.card := by
  have he : W=K*(ζ*ζ) := by rw [←mul_assoc,K_zeta,V_zeta]
  rw [he,ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d j => K d * ((ζ:ArithmeticFunction ℝ)*ζ) j)]
  apply sum_congr rfl;intro d hd
  have hn : 0<n/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
    (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [coe_mul_zeta_apply]
  congr 1
  calc
    _ = ∑ _ ∈ (n/d).divisors,(1:ℝ) := by
      apply sum_congr rfl;intro j hj
      rw [natCoe_apply,zeta_apply_ne (Nat.pos_of_mem_divisors hj).ne'];norm_num
    _ = _ := by simp

end
end FiniteRoughMean

end

section
open Finset
namespace FiniteRoughMean
noncomputable section
open scoped Classical
def z (p:ℕ) : ℝ := 1/((p:ℝ)*((p:ℝ)-2))
def pp (p j:ℕ) : ℝ := K (p^j)/(p:ℝ)^j

private theorem geom (p:ℕ) (h:3≤p) (m:ℕ) :
    ∑ j∈range m, (2/(p:ℝ))^j ≤ (1-2/(p:ℝ))⁻¹ := by
  have hp:(0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have h2: 2/(p:ℝ)<1 := (div_lt_one hp).mpr (by exact_mod_cast (show 2<p by omega))
  let r:=2/(p:ℝ)
  have h := hasSum_geometric_of_lt_one (show 0≤r by dsimp [r];positivity) h2
  rw [←h.tsum_eq]
  exact h.summable.sum_le_tsum (range m) (fun i hi=>pow_nonneg (by positivity) _)

theorem local_sum (p m:ℕ) (hp:p.Prime) (h3:3≤p) :
    ∑ j∈range m,pp p j ≤ 1+z p := by
  have hpos:(0:ℝ)<p := by exact_mod_cast hp.pos
  have h2 : (2:ℝ)<p := by exact_mod_cast (show 2<p by omega)
  have hz:0≤z p := div_nonneg (by norm_num) (mul_nonneg hpos.le (by linarith))
  cases m with
  | zero => simp;linarith
  | succ m => cases m with
    | zero => simpa [pp,K_mult.map_one] using hz
    | succ m =>
      rw [sum_range_succ',sum_range_succ']
      have term (j:ℕ) : pp p (j+1+1)=(p:ℝ)⁻¹^2*(2/(p:ℝ))^j := by
        unfold pp;rw [K_pow hp,div_pow,pow_add];ring
      simp_rw [term,←mul_sum]
      have hm:=mul_le_mul_of_nonneg_left (geom p h3 m) (sq_nonneg (p:ℝ)⁻¹)
      have he : (p:ℝ)⁻¹^2*(1-2/(p:ℝ))⁻¹ = z p := by
        unfold z;field_simp [hpos.ne',(sub_pos.mpr h2).ne'] <;> ring
      rw [he] at hm
      simp [pp,K_prime hp,K_mult.map_one] at *
      linarith

theorem prod_cap (m:ℕ) : ∏ j∈range m,(1+z (j+3)) ≤ 2 := by
  have h (n:ℕ) : ∏ j∈range n,(1+z (j+3)) = 2*((n:ℝ)+1)/((n:ℝ)+2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [prod_range_succ,ih];unfold z;push_cast
      have hn:(0:ℝ)<(n:ℝ)+2 := by positivity
      have hn':(0:ℝ)<(n:ℝ)+3 := by positivity
      have hh:(0:ℝ)<(n:ℝ)+3-2 := by linarith
      field_simp [hn.ne',hn'.ne',hh.ne'];ring
  rw [h];apply (div_le_iff₀ (by positivity)).mpr;linarith

end
end FiniteRoughMean

end

section
open Finset
namespace FiniteRoughMean
noncomputable section
open scoped Classical

theorem kernel_mass (X:ℕ) : ∑ d∈(Icc 1 X).filter Odd,K d/(d:ℝ) ≤ 2 := by
  let S:=(Icc 1 X).filter Odd
  let W:=(range X).image (fun j:ℕ=>j+3)
  let P:=W.filter Nat.Prime
  let f (d:ℕ) : ↑P→ℕ := fun p=>d.factorization p.val
  let T:=Fintype.piFinset (fun _ : ↑P => range (X+1))
  let g (v:↑P→ℕ) := ∏ p:↑P,pp p.val (v p)
  have pins (p:↑P) : p.val.Prime ∧ 3≤p.val := by
    obtain ⟨h,hp⟩:=mem_filter.mp p.property
    obtain ⟨j,hj,e⟩:=mem_image.mp h
    exact ⟨hp,by omega⟩
  have facs {d:ℕ} (hd:d∈S) : d.primeFactors ⊆ P := by
    obtain ⟨hi,ho⟩:=mem_filter.mp hd
    intro p hp
    have prime:=Nat.prime_of_mem_primeFactors hp
    have pdvd:=Nat.dvd_of_mem_primeFactors hp
    have p2: p≠2 := by rintro rfl;exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr pdvd)
    have h3:3≤p := by have := prime.two_le;omega
    have hl:= (Nat.le_of_dvd (mem_Icc.mp hi).1 pdvd).trans (mem_Icc.mp hi).2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p-3,mem_range.mpr (by omega),by omega⟩,prime⟩
  have fin (d:ℕ) (hd:d∈S) : f d∈T := by
    apply Fintype.mem_piFinset.mpr
    intro p;apply mem_range.mpr
    have hh:(p:ℕ)*d.factorization p ≤ d := Nat.mul_factorization_le
    have hl:=Nat.le_mul_of_pos_left (d.factorization p) (pins p).1.pos
    have hdx: d≤X := (mem_Icc.mp (mem_filter.mp hd).1).2
    dsimp [f];omega
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro d hd e he ee
    apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1) (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp he).1).1)
    intro p
    by_cases h:p∈P
    · exact congrFun ee ⟨p,h⟩
    · rw [Finsupp.notMem_support_iff.mp (fun m=>h (facs hd m)),Finsupp.notMem_support_iff.mp (fun m=>h (facs he m))]
  have term (d:ℕ) (hd:d∈S) : K d/(d:ℝ)=g (f d) := by
    have hd0:=Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
    have k: K d=∏ p∈d.primeFactors,K (p^d.factorization p) := K_mult.multiplicative_factorization K hd0
    have den: (d:ℝ)=∏ p∈d.primeFactors,(p:ℝ)^d.factorization p := by
      exact_mod_cast (Nat.prod_factorization_pow_eq_self hd0).symm
    calc
      _ = ∏ p∈d.primeFactors,pp p (d.factorization p) := by
        unfold pp
        rw [prod_div_distrib,←k,←den]
      _ = ∏ p∈P,pp p (d.factorization p) := by
        apply prod_subset (facs hd)
        intro p hp hn
        have hzero : d.factorization p=0 := Finsupp.notMem_support_iff.mp hn
        simp [hzero,pp,K_mult.map_one]
      _ = _ := (prod_attach P (fun p=>pp p (d.factorization p))).symm
  have pp_nonneg (p j:ℕ) : 0≤pp p j := div_nonneg (K_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have big (p:ℕ) (hp:p∈W) : 1 ≤ 1+z p := by
    obtain ⟨j,_,rfl⟩:=mem_image.mp hp
    unfold z;push_cast
    have hh:(0:ℝ)<j+3-2:=by linarith [Nat.cast_nonneg j (α:=ℝ)]
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (mul_nonneg (by positivity) hh.le))
  calc
    _ = ∑ d∈S,g (f d) := sum_congr rfl term
    _ = ∑ v∈S.image f,g v := (sum_image inj).symm
    _ ≤ ∑ v∈T,g v := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro v hv;obtain ⟨d,hd,rfl⟩:=mem_image.mp hv;exact fin d hd
      · intro v _ _;exact prod_nonneg fun p _=>pp_nonneg .. 
    _ = ∏ p:↑P,∑ j∈range (X+1),pp p.val j := (prod_univ_sum _ _).symm
    _ ≤ ∏ p:↑P,(1+z p.val) := prod_le_prod₀ (fun p _=>sum_nonneg (fun i _=>pp_nonneg ..))
        (fun p _=>local_sum _ _ (pins p).1 (pins p).2)
    _ = ∏ p∈P,(1+z p) := prod_attach P (fun p:ℕ=>1+z p)
    _ ≤ ∏ p∈W,(1+z p) := by
      dsimp only [P];rw [prod_filter]
      apply prod_le_prod₀
      · intro p hp;split <;> first | exact zero_le_one.trans (big p hp) | norm_num
      · intro p hp;split <;> first | exact le_rfl | exact big p hp
    _ = ∏ j∈range X,(1+z (j+3)) := by
      dsimp only [W];rw [prod_image];intro j _ k _ h;exact Nat.add_right_cancel h
    _ ≤ _ := prod_cap X

end
end FiniteRoughMean

end

section
open Finset ArithmeticFunction
namespace FiniteRoughMean
noncomputable section
-- Finite hyperbola reindexing, adapted from AnalyticNumberTheory.AnalyticTools.Summation.DivisorSums.
theorem sum_Icc_divisors_mul {R : Type*} [AddCommMonoid R] (N M : ℕ) (g : ℕ → ℕ → R) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors with d ≤ M, g d (n / d) =
      ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (N / d), g d m := by
  rw [Finset.sum_sigma' (Finset.Icc 1 N) (fun n => n.divisors.filter (· ≤ M))
    (fun n d => g d (n / d)),
    Finset.sum_sigma' (Finset.Icc 1 M) (fun d => Finset.Icc 1 (N / d)) (fun d m => g d m)]
  refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp
    have hn_pos : 0 < n := hp.1.1
    have hd_dvd : d ∣ n := hp.2.1.1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
    have hd_le_n : d ≤ n := Nat.le_of_dvd hn_pos hd_dvd
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hp.2.2⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le_n hd_pos, Nat.div_le_div_right hp.1.2⟩⟩
  · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    have hq : n₁ / d₁ = n₂ / d₂ := congrArg Sigma.snd heq
    have hn : n₁ = n₂ := by
      calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1.1).symm
        _ = d₂ * (n₂ / d₂) := by rw [hq, hd]
        _ = n₂ := Nat.mul_div_cancel' hp₂.2.1.1
    cases hn; cases hd; rfl
  · intro ⟨d, m⟩ hdm
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hdm
    have hd_pos : 0 < d := hdm.1.1
    have hm_pos : 0 < m := hdm.2.1
    have hdm_le : d * m ≤ N := (Nat.mul_le_mul_left d hdm.2.2).trans (Nat.mul_div_le N d)
    refine ⟨⟨d * m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm_pos, hdm_le⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d m, (Nat.mul_pos hd_pos hm_pos).ne'⟩,
        hdm.1.2⟩⟩, ?_⟩
    dsimp only
    rw [Nat.mul_div_cancel_left m hd_pos]
  · intro _ _
    rfl

theorem sum_divisors (X:ℕ) (f:ℕ→ℕ→ℝ) :
    ∑ n∈Icc 1 X,∑ d∈n.divisors,f d (n/d) = ∑ d∈Icc 1 X,∑ j∈Icc 1 (X/d),f d j := by
  refine Eq.trans ?_ (sum_Icc_divisors_mul X X f)
  apply sum_congr rfl; intro n hn
  have h : n.divisors.filter (·≤X)=n.divisors := by
    apply filter_eq_self.mpr
    intro d hd
    exact (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2
  rw [h]

private theorem tau_prefix (Y:ℕ) : ∑ j∈Icc 1 Y,(j.divisors.card:ℝ) ≤ (Y:ℝ)*(1+Real.log Y) := by
  have h:=sum_divisors Y (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [h]
  calc
    _ ≤ ∑ j∈Icc 1 Y,(Y:ℝ)/j := sum_le_sum (fun j _=>Nat.cast_div_le)
    _ = (Y:ℝ)*(harmonic Y:ℝ) := by
      simp [harmonic_eq_sum_Icc,mul_sum,div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Y) (Nat.cast_nonneg Y)

theorem odd_weight_sum (X:ℕ) (hX:1≤X) :
    ∑ m ∈ (Icc 1 X).filter Odd, (2:ℝ)^m.primeFactorsList.length ≤ 2*(X:ℝ)*(1+Real.log X) := by
  let ko (d:ℕ) : ℝ := if Odd d then K d else 0
  have hko (d:ℕ) : 0≤ko d := by dsimp [ko];split <;> first | exact K_nonneg _ | norm_num
  let f (d j:ℕ) := ko d * j.divisors.card
  have pos (d j:ℕ) : 0≤f d j := mul_nonneg (hko _) (Nat.cast_nonneg _)
  have ident (n:ℕ) (hn:n∈(Icc 1 X).filter Odd) :
      (2:ℝ)^n.primeFactorsList.length = ∑ d∈n.divisors,f d (n/d) := by
    obtain ⟨hi,ho⟩:=mem_filter.mp hn
    rw [←W_pos (Nat.ne_of_gt (mem_Icc.mp hi).1),expand]
    apply sum_congr rfl;intro d hd
    dsimp only [f,ko];rw [if_pos (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd))]
  have hy : 0≤1+Real.log (X:ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hX : (1:ℝ)≤X)]
  have bound (d:ℕ) (hd:d∈Icc 1 X) :
      ∑ j∈Icc 1 (X/d),f d j ≤ ((X:ℝ)*(1+Real.log X))*(ko d/d) := by
    have h1:1≤X/d := Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1
    have h2:X/d≤X := Nat.div_le_self .. 
    have hg : 1+Real.log ((X/d:ℕ):ℝ) ≤1+Real.log X := by
      exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr h2))
    dsimp only [f];rw [←mul_sum]
    calc
      _ ≤ ko d*(((X:ℝ)/d)*(1+Real.log X)) := by
        apply mul_le_mul_of_nonneg_left _ (hko d)
        apply (tau_prefix _).trans
        exact mul_le_mul Nat.cast_div_le hg (by linarith [Real.log_nonneg (by exact_mod_cast h1 : (1:ℝ)≤(X/d:ℕ))]) (by positivity)
      _ = _ := by ring
  have mass : ∑ d∈Icc 1 X,ko d/d ≤ 2 := by
    simpa only [ko,Finset.sum_filter,ite_div,zero_div] using kernel_mass X
  calc
    _ = ∑ n∈(Icc 1 X).filter Odd,∑ d∈n.divisors,f d (n/d) := sum_congr rfl ident
    _ ≤ ∑ n∈Icc 1 X,∑ d∈n.divisors,f d (n/d) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _=>sum_nonneg fun d _=>pos ..)
    _ = _ := sum_divisors X f
    _ ≤ ∑ d∈Icc 1 X,((X:ℝ)*(1+Real.log X))*(ko d/d) := sum_le_sum bound
    _ = ((X:ℝ)*(1+Real.log X))*∑ d∈Icc 1 X,ko d/d := (mul_sum ..).symm
    _ ≤ ((X:ℝ)*(1+Real.log X))*2 := mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg X) hy)
    _ = _ := by ring
end
end FiniteRoughMean

end

section

namespace RoughBudget

theorem log_bound {n : ℕ} (hn : 0 < n) (hu : n ≤ 10^1303) : Real.log (n:ℝ) ≤ 4000 := by
  have h10 : Real.log 10 ≤ 3 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ Real.exp 1 from by linarith [Real.exp_one_gt_d9]) 3
    rw [←Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have u : (n:ℝ) ≤ (10:ℝ)^1303 := by exact_mod_cast hu
  have h := Real.log_le_log (by positivity) u
  rw [Real.log_pow] at h
  norm_num at h
  linarith

theorem prime_budget {n : ℕ} (hn : 100000 ≤ n) (hu : n ≤ 10^1303) :
    2 * (n:ℝ) * (1+Real.log n) / (2:ℝ)^59 < ((n-2).primeCounting:ℝ)-1 := by
  let m := n-2
  have h4 : 4 ≤ m := by dsimp [m]; omega
  have hm : (m:ℝ)+2 = (n:ℝ) := by exact_mod_cast (show m+2=n by dsimp [m]; omega)
  have hml : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hn' : (100000:ℝ) ≤ n := by exact_mod_cast hn
  have hln := log_bound (show 0 < n by omega) hu
  have hlm : Real.log (m:ℝ) ≤ 4000 :=
    (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (show (m:ℝ) ≤ (n:ℝ) by linarith)).trans hln
  have hpi := (div_le_iff₀ hml).mp (Chebyshev.pi_ge_of_four_le h4)
  have h2 : (m:ℝ)*(1/2:ℝ) ≤ (m:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have plenty : (n:ℝ)/16000 < (m.primeCounting:ℝ)-1 := by
    by_contra! h
    have hcost : (m.primeCounting:ℝ)*Real.log (m:ℝ) ≤ ((n:ℝ)/16000+1)*4000 :=
      mul_le_mul (by linarith) hlm hml.le (by positivity)
    linarith
  apply lt_trans _ plenty
  have hh : 2*(n:ℝ)*(1+Real.log n) ≤ 2*n*4001 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  norm_num
  linarith

private theorem pow_le_prod (l : List ℕ) (h : ∀ d∈l, 2≤d) : 2^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    rw [Nat.mul_comm (2^l.length)]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun d hd => h d (by simp [hd])))

theorem small {n : ℕ} (hn : 4≤n) (hu : n<100000) :
    ∃ p : ℕ, p.Prime ∧ 2≤n-p ∧ (n-p).primeFactorsList.length ≤ 58 := by
  refine ⟨2,Nat.prime_two,by omega,?_⟩
  have h := pow_le_prod (n-2).primeFactorsList (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)
  rw [Nat.prod_primeFactorsList (by omega)] at h
  by_contra! bad
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show 59 ≤ (n-2).primeFactorsList.length by omega)
  norm_num at hl
  omega

end RoughBudget
end

section
open scoped BigOperators

namespace RoughTransfer

set_option maxRecDepth 12000 in
theorem from_odd_weight (n : ℕ) (hn : 4≤n) (he : Even n) (hu : n≤10^1303)
    (mean : (∑ m ∈ (Finset.Icc 1 n).filter Odd, (2:ℝ)^m.primeFactorsList.length) ≤
      2*(n:ℝ)*(1+Real.log n)) :
    ∃ p : ℕ, p.Prime ∧ 2≤n-p ∧ (n-p).primeFactorsList.length≤58 := by
  classical
  by_cases lo : n<100000
  · exact RoughBudget.small hn lo
  have large : 100000≤n := by omega
  have budget := RoughBudget.prime_budget (n:=n) large hu
  let P:=((n-2).primesLE).erase 2
  let S:=(Finset.Icc 1 n).filter Odd
  let wt:=fun m : ℕ=>(2:ℝ)^m.primeFactorsList.length
  have two : 2∈(n-2).primesLE := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have c : ((P.card:ℕ):ℝ)=((n-2).primeCounting:ℝ)-1 := by
    have e : P.card+1=(n-2).primeCounting := (Finset.card_erase_add_one two).trans (Nat.primesLE_card_eq_primeCounting _)
    have er : (P.card:ℝ)+1=((n-2).primeCounting:ℝ) := by exact_mod_cast e
    linarith
  have data (p : ℕ) (hp : p∈P) : p.Prime ∧ 2≤n-p ∧ p≤n ∧ Odd p := by
    obtain ⟨ne,hm⟩:=Finset.mem_erase.mp hp
    obtain ⟨up,pr⟩:=Nat.mem_primesLE.mp hm
    exact ⟨pr,by omega,by omega,pr.odd_of_ne_two ne⟩
  have within : P.image (fun p=>n-p) ⊆ S := by
    intro m hm
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hm
    obtain ⟨_,lo,up,odd⟩:=data p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩,?_⟩
    obtain ⟨a,ha⟩:=he
    obtain ⟨b,hb⟩:=odd
    exact ⟨a-(b+1),by omega⟩
  have inj : Set.InjOn (fun p=>n-p) (P:Set ℕ) := by
    intro p hp q hq eq
    change n-p=n-q at eq
    have p' := (data p hp).2.2.1
    have q' := (data q hq).2.2.1
    omega
  by_contra missing
  have first (p : ℕ) (hp:p∈P) : 59≤(n-p).primeFactorsList.length := by
    by_contra! bad
    exact missing ⟨p,(data p hp).1,(data p hp).2.1,by omega⟩
  have bound : (P.card:ℝ)*(2:ℝ)^59 ≤ 2*n*(1+Real.log n) := by
    calc _ = ∑ _p∈P, (2:ℝ)^59 := by simp
         _ ≤ ∑ p∈P,wt (n-p) := Finset.sum_le_sum (fun p h=>pow_le_pow_right₀ (by norm_num) (first p h))
         _ = ∑ m∈P.image (fun p=>n-p),wt m := (Finset.sum_image inj).symm
         _ ≤ ∑ m∈S,wt m := Finset.sum_le_sum_of_subset_of_nonneg within (fun _ _ _=>by dsimp [wt];positivity)
         _ ≤ _ := mean
  rw [←c] at budget
  exact (not_lt_of_ge bound) ((div_lt_iff₀ (by positivity)).mp budget)

end RoughTransfer


end

theorem Conjectures.Goldbach.FiniteRough58To316 : (∀ n : ℕ, 4 ≤ n → Even n → n ≤ 10 ^ 316 → ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 58) := by
  intro n hn he hu
  have hi : n≤10^1303 := hu.trans (Nat.pow_le_pow_right (by decide : 0<10) (by decide : 316≤1303))
  exact RoughTransfer.from_odd_weight n hn he hi (FiniteRoughMean.odd_weight_sum n (by omega))
