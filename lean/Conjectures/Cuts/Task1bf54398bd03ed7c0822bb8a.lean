import Mathlib
import Main
import Conjectures.Cuts.Taskd62a771143b1a1050296f08b
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi

namespace ModSixteenLowEngine
open Complex Filter Topology

noncomputable def D (s:ℂ) (n:ℕ):ℂ:=(n:ℂ)^(-s)
noncomputable def D2 (s:ℂ) (n:ℕ):ℂ:=D s n-2*D s (n+1)+D s (n+2)
theorem norm_rpow_ofReal {y:ℝ} (hy:0<y) (r:ℂ):‖(y:ℂ)^r‖=y^r.re := Complex.norm_cpow_eq_rpow_re_of_pos hy r
theorem norm_D {n:ℕ} (hn:1≤n) (s:ℂ):‖D s n‖=(n:ℝ)^(-s.re):=by
 have h:(n:ℂ)=((n:ℝ):ℂ):=by push_cast;rfl
 rw[D,h,norm_rpow_ofReal (by exact_mod_cast hn)]
 simp
theorem diff1 {s:ℂ} (hs:0<s.re) {x:ℝ} (hx:1≤x) : ‖((x+1:ℝ):ℂ)^(-s-1)-(x:ℂ)^(-s-1)‖≤‖s+1‖*x^(-s.re-2):=by
 have hr:(-s-1:ℂ)≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 have key:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=fun y:ℝ=>(y:ℂ)^(-s-1)) (f':=fun y:ℝ=>(-s-1)*(y:ℂ)^(-s-1-1)) (a:=x) (b:=x+1) (C:=‖s+1‖*x^(-s.re-2)) (fun y hy=>(hasDerivAt_ofReal_cpow_const (by linarith[hy.1]) hr).hasDerivWithinAt) (fun y hy=>by
   have hy0:0<y:=by linarith[hy.1]
   rw[norm_mul,norm_rpow_ofReal hy0,show ‖-s-1‖=‖s+1‖ by rw[← norm_neg];ring_nf]
   gcongr
   ·simp only[sub_re,neg_re,one_re]
    exact (Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by linarith)).trans (le_of_eq (by ring_nf)))
  (x+1) ⟨by linarith,le_rfl⟩
 simpa using key
theorem D2_bound {s:ℂ} (hs:0<s.re) {m:ℕ} (hm:1 ≤ m) : ‖D2 s m‖≤‖s‖*‖s+1‖*(m:ℝ)^(-s.re-2):=by
 have hs0:s≠0:=by intro h;simp[h] at hs
 have hns:(-s:ℂ)≠0:=neg_ne_zero.mpr hs0;have hm1:(1:ℝ) ≤ m:=by exact_mod_cast hm
 let g:ℝ→ℂ:=fun y=>(y:ℂ)^(-s)-((y+1:ℝ):ℂ)^(-s)
 let g':ℝ→ℂ:=fun y=>(-s)*(y:ℂ)^(-s-1)-(-s)*((y+1:ℝ):ℂ)^(-s-1)
 have key:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=g) (f':=g') (a:=(m:ℝ)) (b:=(m:ℝ)+1) (C:=‖s‖*‖s+1‖*(m:ℝ)^(-s.re-2)) (fun y hy=>by
   have hy0:0<y:=by linarith[hy.1]
   have h1:=hasDerivAt_ofReal_cpow_const hy0.ne' hns;have h2:=(hasDerivAt_ofReal_cpow_const (x:=y+1) (by linarith) hns).comp_add_const y 1
   exact (h1.sub h2).hasDerivWithinAt)
  (fun y hy=>by
   have hy1:1≤y:=hm1.trans hy.1;have hd:=diff1 hs hy1;have he:g' y=s*(((y+1:ℝ):ℂ)^(-s-1)-(y:ℂ)^(-s-1)):=by
    simp only[g'];ring
   rw[he,norm_mul,mul_assoc];gcongr;refine hd.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _));refine Real.rpow_le_rpow_of_nonpos ?_ hy.1 ?_<;>linarith)
  ((m:ℝ)+1) ⟨by linarith,le_rfl⟩
 have e1:D2 s m=-(g ((m:ℝ)+1)-g (m:ℝ)):=by
  simp only[g,D2,D];push_cast;ring_nf
 rw[e1,norm_neg];simpa using key
theorem D_one (s:ℂ):D s 1=1:=by simp[D]
theorem D_diff {m:ℕ} (hm:m≠0):Differentiable ℂ (fun s=>D s m):=fun _ =>
 (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hm))
theorem D2_diff {m:ℕ} (hm:m≠0):Differentiable ℂ (fun s=>D2 s m) := ((D_diff hm).sub ((D_diff (by omega)).const_mul 2)).add (D_diff (by omega))
theorem D_tendsto {s:ℂ} (hs:0<s.re) (P c:ℕ) (hP:1≤P) : Tendsto (fun L:ℕ=>D s (P*L+c+1)) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have hK:Tendsto (fun L:ℕ=>((P*L+c+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun L=>show L≤P*L+c+1 by nlinarith) tendsto_id)
 refine ((tendsto_rpow_neg_atTop hs).comp hK).congr (fun L=>?_)
 simp only[Function.comp];rw[norm_D (by omega)]
section Rep
variable {a B : ℕ → ℂ} {μ : ℂ} {P : ℕ}

theorem fin_id (ha1:a 1=B 1+μ) (ha:∀ n,a (n+2)=B (n+2)-2*B (n+1)+B n) (hB0:B 0=0) (s:ℂ) (M:ℕ) : μ+∑ n∈Finset.range (M+1),B (n+1)*D2 s (n+1) = ∑ n∈Finset.range (M+1),a (n+1)*D s (n+1) + (B M-2*B (M+1))*D s (M+2)+B (M+1)*D s (M+3):=by
 induction M with
 | zero=>simp only[D2,zero_add,Finset.sum_range_one,ha1,hB0,D_one];ring
 | succ M ih =>
  rw[Finset.sum_range_succ,Finset.sum_range_succ (fun n=>a (n+1)*D s (n+1)), ← add_assoc,ih]
  simp only[D2,show M+1+1=M+2 by ring,show M+1+2=M+3 by ring, show M+1+3=M+4 by ring]
  linear_combination (-D s (M+2))*ha M
theorem sum_blocks (f:ℕ→ℂ) (P L:ℕ) : ∑ k∈Finset.range L,∑ j∈Finset.range P,f (P*k+j) = ∑ n∈Finset.range (P*L),f n:=by
 induction L with
 | zero=>simp
 | succ L ih=>rw[Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add]
variable (a B μ P)

noncomputable def R (s:ℂ) (k:ℕ):ℂ := ∑ j∈Finset.range P,B (P*k+j+1)*D2 s (P*k+j+1)
noncomputable def head (s:ℂ) (K:ℕ):ℂ := ∑ n∈Finset.range (P*K),a (n+1)*D s (n+1)+B (P-1)*D s (P*K+1)
noncomputable def βs:ℝ:=∑ j∈Finset.range P,‖B (j+1)‖
variable {a B μ P}

theorem B_per (hBper:∀ n,B (n+P)=B n) (n k:ℕ):B (P*k+n)=B n:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[Nat.mul_succ,show P*k+P+n=(P*k+n)+P by ring,hBper,ih]
theorem head_eq (ha1:a 1=B 1+μ) (ha:∀ n,a (n+2)=B (n+2)-2*B (n+1)+B n) (hB0:B 0=0) (hBper:∀ n,B (n+P)=B n) (hP:1≤P) (s:ℂ) {K:ℕ} (hK:1≤K) : μ+∑ k∈Finset.range K,R B P s k=head a B P s K:=by
 have hs:=sum_blocks (fun n=>B (n+1)*D2 s (n+1)) P K
 simp only[R];rw[hs];obtain ⟨M,hM⟩:∃ M,P*K=M+1:=⟨P*K-1,by have:=Nat.mul_le_mul hP hK;omega⟩
 rw[hM,fin_id ha1 ha hB0,head,hM];have h1:B (M+1)=0:=by rw[← hM,← add_zero (P*K),B_per hBper,hB0]
 have h2:B M=B (P-1):=by
  have:M=P*(K-1)+(P-1):=by
   obtain ⟨K',rfl⟩:∃ K',K=K'+1:=⟨K-1,by omega⟩
   simp only[Nat.add_sub_cancel];rw[Nat.mul_succ] at hM;omega
  rw[this,B_per hBper]
 rw[h1,h2];ring
theorem R_bound (hBper:∀ n,B (n+P)=B n) {s:ℂ} (hs:0<s.re) (k:ℕ) : ‖R B P s k‖≤βs B P*(‖s‖*‖s+1‖*((P*k+1:ℕ):ℝ)^(-s.re-2)):=by
 rw[βs,Finset.sum_mul];refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_)
 rw[norm_mul,show P*k+j+1=P*k+(j+1) by ring,B_per hBper]
 refine mul_le_mul_of_nonneg_left ((D2_bound hs (by omega)).trans ?_) (norm_nonneg _)
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega)) (by linarith)
theorem rpow_le_inv_sq {m:ℝ} (hm:1 ≤ m) {σ:ℝ} (hσ:0≤σ):m^(-σ-2)≤1/m^2:=by
 calc m^(-σ-2) ≤ m^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  _=1/m^2:=by rw[Real.rpow_neg (by linarith),Real.rpow_two,one_div]
theorem summable_inv_sq:Summable (fun k:ℕ=>1/((k:ℝ)+1)^2):=by
 have h:=(summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two);simpa using h
theorem R_le_sq (hBper:∀ n,B (n+P)=B n) (hP:1≤P) {s:ℂ} (hs:0<s.re) (k:ℕ) : ‖R B P s k‖≤βs B P*(‖s‖*‖s+1‖)*(1/((k:ℝ)+1)^2):=by
 refine (R_bound hBper hs k).trans ?_;have hm:(1:ℝ)≤((P*k+1:ℕ):ℝ):=by exact_mod_cast (by omega)
 have h2:((P*k+1:ℕ):ℝ)^(-s.re-2)≤1/((k:ℝ)+1)^2:=by
  refine (rpow_le_inv_sq hm hs.le).trans ?_;gcongr;have:(k:ℝ)≤P*k:=by
   have hP':(1:ℝ)≤P:=by exact_mod_cast hP
   nlinarith[(Nat.cast_nonneg k:(0:ℝ)≤k)]
  push_cast;linarith
 have hb:0≤βs B P:=Finset.sum_nonneg fun _ _=>norm_nonneg _
 calc βs B P*(‖s‖*‖s+1‖*((P*k+1:ℕ):ℝ)^(-s.re-2)) = βs B P*(‖s‖*‖s+1‖)*((P*k+1:ℕ):ℝ)^(-s.re-2):=by ring
  _≤_:=by gcongr
theorem summable_R (hBper:∀ n,B (n+P)=B n) (hP:1≤P) {s:ℂ} (hs:0<s.re) : Summable (fun k=>R B P s k) := Summable.of_norm_bounded ((summable_inv_sq).mul_left (βs B P*(‖s‖*‖s+1‖))) (R_le_sq hBper hP hs)
theorem rep_gt_one (ha1:a 1=B 1+μ) (ha:∀ n,a (n+2)=B (n+2)-2*B (n+1)+B n) (hB0:B 0=0) (hBper:∀ n,B (n+P)=B n) (hP:1≤P) {s:ℂ} (hs:1<s.re) (hsum:LSeriesSummable a s):LSeries a s=μ+∑' k,R B P s k:=by
 have hs0:0<s.re:=by linarith
 have ht:=hsum.LSeriesHasSum.tendsto_sum_nat;have hK:Tendsto (fun L:ℕ=>P*(L+1)+1) atTop atTop := tendsto_atTop_mono (fun L=>show L≤P*(L+1)+1 by nlinarith) tendsto_id
 have ht2:=ht.comp hK;have hid:∀ L:ℕ,∑ n∈Finset.range (P*(L+1)+1),LSeries.term a s n = μ+∑ k∈Finset.range (L+1),R B P s k-B (P-1)*D s (P*(L+1)+1):=by
  intro L;rw[head_eq ha1 ha hB0 hBper hP s (by omega),head,Finset.sum_range_succ', LSeries.term_zero,add_zero]
  have:∀ n∈Finset.range (P*(L+1)),LSeries.term a s (n+1)=a (n+1)*D s (n+1):=by
   intro n _;rw[LSeries.term_of_ne_zero (by omega),D,Complex.cpow_neg,div_eq_mul_inv]
  rw[Finset.sum_congr rfl this];ring
 have hlim:Tendsto (fun L:ℕ=>μ+∑ k∈Finset.range (L+1),R B P s k - B (P-1)*D s (P*(L+1)+1)) atTop (𝓝 (μ+∑' k,R B P s k-B (P-1)*0)):=by
  refine (tendsto_const_nhds.add ?_).sub (tendsto_const_nhds.mul ?_)
  ·exact ((summable_R hBper hP hs0).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  ·exact (D_tendsto hs0 P P hP).congr (fun L=>by rw[Nat.mul_succ])
 rw[mul_zero,sub_zero] at hlim;exact tendsto_nhds_unique ht2 (hlim.congr (fun L=>(hid L).symm))
theorem rep {F:ℂ→ℂ} {V:Set ℂ} {Rad:ℝ} (hVo:IsOpen V) (hVc:IsPreconnected V) (hV:∀ s∈V,0<s.re∧‖s‖<Rad) (hF:DifferentiableOn ℂ F V) {z₀:ℂ} (hz₀:z₀∈V) (hFL:∀ᶠ s in 𝓝 z₀,F s=LSeries a s∧1<s.re∧LSeriesSummable a s) (ha1:a 1=B 1+μ) (ha:∀ n,a (n+2)=B (n+2)-2*B (n+1)+B n) (hB0:B 0=0) (hBper:∀ n,B (n+P)=B n) (hP:1≤P) : ∀ s∈V,F s=μ+∑' k,R B P s k:=by
 have hRd:∀ k,Differentiable ℂ (fun s=>R B P s k):=fun k=>by
  unfold R;exact Differentiable.fun_sum fun j _=>(D2_diff (by omega)).const_mul _
 have hT:DifferentiableOn ℂ (fun s=>∑' k,R B P s k) V:=by
  refine Complex.differentiableOn_tsum_of_summable_norm ((summable_inv_sq).mul_left (βs B P*(Rad*(Rad+1)))) (fun k=>(hRd k).differentiableOn) hVo (fun k w hw=>(R_le_sq hBper hP (hV w hw).1 k).trans ?_)
  have hw1:‖w+1‖≤Rad+1:=(norm_add_le _ _).trans (by simp;linarith[(hV w hw).2])
  have hb:0≤βs B P:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have hww:‖w‖*‖w+1‖≤Rad*(Rad+1) := mul_le_mul (hV w hw).2.le hw1 (norm_nonneg _) (by linarith[norm_nonneg w,(hV w hw).2])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hww hb) (by positivity)
 have hG:DifferentiableOn ℂ (fun s=>μ+∑' k,R B P s k) V := (differentiableOn_const μ).add hT
 refine (hF.analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hVo) hVc hz₀ ?_;filter_upwards [hFL] with w hw;rw[hw.1];exact rep_gt_one ha1 ha hB0 hBper hP hw.2.1 hw.2.2
theorem split_tail (hBper:∀ n,B (n+P)=B n) (hP:1≤P) (ha1:a 1=B 1+μ) (ha:∀ n,a (n+2)=B (n+2)-2*B (n+1)+B n) (hB0:B 0=0) {s:ℂ} (hs:0<s.re) {K:ℕ} (hK:1≤K) : μ+∑' k,R B P s k=head a B P s K+∑' k,R B P s (k+K):=by
 rw[← (summable_R hBper hP hs).sum_add_tsum_nat_add K,← add_assoc, head_eq ha1 ha hB0 hBper hP s hK]
theorem tel_eq (P u:ℝ) (hP:0<P) (hu:0<u) (n:ℕ) : ∑ k∈Finset.range n,1/((u+P*k)*(u+P*(k+1)))=1/P*(1/u-1/(u+P*n)):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw[Finset.sum_range_succ,ih];have h1:0<u+P*n:=by positivity
  have h2:0<u+P*(n+1):=by positivity
  push_cast;field_simp;ring
theorem tail_le (hBper:∀ n,B (n+P)=B n) (hP:1≤P) {s:ℂ} (hs:s.re=1/2) {K:ℕ} (hK:1≤K) : ‖∑' k,R B P s (k+K)‖≤βs B P*(‖s‖*‖s+1‖) * (((P*K+1:ℕ):ℝ)^(-(1/2:ℝ))*(1/P*(1/((P*(K-1)+1:ℕ):ℝ)))):=by
 have hs0:0<s.re:=by rw[hs];norm_num
 have hPr:(0:ℝ)<P:=by exact_mod_cast hP
 set u:ℝ:=((P*(K-1)+1:ℕ):ℝ);have hu:0<u:=by positivity
 set c:ℝ:=((P*K+1:ℕ):ℝ)^(-(1/2:ℝ));have hc:0≤c:=by positivity
 have hb:0≤βs B P:=Finset.sum_nonneg fun _ _=>norm_nonneg _
 have hkey:∀ k:ℕ,‖R B P s (k+K)‖ ≤ βs B P*(‖s‖*‖s+1‖)*c*(1/((u+P*k)*(u+P*(k+1)))):=by
  intro k;refine (R_bound hBper hs0 (k+K)).trans ?_;set m:ℝ:=((P*(k+K)+1:ℕ):ℝ);have hm0:0 < m:=by positivity
  have hmu:m=u+P*(k+1):=by
   obtain ⟨K',rfl⟩:∃ K',K=K'+1:=⟨K-1,by omega⟩
   simp only[m,u,show K'+1-1=K' by omega];push_cast;ring
  have hcm:m^(-(1/2:ℝ))≤c:=by
   refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
   show ((P*K+1:ℕ):ℝ)≤((P*(k+K)+1:ℕ):ℝ);exact_mod_cast (by nlinarith:P*K+1≤P*(k+K)+1)
  have hsq:m^(-2:ℝ)≤1/((u+P*k)*(u+P*(k+1))):=by
   rw[Real.rpow_neg hm0.le,Real.rpow_two,← one_div,← hmu];apply one_div_le_one_div_of_le (by positivity)
   rw[sq];gcongr;rw[hmu];nlinarith
  rw[hs,show -(1/2 : ℝ) - 2=-(1/2)+-2 by norm_num,Real.rpow_add hm0]
  have h3:0 ≤ m^(-(1/2:ℝ)):=by positivity
  have h4:0 ≤ m^(-2:ℝ):=by positivity
  calc βs B P*(‖s‖*‖s+1‖*(m^(-(1/2:ℝ))*m^(-2:ℝ))) = βs B P*(‖s‖*‖s+1‖)*(m^(-(1/2:ℝ))*m^(-2:ℝ)):=by ring
   _≤βs B P*(‖s‖*‖s+1‖)*(c*(1/((u+P*k)*(u+P*(k+1))))):=by gcongr
   _=_:=by ring
 have hnn:∀ k:ℕ,0≤1/((u+P*k)*(u+P*(k+1))):=fun k=>by positivity
 have hpart:∀ n,∑ k∈Finset.range n,1/((u+P*k)*(u+P*(k+1)))≤1/P*(1/u):=by
  intro n;rw[tel_eq P u hPr hu n];have:0≤1/(u+P*n):=by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have hsum:Summable (fun k:ℕ=>1/((u+P*k)*(u+P*(k+1)))) := summable_of_sum_range_le hnn hpart
 have hnorm:Summable (fun k=>‖R B P s (k+K)‖) := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hkey (hsum.mul_left _)
 calc ‖∑' k,R B P s (k+K)‖≤∑' k,‖R B P s (k+K)‖:=norm_tsum_le_tsum_norm hnorm
  _≤∑' k:ℕ,βs B P*(‖s‖*‖s+1‖)*c*(1/((u+P*k)*(u+P*(k+1)))) := Summable.tsum_le_tsum hkey hnorm (hsum.mul_left _)
  _=βs B P*(‖s‖*‖s+1‖)*c*∑' k:ℕ,1/((u+P*k)*(u+P*(k+1))) := tsum_mul_left
  _≤βs B P*(‖s‖*‖s+1‖)*c*(1/P*(1/u)):=by
    gcongr;exact Real.tsum_le_of_sum_range_le hnn hpart
  _=_:=by ring
end Rep

end ModSixteenLowEngine

namespace ModSixteenLowEngine
open Complex ComplexConjugate

noncomputable def lt (m:ℕ):ℝ:=(m:ℝ)^(-(1/2:ℝ))*Real.log m
theorem D_lip (t t':ℝ) {m:ℕ} (hm:1 ≤ m) : ‖D (1/2+t*I) m-D (1/2+t'*I) m‖≤|t-t'| * lt m:=by
 have hm0:(0:ℝ) < m:=by exact_mod_cast hm
 have hmc:(m:ℂ)≠0:=by exact_mod_cast (by omega:m≠0)
 have hcast:(m:ℂ)=((m:ℝ):ℂ):=by push_cast;rfl
 have hsplit:D (1/2+t*I) m = D (1/2+t'*I) m*(m:ℂ)^(((t'-t:ℝ):ℂ)*I):=by
  rw[D,D,← Complex.cpow_add _ _ hmc];congr 1;push_cast;ring
 have hphase:(m:ℂ)^(((t'-t:ℝ):ℂ)*I) = Complex.exp (I*(((t'-t)*Real.log m:ℝ):ℂ)):=by
  rw[Complex.cpow_def_of_ne_zero hmc,hcast,← Complex.ofReal_log hm0.le];congr 1;push_cast;ring
 have hnorm:‖D (1/2+t'*I) m‖=(m:ℝ)^(-(1/2:ℝ)):=by
  rw[norm_D hm];simp
 have hlog:0≤Real.log m:=Real.log_nonneg (by exact_mod_cast hm)
 rw[hsplit,hphase,show ∀ a b:ℂ,a*b-a=a*(b-1) from fun a b=>by ring,norm_mul, hnorm]
 have h1:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(t'-t)*Real.log m);rw[Real.norm_eq_abs,abs_mul,abs_of_nonneg hlog,abs_sub_comm] at h1;have hp:(0:ℝ)≤(m:ℝ)^(-(1/2:ℝ)):=by positivity
 calc (m:ℝ)^(-(1/2:ℝ))*‖Complex.exp (I*(((t'-t)*Real.log m:ℝ):ℂ))-1‖ ≤ (m:ℝ)^(-(1/2:ℝ))*(|t-t'| * Real.log m):=mul_le_mul_of_nonneg_left h1 hp
  _=|t-t'| * lt m:=by rw[lt];ring
theorem D_conj (t:ℝ) (n:ℕ) : D (1/2+((-t:ℝ):ℂ)*I) n=conj (D (1/2+(t:ℂ)*I) n):=by
 have harg:(n:ℂ).arg≠Real.pi:=by
  rw[Complex.natCast_arg];exact Real.pi_pos.ne
 have hc:-(1/2+((-t:ℝ):ℂ)*I)=conj (-(1/2+(t:ℂ)*I)):=by
  apply Complex.ext<;>simp
 rw[D,D,hc,Complex.cpow_conj _ _ harg,Complex.conj_natCast]
noncomputable def Lam (a B:ℕ→ℂ) (P K:ℕ):ℝ := ∑ n∈Finset.range (P*K),‖a (n+1)‖*lt (n+1)+‖B (P-1)‖*lt (P*K+1)
theorem head_lip (a B:ℕ→ℂ) (P K:ℕ) (t t':ℝ) : ‖head a B P (1/2+t*I) K-head a B P (1/2+t'*I) K‖≤|t-t'| * Lam a B P K:=by
 have e:head a B P (1/2+t*I) K-head a B P (1/2+t'*I) K = ∑ n∈Finset.range (P*K),a (n+1)*(D (1/2+t*I) (n+1)-D (1/2+t'*I) (n+1)) + B (P-1)*(D (1/2+t*I) (P*K+1)-D (1/2+t'*I) (P*K+1)):=by
  simp only[head,mul_sub,Finset.sum_sub_distrib];ring
 rw[e,Lam,mul_add,Finset.mul_sum];refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=>?_)) ?_)
 ·rw[norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D_lip t t' (by omega)) (norm_nonneg _)
 ·rw[norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D_lip t t' (by omega)) (norm_nonneg _)
theorem head_conj (a B:ℕ→ℂ) (P K:ℕ) (t:ℝ) : head a B P (1/2+((-t:ℝ):ℂ)*I) K = conj (head (fun n=>conj (a n)) (fun n=>conj (B n)) P (1/2+(t:ℂ)*I) K):=by
 simp only[head,map_add,map_sum,map_mul,Complex.conj_conj,D_conj]
theorem βs_conj (B:ℕ→ℂ) (P:ℕ):βs (fun n=>conj (B n)) P=βs B P:=by
 simp only[βs,Complex.norm_conj]
/-! Fixed-point machine. -/

def Q:ℤ:=281474976710656
noncomputable def toC (z:ℤ×ℤ):ℂ:=⟨(z.1:ℝ)/(Q:ℝ),(z.2:ℝ)/(Q:ℝ)⟩
def rot (z w:ℤ×ℤ):ℤ×ℤ:=((z.1*w.1-z.2*w.2)/Q,(z.1*w.2+z.2*w.1)/Q)
def gmul (c z:ℤ×ℤ):ℤ×ℤ:=(c.1*z.1-c.2*z.2,c.1*z.2+c.2*z.1)
noncomputable def gc (c:ℤ×ℤ):ℂ:=⟨c.1,c.2⟩
def gq (tb:List (ℤ×ℤ)) (n:ℕ):ℤ×ℤ:=tb.getD (n % tb.length) (0,0)
def Rv (n:ℕ):ℤ:=((Nat.sqrt (79228162514264337593543950336/n):ℕ):ℤ)
def logSer (x:ℚ):ℕ→ℚ
 | 0=>0
 | M+1=>logSer x M+x^(M+1)/(M+1)
def kOf (n:ℕ):ℕ:=Nat.log2 (3*n/2)
def lam (n:ℕ):ℚ := (kOf n:ℚ)*(69314718055/100000000000)-logSer (1-(n:ℚ)/2^kOf n) 20
def cosT (x:ℚ):ℚ:=1-x^2/2+x^4/24
def sinT (x:ℚ):ℚ:=x-x^3/6+x^5/120
def W0 (n:ℕ):ℤ×ℤ := (⌊(Q:ℚ)*cosT (lam n/4096)⌋,⌊-((Q:ℚ)*sinT (lam n/4096))⌋)
def Wt (n:ℕ):ℕ→ℤ×ℤ
 | 0=>W0 n
 | k+1=>rot (Wt n k) (Wt n k)
def W (e n:ℕ):ℤ×ℤ:=Wt n (12-e)
def nsq (v:ℤ×ℤ):ℤ:=v.1*v.1+v.2*v.2
def nOK (n:ℕ):Bool := decide (3*((2:ℤ)^kOf n-n).natAbs≤2^kOf n) && decide (kOf n≤7) && decide (Rv n*Rv n*n≤Q*Q) && decide (Q*Q≤(Rv n+1)*(Rv n+1)*n) && decide (0≤lam n) && decide (lam n≤5) && (List.range 10).all (fun k=>decide (nsq (Wt n k)≤Q*Q))
def coefs (cz:List (ℤ×ℤ)) (bP:ℤ×ℤ) (M N:ℕ):List (ℤ×ℤ) := (List.range N).map (fun i=>if i<M then gq cz (i+1) else if i=M then bP else (0,0))
def dot (cs zs:List (ℤ×ℤ)):ℤ×ℤ:=(List.zipWith gmul cs zs).sum
def runSeg (ws cs:List (ℤ×ℤ)) (thr:ℤ):ℕ→List (ℤ×ℤ)→Option (List (ℤ×ℤ))
 | 0,zs=>some zs
 | K+1,zs=>if thr<nsq (dot cs zs) then runSeg ws cs thr K (List.zipWith rot zs ws) else none
def absq (z:ℤ×ℤ):ℚ:=|(z.1:ℚ)|+|(z.2:ℚ)|
def rq (n:ℕ):ℚ:=((Rv n:ℚ)+1)/Q
def ltq (n:ℕ):ℚ:=rq n*(lam n+2/10^9)
def csq (cs:List (ℤ×ℤ)) (N:ℕ):ℚ:=((List.range N).map (fun i=>absq (cs.getD i (0,0)))).sum
def lipq (cs:List (ℤ×ℤ)) (N:ℕ):ℚ := ((List.range N).map (fun i=>absq (cs.getD i (0,0))*ltq (i+1))).sum
def bsq (bz:List (ℤ×ℤ)):ℚ:=((List.range bz.length).map (fun j=>absq (gq bz (j+1)))).sum
def tailq (bs:ℚ) (P L:ℕ) (tm:ℚ):ℚ := bs*(tm^2+5/4)*(rq (P*L+1)*(1/P*(1/(P*(L-1)+1))))
def wsOf (N e:ℕ):List (ℤ×ℤ):=(List.range N).map (fun i=>W e (i+1))
def csOf (cz bz:List (ℤ×ℤ)) (L N:ℕ):List (ℤ×ℤ) := coefs cz (gq bz (cz.length-1)) (cz.length*L) N
def thrOf (cz bz:List (ℤ×ℤ)) (N:ℕ) (E t0:ℚ) (K e L:ℕ):ℤ := ⌈((Q:ℚ)*(csq (csOf cz bz L N) N*E+tailq (bsq bz) cz.length L (t0+K*(1/2^e)) + lipq (csOf cz bz L N) N*(1/2^e)))^2⌉
def run (cz bz:List (ℤ×ℤ)) (N:ℕ) (E:ℚ):ℚ→List (ℕ×ℕ×ℕ)→List (ℤ×ℤ)→Bool
 | _,[],_=>true
 | t0,(K,e,L) :: sg,zs =>
  match runSeg (wsOf N e) (csOf cz bz L N) (thrOf cz bz N E t0 K e L) K zs with
  | none=>false
  | some zs'=>run cz bz N E (t0+K*(1/2^e)) sg zs'
def totT:List (ℕ×ℕ×ℕ)→ℚ
 | []=>0
 | (K,e,_) :: sg=>K*(1/2^e)+totT sg
def totK:List (ℕ×ℕ×ℕ)→ℕ
 | []=>0
 | (K,_,_) :: sg=>K+totK sg
def segOK (P N:ℕ) (x:ℕ×ℕ×ℕ):Bool := decide (1≤x.1) && decide (3≤x.2.1) && decide (x.2.1≤12) && decide (1≤x.2.2) && decide (P*x.2.2+1≤N)
def relOK (cz bz:List (ℤ×ℤ)) (mz:ℤ×ℤ):Bool := decide (bz.length=cz.length) && decide (1≤cz.length) && decide (gq bz 0=(0,0)) && decide (gq cz 1=((gq bz 1).1+mz.1,(gq bz 1).2+mz.2)) && (List.range cz.length).all (fun r=>decide (gq cz (r+2) = ((gq bz (r+2)).1-2*(gq bz (r+1)).1+(gq bz r).1, (gq bz (r+2)).2-2*(gq bz (r+1)).2+(gq bz r).2)))
def εq:ℚ:=3/10^10
def z0s (N:ℕ):List (ℤ×ℤ):=(List.range N).map (fun i=>(Rv (i+1),0))
def cert (cz bz:List (ℤ×ℤ)) (mz:ℤ×ℤ) (N:ℕ) (E T:ℚ) (sg:List (ℕ×ℕ×ℕ)):Bool := relOK cz bz mz && (List.range N).all (fun i=>nOK (i+1)) && sg.all (segOK cz.length N) && decide (sg≠[]) && decide (1/(Q:ℚ)+totK sg*εq≤E) && decide (T≤totT sg) && run cz bz N E 0 sg (z0s N)
def cjZ (z:ℤ×ℤ):ℤ×ℤ:=(z.1,-z.2)
def cjL (l:List (ℤ×ℤ)):List (ℤ×ℤ):=l.map cjZ
end ModSixteenLowEngine

namespace ModSixteenLowEngine
open Complex ComplexConjugate

theorem Q_pos:(0:ℝ)<(Q:ℝ):=by rw[Q];norm_num
theorem toC_add (a b:ℤ×ℤ):toC (a+b)=toC a+toC b:=by
 apply Complex.ext<;>simp[toC,add_div]
theorem toC_zero:toC 0=0:=by apply Complex.ext<;>simp[toC]
theorem toC_gmul (c z:ℤ×ℤ):toC (gmul c z)=gc c*toC z:=by
 apply Complex.ext<;>simp[toC,gmul,gc]<;>ring
theorem toC_sum (l:List (ℤ×ℤ)):toC l.sum=(l.map toC).sum:=by
 induction l with
 | nil=>simp[toC_zero]
 | cons x l ih=>simp[List.sum_cons,toC_add,ih]
theorem norm_gc_le (c:ℤ×ℤ):‖gc c‖≤((absq c:ℚ):ℝ):=by
 refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_);simp[gc,absq]
theorem nsq_eq (v:ℤ×ℤ):((nsq v:ℤ):ℝ)=(Q:ℝ)^2*‖toC v‖^2:=by
 rw[Complex.sq_norm,Complex.normSq_apply];simp only[nsq,toC];push_cast;field_simp[Q_pos.ne']
theorem norm_toC_le_one {w:ℤ×ℤ} (h:nsq w≤Q*Q):‖toC w‖≤1:=by
 have h':((nsq w:ℤ):ℝ)≤(Q:ℝ)^2:=by rw[sq];exact_mod_cast h
 rw[nsq_eq] at h';have hQ2:0<(Q:ℝ)^2:=pow_pos Q_pos 2;have:‖toC w‖^2≤1:=by nlinarith
 nlinarith[norm_nonneg (toC w)]
theorem floor_err (q:ℚ):|((⌊(Q:ℚ)*q⌋:ℤ):ℝ)/(Q:ℝ)-(q:ℝ)|≤1/(Q:ℝ):=by
 have h1:=Int.floor_le ((Q:ℚ)*q);have h2:=Int.lt_floor_add_one ((Q:ℚ)*q);have h1':((⌊(Q:ℚ)*q⌋:ℤ):ℝ)≤(Q:ℝ)*q:=by exact_mod_cast h1
 have h2':(Q:ℝ)*q<((⌊(Q:ℚ)*q⌋:ℤ):ℝ)+1:=by exact_mod_cast h2
 have hQ:=Q_pos;rw[abs_le];constructor
 ·rw[neg_le_sub_iff_le_add,← add_div,le_div_iff₀ hQ];linarith
 ·rw[sub_le_iff_le_add,div_add' _ _ _ hQ.ne',div_le_div_iff_of_pos_right hQ];linarith
theorem ediv_err (a:ℤ) : |(((a/Q:ℤ)):ℝ)/(Q:ℝ)-(a:ℝ)/(Q:ℝ)/(Q:ℝ)|≤1/(Q:ℝ):=by
 have hQ:=Q_pos;have hQi:(0:ℤ)<Q:=by unfold Q;norm_num
 have h1:=Int.mul_ediv_add_emod a Q;have h2:=Int.emod_nonneg a hQi.ne';have h3:=Int.emod_lt_of_pos a hQi;have h1':((a % Q:ℤ):ℝ)+(Q:ℝ)*((a/Q:ℤ):ℝ)=(a:ℝ):=by
  rw[add_comm];exact_mod_cast h1
 have h2':(0:ℝ)≤((a % Q:ℤ):ℝ):=by exact_mod_cast h2
 have h3':((a % Q:ℤ):ℝ)<(Q:ℝ):=by exact_mod_cast h3
 have he:((a/Q:ℤ):ℝ)/(Q:ℝ)-(a:ℝ)/(Q:ℝ)/(Q:ℝ) = -(((a % Q:ℤ):ℝ)/(Q:ℝ))/(Q:ℝ):=by
  rw[← h1'];field_simp;ring
 rw[he,abs_div,abs_neg,abs_of_pos hQ,abs_div,abs_of_pos hQ,abs_of_nonneg h2'];gcongr;rw[div_le_one hQ];exact h3'.le
theorem rot_err (z w:ℤ×ℤ):‖toC (rot z w)-toC z*toC w‖≤2/(Q:ℝ):=by
 refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_;have e1:=ediv_err (z.1*w.1-z.2*w.2);have e2:=ediv_err (z.1*w.2+z.2*w.1);have hQ:=Q_pos;have hre:(toC (rot z w)-toC z*toC w).re = (((z.1*w.1-z.2*w.2)/Q:ℤ):ℝ)/(Q:ℝ) - ((z.1*w.1-z.2*w.2:ℤ):ℝ)/(Q:ℝ)/(Q:ℝ):=by
  simp only[toC,rot,sub_re,mul_re];push_cast;field_simp
 have him:(toC (rot z w)-toC z*toC w).im = (((z.1*w.2+z.2*w.1)/Q:ℤ):ℝ)/(Q:ℝ) - ((z.1*w.2+z.2*w.1:ℤ):ℝ)/(Q:ℝ)/(Q:ℝ):=by
  simp only[toC,rot,sub_im,mul_im];push_cast;field_simp
 rw[hre,him];exact (add_le_add e1 e2).trans (le_of_eq (by ring))
theorem logSer_cast (x:ℚ) (M:ℕ) : ((logSer x M:ℚ):ℝ)=∑ i∈Finset.range M,(x:ℝ)^(i+1)/(i+1):=by
 induction M with
 | zero=>simp[logSer]
 | succ M ih=>rw[logSer,Finset.sum_range_succ,← ih];push_cast;ring
theorem nOK_parts {n:ℕ} (h:nOK n=true) : 3*((2:ℤ)^kOf n-n).natAbs≤2^kOf n∧kOf n≤7∧Rv n*Rv n*n≤Q*Q ∧ Q*Q≤(Rv n+1)*(Rv n+1)*n∧0≤lam n∧lam n≤5 ∧ ∀ k<10,nsq (Wt n k)≤Q*Q:=by
 simp only[nOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h;exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
theorem nOK_pos {n:ℕ} (h:nOK n=true):1≤n:=by
 by_contra hc;have hn:n=0:=by omega
 obtain ⟨-,-,-,h4,-⟩:=nOK_parts h;subst hn;have hQ2:(0:ℤ)<Q*Q:=by unfold Q;norm_num
 simp at h4;linarith
theorem lam_err {n:ℕ} (h:nOK n=true):|(lam n:ℝ)-Real.log n|≤2/10^9:=by
 have hpos:=nOK_pos h;obtain ⟨h1,h2,-⟩:=nOK_parts h;have h1':(3:ℝ)*|(2:ℝ)^kOf n-n|≤2^kOf n:=by
  have h:=(Nat.cast_le (α:=ℝ)).2 h1;push_cast[Nat.cast_natAbs] at h;simpa using h
 have hk:((kOf n:ℕ):ℝ)≤7:=by exact_mod_cast h2
 have hp:(0:ℝ)<2^kOf n:=by positivity
 have hn:(0:ℝ)<n:=by exact_mod_cast hpos
 set x:ℝ:=1-(n:ℝ)/2^kOf n with hx;have hx3:|x|≤1/3:=by
  rw[hx,show (1:ℝ)-n/2^kOf n=((2:ℝ)^kOf n-n)/2^kOf n by field_simp, abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith
 have hx1:|x|<1:=by linarith
 have hM:=Real.abs_log_sub_add_sum_range_le hx1 20;have hlog:Real.log (1-x)=Real.log n-(kOf n:ℝ)*Real.log 2:=by
  rw[hx,sub_sub_cancel,Real.log_div hn.ne' hp.ne',Real.log_pow]
 have hcast:(lam n:ℝ)=(kOf n:ℝ)*(69314718055/100000000000) - ∑ i∈Finset.range 20,x^(i+1)/(i+1):=by
  rw[lam,Rat.cast_sub,logSer_cast];push_cast;rfl
 have hpow:|x|^(20+1)/(1-|x|)≤(1/3)^21/(2/3):=by
  have h23:2/3≤1-|x|:=by linarith
  gcongr
 have hl2:=Real.log_two_gt_d9;have hl2':=Real.log_two_lt_d9;have hk0:(0:ℝ)≤(kOf n:ℝ):=Nat.cast_nonneg _;rw[hlog] at hM;rw[hcast];have hb:|(kOf n:ℝ)*(69314718055/100000000000-Real.log 2)|≤7*(25/10^11):=by
  rw[abs_mul,abs_of_nonneg hk0];gcongr;rw[abs_le];constructor<;>linarith
 rw[abs_le] at hM hb ⊢;constructor<;>linarith
theorem R_close {n:ℕ} (h:nOK n=true) : |((Rv n:ℤ):ℝ)/(Q:ℝ)-(n:ℝ)^(-(1/2:ℝ))|≤1/(Q:ℝ):=by
 have hpos:=nOK_pos h;obtain ⟨-,-,h6,h7,-⟩:=nOK_parts h;have hQ:=Q_pos;have h6':((Rv n:ℤ):ℝ)^2*n≤(Q:ℝ)^2:=by
  have:=(Int.cast_le (R:=ℝ)).2 h6;push_cast at this;nlinarith
 have h7':(Q:ℝ)^2≤(((Rv n:ℤ):ℝ)+1)^2*n:=by
  have:=(Int.cast_le (R:=ℝ)).2 h7;push_cast at this;nlinarith
 have hR0:(0:ℝ)≤((Rv n:ℤ):ℝ):=by simp[Rv]
 have hn:(0:ℝ)<n:=by exact_mod_cast hpos
 have hs:(n:ℝ)^(-(1/2:ℝ))=1/√n:=by
  rw[Real.rpow_neg hn.le,Real.sqrt_eq_rpow,inv_eq_one_div]
 have hsq:0<√n:=Real.sqrt_pos.2 hn;have a1:((Rv n:ℤ):ℝ)*√n≤Q:=by
  have h:=Real.sqrt_le_sqrt h6';rwa[Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR0,Real.sqrt_sq hQ.le] at h
 have a2:(Q:ℝ)≤(((Rv n:ℤ):ℝ)+1)*√n:=by
  have h:=Real.sqrt_le_sqrt h7';rwa[Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith:(0:ℝ)≤((Rv n:ℤ):ℝ)+1),Real.sqrt_sq hQ.le] at h
 have b1:1/√n≤(((Rv n:ℤ):ℝ)+1)/Q:=by
  rw[div_le_div_iff₀ hsq hQ];linarith
 have b2:((Rv n:ℤ):ℝ)/Q≤1/√n:=by
  rw[div_le_div_iff₀ hQ hsq];linarith
 have b3:(((Rv n:ℤ):ℝ)+1)/Q=((Rv n:ℤ):ℝ)/Q+1/Q:=by ring
 rw[hs,abs_le];constructor<;>linarith
theorem exp_lip (a b:ℝ) : ‖Complex.exp (-((a:ℂ)*I))-Complex.exp (-((b:ℂ)*I))‖≤|a-b|:=by
 have h:Complex.exp (-((a:ℂ)*I))-Complex.exp (-((b:ℂ)*I)) = Complex.exp (-((b:ℂ)*I))*(Complex.exp (I*((b-a:ℝ):ℂ))-1):=by
  rw[mul_sub,mul_one,← Complex.exp_add];push_cast;ring_nf
 rw[h,norm_mul,Complex.norm_exp];simp only[neg_re,mul_re,ofReal_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self, neg_zero,Real.exp_zero,one_mul];refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_);rw[Real.norm_eq_abs,abs_sub_comm]
theorem taylor_eq (θ:ℝ):∑ m∈Finset.range 6,(-((θ:ℂ)*I))^m/(m.factorial:ℂ) = ⟨1-θ^2/2+θ^4/24,-(θ-θ^3/6+θ^5/120)⟩:=by
 apply Complex.ext
 ·simp[Finset.sum_range_succ,Nat.factorial,pow_succ]
  ring
 ·simp[Finset.sum_range_succ,Nat.factorial,pow_succ]
  ring
theorem W0_close {n:ℕ} (h:nOK n=true) : ‖toC (W0 n)-Complex.exp (-(((Real.log n/4096:ℝ):ℂ)*I))‖ ≤ 2/(Q:ℝ)+1/10^20+2/10^9/4096:=by
 have hl:=lam_err h;obtain ⟨-,-,-,-,h3,h4,-⟩:=nOK_parts h;set θq:ℚ:=lam n/4096;set θ:ℝ:=(θq:ℝ);have h3':(0:ℝ)≤θ:=by simp only[θ,θq];push_cast;exact div_nonneg (by exact_mod_cast h3) (by norm_num)
 have h4':θ≤5/4096:=by
  simp only[θ,θq];push_cast;exact div_le_div_of_nonneg_right (by exact_mod_cast h4) (by norm_num)
 have e1:‖toC (W0 n)-(⟨1-θ^2/2+θ^4/24,-(θ-θ^3/6+θ^5/120)⟩:ℂ)‖ ≤ 2/(Q:ℝ):=by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_;have f1:=floor_err (cosT θq);have f2:=floor_err (-sinT θq);have hc:((cosT θq:ℚ):ℝ)=1-θ^2/2+θ^4/24:=by simp[cosT,θ]
  have hs:((-sinT θq:ℚ):ℝ)=-(θ-θ^3/6+θ^5/120):=by simp[sinT,θ]
  rw[hc] at f1;rw[hs] at f2;simp only[W0,toC,sub_re,sub_im];rw[show -((Q:ℚ)*sinT θq)=(Q:ℚ)*(-sinT θq) by ring]
  calc _≤1/(Q:ℝ)+1/(Q:ℝ):=add_le_add f1 f2
   _=2/(Q:ℝ):=by ring
 have hx:‖-((θ:ℂ)*I)‖=θ:=by
  rw[norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg h3']
 have e2:‖(⟨1-θ^2/2+θ^4/24,-(θ-θ^3/6+θ^5/120)⟩:ℂ) - Complex.exp (-((θ:ℂ)*I))‖≤1/10^20:=by
  have hb:=Complex.exp_bound (x:=-((θ:ℂ)*I)) (by rw[hx];linarith) (n:=6) (by norm_num)
  rw[taylor_eq,hx] at hb;rw[norm_sub_rev];refine hb.trans ?_;have:θ^6≤(5/4096)^6:=by gcongr
  norm_num;nlinarith
 have e3:=exp_lip θ (Real.log n/4096);have e4:|θ-Real.log n/4096|≤2/10^9/4096:=by
  simp only[θ,θq];push_cast;rw[show (lam n:ℝ)/4096-Real.log n/4096=((lam n:ℝ)-Real.log n)/4096 by ring, abs_div,abs_of_pos (by norm_num:(0:ℝ)<4096)]
  gcongr
 have:=norm_sub_le_norm_sub_add_norm_sub (toC (W0 n)) (⟨1-θ^2/2+θ^4/24,-(θ-θ^3/6+θ^5/120)⟩:ℂ) (Complex.exp (-(((Real.log n/4096:ℝ):ℂ)*I)));have:=norm_sub_le_norm_sub_add_norm_sub (⟨1-θ^2/2+θ^4/24,-(θ-θ^3/6+θ^5/120)⟩:ℂ) (Complex.exp (-((θ:ℂ)*I))) (Complex.exp (-(((Real.log n/4096:ℝ):ℂ)*I)));linarith
theorem norm_exp_neg_I (x:ℝ):‖Complex.exp (-((x:ℂ)*I))‖=1:=by
 rw[Complex.norm_exp];simp
theorem sq_close {w:ℤ×ℤ} {ω:ℂ} {δ:ℝ} (hw:‖toC w‖≤1) (hω:‖ω‖=1) (h:‖toC w-ω‖≤δ):‖toC (rot w w)-ω*ω‖≤2/(Q:ℝ)+2*δ:=by
 have e:toC (rot w w)-ω*ω=(toC (rot w w)-toC w*toC w)+(toC w-ω)*toC w + ω*(toC w-ω):=by ring
 have h1:=rot_err w w;have h2:‖(toC w-ω)*toC w‖≤δ:=by
  rw[norm_mul]
  calc ‖toC w-ω‖*‖toC w‖≤δ*1:=mul_le_mul h hw (norm_nonneg _) ((norm_nonneg _).trans h)
   _=δ:=mul_one δ
 have h3:‖ω*(toC w-ω)‖≤δ:=by rw[norm_mul,hω,one_mul];exact h
 have h4:=norm_add_le ((toC (rot w w)-toC w*toC w)+(toC w-ω)*toC w) (ω*(toC w-ω));have h5:=norm_add_le (toC (rot w w)-toC w*toC w) ((toC w-ω)*toC w);rw[e];linarith
theorem Wt_close {n:ℕ} (h:nOK n=true) (k:ℕ) (hk:k<10) : ‖toC (Wt n k)-Complex.exp (-(((2^k*(Real.log n/4096):ℝ):ℂ)*I))‖ ≤ 2^k*(2*(2/(Q:ℝ))+(1/10^20+2/10^9/4096))-2/(Q:ℝ):=by
 induction k with
 | zero =>
  simp only[pow_zero,one_mul,Wt];have:=W0_close h;linarith
 | succ k ih =>
  have hk':k<10:=by omega
  have hw:=norm_toC_le_one ((nOK_parts h).2.2.2.2.2.2 k hk');have hsq:=sq_close hw (norm_exp_neg_I _) (ih hk');rw[← Complex.exp_add] at hsq;have e:-((((2:ℝ)^k*(Real.log n/4096):ℝ):ℂ)*I) + -((((2:ℝ)^k*(Real.log n/4096):ℝ):ℂ)*I) = -((((2:ℝ)^(k+1)*(Real.log n/4096):ℝ):ℂ)*I):=by push_cast;ring
  rw[e] at hsq;simp only[Wt];refine hsq.trans (le_of_eq ?_);ring
end ModSixteenLowEngine

namespace ModSixteenLowEngine
open Complex ComplexConjugate

theorem lsum_range {M:Type*} [AddCommMonoid M] (f:ℕ→M) (N:ℕ) : ((List.range N).map f).sum=∑ i∈Finset.range N,f i:=by
 induction N with
 | zero=>simp
 | succ N ih =>
  rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp
theorem getD_range_map {α:Type*} (f:ℕ→α) (d:α) {N i:ℕ} (hi:i<N) : ((List.range N).map f).getD i d=f i:=by
 simp[List.getD_eq_getElem?_getD,hi]
theorem zipWith_sum {α β γ:Type*} [AddCommMonoid γ] (f:α→β→γ) (da:α) (db:β) : ∀ (l1:List α) (l2:List β),l1.length=l2.length → (List.zipWith f l1 l2).sum=∑ i∈Finset.range l1.length,f (l1.getD i da) (l2.getD i db)
 | [],_,_=>by simp
 | _ :: _,[],h=>by simp at h
 | a :: l1,b :: l2,h=>by
  rw[List.zipWith_cons_cons,List.sum_cons,List.length_cons,Finset.sum_range_succ', zipWith_sum f da db l1 l2 (by simpa using h)]
  simp only[List.getD_cons_succ,List.getD_cons_zero];rw[add_comm]
theorem getD_zipWith {α β γ:Type*} (f:α→β→γ) (da:α) (db:β) (dc:γ) : ∀ (l1:List α) (l2:List β) (i:ℕ),i<l1.length→i<l2.length → (List.zipWith f l1 l2).getD i dc=f (l1.getD i da) (l2.getD i db)
 | [],_,_,h,_=>by simp at h
 | _ :: _,[],_,_,h=>by simp at h
 | a :: l1,b :: l2,0,_,_=>by simp
 | a :: l1,b :: l2,i+1,h1,h2=>by
  rw[List.zipWith_cons_cons,List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ];exact getD_zipWith f da db dc l1 l2 i (by simpa using h1) (by simpa using h2)
theorem toC_fsum (s:Finset ℕ) (f:ℕ→ℤ×ℤ):toC (∑ i∈s,f i)=∑ i∈s,toC (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[toC_zero]
 | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,toC_add,ih]
noncomputable def afun (cz:List (ℤ×ℤ)) (n:ℕ):ℂ:=gc (gq cz n)
noncomputable def G (cs:List (ℤ×ℤ)) (N:ℕ) (t:ℝ):ℂ := ∑ i∈Finset.range N,gc (cs.getD i (0,0))*D (1/2+(t:ℂ)*I) (i+1)
def Apx (zs:List (ℤ×ℤ)) (N:ℕ) (t err:ℝ):Prop := zs.length=N∧∀ i<N,‖toC (zs.getD i (0,0))-D (1/2+(t:ℂ)*I) (i+1)‖≤err
theorem gc_zero:gc (0,0)=0:=by apply Complex.ext<;>simp[gc]
theorem absq_nonneg (z:ℤ×ℤ):0≤absq z:=by unfold absq;positivity
theorem D_half (n:ℕ):D (1/2+((0:ℝ):ℂ)*I) n=(((n:ℝ)^(-(1/2:ℝ)):ℝ):ℂ):=by
 rw[D,Complex.ofReal_cpow (Nat.cast_nonneg n)];push_cast;ring_nf
theorem D_shift (t h:ℝ) {n:ℕ} (hn:1≤n) : D (1/2+((t+h:ℝ):ℂ)*I) n = D (1/2+(t:ℂ)*I) n*Complex.exp (-(((h*Real.log n:ℝ):ℂ)*I)):=by
 have hmc:(n:ℂ)≠0:=by exact_mod_cast (by omega:n≠0)
 have hlog:Complex.log (n:ℂ)=((Real.log n:ℝ):ℂ):=by
  rw[show (n:ℂ)=((n:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_log (Nat.cast_nonneg n)]
 rw[D,D,Complex.cpow_def_of_ne_zero hmc,Complex.cpow_def_of_ne_zero hmc,← Complex.exp_add,hlog];congr 1;push_cast;ring
theorem norm_D_le_one {n:ℕ} (hn:1≤n) (t:ℝ):‖D (1/2+(t:ℂ)*I) n‖≤1:=by
 rw[norm_D hn];refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ?_
 simp
theorem apx_init {N:ℕ} (hN:∀ i<N,nOK (i+1)=true):Apx (z0s N) N 0 (1/(Q:ℝ)):=by
 refine ⟨by simp[z0s],fun i hi=>?_⟩
 rw[z0s,getD_range_map _ _ hi,D_half];have h:=R_close (hN i hi);set r:ℝ:=((i+1:ℕ):ℝ)^(-(1/2:ℝ));have e:toC (Rv (i+1),0)-(r:ℂ)=((((Rv (i+1):ℤ):ℝ)/(Q:ℝ)-r:ℝ):ℂ):=by
  apply Complex.ext<;>simp[toC]
 rw[e,Complex.norm_real,Real.norm_eq_abs];exact h
theorem eps_ok:2/(Q:ℝ)+((2:ℝ)^9*(2*(2/(Q:ℝ))+(1/10^20+2/10^9/4096)) - 2/(Q:ℝ))≤((εq:ℚ):ℝ):=by
 simp only[εq,Q];norm_num
theorem step_apx {zs:List (ℤ×ℤ)} {N e:ℕ} {t err:ℝ} (hN:∀ i<N,nOK (i+1)=true) (he1:3≤e) (he2:e≤12) (hz:Apx zs N t err) : Apx (List.zipWith rot zs (wsOf N e)) N (t+1/2^e) (err+(εq:ℝ)):=by
 obtain ⟨hlen,hz⟩:=hz;refine ⟨by simp[hlen,wsOf],fun i hi=>?_⟩
 have hn:=hN i hi;have hn1:1 ≤ i+1:=by omega
 rw[getD_zipWith rot (0,0) (0,0) (0,0) zs _ i (by omega) (by simp[wsOf];omega),wsOf, getD_range_map _ _ hi]
 have hk:12-e<10:=by omega
 have hwc:=Wt_close hn (12-e) hk;have hpow:(2:ℝ)^(12-e)*(Real.log ((i+1:ℕ):ℝ)/4096) = 1/2^e*Real.log ((i+1:ℕ):ℝ):=by
  have h2:(2:ℝ)^(12-e)*2^e=4096:=by
   rw[← pow_add,Nat.sub_add_cancel he2];norm_num
  rw[← h2];field_simp
 rw[hpow] at hwc;have h9:(2:ℝ)^(12-e)≤2^9:=pow_le_pow_right₀ (by norm_num) (by omega)
 have hpos:0≤2*(2/(Q:ℝ))+(1/10^20+2/10^9/4096):=by
  have:=Q_pos;positivity
 have hδ:‖toC (W e (i+1))-Complex.exp (-(((1/2^e*Real.log ((i+1:ℕ):ℝ):ℝ):ℂ)*I))‖ ≤ (2:ℝ)^9*(2*(2/(Q:ℝ))+(1/10^20+2/10^9/4096))-2/(Q:ℝ) := hwc.trans (by nlinarith)
 have hw1:‖toC (W e (i+1))‖≤1:=norm_toC_le_one ((nOK_parts hn).2.2.2.2.2.2 (12-e) hk);have hD1:=norm_D_le_one hn1 t;rw[show (((t+1/2^e:ℝ)):ℂ)=((t+1/2^e:ℝ):ℂ) from rfl,D_shift t (1/2^e) hn1];set z:=zs.getD i (0,0);set w:=W e (i+1);set D0:=D (1/2+(t:ℂ)*I) (i+1);set ω:=Complex.exp (-(((1/2^e*Real.log ((i+1:ℕ):ℝ):ℝ):ℂ)*I));have hz0:=hz i hi;have e1:toC (rot z w)-D0*ω=(toC (rot z w)-toC z*toC w)+(toC z-D0)*toC w + D0*(toC w-ω):=by ring
 have b1:=rot_err z w;have b2:‖(toC z-D0)*toC w‖≤err:=by
  rw[norm_mul]
  calc ‖toC z-D0‖*‖toC w‖≤err*1 := mul_le_mul hz0 hw1 (norm_nonneg _) ((norm_nonneg _).trans hz0)
   _=err:=mul_one err
 have b3:‖D0*(toC w-ω)‖≤(2:ℝ)^9*(2*(2/(Q:ℝ))+(1/10^20+2/10^9/4096)) - 2/(Q:ℝ):=by
  rw[norm_mul]
  calc ‖D0‖*‖toC w-ω‖≤1*‖toC w-ω‖:=mul_le_mul_of_nonneg_right hD1 (norm_nonneg _)
   _≤_:=by rw[one_mul];exact hδ
 have b4:=norm_add_le ((toC (rot z w)-toC z*toC w)+(toC z-D0)*toC w) (D0*(toC w-ω));have b5:=norm_add_le (toC (rot z w)-toC z*toC w) ((toC z-D0)*toC w);rw[e1];linarith[eps_ok]
theorem dot_toC {cs zs:List (ℤ×ℤ)} {N:ℕ} (hcs:cs.length=N) (hzs:zs.length=N) : toC (dot cs zs)=∑ i∈Finset.range N,gc (cs.getD i (0,0))*toC (zs.getD i (0,0)):=by
 rw[dot,zipWith_sum gmul (0,0) (0,0) cs zs (by rw[hcs,hzs]),toC_fsum,hcs]
 exact Finset.sum_congr rfl fun i _=>toC_gmul _ _
theorem csq_eq (cs:List (ℤ×ℤ)) (N:ℕ) : ((csq cs N:ℚ):ℝ)=∑ i∈Finset.range N,((absq (cs.getD i (0,0)):ℚ):ℝ):=by
 rw[csq,lsum_range];push_cast;rfl
theorem point_ok {cs zs:List (ℤ×ℤ)} {N:ℕ} {t err E Y:ℝ} {thr:ℤ} (hcs:cs.length=N) (hz:Apx zs N t err) (hE:err≤E) (hthr:((Q:ℝ)*(((csq cs N:ℚ):ℝ)*E+Y))^2≤(thr:ℝ)) (hlt:thr<nsq (dot cs zs)):Y<‖G cs N t‖:=by
 have hQ:=Q_pos;have hc0:0≤((csq cs N:ℚ):ℝ):=by
  rw[csq_eq];exact Finset.sum_nonneg fun i _=>by exact_mod_cast absq_nonneg _
 have hv:((csq cs N:ℚ):ℝ)*E+Y<‖toC (dot cs zs)‖:=by
  have h1:((thr:ℤ):ℝ)<((nsq (dot cs zs):ℤ):ℝ):=by exact_mod_cast hlt
  rw[nsq_eq] at h1;by_contra hcon;replace hcon:=not_lt.mp hcon;have h2:(Q:ℝ)*‖toC (dot cs zs)‖≤(Q:ℝ)*(((csq cs N:ℚ):ℝ)*E+Y) := mul_le_mul_of_nonneg_left hcon hQ.le;have h3:0≤(Q:ℝ)*‖toC (dot cs zs)‖:=by positivity
  have h4:((Q:ℝ)*‖toC (dot cs zs)‖)^2≤((Q:ℝ)*(((csq cs N:ℚ):ℝ)*E+Y))^2 := pow_le_pow_left₀ h3 h2 2;nlinarith
 have hdiff:‖toC (dot cs zs)-G cs N t‖≤((csq cs N:ℚ):ℝ)*E:=by
  rw[dot_toC hcs hz.1,G,← Finset.sum_sub_distrib,csq_eq,Finset.sum_mul];refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi=>?_)
  rw[← mul_sub,norm_mul];have hi':i<N:=Finset.mem_range.mp hi;exact mul_le_mul (norm_gc_le _) ((hz.2 i hi').trans hE) (norm_nonneg _) (by exact_mod_cast absq_nonneg _)
 have:=norm_sub_norm_le (toC (dot cs zs)) (G cs N t);linarith
theorem runSeg_sound {N e:ℕ} (hN:∀ i<N,nOK (i+1)=true) (he1:3≤e) (he2:e≤12) {cs:List (ℤ×ℤ)} (hcs:cs.length=N) {thr:ℤ} {E Y:ℝ} (hthr:((Q:ℝ)*(((csq cs N:ℚ):ℝ)*E+Y))^2≤(thr:ℝ)) : ∀ (K:ℕ) (zs zs':List (ℤ×ℤ)) (t err:ℝ), runSeg (wsOf N e) cs thr K zs=some zs'→Apx zs N t err→err+K*(εq:ℝ)≤E → (∀ j:ℕ,j<K→Y<‖G cs N (t+j*(1/2^e))‖) ∧ Apx zs' N (t+K*(1/2^e)) (err+K*(εq:ℝ)):=by
 intro K;induction K with
 | zero =>
  intro zs zs' t err h hz _;simp only[runSeg,Option.some.injEq] at h;subst h;refine ⟨fun j hj=>absurd hj (by omega),?_⟩
  simpa using hz
 | succ K ih =>
  intro zs zs' t err h hz hE;have heq:(0:ℝ)≤(εq:ℝ):=by simp only[εq];norm_num
  simp only[runSeg] at h;split_ifs at h with hlt;have hz':=step_apx hN he1 he2 hz;have hE':err+(εq:ℝ)+K*(εq:ℝ)≤E:=by push_cast at hE ⊢;linarith
  obtain ⟨h1,h2⟩:=ih _ zs' _ _ h hz' hE';have hK:(0:ℝ)≤K*(εq:ℝ):=by positivity
  refine ⟨fun j hj=>?_,?_⟩
  ·rcases j with _ | j
   ·simpa using point_ok hcs hz (by push_cast at hE;linarith) hthr hlt
   ·have e3:t+((j+1:ℕ):ℝ)*(1/2^e)=t+1/2^e+j*(1/2^e):=by
     push_cast;ring
    rw[e3];exact h1 j (by omega)
  ·have e1:t+((K+1:ℕ):ℝ)*(1/2^e)=t+1/2^e+K*(1/2^e):=by
    push_cast;ring
   have e2:err+((K+1:ℕ):ℝ)*(εq:ℝ)=err+εq+K*εq:=by push_cast;ring
   rw[e1,e2];exact h2
end ModSixteenLowEngine

namespace ModSixteenLowEngine
open Complex ComplexConjugate

noncomputable def bfun (bz:List (ℤ×ℤ)) (n:ℕ):ℂ:=gc (gq bz n)
theorem gq_shift (l:List (ℤ×ℤ)) (n k:ℕ):gq l (n+k)=gq l (n % l.length+k):=by
 simp only[gq,Nat.mod_add_mod]
theorem gq_mod (l:List (ℤ×ℤ)) (n:ℕ):gq l n=gq l (n % l.length):=by
 simpa using gq_shift l n 0
theorem gc_add (x y:ℤ×ℤ):gc (x.1+y.1,x.2+y.2)=gc x+gc y:=by
 apply Complex.ext<;>simp[gc]
theorem gc_add3 (x y z:ℤ×ℤ) : gc (x.1-2*y.1+z.1,x.2-2*y.2+z.2)=gc x-2*gc y+gc z:=by
 apply Complex.ext<;>simp[gc]
theorem rel_facts {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} (h:relOK cz bz mz=true) : bz.length=cz.length∧1≤cz.length∧bfun bz 0=0∧afun cz 1=bfun bz 1+gc mz ∧ (∀ n,afun cz (n+2)=bfun bz (n+2)-2*bfun bz (n+1)+bfun bz n) ∧ (∀ n,bfun bz (n+cz.length)=bfun bz n):=by
 simp only[relOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h;obtain ⟨⟨⟨⟨hlen,hpos⟩,hb0⟩,ha1⟩,hrec⟩:=h;refine ⟨hlen,hpos,?_,?_,?_,?_⟩
 ·rw[bfun,hb0,gc_zero]
 ·rw[afun,bfun,ha1,gc_add]
 ·intro n
  have hr:=hrec (n % cz.length) (Nat.mod_lt _ (by omega))
  have e1:gq cz (n+2)=gq cz (n % cz.length+2):=gq_shift cz n 2;have e2:gq bz (n+2)=gq bz (n % cz.length+2):=by rw[gq_shift bz n 2,hlen]
  have e3:gq bz (n+1)=gq bz (n % cz.length+1):=by rw[gq_shift bz n 1,hlen]
  have e4:gq bz n=gq bz (n % cz.length):=by rw[gq_mod bz n,hlen]
  simp only[afun,bfun];rw[e1,e2,e3,e4,hr,gc_add3]
 ·intro n
  simp only[bfun,gq,← hlen,Nat.add_mod_right]
theorem csOf_getD {cz bz:List (ℤ×ℤ)} {L N i:ℕ} (hi:i<N) : (csOf cz bz L N).getD i (0,0)=if i<cz.length*L then gq cz (i+1) else if i=cz.length*L then gq bz (cz.length-1) else (0,0):=by
 rw[csOf,coefs,getD_range_map _ _ hi]
theorem csOf_length (cz bz:List (ℤ×ℤ)) (L N:ℕ):(csOf cz bz L N).length=N:=by
 simp[csOf,coefs]
theorem split_range {M:Type*} [AddCommMonoid M] (f:ℕ→M) {m N:ℕ} (h:m+1≤N) : ∑ i∈Finset.range N,f i = ∑ i∈Finset.range m,f i+f m+∑ i∈Finset.range (N-(m+1)),f (m+1+i):=by
 obtain ⟨r,rfl⟩:∃ r,N=m+1+r:=⟨N-(m+1),by omega⟩
 rw[Finset.sum_range_add,Finset.sum_range_succ,show m+1+r-(m+1)=r by omega]
theorem G_csOf (cz bz:List (ℤ×ℤ)) {L N:ℕ} (hLN:cz.length*L+1≤N) (t:ℝ) : G (csOf cz bz L N) N t=head (afun cz) (bfun bz) cz.length (1/2+(t:ℂ)*I) L:=by
 rw[G,Finset.sum_congr rfl fun i hi=>by rw[csOf_getD (Finset.mem_range.mp hi)], split_range _ hLN,head]
 have h1:∑ i∈Finset.range (N-(cz.length*L+1)), gc (if cz.length*L+1+i<cz.length*L then gq cz (cz.length*L+1+i+1) else if cz.length*L+1+i=cz.length*L then gq bz (cz.length-1) else (0,0)) * D (1/2+(t:ℂ)*I) (cz.length*L+1+i+1)=0:=by
  refine Finset.sum_eq_zero fun i _=>?_
  rw[ite_eq_right (by omega),ite_eq_right (by omega),gc_zero,zero_mul]
 rw[h1,add_zero,ite_eq_right (lt_irrefl _),ite_eq_left rfl];congr 1;refine Finset.sum_congr rfl fun i hi=>?_
 rw[ite_eq_left (Finset.mem_range.mp hi)];rfl
theorem lt_le_ltq {n:ℕ} (h:nOK n=true):lt n≤((ltq n:ℚ):ℝ):=by
 have hpos:=nOK_pos h;have hr:=R_close h;have hl:=lam_err h;have hlog:0≤Real.log n:=Real.log_nonneg (by exact_mod_cast hpos)
 have hR0:(0:ℝ)≤((Rv n:ℤ):ℝ):=by simp[Rv]
 rw[lt,ltq,rq];push_cast;rw[abs_le] at hr hl;have hQ:=Q_pos;refine mul_le_mul ?_ ?_ hlog (by positivity)
 ·rw[add_div];linarith[hr.2]
 ·linarith[hl.1]
theorem lt_nonneg (n:ℕ):0≤lt n:=mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
theorem Lam_nonneg (a B:ℕ→ℂ) (P K:ℕ):0≤Lam a B P K:=by
 exact add_nonneg (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (lt_nonneg _)) (mul_nonneg (norm_nonneg _) (lt_nonneg _))
theorem rq_cast (n:ℕ):((rq n:ℚ):ℝ)=((Rv n:ℤ):ℝ)/(Q:ℝ)+1/(Q:ℝ):=by
 rw[rq];push_cast;ring
theorem rpow_le_rq {n:ℕ} (h:nOK n=true):(n:ℝ)^(-(1/2:ℝ))≤((rq n:ℚ):ℝ):=by
 have hr:=R_close h;rw[abs_le] at hr;rw[rq_cast];linarith[hr.1]
theorem tailq_cast (bs:ℚ) (P L:ℕ) (tm:ℚ):((tailq bs P L tm:ℚ):ℝ) = (bs:ℝ)*((tm:ℝ)^2+5/4) * (((rq (P*L+1):ℚ):ℝ)*(1/(P:ℝ)*(1/((P:ℝ)*((L:ℝ)-1)+1)))):=by
 rw[tailq];push_cast;ring
theorem Lam_le {cz bz:List (ℤ×ℤ)} {L N:ℕ} (hN:∀ i<N,nOK (i+1)=true) (hLN:cz.length*L+1≤N) : Lam (afun cz) (bfun bz) cz.length L≤((lipq (csOf cz bz L N) N:ℚ):ℝ):=by
 rw[lipq,lsum_range];push_cast;rw[Finset.sum_congr rfl fun i hi=>by rw[csOf_getD (Finset.mem_range.mp hi)], split_range _ hLN,Lam,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
 have hrest:0≤∑ i∈Finset.range (N-(cz.length*L+1)), ((absq (if cz.length*L+1+i<cz.length*L then gq cz (cz.length*L+1+i+1) else if cz.length*L+1+i=cz.length*L then gq bz (cz.length-1) else (0,0)):ℚ):ℝ) * ((ltq (cz.length*L+1+i+1):ℚ):ℝ):=by
  refine Finset.sum_nonneg fun i hi=>?_
  rw[ite_eq_right (by omega),ite_eq_right (by omega)]
  simp[absq]
 have hmain:∑ n∈Finset.range (cz.length*L),‖afun cz (n+1)‖*lt (n+1) ≤ ∑ i∈Finset.range (cz.length*L), ((absq (if i<cz.length*L then gq cz (i+1) else if i=cz.length*L then gq bz (cz.length-1) else (0,0)):ℚ):ℝ) * ((ltq (i+1):ℚ):ℝ):=by
  refine Finset.sum_le_sum fun i hi=>?_
  have hi':=Finset.mem_range.mp hi;rw[ite_eq_left hi'];exact mul_le_mul (norm_gc_le _) (lt_le_ltq (hN i (by omega))) (lt_nonneg _) (by exact_mod_cast absq_nonneg _)
 have hlast:‖bfun bz (cz.length-1)‖*lt (cz.length*L+1) ≤ ((absq (gq bz (cz.length-1)):ℚ):ℝ)*((ltq (cz.length*L+1):ℚ):ℝ) := mul_le_mul (norm_gc_le _) (lt_le_ltq (hN _ (by omega))) (lt_nonneg _) (by exact_mod_cast absq_nonneg _)
 linarith
theorem norm_mul_le_sq (t:ℝ):‖(1/2+(t:ℂ)*I)‖*‖(1/2+(t:ℂ)*I)+1‖≤t^2+5/4:=by
 have h1:‖(1/2+(t:ℂ)*I)‖^2=1/4+t^2:=by
  rw[Complex.sq_norm,Complex.normSq_apply];simp;ring
 have h2:‖(1/2+(t:ℂ)*I)+1‖^2=9/4+t^2:=by
  rw[Complex.sq_norm,Complex.normSq_apply];simp;ring
 nlinarith[sq_nonneg (‖(1/2+(t:ℂ)*I)‖-‖(1/2+(t:ℂ)*I)+1‖)]
theorem tail_q {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} (hrel:relOK cz bz mz=true) {L N:ℕ} (hN:∀ i<N,nOK (i+1)=true) (hLN:cz.length*L+1≤N) (hL:1≤L) {t:ℝ} {tm:ℚ} (ht0:0≤t) (htm:t≤tm) : ‖∑' k,R (bfun bz) cz.length (1/2+(t:ℂ)*I) (k+L)‖ ≤ ((tailq (bsq bz) cz.length L tm:ℚ):ℝ):=by
 obtain ⟨hlen,hP,-,-,-,hper⟩:=rel_facts hrel;have hs:(1/2+(t:ℂ)*I).re=1/2:=by simp
 refine (tail_le hper hP hs hL).trans ?_;have hβ:βs (bfun bz) cz.length≤((bsq bz:ℚ):ℝ):=by
  rw[βs,bsq,lsum_range,hlen];push_cast;exact Finset.sum_le_sum fun j _=>norm_gc_le _
 have hrq:=rpow_le_rq (hN (cz.length*L) (by omega))
 have hss:=norm_mul_le_sq t;have htt:t^2≤(tm:ℝ)^2:=pow_le_pow_left₀ ht0 htm 2;have hβ0:0≤βs (bfun bz) cz.length:=Finset.sum_nonneg fun _ _=>norm_nonneg _
 have hP0:(0:ℝ)<cz.length:=by exact_mod_cast hP
 have hcast:((cz.length*(L-1)+1:ℕ):ℝ)=(cz.length:ℝ)*((L:ℝ)-1)+1:=by
  push_cast[Nat.cast_sub hL];ring
 have hpos2:0<(cz.length:ℝ)*((L:ℝ)-1)+1:=by
  have:(1:ℝ)≤L:=by exact_mod_cast hL
  nlinarith
 have hc0:0≤1/(cz.length:ℝ)*(1/((cz.length:ℝ)*((L:ℝ)-1)+1)):=by positivity
 have hr0:0≤((cz.length*L+1:ℕ):ℝ)^(-(1/2:ℝ)):=by positivity
 rw[tailq_cast,hcast];refine mul_le_mul (mul_le_mul hβ (by linarith) (by positivity) (hβ0.trans hβ)) (mul_le_mul_of_nonneg_right hrq hc0) (mul_nonneg hr0 hc0) (mul_nonneg (hβ0.trans hβ) (by positivity))
theorem seg_cover {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} (hrel:relOK cz bz mz=true) {N K e L:ℕ} (hN:∀ i<N,nOK (i+1)=true) (hseg:segOK cz.length N (K,e,L)=true) {t0:ℚ} (ht0:0≤t0) (hpts:∀ j:ℕ,j<K→((tailq (bsq bz) cz.length L (t0+K*(1/2^e)):ℚ):ℝ) + ((lipq (csOf cz bz L N) N:ℚ):ℝ)*(1/2^e) < ‖G (csOf cz bz L N) N (t0+j*(1/2^e))‖) : ∀ t:ℝ,(t0:ℝ)≤t→t≤(t0:ℝ)+K*(1/2^e) → gc mz+∑' k,R (bfun bz) cz.length (1/2+(t:ℂ)*I) k≠0:=by
 intro t ht1 ht2;simp only[segOK,Bool.and_eq_true,decide_eq_true_eq] at hseg;obtain ⟨⟨⟨⟨hK,he1⟩,he2⟩,hL⟩,hLN⟩:=hseg;obtain ⟨hlen,hP,hb0,ha1,hrec,hper⟩:=rel_facts hrel;have hh0:(0:ℝ)<1/2^e:=by positivity
 have ht0':(0:ℝ)≤t0:=by exact_mod_cast ht0
 set x:ℝ:=(t-t0)/(1/2^e) with hx;have hxh:t-t0=x*(1/2^e):=by rw[hx];field_simp
 have hx0:0≤x:=div_nonneg (by linarith) hh0.le
 set j:=min ⌊x⌋₊ (K-1) with hjdef;have hjK:j<K:=by omega
 have hj1:(j:ℝ)*(1/2^e)≤t-t0:=by
  have:(j:ℝ)≤x:=((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx0));rw[hxh];exact mul_le_mul_of_nonneg_right this hh0.le
 have hj2:t-t0≤((j:ℝ)+1)*(1/2^e):=by
  rcases le_total ⌊x⌋₊ (K-1) with hc | hc
  ·have hj:j=⌊x⌋₊:=min_eq_left hc
   have:=Nat.lt_floor_add_one x;rw[hj,hxh];exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
  ·have hj:j=K-1:=min_eq_right hc
   have hK1:((K-1:ℕ):ℝ)+1=K:=by
    rw[Nat.cast_sub (by omega)];push_cast;ring
   rw[hj,hK1];linarith
 have hpt:=hpts j hjK;rw[G_csOf cz bz hLN] at hpt;have hlip:=head_lip (afun cz) (bfun bz) cz.length L t (t0+j*(1/2^e));have habs:|t-(t0+j*(1/2^e))|≤1/2^e:=by
  rw[abs_le];constructor<;>nlinarith
 have hLam:=Lam_le (bz:=bz) hN hLN;have hLam0:=Lam_nonneg (afun cz) (bfun bz) cz.length L;have hlip2:|t-(t0+j*(1/2^e))| * Lam (afun cz) (bfun bz) cz.length L ≤ ((lipq (csOf cz bz L N) N:ℚ):ℝ)*(1/2^e):=by
  rw[mul_comm ((lipq (csOf cz bz L N) N:ℚ):ℝ)];exact mul_le_mul habs hLam hLam0 hh0.le
 have htm:t≤(((t0+K*(1/2^e):ℚ)):ℝ):=by push_cast;linarith
 have htail:=tail_q (t:=t) hrel hN hLN hL (by linarith) htm
 have hsplit:=split_tail hper hP ha1 hrec hb0 (s:=1/2+(t:ℂ)*I) (by simp) hL
 rw[hsplit];intro hzero;have h1:=norm_sub_norm_le (head (afun cz) (bfun bz) cz.length (1/2+((t0+j*(1/2^e):ℝ):ℂ)*I) L) (head (afun cz) (bfun bz) cz.length (1/2+(t:ℂ)*I) L);rw[norm_sub_rev] at h1;have h2:‖head (afun cz) (bfun bz) cz.length (1/2+(t:ℂ)*I) L‖ = ‖∑' k,R (bfun bz) cz.length (1/2+(t:ℂ)*I) (k+L)‖:=by
  rw[add_eq_zero_iff_eq_neg.mp hzero,norm_neg]
 linarith
end ModSixteenLowEngine

namespace ModSixteenLowEngine
open Complex ComplexConjugate Filter Topology

noncomputable def F0 (cz bz:List (ℤ×ℤ)) (mz:ℤ×ℤ) (s:ℂ):ℂ := gc mz+∑' k,R (bfun bz) cz.length s k
theorem thr_ok (cz bz:List (ℤ×ℤ)) (N:ℕ) (E t0:ℚ) (K e L:ℕ) : ((Q:ℝ)*(((csq (csOf cz bz L N) N:ℚ):ℝ)*(E:ℝ) + (((tailq (bsq bz) cz.length L (t0+K*(1/2^e)):ℚ):ℝ) + ((lipq (csOf cz bz L N) N:ℚ):ℝ)*(1/2^e))))^2 ≤ ((thrOf cz bz N E t0 K e L:ℤ):ℝ):=by
 have h:=Int.le_ceil (((Q:ℚ)*(csq (csOf cz bz L N) N*E + tailq (bsq bz) cz.length L (t0+K*(1/2^e))+lipq (csOf cz bz L N) N*(1/2^e)))^2);have h':((((Q:ℚ)*(csq (csOf cz bz L N) N*E+tailq (bsq bz) cz.length L (t0+K*(1/2^e)) + lipq (csOf cz bz L N) N*(1/2^e)))^2:ℚ):ℝ)≤((thrOf cz bz N E t0 K e L:ℤ):ℝ):=by
  rw[thrOf];exact_mod_cast h
 push_cast at h';refine le_trans (le_of_eq ?_) h';ring
theorem run_sound {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} (hrel:relOK cz bz mz=true) {N:ℕ} {E:ℚ} (hN:∀ i<N,nOK (i+1)=true) : ∀ (sg:List (ℕ×ℕ×ℕ)) (t0:ℚ) (zs:List (ℤ×ℤ)) (err:ℝ), sg.all (segOK cz.length N)=true → run cz bz N E t0 sg zs=true→Apx zs N t0 err → err+totK sg*(εq:ℝ)≤E→0≤t0→sg≠[] → ∀ t:ℝ,(t0:ℝ)≤t→t≤(t0:ℝ)+totT sg→F0 cz bz mz (1/2+(t:ℂ)*I)≠0:=by
 intro sg;induction sg with
 | nil=>intro _ _ _ _ _ _ _ _ h;exact absurd rfl h
 | cons x sg ih =>
  obtain ⟨K,e,L⟩:=x;intro t0 zs err hall hrun hz hE ht0 _ t ht1 ht2;simp only[List.all_cons,Bool.and_eq_true] at hall;obtain ⟨hseg,hall⟩:=hall;have hseg':=hseg;simp only[segOK,Bool.and_eq_true,decide_eq_true_eq] at hseg';obtain ⟨⟨⟨⟨hK,he1⟩,he2⟩,hL⟩,hLN⟩:=hseg';have hεq:(0:ℝ)≤(εq:ℝ):=by simp only[εq];norm_num
  have htot:((totK ((K,e,L) :: sg):ℕ):ℝ)=K+totK sg:=by simp[totK]
  have htT:((totT ((K,e,L) :: sg):ℚ):ℝ)=K*(1/2^e)+totT sg:=by
   simp only[totT];push_cast;ring
  rw[htot] at hE;rw[htT] at ht2;have hE1:err+K*(εq:ℝ)≤E:=by
   have:(0:ℝ)≤(totK sg:ℝ)*εq:=by positivity
   linarith
  cases hrs:runSeg (wsOf N e) (csOf cz bz L N) (thrOf cz bz N E t0 K e L) K zs with
  | none=>simp[run,hrs] at hrun
  | some zs' =>
   simp only[run,hrs] at hrun;obtain ⟨hpts,hz'⟩:=runSeg_sound hN he1 he2 (csOf_length cz bz L N) (thr_ok cz bz N E t0 K e L) K zs zs' t0 err hrs hz hE1;rcases le_or_gt t ((t0:ℝ)+K*(1/2^e)) with hle | hgt
   ·exact seg_cover hrel hN hseg ht0 hpts t ht1 hle
   ·have hsg:sg≠[]:=by
     rintro rfl;simp only[totT,Rat.cast_zero,add_zero] at ht2;linarith
    have hcast:(((t0+K*(1/2^e):ℚ)):ℝ)=(t0:ℝ)+K*(1/2^e):=by
     push_cast;ring
    refine ih (t0+K*(1/2^e)) zs' (err+K*εq) hall hrun (by rw[hcast];exact hz') (by linarith) (by positivity) hsg t (by rw[hcast];linarith) (by rw[hcast];linarith)
theorem cert_sound {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} {N:ℕ} {E T:ℚ} {sg:List (ℕ×ℕ×ℕ)} (hc:cert cz bz mz N E T sg=true) : ∀ t:ℝ,0≤t→t≤T→F0 cz bz mz (1/2+(t:ℂ)*I)≠0:=by
 intro t ht0 htT;simp only[cert,Bool.and_eq_true,decide_eq_true_eq] at hc;obtain ⟨⟨⟨⟨⟨⟨hrel,hN⟩,hall⟩,hne⟩,hE⟩,hT⟩,hrun⟩:=hc;have hN':∀ i<N,nOK (i+1)=true:=by
  intro i hi;simp only[List.all_eq_true,List.mem_range] at hN;exact hN i hi
 have hE':1/(Q:ℝ)+(totK sg:ℝ)*(εq:ℝ)≤(E:ℝ):=by
  have:=(Rat.cast_le (K:=ℝ)).mpr hE;push_cast at this;exact this
 have hT':(T:ℝ)≤(totT sg:ℝ):=by exact_mod_cast hT
 refine run_sound hrel hN' sg 0 (z0s N) (1/Q) hall hrun (by simpa using apx_init hN') hE' le_rfl hne t (by simpa using ht0) (by simp;linarith)
theorem D_conj' (s:ℂ) (n:ℕ):D (conj s) n=conj (D s n):=by
 have harg:(n:ℂ).arg≠Real.pi:=by rw[Complex.natCast_arg];exact Real.pi_pos.ne
 rw[D,D,← map_neg,Complex.cpow_conj _ _ harg,Complex.conj_natCast]
theorem D2_conj (s:ℂ) (n:ℕ):D2 (conj s) n=conj (D2 s n):=by
 simp only[D2,D_conj',map_add,map_sub,map_mul,map_ofNat]
theorem gq_cjL (l:List (ℤ×ℤ)) (n:ℕ):gq (cjL l) n=cjZ (gq l n):=by
 simp only[gq,cjL,List.length_map];conv_lhs=>rw[show ((0:ℤ),(0:ℤ))=cjZ (0,0) by simp[cjZ]]
 rw[List.getD_map]
theorem gc_cjZ (z:ℤ×ℤ):gc (cjZ z)=conj (gc z):=by
 apply Complex.ext<;>simp[gc,cjZ]
theorem R_conj (bz:List (ℤ×ℤ)) (P:ℕ) (s:ℂ) (k:ℕ) : R (bfun bz) P (conj s) k=conj (R (bfun (cjL bz)) P s k):=by
 simp only[R,map_sum,map_mul,bfun,gq_cjL,gc_cjZ,Complex.conj_conj,D2_conj]
theorem F0_conj (cz bz:List (ℤ×ℤ)) (mz:ℤ×ℤ) (s:ℂ) : F0 cz bz mz (conj s)=conj (F0 (cjL cz) (cjL bz) (cjZ mz) s):=by
 simp only[F0,map_add,gc_cjZ,Complex.conj_conj,Complex.conj_tsum,cjL,List.length_map];congr 1;exact tsum_congr fun k=>by rw[R_conj];rfl
theorem cert_sound2 {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} {N:ℕ} {E T:ℚ} {sg sg':List (ℕ×ℕ×ℕ)} (hc:cert cz bz mz N E T sg=true) (hc':cert (cjL cz) (cjL bz) (cjZ mz) N E T sg'=true) : ∀ t:ℝ,|t|≤T→F0 cz bz mz (1/2+(t:ℂ)*I)≠0:=by
 intro t ht;rcases le_total 0 t with h0 | h0
 ·exact cert_sound hc t h0 (le_of_abs_le ht)
 ·have hu:=cert_sound hc' (-t) (by linarith) (by rw[abs_le] at ht;linarith)
  have e:(1/2+(t:ℂ)*I)=conj (1/2+((-t:ℝ):ℂ)*I):=by
   apply Complex.ext<;>simp
  rw[e,F0_conj];intro h0';exact hu ((map_eq_zero _).mp h0')
theorem rep_F0 {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} (hrel:relOK cz bz mz=true) {F:ℂ→ℂ} {V:Set ℂ} {Rad:ℝ} (hVo:IsOpen V) (hVc:IsPreconnected V) (hV:∀ s∈V,0<s.re∧‖s‖<Rad) (hF:DifferentiableOn ℂ F V) {z₀:ℂ} (hz₀:z₀∈V) (hFL:∀ᶠ s in 𝓝 z₀,F s=LSeries (afun cz) s∧1<s.re∧LSeriesSummable (afun cz) s) : ∀ s∈V,F s=F0 cz bz mz s:=by
 obtain ⟨_,hP,hb0,ha1,hrec,hper⟩:=rel_facts hrel;exact rep hVo hVc hV hF hz₀ hFL ha1 hrec hb0 hper hP
end ModSixteenLowEngine

namespace ModSixteenLowCert
open ModSixteenLowEngine

def czEta:List (ℤ×ℤ):=[(-2,0),(2,0)]
def bzEta:List (ℤ×ℤ):=[(0,0),(1,0)]
def mzEta:ℤ×ℤ:=(1,0)
def sgEta:List (ℕ×ℕ×ℕ):=[(12,3,2),(12,3,2),(24,3,4),(12,3,4),(12,4,4),(12,5,6),(6,5,8),(48,6,8),(48,5,8),(12,3,5),(11,4,8),(12,5,10),(12,6,16),(12,7,16),(12,8,18),(6,8,20),(12,9,20)]
set_option maxRecDepth 100000 in
def certEta : PLift (cert czEta bzEta mzEta 49 (1 / 10 ^ 7) (14) sgEta = true) :=
  ⟨by decide +kernel⟩

def czC4:List (ℤ×ℤ):=[(0,0),(2,0),(0,0),(-2,0)]
def bzC4:List (ℤ×ℤ):=[(0,0),(1,0),(2,0),(1,0)]
def mzC4:ℤ×ℤ:=(1,0)
def sgC4:List (ℕ×ℕ×ℕ):=[(23,3,2),(12,3,2),(6,3,3),(5,4,3),(6,5,4),(12,6,6)]
set_option maxRecDepth 100000 in
def certC4 : PLift (cert czC4 bzC4 mzC4 25 (1 / 10 ^ 7) (29 / 5) sgC4 = true) :=
  ⟨by decide +kernel⟩

def czC8e:List (ℤ×ℤ):=[(0,0),(1,0),(0,0),(-1,0),(0,0),(-1,0),(0,0),(1,0)]
def bzC8e:List (ℤ×ℤ):=[(0,0),(1,0),(2,0),(2,0),(2,0),(1,0),(0,0),(0,0)]
def mzC8e:ℤ×ℤ:=(0,0)
def sgC8e:List (ℕ×ℕ×ℕ):=[(12,4,2),(48,4,3),(4,3,2),(4,4,3),(3,5,3),(7,7,3),(14,8,3)]
set_option maxRecDepth 100000 in
def certC8e : PLift (cert czC8e bzC8e mzC8e 25 (1 / 10 ^ 7) (47 / 10) sgC8e = true) :=
  ⟨by decide +kernel⟩

def czC8o:List (ℤ×ℤ):=[(0,0),(1,0),(0,0),(1,0),(0,0),(-1,0),(0,0),(-1,0)]
def bzC8o:List (ℤ×ℤ):=[(0,0),(0,0),(0,0),(1,0),(2,0),(2,0),(2,0),(1,0)]
def mzC8o:ℤ×ℤ:=(1,0)
def sgC8o:List (ℕ×ℕ×ℕ):=[(14,3,2),(7,3,2),(6,4,2),(6,5,2),(7,6,3),(14,7,3)]
set_option maxRecDepth 100000 in
def certC8o : PLift (cert czC8o bzC8o mzC8o 25 (1 / 10 ^ 7) (17 / 5) sgC8o = true) :=
  ⟨by decide +kernel⟩

def czC16e:List (ℤ×ℤ):=[(0,0),(1,0),(0,0),(0,-1),(0,0),(0,1),(0,0),(-1,0),(0,0),(-1,0),(0,0),(0,1),(0,0),(0,-1),(0,0),(1,0)]
def bzC16e:List (ℤ×ℤ):=[(0,0),(1,0),(2,0),(3,-1),(4,-2),(5,-2),(6,-2),(6,-2),(6,-2),(5,-2),(4,-2),(3,-1),(2,0),(1,0),(0,0),(0,0)]
def mzC16e:ℤ×ℤ:=(0,0)
def sgC16e:List (ℕ×ℕ×ℕ):=[(48,5,2),(9,4,2),(9,5,2),(4,5,2),(4,6,2),(18,8,2)]
set_option maxRecDepth 100000 in
def certC16e : PLift (cert czC16e bzC16e mzC16e 33 (1 / 10 ^ 7) (13 / 5) sgC16e = true) :=
  ⟨by decide +kernel⟩

def sgC16ec:List (ℕ×ℕ×ℕ):=[(48,5,2),(9,3,2)]
set_option maxRecDepth 100000 in
def certC16ec : PLift (cert (cjL czC16e) (cjL bzC16e) (cjZ mzC16e) 33 (1 / 10 ^ 7) (13 / 5) sgC16ec = true) :=
  ⟨by decide +kernel⟩

def czC16o:List (ℤ×ℤ):=[(0,0),(1,0),(0,0),(0,1),(0,0),(0,1),(0,0),(1,0),(0,0),(-1,0),(0,0),(0,-1),(0,0),(0,-1),(0,0),(-1,0)]
def bzC16o:List (ℤ×ℤ):=[(0,0),(0,-1),(0,-2),(0,-2),(0,-2),(0,-1),(0,0),(1,1),(2,2),(2,3),(2,4),(2,4),(2,4),(2,3),(2,2),(1,1)]
def mzC16o:ℤ×ℤ:=(1,1)
def sgC16o:List (ℕ×ℕ×ℕ):=[(24,4,2)]
set_option maxRecDepth 100000 in
def certC16o : PLift (cert czC16o bzC16o mzC16o 33 (1 / 10 ^ 7) (3 / 2) sgC16o = true) :=
  ⟨by decide +kernel⟩

def sgC16oc:List (ℕ×ℕ×ℕ):=[(12,4,2),(12,5,2),(12,6,2),(12,7,2),(12,8,2),(6,8,2),(6,9,2),(12,10,2)]
set_option maxRecDepth 100000 in
def certC16oc : PLift (cert (cjL czC16o) (cjL bzC16o) (cjZ mzC16o) 33 (1 / 10 ^ 7) (3 / 2) sgC16oc = true) :=
  ⟨by decide +kernel⟩

end ModSixteenLowCert

namespace ModSixteenLowFinal
open Complex ModSixteenLowEngine ModSixteenLowCert Filter Topology

theorem cjL_cjL (l:List (ℤ×ℤ)):cjL (cjL l)=l:=by
 simp[cjL,cjZ,Function.comp_def]
theorem cjZ_cjZ (z:ℤ×ℤ):cjZ (cjZ z)=z:=by simp[cjZ]
theorem near_re {z:ℂ} (hz:1<z.re):∀ᶠ s in 𝓝 z,1<s.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
theorem crit_mem {t:ℝ} (ht:|t|≤14):‖(1/2+(t:ℂ)*I)‖<20:=by
 have h1:‖(1/2+(t:ℂ)*I)‖≤1/2+|t|:=(norm_add_le _ _).trans (by simp)
 linarith
theorem ne_zero_of_cert {q:ℕ} [NeZero q] (ψ:DirichletCharacter ℂ q) (hψ:ψ≠1) {cz bz:List (ℤ×ℤ)} {mz:ℤ×ℤ} {N:ℕ} {E T:ℚ} {sg sg':List (ℕ×ℕ×ℕ)} (hc:cert cz bz mz N E T sg=true) (hc':cert (cjL cz) (cjL bz) (cjZ mz) N E T sg'=true) (hT:T≤14) (dn:ℂ) (hval:∀ n:ℕ,afun cz n=dn*ψ n) {t:ℝ} (ht:|t|≤T) : ψ.LFunction (1/2+(t:ℂ)*I)≠0:=by
 have hrel:relOK cz bz mz=true:=by
  simp only[cert,Bool.and_eq_true] at hc;exact hc.1.1.1.1.1.1
 have hT':(T:ℝ)≤14:=by exact_mod_cast hT
 have hF:=rep_F0 hrel (V:={s:ℂ | 0<s.re} ∩ Metric.ball 0 20) (Rad:=20) (F:=fun s=>dn*ψ.LFunction s) ((isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball) ((convex_halfSpace_re_gt 0).inter (convex_ball 0 20)).isPreconnected (fun s hs=>⟨hs.1,by simpa using hs.2⟩) ((DirichletCharacter.differentiable_LFunction hψ).const_mul dn).differentiableOn (z₀:=2) ⟨by simp,by norm_num⟩ ?_
 ·intro h0
  have:=hF (1/2+(t:ℂ)*I) ⟨by simp,by simpa using crit_mem (ht.trans hT')⟩
  simp only[h0,mul_zero] at this;exact cert_sound2 hc hc' t ht this.symm
 ·filter_upwards [near_re (z:=2) (by simp)] with s hs
  have hb:∀ n≠0,‖afun cz n‖≤‖dn‖:=fun n _=>by
   rw[hval,norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
  refine ⟨?_,hs,LSeriesSummable_of_bounded_of_one_lt_re hb hs⟩;rw[DirichletCharacter.LFunction_eq_LSeries ψ hs,← LSeries_smul];exact (LSeries_congr (fun {n} _=>by rw[hval];rfl) s).symm
theorem gc_eq (c:ℤ×ℤ):gc c=(c.1:ℂ)+(c.2:ℂ)*I := Complex.ext (by simp[gc]) (by simp[gc])
theorem afun_eta (n:ℕ) : afun czEta n=4*(1:DirichletCharacter ℂ 2) n-2*(1:ℕ→ℂ) n:=by
 have h:=Nat.mod_two_eq_zero_or_one n;have hc:((n:ℕ):ZMod 2)=((n % 2:ℕ):ZMod 2):=(ZMod.natCast_mod n 2).symm;simp only[afun,gq,czEta,List.length_cons,List.length_nil,Pi.one_apply,gc_eq];rcases h with h | h<;>rw[hc,h]
 ·simp[MulChar.map_zero]
 ·simp;norm_num
theorem riemannZeta_ne_zero_of_abs_im_le_14 {t:ℝ} (ht:|t|≤14) : riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)≠0:=by
 set V₁:Set ℂ:={s:ℂ | 0<s.re} ∩ Metric.ball 0 20 ∩ {s:ℂ | 0<s.im};set V₃:Set ℂ:={s:ℂ | 0<s.re} ∩ {s:ℂ | s.re<1} ∩ Metric.ball 0 20;have hre:IsOpen {s:ℂ | (0:ℝ)<s.re}:=isOpen_lt continuous_const Complex.continuous_re;have hrel:relOK czEta bzEta mzEta=true:=by decide
 have hb1:‖(1/2+I:ℂ)‖<20:=by simpa using crit_mem (t:=1) (by simp)
 have hm₁:(1/2+I:ℂ)∈V₁:=⟨⟨by simp,by simpa using hb1⟩,by simp⟩
 have hm₃:(1/2+I:ℂ)∈V₃:=⟨⟨by simp,by simp;norm_num⟩,by simpa using hb1⟩
 have hz:(2+I:ℂ)∈V₁:=by
  refine ⟨⟨by simp,?_⟩,by simp⟩
  have:‖(2+I:ℂ)‖≤3:=(norm_add_le _ _).trans (by simp;norm_num)
  simp only[Metric.mem_ball,dist_zero_right];linarith
 have hF:=rep_F0 hrel (V:=V₁ ∪ V₃) (Rad:=20) (F:=fun s=>4*DirichletCharacter.LFunctionTrivChar 2 s-2*riemannZeta s) (((hre.inter Metric.isOpen_ball).inter (isOpen_lt continuous_const Complex.continuous_im)).union ((hre.inter (isOpen_lt Complex.continuous_re continuous_const)).inter Metric.isOpen_ball)) ((((convex_halfSpace_re_gt 0).inter (convex_ball 0 20)).inter (convex_halfSpace_im_gt 0)).isPreconnected.union (1/2+I) hm₁ hm₃ (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).inter (convex_ball 0 20)).isPreconnected) (fun s hs=>by
   rcases hs with ⟨⟨h1,h2⟩,-⟩ | ⟨⟨h1,-⟩,h2⟩<;>exact ⟨h1,by simpa using h2⟩)
  (fun s hs=>by
   have hs1:s≠1:=by
    rintro rfl;rcases hs with ⟨-,h⟩ | ⟨⟨-,h⟩,-⟩<;>simp at h
   exact (((DirichletCharacter.differentiableAt_LFunction _ s (Or.inl hs1)).const_mul 4).sub ((differentiableAt_riemannZeta hs1).const_mul 2)).differentiableWithinAt)
  (z₀:=2+I) (Or.inl hz) ?_
 ·intro h0
  have hs:(1/2+(t:ℂ)*I)∈V₁ ∪ V₃ := Or.inr ⟨⟨by simp,by simp;norm_num⟩,by simpa using crit_mem ht⟩
  have h1:=hF _ hs;have hs1:(1/2+(t:ℂ)*I)≠1:=fun h=>by
   have:=congrArg Complex.re h;simp at this
  rw[DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1,h0] at h1;simp only[mul_zero,sub_zero] at h1;have hc:cert (cjL czEta) (cjL bzEta) (cjZ mzEta) 49 (1/10^7) 14 sgEta=true:=by
   rw[show cjL czEta=czEta by decide,show cjL bzEta=bzEta by decide, show cjZ mzEta=mzEta by decide]
   exact certEta.down
  exact cert_sound2 certEta.down hc t ht h1.symm
 ·filter_upwards [near_re (z:=2+I) (by simp)] with s hs
  have h1:=(DirichletCharacter.LSeriesSummable_iff (by norm_num:(2:ℕ)≠0) (1:DirichletCharacter ℂ 2)).2 hs
  have h2:LSeriesSummable (1:ℕ→ℂ) s:=LSeriesSummable_one_iff.mpr hs;have hb:∀ n≠0,‖afun czEta n‖≤2:=fun n _=>by
   have h:=Nat.mod_two_eq_zero_or_one n;simp only[afun,gq,czEta,List.length_cons,List.length_nil,gc_eq];rcases h with h | h<;>rw[h]<;>simp
  refine ⟨?_,hs,LSeriesSummable_of_bounded_of_one_lt_re hb hs⟩;rw[LSeries_congr (g:=(4:ℂ)•(fun n:ℕ=>(1:DirichletCharacter ℂ 2) n)-(2:ℂ)•1) (fun {n} _=>by rw[afun_eta];rfl) s,LSeries_sub (h1.smul 4) (h2.smul 2),LSeries_smul, LSeries_smul,LSeries_one_eq_riemannZeta hs,← DirichletCharacter.LFunction_eq_LSeries _ hs]
/-! Characters mod 16. -/

theorem units16 (z w:ZMod 16) (h:z*w=1) : z=1∨z=5∨z=9∨z=13∨z=15∨z=11∨z=7∨z=3:=by
 revert z w;decide
theorem vals16 (χ:DirichletCharacter ℂ 16) : χ 9=χ 5^2∧χ 13=χ 5^3∧χ 11=χ 15*χ 5∧χ 7=χ 15*χ 5^2 ∧ χ 3=χ 15*χ 5^3∧χ 15^2=1∧χ 5^4=1:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·rw[← map_pow];rfl
 ·rw[← map_pow];rfl
 ·rw[← map_mul];rfl
 ·rw[← map_pow,← map_mul];rfl
 ·rw[← map_pow,← map_mul];rfl
 ·rw[← map_pow,show (15:ZMod 16)^2=1 by decide,map_one]
 ·rw[← map_pow,show (5:ZMod 16)^4=1 by decide,map_one]
theorem eq_of_vals (χ χ':DirichletCharacter ℂ 16) (h15:χ 15=χ' 15) (h5:χ 5=χ' 5) : χ=χ':=by
 obtain ⟨a1,a2,a3,a4,a5,-⟩:=vals16 χ;obtain ⟨b1,b2,b3,b4,b5,-⟩:=vals16 χ';refine MulChar.ext fun u=>?_
 rcases units16 _ _ u.mul_inv with h | h | h | h | h | h | h | h<;>rw[h] <;>
  simp only[map_one,a1,a2,a3,a4,a5,b1,b2,b3,b4,b5,h15,h5]
theorem sq_one {z:ℂ} (h:z^2=1):z=1∨z=-1:=by
 have:(z-1)*(z+1)=0:=by linear_combination h
 rcases mul_eq_zero.mp this with h | h
 ·left;linear_combination h
 ·right;linear_combination h
theorem four_one {z:ℂ} (h:z^4=1):z=1∨z=-1∨z=I∨z=-I:=by
 have:(z-1)*(z+1)*((z-I)*(z+I))=0:=by
  linear_combination h-(z^2-1)*Complex.I_sq
 rcases mul_eq_zero.mp this with h | h
 ·rcases mul_eq_zero.mp h with h | h
  ·left;linear_combination h
  ·right;left;linear_combination h
 ·rcases mul_eq_zero.mp h with h | h
  ·right;right;left;linear_combination h
  ·right;right;right;linear_combination h
theorem dvd_of_ker {n:ℕ} [NeZero n] (χ:DirichletCharacter ℂ n) {d:ℕ} (hd:d∣n) (h:∀ z w:ZMod n,(ZMod.cast z:ZMod d)=1→z*w=1→χ z=1):χ.conductor∣d:=by
 refine (χ.mem_conductorSet_iff_conductor_dvd hd).1 ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).2 fun u hu=>?_)
 rw[MonoidHom.mem_ker] at hu ⊢;have hv:=congrArg Units.val hu;rw[ZMod.unitsMap_val,Units.val_one] at hv;exact Units.ext (by rw[MulChar.coe_toUnitHom,Units.val_one];exact h _ _ hv u.mul_inv)
theorem apply_eq_one {n:ℕ} [NeZero n] (χ:DirichletCharacter ℂ n) {a:ℤ} (ha:IsCoprime a (n:ℤ)) {m:ℕ} (hm:χ.conductor∣m) (h:(m:ℤ)∣a-1) : χ (a:ZMod n)=1:=by
 rw[← χ.primitiveCharacter_apply_of_isCoprime ha, show ((a:ℤ):ZMod χ.conductor)=((1:ℤ):ZMod χ.conductor) from (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 ((Int.natCast_dvd_natCast.2 hm).trans h)),Int.cast_one,map_one]
theorem prim_odd (χ:DirichletCharacter ℂ 16) (n:ℕ) (hn:n % 2=1) : χ.primitiveCharacter n=χ n:=by
 have hc:Nat.Coprime n 16:=by
  have:Nat.Coprime n 2:=Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hn);simpa using this.pow_right 4
 have h:=χ.primitiveCharacter_apply_of_isCoprime (a:=(n:ℤ)) (by rw[Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast];exact hc)
 simpa using h
theorem prim_even {χ:DirichletCharacter ℂ 16} (h2:2∣χ.conductor) (n:ℕ) (hn:n % 2=0) : χ.primitiveCharacter n=0:=by
 refine MulChar.map_nonunit _ fun hu=>?_
 have hc:=(ZMod.isUnit_iff_coprime n χ.conductor).mp hu;exact absurd (Nat.Coprime.coprime_dvd_right h2 hc) (by
  rw[Nat.coprime_two_right];simp[Nat.odd_iff,hn])
theorem hval16 (χ:DirichletCharacter ℂ 16) (h2:2∣χ.conductor) (cz:List (ℤ×ℤ)) (hlen:cz.length∣16) (dn:ℂ) (htab:∀ r<16,gc (cz.getD (r % cz.length) (0,0))=if r % 2=1 then dn*χ r else 0) : ∀ n,afun cz n=dn*χ.primitiveCharacter n:=by
 intro n;have hr:=htab (n % 16) (Nat.mod_lt _ (by norm_num))
 rw[Nat.mod_mod_of_dvd n hlen,Nat.mod_mod_of_dvd n (by norm_num:2∣16), ZMod.natCast_mod] at hr
 rw[afun,gq,hr];split_ifs with h
 ·rw[prim_odd χ n h]
 ·rw[prim_even h2 n (by omega),mul_zero]
theorem cond_cases (χ:DirichletCharacter ℂ 16) (hχ:χ≠1) : (χ 5=1∧χ 15=-1∧χ.conductor=4)∨(χ 5=-1∧(χ 15=1∨χ 15=-1)∧χ.conductor=8) ∨ ((χ 5=I∨χ 5=-I)∧(χ 15=1∨χ 15=-1)∧χ.conductor=16):=by
 obtain ⟨a9,a13,-,-,-,a15,a5⟩:=vals16 χ;have hdvd:χ.conductor∣16:=χ.conductor_dvd_level;have hc1:χ.conductor≠1:=fun h=>hχ ((χ.eq_one_iff_conductor_eq_one).2 h)
 have hle:χ.conductor≤16:=Nat.le_of_dvd (by norm_num) hdvd
 have one15:(1:DirichletCharacter ℂ 16) 15=1 := MulChar.one_apply (IsUnit.of_mul_eq_one (15:ZMod 16) (by decide))
 have one5:(1:DirichletCharacter ℂ 16) 5=1 := MulChar.one_apply (IsUnit.of_mul_eq_one (13:ZMod 16) (by decide))
 have ap:=fun (a:ℤ) (m:ℕ) (ha:IsCoprime a 16) (hm:χ.conductor∣m) (h:(m:ℤ)∣a-1) =>
  apply_eq_one χ (a:=a) (by simpa using ha) hm h
 rcases four_one a5 with h5 | h5 | h5 | h5
 ·have h15:χ 15=-1:=(sq_one a15).resolve_left fun h =>
   hχ (eq_of_vals χ 1 (by rw[h,one15]) (by rw[h5,one5]))
  have h4:χ.conductor∣4:=dvd_of_ker χ (by norm_num) fun z w hz hw=>by
   have key:∀ z w:ZMod 16,(ZMod.cast z:ZMod 4)=1→z*w=1 → z=1∨z=5∨z=9∨z=13:=by decide
   rcases key z w hz hw with rfl | rfl | rfl | rfl
   ·exact map_one χ
   ·exact h5
   ·rw[a9,h5];norm_num
   ·rw[a13,h5];norm_num
  have h2:¬ χ.conductor∣2:=fun h=>by
   have:=ap 15 2 (by norm_num[Int.isCoprime_iff_gcd_eq_one]) h (by norm_num)
   rw[show ((15:ℤ):ZMod 16)=15 by decide,h15] at this;norm_num at this
  refine Or.inl ⟨h5,h15,?_⟩;have hle4:χ.conductor≤4:=Nat.le_of_dvd (by norm_num) h4
  interval_cases h:χ.conductor<;>simp_all
 ·have h8:χ.conductor∣8:=dvd_of_ker χ (by norm_num) fun z w hz hw=>by
   have key:∀ z w:ZMod 16,(ZMod.cast z:ZMod 8)=1→z*w=1→z=1∨z=9:=by decide
   rcases key z w hz hw with rfl | rfl
   ·exact map_one χ
   ·rw[a9,h5];norm_num
  have h4:¬ χ.conductor∣4:=fun h=>by
   have:=ap 5 4 (by norm_num[Int.isCoprime_iff_gcd_eq_one]) h (by norm_num)
   rw[show ((5:ℤ):ZMod 16)=5 by decide,h5] at this;norm_num at this
  refine Or.inr (Or.inl ⟨h5,sq_one a15,?_⟩);have hle8:χ.conductor≤8:=Nat.le_of_dvd (by norm_num) h8
  interval_cases h:χ.conductor<;>simp_all
 all_goals
  have h8:¬ χ.conductor∣8:=fun h=>by
   have:=ap 9 8 (by norm_num[Int.isCoprime_iff_gcd_eq_one]) h (by norm_num)
   rw[show ((9:ℤ):ZMod 16)=9 by decide,a9,h5] at this
   simp at this;norm_num at this
  refine Or.inr (Or.inr ⟨by simp[h5],sq_one a15,?_⟩)
  interval_cases h:χ.conductor<;>simp_all
theorem prim_ne_one {n:ℕ} [NeZero n] {χ:DirichletCharacter ℂ n} (hc:χ.conductor≠1) [NeZero χ.conductor]:χ.primitiveCharacter≠1:=by
 intro h;have h1:=χ.primitiveCharacter_isPrimitive;rw[h,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at h1;exact hc h1.symm
noncomputable def ZF16 (χ:DirichletCharacter ℂ 16):ℝ := if χ 5=1 then 5.8 else if χ 5=-1 then (if χ 15=1 then 4.7 else 3.4) else if χ 15=1 then 2.6 else 1.5
noncomputable def TH16 (χ:DirichletCharacter ℂ 16):ℝ := if χ 5=1 then 5.8 else if χ 5=-1 then (if χ 15=1 then 4.7 else 3.4) else if χ 15=1 then 2.6 else 2
noncomputable def PN16 (χ:DirichletCharacter ℂ 16):ℝ := if χ 5=1∨χ 5=-1∨χ 15=1 then 0 else 16/3
theorem cdist:(1:ℂ)≠-1∧I≠1∧I≠-1∧-I≠1∧-I≠-1∧I≠-I:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>simp[Complex.ext_iff]<;>norm_num
theorem zf16 (χ:DirichletCharacter ℂ 16) (hχ:χ≠1) [NeZero χ.conductor] {t:ℝ} (ht:|t|≤ZF16 χ):χ.primitiveCharacter.LFunction (1/2+(t:ℂ)*I)≠0:=by
 obtain ⟨a9,a13,a11,a7,a3,-,-⟩:=vals16 χ;obtain ⟨d1,d2,d3,d4,d5,d6⟩:=cdist;have hp:χ.conductor≠1:=fun h=>hχ ((χ.eq_one_iff_conductor_eq_one).2 h)
 have hψ:=prim_ne_one hp (χ:=χ);rcases cond_cases χ hχ with ⟨h5,h15,hc⟩ | ⟨h5,h15 | h15,hc⟩ | ⟨h5 | h5,h15 | h15,hc⟩
 ·have ht':|t|≤5.8:=by simpa[ZF16,h5] using ht
  refine ne_zero_of_cert _ hψ certC4.down certC4.down (by norm_num) 2 (hval16 χ (by rw[hc];norm_num) _ (by decide) 2 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC4,gc_eq,a3,a7,a9,a11,a13,h15,h5]
 ·have ht':|t|≤4.7:=by simpa[ZF16,h5,h15,d1.symm] using ht
  refine ne_zero_of_cert _ hψ certC8e.down certC8e.down (by norm_num) 1 (hval16 χ (by rw[hc];norm_num) _ (by decide) 1 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC8e,gc_eq,a3,a7,a9,a11,a13,h15,h5,pow_succ]
 ·have ht':|t|≤3.4:=by simpa[ZF16,h5,h15,d1.symm,d1] using ht
  refine ne_zero_of_cert _ hψ certC8o.down certC8o.down (by norm_num) 1 (hval16 χ (by rw[hc];norm_num) _ (by decide) 1 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC8o,gc_eq,a3,a7,a9,a11,a13,h15,h5,pow_succ]
 ·have ht':|t|≤2.6:=by simpa[ZF16,h5,h15,d2,d3] using ht
  refine ne_zero_of_cert _ hψ certC16e.down certC16ec.down (by norm_num) 1 (hval16 χ (by rw[hc];norm_num) _ (by decide) 1 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC16e,gc_eq,a3,a7,a9,a11,a13,h15,h5,pow_succ]
 ·have ht':|t|≤1.5:=by simpa[ZF16,h5,h15,d2,d3,d1.symm] using ht
  refine ne_zero_of_cert _ hψ certC16o.down certC16oc.down (by norm_num) 1 (hval16 χ (by rw[hc];norm_num) _ (by decide) 1 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC16o,gc_eq,a3,a7,a9,a11,a13,h15,h5,pow_succ]
 ·have ht':|t|≤2.6:=by simpa[ZF16,h5,h15,d4,d5] using ht
  have hc':cert (cjL (cjL czC16e)) (cjL (cjL bzC16e)) (cjZ (cjZ mzC16e)) 33 (1/10^7) (13/5) sgC16e=true:=by
   rw[cjL_cjL,cjL_cjL,cjZ_cjZ];exact certC16e.down
  refine ne_zero_of_cert _ hψ certC16ec.down hc' (by norm_num) 1 (hval16 χ (by rw[hc];norm_num) _ (by decide) 1 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC16e,cjL,cjZ,gc_eq,a3,a7,a9,a11,a13,h15,h5,pow_succ]
 ·have ht':|t|≤1.5:=by simpa[ZF16,h5,h15,d4,d5,d1.symm] using ht
  have hc':cert (cjL (cjL czC16o)) (cjL (cjL bzC16o)) (cjZ (cjZ mzC16o)) 33 (1/10^7) (3/2) sgC16o=true:=by
   rw[cjL_cjL,cjL_cjL,cjZ_cjZ];exact certC16o.down
  refine ne_zero_of_cert _ hψ certC16oc.down hc' (by norm_num) 1 (hval16 χ (by rw[hc];norm_num) _ (by decide) 1 fun r hr=>?_) (le_of_le_of_eq ht' (by norm_num))
  interval_cases r<;>simp[czC16o,cjL,cjZ,gc_eq,a3,a7,a9,a11,a13,h15,h5,pow_succ]
theorem cond14 (χ:DirichletCharacter ℂ 14) (hχ:χ≠1):χ.conductor=7:=by
 have h7:χ.conductor∣7:=dvd_of_ker χ (by norm_num) fun z w hz hw=>by
  have key:∀ z w:ZMod 14,(ZMod.cast z:ZMod 7)=1→z*w=1→z=1:=by decide
  rw[key z w hz hw,map_one]
 rcases (Nat.dvd_prime (by norm_num)).1 h7 with h | h
 ·exact absurd ((χ.eq_one_iff_conductor_eq_one).2 h) hχ
 ·exact h
theorem zf7 {m:ℕ} [NeZero m] (hm:m=7) (ψ:DirichletCharacter ℂ m) (hψ:ψ≠1) {z:ℂ} (hre:z.re=1/2) (him:|z.im|≤2):ψ.LFunction z≠0:=by
 subst hm;exact ModSevenLowFinal.LFunction_ne_zero_low ψ hψ z hre him
end ModSixteenLowFinal

noncomputable section

namespace ModSixteenSharpTail

open Real Complex Finset ArithmeticFunction MeasureTheory
open Conjectures.Goldbach.GmUnsmoothPsiApAux

def zeroTailPart2 (d:ℕ) (T₀ U Nlo:ℝ):ℝ := (1/π)*(Real.log ((d:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + (0.35*Real.log (d:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀-Nlo/T₀
lemma integral_nUpper_div_sq_from_T0 (d:ℕ) (hd:1≤d) {T₀ U:ℝ} (hT₀:2≤T₀) (hU:T₀≤U) : ∫ v in T₀..U,nUpper d v/v^2 ≤ (1/π)*(Real.log ((d:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + (0.35*Real.log (d:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀:=by
 have hd0:(0:ℝ)<(d:ℝ):=by exact_mod_cast hd
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 let c0:=Real.log ((d:ℝ)/(2*π*rexp 1));let c1:=0.35*Real.log (d:ℝ)+6.5;have hsplit:∀ v∈Set.Icc T₀ U,nUpper d v/v^2 = (c0/π)*(1/v)+(1/π)*(Real.log v/v) + c1*(1/v^2)+0.35*(Real.log v/v^2):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log ((d:ℝ)*v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show (d:ℝ)*v/(2*π*rexp 1) = ((d:ℝ)/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  have hlog2:Real.log ((d:ℝ)*v)=Real.log (d:ℝ)+Real.log v := Real.log_mul hd0.ne' hv0.ne';unfold nUpper;rw[hlog1,hlog2];dsimp [c0,c1];field_simp[hv0.ne'];ring
 have i1:IntervalIntegrable (fun v=>(c0/π)*(1/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i2:IntervalIntegrable (fun v=>(1/π)*(Real.log v/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i3:IntervalIntegrable (fun v=>c1*(1/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have i4:IntervalIntegrable (fun v=>0.35*(Real.log v/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have heq_int:∫ v in T₀..U,nUpper d v/v^2 = ∫ v in T₀..U,(c0/π)*(1/v)+(1/π)*(Real.log v/v) + c1*(1/v^2)+0.35*(Real.log v/v^2) := intervalIntegral.integral_congr (fun v hv=>by rw[Set.uIcc_of_le hU] at hv;exact hsplit v hv)
 rw[heq_int,intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, integral_one_div T₀ U hT₀pos hU,integral_log_div T₀ U hT₀pos hU, ← inv_sub_inv_eq_integral hT₀pos hU,integral_log_div_sq T₀ U (by linarith) hU]
 have hc1_nn:0≤c1:=by
  dsimp [c1];linarith[Real.log_nonneg (by exact_mod_cast hd:(1:ℝ)≤(d:ℝ))]
 have hlogU_nn:0≤1+Real.log U:=by linarith[Real.log_nonneg (by linarith:1≤U)]
 have ht1:0≤c1/U:=div_nonneg hc1_nn hUpos.le;have ht2:0≤0.35*((1+Real.log U)/U):=mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
 have halg:(c0/π)*(Real.log U-Real.log T₀) + (1/π)*((Real.log U^2-Real.log T₀^2)/2) + c1*(1/T₀-1/U)+0.35*((1+Real.log T₀)/T₀-(1+Real.log U)/U) + c1/U+0.35*((1+Real.log U)/U) = (1/π)*(c0*(Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) + c1/T₀+0.35*(1+Real.log T₀)/T₀:=by ring
 dsimp [c0,c1] at halg ht1 ht2 ⊢;linarith
lemma zero_sum_tail_above_T0 {q d:ℕ} [NeZero q] (hq:2≤q) (hqd:q≤d) (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) {T₀ U T Cm Ct Nlo:ℝ} (hT₀:2≤T₀) (hT₀U:T₀≤U) (hU6:6≤U) (hUT:U≤T) (hCm:0≤Cm) (hCmCt:Cm≤Ct) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧DirichletCharacter.LFunction χ s=0) (hNlo:Nlo≤∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T₀),(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)) (w:ℂ→ℝ) (hw2:∀ ρ∈Z,T₀ < |ρ.im|→|ρ.im|≤U → w ρ≤Cm*((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)/|ρ.im|)) (hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w ρ≤Ct*(U^2*(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)/|ρ.im|^3)) : (∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ) ≤ Cm*zeroTailPart2 d T₀ U Nlo+Ct*(zeroSumPart3 d U+U^2*nUpper d T/T^3):=by
 have hd1:1≤d:=by omega
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 have hU2:2≤U:=hT₀.trans hT₀U;have hT2:2≤T:=hU2.trans hUT;have hqdR:(q:ℝ)≤(d:ℝ):=by exact_mod_cast hqd
 have hnUpper_mono:∀ {v:ℝ},2≤v→nUpper q v≤nUpper d v:=by
  intro v hv;unfold nUpper;have hv0:0<v:=by linarith
  have hq0:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
  have h1:Real.log ((q:ℝ)*v/(2*π*rexp 1)) ≤ Real.log ((d:ℝ)*v/(2*π*rexp 1)):=by
   refine Real.log_le_log (by positivity) ?_;gcongr
  have h2:Real.log ((q:ℝ)*v)≤Real.log ((d:ℝ)*v) := Real.log_le_log (by positivity) (by gcongr)
  nlinarith[div_nonneg hv0.le Real.pi_pos.le]
 let m:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)
 let Nle:ℝ→ℝ:=fun v=>∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),m ρ
 have hm_nn:∀ ρ,0 ≤ m ρ:=fun _=>Nat.cast_nonneg _
 have hNle_ub:∀ {v:ℝ},2≤v→v≤T→Nle v≤nUpper d v:=fun hv2 hvT =>
  (zeroCount_le_nUpper χ hχ Z hZ hv2 hvT).trans (hnUpper_mono hv2)
 let Z1:=Z.filter (fun ρ=>|ρ.im|≤T₀)
 let Z2:=Z.filter (fun ρ=>T₀ < |ρ.im|∧|ρ.im|≤U)
 let Z3:=Z.filter (fun ρ=>U < |ρ.im|∧|ρ.im|≤T)
 have hpart_hi:Z.filter (fun ρ=>T₀ < |ρ.im|)=Z2 ∪ Z3:=by
  ext ρ;simp only[Z2,Z3,Finset.mem_union,Finset.mem_filter];constructor
  ·rintro ⟨hρ,hgt⟩
   have him:=((hZ ρ).mp hρ).2.2.1;rcases le_or_gt |ρ.im| U with hU' | hU'
   ·exact Or.inl ⟨hρ,hgt,hU'⟩
   ·exact Or.inr ⟨hρ,hU',him⟩
  ·rintro (⟨hρ,hgt,_⟩ | ⟨hρ,hgt,_⟩)
   ·exact ⟨hρ,hgt⟩
   ·exact ⟨hρ,lt_of_le_of_lt hT₀U hgt⟩
 have hd12:Disjoint Z1 Z2:=by
  rw[Finset.disjoint_left];intro ρ h1 h2;simp only[Z1,Z2,Finset.mem_filter] at h1 h2;linarith
 have hd23:Disjoint Z2 Z3:=by
  rw[Finset.disjoint_left];intro ρ h2 h3;simp only[Z2,Z3,Finset.mem_filter] at h2 h3;linarith
 have hsum_split:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ=(∑ ρ∈Z2,w ρ)+(∑ ρ∈Z3,w ρ):=by
  rw[hpart_hi,Finset.sum_union hd23]
 have hZ2_sum:∑ ρ∈Z2,m ρ=Nle U-Nle T₀:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤U)=Z1 ∪ Z2:=by
   ext ρ;simp only[Z1,Z2,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hU'⟩
    rcases le_or_gt |ρ.im| T₀ with h1 | h1
    ·exact Or.inl ⟨hρ,h1⟩
    ·exact Or.inr ⟨hρ,h1,hU'⟩
   ·rintro (⟨hρ,h1⟩ | ⟨hρ,_,hU'⟩)
    ·exact ⟨hρ,h1.trans hT₀U⟩
    ·exact ⟨hρ,hU'⟩
  have hnu:Nle U=Nle T₀+∑ ρ∈Z2,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U),m ρ=_
   rw[hu,Finset.sum_union hd12]
  linarith
 have hZ2:∑ ρ∈Z2,w ρ ≤ Cm*((Nle U-Nle T₀)/U+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2)):=by
  have hstep1:∑ ρ∈Z2,w ρ≤Cm*∑ ρ∈Z2,m ρ*(1/|ρ.im|):=by
   rw[Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact (hw2 ρ hρZ h1 hU').trans_eq (by ring)
  have hg_cont2:ContinuousOn (fun v:ℝ=>1/v^2) (Set.Icc T₀ U):=fun v hv=>by
   have hv0:v≠0:=by linarith[hv.1]
   exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt
  have hst:∑ ρ∈Z2,m ρ*(1/|ρ.im|) ≤ (∑ ρ∈Z2,m ρ)*(1/U)+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2):=by
   refine stieltjes_sum_le Z2 m (fun ρ _=>hm_nn ρ) T₀ U hT₀U (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v) (fun v=>1/v^2) hg_cont2 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq=>by linarith)
    (fun v=>nUpper d v-Nle T₀)
    ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z1 ∪ Z2.filter (fun ρ=>|ρ.im|<v)⊆Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z1,Z2] at hρ ⊢;rcases hρ with ⟨hρZ,h1⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,h1.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint Z1 (Z2.filter (fun ρ=>|ρ.im|<v)) := Disjoint.mono_right (Finset.filter_subset _ _) hd12
     have hsum_le:Nle T₀+∑ ρ∈Z2.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle T₀+∑ ρ∈Z2.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z1 ∪ Z2.filter (fun ρ=>|ρ.im|<v),m ρ:=(Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (hT₀.trans hv.1) (hv.2.trans hUT)])
  rw[hZ2_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
 have hZ3_sum:∑ ρ∈Z3,m ρ=Nle T-Nle U:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤T)=Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3:=by
   ext ρ;simp only[Z3,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hT'⟩
    rcases le_or_gt |ρ.im| U with hU' | hU'
    ·exact Or.inl ⟨hρ,hU'⟩
    ·exact Or.inr ⟨hρ,hU',hT'⟩
   ·rintro (⟨hρ,hU'⟩ | ⟨hρ,_,hT'⟩)
    ·exact ⟨hρ,hU'.trans hUT⟩
    ·exact ⟨hρ,hT'⟩
  have hd_UT:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) Z3:=by
   rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Z3,Finset.mem_filter] at h1 h3;linarith
  have hnt:Nle T=Nle U+∑ ρ∈Z3,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T),m ρ=_
   rw[hu,Finset.sum_union hd_UT]
  linarith
 have hCt:0≤Ct:=hCm.trans hCmCt;have hZ3:∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3 + ∫ v in U..T,(nUpper d v-Nle U)*(3/v^4))):=by
  have hstep1:∑ ρ∈Z3,w ρ≤Ct*(U^2*∑ ρ∈Z3,m ρ*(1/|ρ.im|^3)):=by
   rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
  have hg_cont4:ContinuousOn (fun v:ℝ=>3/v^4) (Set.Icc U T):=fun v hv=>by
   have hv0:v≠0:=by linarith[hv.1]
   exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt
  have hst:∑ ρ∈Z3,m ρ*(1/|ρ.im|^3) ≤ (∑ ρ∈Z3,m ρ)*(1/T^3)+∫ v in U..T,(nUpper d v-Nle U)*(3/v^4):=by
   refine stieltjes_sum_le Z3 m (fun ρ _=>hm_nn ρ) U T hUT (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v^3) (fun v=>3/v^4) hg_cont4 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq=>by linarith)
    (fun v=>nUpper d v-Nle U)
    ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v) ⊆ Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z3] at hρ ⊢;rcases hρ with ⟨hρZ,hU'⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,hU'.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) (Z3.filter (fun ρ=>|ρ.im|<v)):=by
      rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Finset.mem_filter,Z3] at h1 h3;linarith
     have hsum_le:Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v),m ρ := (Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (hU2.trans hv.1) hv.2])
  rw[hZ3_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
 have hI2_int:∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2) = (∫ v in T₀..U,nUpper d v/v^2)-Nle T₀*(1/T₀-1/U):=by
  have hcont2:ContinuousOn (fun v:ℝ=>nUpper d v/v^2) (Set.Icc T₀ U) := (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))
  have hc_cont2:ContinuousOn (fun v:ℝ=>Nle T₀/v^2) (Set.Icc T₀ U) := continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))
  have hfun:∀ v,(nUpper d v-Nle T₀)*(1/v^2)=nUpper d v/v^2-Nle T₀/v^2:=fun v=>by ring
  simp_rw [hfun];rw[intervalIntegral.integral_sub (hcont2.intervalIntegrable_of_Icc hT₀U) (hc_cont2.intervalIntegrable_of_Icc hT₀U)];have hconst:∫ v in T₀..U,Nle T₀/v^2=Nle T₀*(1/T₀-1/U):=by
   simp_rw [div_eq_mul_inv,intervalIntegral.integral_const_mul,← one_div];rw[← inv_sub_inv_eq_integral hT₀pos hT₀U];ring
  rw[hconst]
 have hI3_int:∫ v in U..T,(nUpper d v-Nle U)*(3/v^4) = 3*(∫ v in U..T,nUpper d v/v^4)-Nle U*(1/U^3-1/T^3):=by
  have hcont4:ContinuousOn (fun v:ℝ=>nUpper d v/v^4) (Set.Icc U T) := (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 4) (fun v hv=>ne_of_gt (pow_pos (by linarith[hv.1]) 4))
  have hc_cont4:ContinuousOn (fun v:ℝ=>Nle U*(3/v^4)) (Set.Icc U T) := continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>ne_of_gt (pow_pos (by linarith[hv.1]) 4)))
  have hfun:∀ v,(nUpper d v-Nle U)*(3/v^4)=3*(nUpper d v/v^4)-Nle U*(3/v^4) := fun v=>by ring
  simp_rw [hfun];rw[intervalIntegral.integral_sub ((hcont4.intervalIntegrable_of_Icc hUT).const_mul 3) (hc_cont4.intervalIntegrable_of_Icc hUT), intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, ← inv_cube_sub_inv_cube_eq_integral hUpos hUT]
 have hn_sq:=integral_nUpper_div_sq_from_T0 d hd1 hT₀ hT₀U;have hn_quart:=integral_nUpper_div_quart d (hq.trans hqd) hU6 hUT;have hNU:0≤Nle U:=Finset.sum_nonneg fun _ _=>hm_nn _
 have hNT:Nle T≤nUpper d T:=hNle_ub hT2 le_rfl;have hcomb:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ ≤ Cm*((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀) + Ct*(3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3):=by
  have hsplit_bnd:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ ≤ Cm*((Nle U-Nle T₀)/U+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2)) + Ct*(U^2*((Nle T-Nle U)/T^3 + ∫ v in U..T,(nUpper d v-Nle U)*(3/v^4))):=by
   rw[hsum_split];exact add_le_add hZ2 hZ3
  have hNu_drop:Cm*(Nle U/U)-Ct*(Nle U/U)≤0:=by
   have:0≤Nle U/U:=div_nonneg hNU hUpos.le;nlinarith only[this,hCmCt]
  have hId : Cm*((Nle U-Nle T₀)/U+((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀*(1/T₀-1/U))) + Ct*(U^2*((Nle T-Nle U)/T^3 + (3*(∫ v in U..T,nUpper d v/v^4)-Nle U*(1/U^3-1/T^3)))) = Cm*((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀) + Ct*(3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3) + (Cm*(Nle U/U)-Ct*(Nle U/U)):=by
   field_simp[hT₀pos.ne',hUpos.ne',hTpos.ne'];ring
  rw[hI2_int,hI3_int] at hsplit_bnd;linarith only[hsplit_bnd,hNu_drop,hId]
 have hNlo_div:Nlo/T₀≤Nle T₀/T₀:=div_le_div_of_nonneg_right hNlo hT₀pos.le;have hNT_div:U^2*Nle T/T^3≤U^2*nUpper d T/T^3:=by gcongr
 have hp2:(∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀≤zeroTailPart2 d T₀ U Nlo:=by
  dsimp [zeroTailPart2];linarith only[hn_sq,hNlo_div]
 have hp3:3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3 ≤ zeroSumPart3 d U+U^2*nUpper d T/T^3:=by
  dsimp [zeroSumPart3];linarith only[hn_quart,hNT_div]
 exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hp2 hCm) (mul_le_mul_of_nonneg_left hp3 hCt))
theorem primitiveCharacter_smooth_split_bound (hGRH:GRHHyp) {q:ℕ} [NeZero q] (hq2:2≤q) (χq:DirichletCharacter ℂ q) (hχq:χq.IsPrimitive) {x y δ T₀ Nlo:ℝ} (hx:340000≤x) (hq_lt:(q:ℝ)<√x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) (hT₀:2≤T₀) (hT₀U:T₀≤2/δ) (hNlo:∀ Z:Finset ℂ, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T₀∧DirichletCharacter.LFunction χq s=0) → Nlo≤∑ ρ∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χq) ρ:ℝ)) : ∃ Zlow:Finset ℂ, (∀ s:ℂ,s∈Zlow↔0<s.re∧s.re<1∧|s.im|≤T₀∧DirichletCharacter.LFunction χq s=0) ∧ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z‖ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ (2/δ) Nlo + (1+δ^2/8)*(zeroSumPart3 q (2/δ)+(2/δ)^2*nUpper q (x^2)/(x^2)^3)) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+5*(Real.log x+2*δ)):=by
 classical
 have hsx_ge:(583:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hx0:0<x:=by linarith only[hx]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ18:δ≤1/18:=hδ_hi.trans (by rw[div_le_iff₀ (by positivity)];linarith only[hsx_ge])
 have hδ12:δ≤1/2:=hδ18.trans (by norm_num)
 have hU36:36≤2/δ:=by rw[le_div_iff₀ hδ0];nlinarith only[hsx_ge,hδ18]
 have hy_pos:0<y:=lt_of_lt_of_le (by positivity) hy_lo
 have hexp_neg:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
 have hy2:2≤y:=by
  have:17/18≤rexp (-δ):=by linarith only[hexp_neg,hδ18]
  nlinarith only[this,hy_lo,hx]
 let T:ℝ:=x^2;have hT2:2≤T:=by dsimp [T];nlinarith only[hx]
 obtain ⟨Z,hZ_mem,hZ_bnd⟩:=smoothed_explicit_sharp hGRH hq2 le_rfl χq hχq hy2 hδ0 hδ12 hT2;let U:=2/δ;have hU_le_sx:U≤√x:=by
  dsimp [U];rw[div_le_iff₀ hδ0];have:=(div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo;linarith only[this]
 have hUT:U≤T:=by
  have hsx_le_x:√x≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only[hx]⟩
  have hx_le_T:x≤T:=by dsimp [T];nlinarith only[hx]
  exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
 have hT₀T:T₀≤T:=hT₀U.trans hUT;let Zlow:=Z.filter (fun ρ=>|ρ.im|≤T₀)
 let Zhi:=Z.filter (fun ρ=>T₀ < |ρ.im|)
 have hZlow_mem:∀ s:ℂ,s∈Zlow↔0<s.re∧s.re<1∧|s.im|≤T₀∧χq.LFunction s=0:=by
  intro s;simp only[Zlow,Finset.mem_filter,hZ_mem];constructor
  ·rintro ⟨⟨h0,h1,_,hz⟩,hle⟩;exact ⟨h0,h1,hle,hz⟩
  ·rintro ⟨h0,h1,hle,hz⟩;exact ⟨⟨h0,h1,hle.trans hT₀T,hz⟩,hle⟩
 refine ⟨Zlow,hZlow_mem,?_⟩;have hZpart:Z=Zlow ∪ Zhi:=by
  ext ρ;simp only[Zlow,Zhi,Finset.mem_union,Finset.mem_filter];constructor
  ·intro hρ;rcases le_or_gt |ρ.im| T₀ with h | h;exact Or.inl ⟨hρ,h⟩;exact Or.inr ⟨hρ,h⟩
  ·rintro (⟨hρ,_⟩ | ⟨hρ,_⟩)<;>exact hρ
 have hZdisj:Disjoint Zlow Zhi:=by
  rw[Finset.disjoint_left];intro ρ h1 h2;simp only[Zlow,Zhi,Finset.mem_filter] at h1 h2;linarith
 have hlog_y_ub:Real.log y+δ-1/8≤Real.log x+2*δ:=by
  have:Real.log y≤Real.log x+δ:=by
   calc Real.log y≤Real.log (x*rexp δ):=Real.log_le_log hy_pos hy_hi
    _=Real.log x+δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only[this,hδ0]
 have hlow_ub:=zeroSum_bound_8 hq2;have hq_le_x:(q:ℝ)≤x:=by
  have hsx_le_x:√x≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only[hx]⟩
  linarith only[hq_lt,hsx_le_x]
 have hgm_tail:=primitiveCharacter_gm_tail (by omega:1≤q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
 have hre_Z:∀ ρ∈Z,ρ.re=1/2:=fun ρ hρ=>by
  rcases (hZ_mem ρ).mp hρ with ⟨h0,h1,_,hzero⟩;exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχq h0 h1 hzero
 let term:ℂ→ℂ:=fun z=>((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z
 let w0:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖
 have hnorm_term:∀ ρ∈Z,‖term ρ‖=√y*w0 ρ:=by
  intro ρ hρ;have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ);dsimp [term,w0];rw[norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz];ring
 have hw2:∀ ρ∈Z,T₀ < |ρ.im|→|ρ.im|≤U → w0 ρ≤(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|):=by
  intro ρ hρ hgt _;have hre:=hre_Z ρ hρ;have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).1;have hnorm:|ρ.im|≤‖ρ‖:=Complex.abs_im_le_norm ρ;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le (by linarith only[hgt,hT₀]) hnorm
  dsimp [w0]
  calc (analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1/‖ρ‖)):=by ring
   _≤(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1/|ρ.im|)):=by gcongr
   _=(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|):=by ring
 have hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w0 ρ≤(1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|^3):=by
  intro ρ hρ hU' _;have hre:=hre_Z ρ hρ;have him:0 < |ρ.im|:=by linarith only[hU',hU36]
  have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).2 him;have hnorm:|ρ.im|≤‖ρ‖:=Complex.abs_im_le_norm ρ;have hUeq:4/δ^2=U^2:=by dsimp [U];ring
  have h_ub:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)≤(1+δ^2/8)*U^2/|ρ.im|^2:=by
   have h1:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)=(1+δ^2/8)*U^2/‖ρ‖^2:=by rw[← hUeq];ring
   rw[h1];gcongr
  have hm':‖mellinKernel δ ρ‖≤(1+δ^2/8)*U^2/|ρ.im|^2:=hm.trans h_ub;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le him hnorm;dsimp [w0]
  calc (analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*(1/‖ρ‖)*(analyticOrderNatAt χq.LFunction ρ:ℝ):=by ring
   _≤((1+δ^2/8)*U^2/|ρ.im|^2)*(1/|ρ.im|)*(analyticOrderNatAt χq.LFunction ρ:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
   _=(1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|^3):=by ring
 have hCmCt:1+δ^2/32≤1+δ^2/8:=by linarith only[sq_nonneg δ]
 have htail:=zero_sum_tail_above_T0 hq2 le_rfl χq hχq hT₀ hT₀U (by linarith only[hU36]) hUT (by positivity) hCmCt Z hZ_mem (hNlo Zlow hZlow_mem) w0 hw2 hw3
 have hZhi_norm:‖∑ z∈Zhi,term z‖ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U Nlo + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q T/T^3)):=by
  calc ‖∑ z∈Zhi,term z‖ ≤ ∑ z∈Zhi,‖term z‖:=norm_sum_le _ _
   _=√y*∑ z∈Zhi,w0 z:=by
     rw[Finset.mul_sum];exact Finset.sum_congr rfl fun ρ hρ=>hnorm_term ρ (Finset.mem_filter.mp hρ).1
   _≤_:=mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
 let S_prim:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q);have hZsum_eq:(∑ z∈Z,term z)=(∑ z∈Zlow,term z)+(∑ z∈Zhi,term z):=by
  rw[hZpart,Finset.sum_union hZdisj]
 have hmain_bnd:‖S_prim+∑ z∈Z,term z‖ ≤ (3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+5*(Real.log x+2*δ):=by
  linarith only[hZ_bnd,hgm_tail,hlow_ub,hlog_y_ub]
 calc ‖S_prim+∑ z∈Zlow,term z‖ = ‖(S_prim+∑ z∈Z,term z)-∑ z∈Zhi,term z‖:=by
         congr 1;rw[hZsum_eq];ring
  _≤‖S_prim+∑ z∈Z,term z‖+‖∑ z∈Zhi,term z‖:=norm_sub_le _ _
  _≤_:=by linarith only[hmain_bnd,hZhi_norm]
end ModSixteenSharpTail

end

noncomputable section

namespace ModSixteenZetaIBP

open Complex Real Finset Filter MeasureTheory Set Topology
open Conjectures.Goldbach.GmUnsmoothPsiApAux

lemma re_eq_half_of_rh_zero {hRH:∀ s:ℂ,1/2<s.re→s≠1 → riemannZeta s≠0} {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1) (hz:riemannZeta ρ=0):ρ.re=1/2:=by
 have hle:ρ.re≤1/2:=by
  by_contra hgt;push Not at hgt;exact hRH ρ hgt (fun h=>by rw[h] at h1;norm_num at h1) hz
 have hge:1/2≤ρ.re:=by
  by_contra hlt;push Not at hlt;have hρ0:ρ≠0:=fun h=>by rw[h] at h0;norm_num at h0
  have h1ρ0:1-ρ≠0:=fun h=>by
   have:=congr_arg Complex.re h;simp only[Complex.sub_re,Complex.one_re,Complex.zero_re] at this;linarith
  have h1ρ1:1-ρ≠1:=fun h=>hρ0 (by linear_combination -h)
  have hcomp0:completedRiemannZeta ρ=0:=by
   rw[riemannZeta_def_of_ne_zero hρ0,div_eq_zero_iff] at hz;exact hz.resolve_right (Gammaℝ_ne_zero_of_re_pos h0)
  have hcomp1:completedRiemannZeta (1-ρ)=0:=by
   rw[completedRiemannZeta_one_sub,hcomp0]
  have hz1:riemannZeta (1-ρ)=0:=by
   rw[riemannZeta_def_of_ne_zero h1ρ0,hcomp1,zero_div]
  have hre1:1/2<(1-ρ).re:=by simp only[Complex.sub_re,Complex.one_re];linarith
  exact hRH (1-ρ) hre1 h1ρ1 hz1
 linarith
def zetaNUpper (v:ℝ):ℝ := (v/π)*Real.log (v/(2*π*rexp 1))+0.4*Real.log v+11.75
def zetaTailPart2 (T₀ U:ℝ):ℝ := (1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + 11.75/T₀+0.4*(1+Real.log T₀)/T₀
def zetaSumPart3 (U:ℝ):ℝ := (3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) + (11.75+0.4*(Real.log U+1/3))/U
lemma zetaNUpper_continuousOn {a:ℝ} (ha:0<a) : ContinuousOn zetaNUpper (Set.Ici a):=by
 intro v hv;have hv0:0<v:=lt_of_lt_of_le ha hv;have h1:ContinuousAt (fun x:ℝ=>x/π) v:=continuousAt_id.div_const _
 have h2:ContinuousAt (fun x:ℝ=>Real.log (x/(2*π*rexp 1))) v := (Real.continuousAt_log (by positivity)).comp (continuousAt_id.div_const _)
 have h3:ContinuousAt (fun x:ℝ=>0.4*Real.log x) v := continuousAt_const.mul (Real.continuousAt_log hv0.ne')
 exact ((h1.mul h2).add h3 |>.add continuousAt_const).continuousWithinAt
lemma zeta_sym_zeroCount_le {T v:ℝ} (hv3:3≤v) (hvT:v≤T) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧riemannZeta s=0) : (∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),(analyticOrderNatAt riemannZeta ρ:ℝ))≤zetaNUpper v:=by
 obtain ⟨Zv,hZv,hb⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count (by linarith:(2:ℝ)≤v)
 have hfeq:Z.filter (fun ρ=>|ρ.im|≤v)=Zv:=by
  ext s;rw[Finset.mem_filter,hZ,hZv];constructor
  ·rintro ⟨⟨h1,h2,_,h4⟩,hsv⟩;exact ⟨h1,h2,hsv,h4⟩
  ·rintro ⟨h1,h2,hsv,h4⟩;exact ⟨⟨h1,h2,hsv.trans hvT,h4⟩,hsv⟩
 rw[hfeq];have h1:=(abs_sub_le_iff.mp hb).1;have hl:0≤Real.log v:=Real.log_nonneg (by linarith)
 push_cast at h1 ⊢;unfold zetaNUpper;linarith
lemma integral_zetaNUpper_div_sq {T₀ U:ℝ} (hT₀:3≤T₀) (hU:T₀≤U) : ∫ v in T₀..U,zetaNUpper v/v^2≤zetaTailPart2 T₀ U:=by
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 let c0:=Real.log (1/(2*π*rexp 1));have hsplit:∀ v∈Set.Icc T₀ U,zetaNUpper v/v^2 = (c0/π)*(1/v)+(1/π)*(Real.log v/v) + 11.75*(1/v^2)+0.4*(Real.log v/v^2):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log (v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show v/(2*π*rexp 1)=(1/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  unfold zetaNUpper;rw[hlog1];dsimp [c0];field_simp[hv0.ne'];ring
 have i1:IntervalIntegrable (fun v=>(c0/π)*(1/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i2:IntervalIntegrable (fun v=>(1/π)*(Real.log v/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i3:IntervalIntegrable (fun v=>11.75*(1/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have i4:IntervalIntegrable (fun v=>0.4*(Real.log v/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have heq_int:∫ v in T₀..U,zetaNUpper v/v^2 = ∫ v in T₀..U,(c0/π)*(1/v)+(1/π)*(Real.log v/v) + 11.75*(1/v^2)+0.4*(Real.log v/v^2) := intervalIntegral.integral_congr (fun v hv=>by rw[Set.uIcc_of_le hU] at hv;exact hsplit v hv)
 rw[heq_int,intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, integral_one_div T₀ U hT₀pos hU,integral_log_div T₀ U hT₀pos hU, ← inv_sub_inv_eq_integral hT₀pos hU,integral_log_div_sq T₀ U (by linarith) hU]
 have hlogU_nn:0≤1+Real.log U:=by linarith[Real.log_nonneg (by linarith:1≤U)]
 have ht1:0≤11.75/U:=by positivity
 have ht2:0≤0.4*((1+Real.log U)/U):=mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
 unfold zetaTailPart2;have halg:(c0/π)*(Real.log U-Real.log T₀) + (1/π)*((Real.log U^2-Real.log T₀^2)/2) + 11.75*(1/T₀-1/U)+0.4*((1+Real.log T₀)/T₀-(1+Real.log U)/U) + 11.75/U+0.4*((1+Real.log U)/U) = (1/π)*(c0*(Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) + 11.75/T₀+0.4*(1+Real.log T₀)/T₀:=by ring
 dsimp [c0] at halg ⊢;linarith
lemma integral_zetaNUpper_div_quart {U T:ℝ} (hU:20≤U) (hUT:U≤T) : U^2*∫ v in U..T,zetaNUpper v*(3/v^4)≤zetaSumPart3 U:=by
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 let c0:=Real.log (1/(2*π*rexp 1));have hsplit:∀ v∈Set.Icc U T,zetaNUpper v*(3/v^4) = (3/π)*(c0*(1/v^3)+Real.log v/v^3) + 11.75*(3/v^4)+0.4*(3*Real.log v/v^4):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log (v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show v/(2*π*rexp 1)=(1/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  unfold zetaNUpper;rw[hlog1];dsimp [c0];field_simp[hv0.ne'];ring
 have hI_v3:∫ v in U..T,(c0*(1/v^3)+Real.log v/v^3) = (c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2):=by
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ=>-((c0+Real.log v+1/2)/(2*v^2))) (f':=fun v:ℝ=>c0*(1/v^3)+Real.log v/v^3) (a:=U) (b:=T) (fun v hv=>by
    rw[Set.uIcc_of_le hUT] at hv;have hv0:0<v:=by linarith[hv.1]
    have hd1:HasDerivAt (fun x:ℝ=>c0+Real.log x+1/2) (1/v) v := (((Real.hasDerivAt_log hv0.ne').const_add c0).add_const (1/2:ℝ)).congr_deriv (by ring)
    have hd2:HasDerivAt (fun x:ℝ=>2*x^2) (4*v) v := ((hasDerivAt_pow 2 v).const_mul (2:ℝ)).congr_deriv (by ring)
    have hq:=(hd1.div hd2 (by positivity)).neg
    refine hq.congr_deriv ?_;field_simp[hv0.ne'];ring)
   (ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
    have hv0:0<v:=by linarith[hv.1]
    have hv3:(id v)^3≠0:=pow_ne_zero 3 hv0.ne';have h1:ContinuousAt (fun x:ℝ=>c0*(1/x^3)) v := continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) hv3)
    have h2:ContinuousAt (fun x:ℝ=>Real.log x/x^3) v := (Real.continuousAt_log hv0.ne').div (continuousAt_id.pow 3) hv3
    exact (h1.add h2).continuousWithinAt)
  rw[hftc];ring
 have hI_logv4:∫ v in U..T,(3*Real.log v/v^4) = (Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3:=by
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ=>-((Real.log v+1/3)/v^3)) (f':=fun v:ℝ=>3*Real.log v/v^4) (a:=U) (b:=T) (fun v hv=>by
    rw[Set.uIcc_of_le hUT] at hv;have hv0:0<v:=by linarith[hv.1]
    have hd1:HasDerivAt (fun x:ℝ=>Real.log x+1/3) (1/v) v := ((Real.hasDerivAt_log hv0.ne').add_const (1/3:ℝ)).congr_deriv (by ring)
    have hd2:HasDerivAt (fun x:ℝ=>x^3) (3*v^2) v:=by
     simpa using hasDerivAt_pow 3 v
    have hq:=(hd1.div hd2 (pow_ne_zero 3 hv0.ne')).neg;refine hq.congr_deriv ?_;field_simp[hv0.ne'];ring)
   (ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
    have hv0:0<v:=by linarith[hv.1]
    exact ((continuousAt_const.mul (Real.continuousAt_log hv0.ne')).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne')).continuousWithinAt)
  rw[hftc];ring
 have i1:IntervalIntegrable (fun v=>(3/π)*(c0*(1/v^3)+Real.log v/v^3)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   have hv3:(id v)^3≠0:=pow_ne_zero 3 hv0.ne';exact (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) hv3)).add ((Real.continuousAt_log hv0.ne').div (continuousAt_id.pow 3) hv3))).continuousWithinAt
 have i2:IntervalIntegrable (fun v=>11.75*(3/v^4)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne'))).continuousWithinAt
 have i3:IntervalIntegrable (fun v=>0.4*(3*Real.log v/v^4)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   exact (continuousAt_const.mul ((continuousAt_const.mul (Real.continuousAt_log hv0.ne')).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne'))).continuousWithinAt
 have heq:∫ v in U..T,zetaNUpper v*(3/v^4) = (3/π)*((c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2)) + 11.75*(1/U^3-1/T^3) + 0.4*((Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3):=by
  have hc:∫ v in U..T,zetaNUpper v*(3/v^4) = ∫ v in U..T,(3/π)*(c0*(1/v^3)+Real.log v/v^3) + 11.75*(3/v^4)+0.4*(3*Real.log v/v^4) := intervalIntegral.integral_congr fun v hv=>by rw[Set.uIcc_of_le hUT] at hv;exact hsplit v hv
  rw[hc,intervalIntegral.integral_add (i1.add i2) i3,intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, hI_v3,← inv_cube_sub_inv_cube_eq_integral hUpos hUT,hI_logv4]
 rw[heq];have hc0T:0≤c0+Real.log T+1/2:=by
  have h2pie:2*π*rexp 1≤20:=by
   have hp:π<3.15:=Real.pi_lt_d2;have he:rexp 1<2.72:=by linarith[Real.exp_one_lt_d9]
   nlinarith[Real.pi_pos,Real.exp_pos 1]
  have hlogT:0≤Real.log (T/(2*π*rexp 1)) := Real.log_nonneg (by rw[one_le_div (by positivity)];linarith)
  have hlog_eq:Real.log (T/(2*π*rexp 1))=c0+Real.log T:=by
   rw[show T/(2*π*rexp 1)=(1/(2*π*rexp 1))*T by ring, Real.log_mul (by positivity) hTpos.ne']
  linarith
 have hlogT_nn:0≤Real.log T+1/3:=by linarith[Real.log_nonneg (by linarith:1≤T)]
 have hdrop1:0≤(3/π)*((c0+Real.log T+1/2)/(2*T^2)):=by positivity
 have hdrop2:0≤11.75*(1/T^3):=by positivity
 have hdrop3:0≤0.4*((Real.log T+1/3)/T^3):=by positivity
 have hle:(3/π)*((c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2)) + 11.75*(1/U^3-1/T^3) + 0.4*((Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3) ≤ (3/π)*((c0+Real.log U+1/2)/(2*U^2)) + 11.75*(1/U^3)+0.4*((Real.log U+1/3)/U^3):=by linarith
 calc U^2*_ ≤ U^2*((3/π)*((c0+Real.log U+1/2)/(2*U^2)) + 11.75*(1/U^3)+0.4*((Real.log U+1/3)/U^3)) := mul_le_mul_of_nonneg_left hle (sq_nonneg U)
  _=zetaSumPart3 U:=by unfold zetaSumPart3;dsimp [c0];field_simp[hUpos.ne'];ring
set_option maxHeartbeats 400000 in
lemma zeta_zero_sum_above_14 (hRH:∀ s:ℂ,1/2<s.re→s≠1 → riemannZeta s≠0) {U T Cm Ct:ℝ} (hU20:20≤U) (hUT:U≤T) (hCm:0≤Cm) (hCmCt:Cm≤Ct) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧riemannZeta s=0) (w:ℂ→ℝ) (hw2:∀ ρ∈Z,14 < |ρ.im|→|ρ.im|≤U → w ρ≤Cm*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|)) (hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w ρ≤Ct*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3)) : (∑ ρ∈Z,w ρ) ≤ Cm*zetaTailPart2 14 U+Ct*(zetaSumPart3 U+U^2*zetaNUpper T/T^3):=by
 have h14U:(14:ℝ)≤U:=by linarith
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 have h14_gt:∀ ρ∈Z,14 < |ρ.im|:=by
  intro ρ hρ;have hmem:=(hZ ρ).mp hρ;have hre:=re_eq_half_of_rh_zero (hRH:=hRH) hmem.1 hmem.2.1 hmem.2.2.2;by_contra hle;push Not at hle;have hρ_eq:ρ=(1/2:ℂ)+(ρ.im:ℂ)*Complex.I:=by
   apply Complex.ext<;>simp[hre]
  rw[hρ_eq] at hmem;exact ModSixteenLowFinal.riemannZeta_ne_zero_of_abs_im_le_14 hle hmem.2.2.2
 let m:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt riemannZeta ρ:ℝ)
 let Nle:ℝ→ℝ:=fun v=>∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),m ρ
 have hm_nn:∀ ρ,0 ≤ m ρ:=fun _=>Nat.cast_nonneg _
 have hNle_ub:∀ {v:ℝ},3≤v→v≤T→Nle v≤zetaNUpper v:=fun hv3 hvT =>
  zeta_sym_zeroCount_le hv3 hvT Z hZ
 let Z2:=Z.filter (fun ρ=>14 < |ρ.im|∧|ρ.im|≤U)
 let Z3:=Z.filter (fun ρ=>U < |ρ.im|∧|ρ.im|≤T)
 have hpart:Z=Z2 ∪ Z3:=by
  ext ρ;simp only[Z2,Z3,Finset.mem_union,Finset.mem_filter];constructor
  ·intro hρ
   have hgt14:=h14_gt ρ hρ;have him:=((hZ ρ).mp hρ).2.2.1;rcases le_or_gt |ρ.im| U with hU' | hU'
   ·exact Or.inl ⟨hρ,hgt14,hU'⟩
   ·exact Or.inr ⟨hρ,hU',him⟩
  ·rintro (⟨hρ,_,_⟩ | ⟨hρ,_,_⟩)<;>exact hρ
 have hd23:Disjoint Z2 Z3:=by
  rw[Finset.disjoint_left];intro ρ h2 h3;simp only[Z2,Z3,Finset.mem_filter] at h2 h3;linarith
 have hZ2_sum:∑ ρ∈Z2,m ρ=Nle U:=by
  change _=∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U),m ρ
  congr 1;ext ρ;simp only[Z2,Finset.mem_filter];exact ⟨fun ⟨hρ,_,hU'⟩=>⟨hρ,hU'⟩,fun ⟨hρ,hU'⟩=>⟨hρ,h14_gt ρ hρ,hU'⟩⟩
 have hZ3_sum:∑ ρ∈Z3,m ρ=Nle T-Nle U:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤T)=Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3:=by
   ext ρ;simp only[Z3,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hT'⟩
    rcases le_or_gt |ρ.im| U with hU' | hU'
    ·exact Or.inl ⟨hρ,hU'⟩
    ·exact Or.inr ⟨hρ,hU',hT'⟩
   ·rintro (⟨hρ,hU'⟩ | ⟨hρ,_,hT'⟩)
    ·exact ⟨hρ,hU'.trans hUT⟩
    ·exact ⟨hρ,hT'⟩
  have hd_UT:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) Z3:=by
   rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Z3,Finset.mem_filter] at h1 h3;linarith
  have hnt:Nle T=Nle U+∑ ρ∈Z3,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T),m ρ=_;rw[hu,Finset.sum_union hd_UT]
  linarith
 have hZ2:∑ ρ∈Z2,w ρ≤Cm*(Nle U/U+∫ v in (14:ℝ)..U,zetaNUpper v/v^2):=by
  have hstep1:∑ ρ∈Z2,w ρ≤Cm*∑ ρ∈Z2,m ρ*(1/|ρ.im|):=by
   rw[Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact (hw2 ρ hρZ h1 hU').trans_eq (by ring)
  have hg_cont2:ContinuousOn (fun v:ℝ=>1/v^2) (Set.Icc 14 U):=fun v hv =>
   (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (by change v≠0;linarith[hv.1]))).continuousWithinAt
  have hst:∑ ρ∈Z2,m ρ*(1/|ρ.im|) ≤ (∑ ρ∈Z2,m ρ)*(1/U)+∫ v in (14:ℝ)..U,zetaNUpper v*(1/v^2):=by
   refine stieltjes_sum_le Z2 m (fun ρ _=>hm_nn ρ) 14 U h14U (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v) (fun v=>1/v^2) hg_cont2 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq=>by linarith)
    zetaNUpper ((zetaNUpper_continuousOn (by norm_num:(0:ℝ)<14)).mono (fun v (hv:v∈Set.Icc 14 U)=>hv.1))
    (fun v hv=>by
     have hsub:Z2.filter (fun ρ=>|ρ.im|<v)⊆Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Z2,Finset.mem_filter] at hρ ⊢;exact ⟨hρ.1.1,hρ.2.le⟩
     exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)).trans (hNle_ub (by linarith[hv.1]) (hv.2.trans hUT)))
  rw[hZ2_sum,mul_one_div] at hst;have hint_eq:∫ v in (14:ℝ)..U,zetaNUpper v*(1/v^2)=∫ v in (14:ℝ)..U,zetaNUpper v/v^2 := intervalIntegral.integral_congr fun v _=>by ring
  rw[hint_eq] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
 have hCt:0≤Ct:=hCm.trans hCmCt;have hZ3:∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3+∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4))):=by
  have hstep1:∑ ρ∈Z3,w ρ≤Ct*(U^2*∑ ρ∈Z3,m ρ*(1/|ρ.im|^3)):=by
   rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
  have hg_cont4:ContinuousOn (fun v:ℝ=>3/v^4) (Set.Icc U T):=fun v hv =>
   (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 (by change v≠0;linarith[hv.1]))).continuousWithinAt
  have hst:∑ ρ∈Z3,m ρ*(1/|ρ.im|^3) ≤ (∑ ρ∈Z3,m ρ)*(1/T^3)+∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4):=by
   refine stieltjes_sum_le Z3 m (fun ρ _=>hm_nn ρ) U T hUT (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v^3) (fun v=>3/v^4) hg_cont4 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq=>by linarith)
    (fun v=>zetaNUpper v-Nle U)
    (((zetaNUpper_continuousOn hUpos).mono (fun v (hv:v∈Set.Icc U T)=>hv.1)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v) ⊆ Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z3] at hρ ⊢;rcases hρ with ⟨hρZ,hU'⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,hU'.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) (Z3.filter (fun ρ=>|ρ.im|<v)):=by
      rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Finset.mem_filter,Z3] at h1 h3;linarith
     have hsum_le:Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v),m ρ := (Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (by linarith[hv.1]) hv.2])
  rw[hZ3_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
 have hI3_int:∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4) = (∫ v in U..T,zetaNUpper v*(3/v^4))-Nle U*(1/U^3-1/T^3):=by
  have hc1:ContinuousOn (fun v:ℝ=>zetaNUpper v*(3/v^4)) (Set.Icc U T) := ((zetaNUpper_continuousOn hUpos).mono (fun v (hv:v∈Set.Icc U T)=>hv.1)).mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>pow_ne_zero 4 (by change v≠0;linarith[hv.1])))
  have hc2:ContinuousOn (fun v:ℝ=>Nle U*(3/v^4)) (Set.Icc U T) := continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>pow_ne_zero 4 (by change v≠0;linarith[hv.1])))
  have hsub:∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4) = ∫ v in U..T,(zetaNUpper v*(3/v^4)-Nle U*(3/v^4)) := intervalIntegral.integral_congr fun v _=>by ring
  rw[hsub,intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hUT) (hc2.intervalIntegrable_of_Icc hUT), intervalIntegral.integral_const_mul,← inv_cube_sub_inv_cube_eq_integral hUpos hUT]
 have hNleU_nn:0≤Nle U:=Finset.sum_nonneg fun ρ _=>hm_nn ρ
 have hcancel:Cm*(Nle U/U)+Ct*(U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3))) ≤ Ct*(U^2*zetaNUpper T/T^3):=by
  have h1:U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)) = U^2*Nle T/T^3-Nle U/U:=by field_simp[hUpos.ne',hTpos.ne'];ring
  rw[h1];have hNT:U^2*Nle T/T^3≤U^2*zetaNUpper T/T^3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hNle_ub (by linarith) le_rfl) (sq_nonneg U)) (by positivity)
  have hdiff:(Cm-Ct)*(Nle U/U)≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hNleU_nn hUpos.le)
  nlinarith
 have hI2:=integral_zetaNUpper_div_sq (by norm_num:(3:ℝ)≤14) h14U
 have hI3:=integral_zetaNUpper_div_quart hU20 hUT;rw[hI3_int] at hZ3;rw[hpart,Finset.sum_union hd23];have hZ2':∑ ρ∈Z2,w ρ≤Cm*(Nle U/U)+Cm*zetaTailPart2 14 U:=by
  have:=mul_le_mul_of_nonneg_left hI2 hCm;linarith
 have hZ3':∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)))+Ct*zetaSumPart3 U:=by
  have h1:U^2*((Nle T-Nle U)/T^3+((∫ v in U..T,zetaNUpper v*(3/v^4)) - Nle U*(1/U^3-1/T^3))) = U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)) + U^2*(∫ v in U..T,zetaNUpper v*(3/v^4)):=by ring
  rw[h1] at hZ3;have:=mul_le_mul_of_nonneg_left hI3 hCt;linarith
 linarith
lemma integral_finset_sum_gen {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s:Finset ι) (f:ι→ℝ→E) {a b:ℝ} (hf:∀ i∈s,IntervalIntegrable (f i) volume a b) : ∫ t in a..b,(∑ i∈s,f i t)=∑ i∈s,∫ t in a..b,f i t:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert k s hks ih =>
  have hk:=hf k (Finset.mem_insert_self k s);have hs:∀ i∈s,IntervalIntegrable (f i) volume a b:=fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have hsum_int:IntervalIntegrable (fun t=>∑ i∈s,f i t) volume a b:=by
   clear hk ih hf hks;induction s using Finset.induction_on with
   | empty=>simp
   | @insert j t hjt iht =>
    have h1:=hs j (Finset.mem_insert_self j t);have h2:=iht (fun i hi=>hs i (Finset.mem_insert_of_mem hi))
    have heq:(fun x=>∑ i∈insert j t,f i x)=fun x=>f j x+∑ i∈t,f i x:=by
     ext x;rw[Finset.sum_insert hjt]
    rw[heq];exact h1.add h2
  have heq:(fun t=>∑ i∈insert k s,f i t)=fun t=>f k t+∑ i∈s,f i t:=by
   ext t;rw[Finset.sum_insert hks]
  rw[heq,intervalIntegral.integral_add hk hsum_int,ih hs,Finset.sum_insert hks]
lemma continuousOn_sum_gen {ι E:Type*} [NormedAddCommGroup E] (s:Finset ι) (f:ι→ℝ→E) (S:Set ℝ) (hf:∀ i∈s,ContinuousOn (f i) S) : ContinuousOn (fun t=>∑ i∈s,f i t) S:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using continuousOn_const (c:=(0:E))
 | @insert k s hks ih =>
  have heq:(fun t=>∑ i∈insert k s,f i t)=fun t=>f k t+∑ i∈s,f i t:=by
   ext t;rw[Finset.sum_insert hks]
  rw[heq];exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
def psi1 (t:ℝ):ℝ := ∑ n∈Finset.Icc 1 ⌊t⌋₊,(t-(n:ℝ))*ArithmeticFunction.vonMangoldt n
def gL (y δ t:ℝ):ℝ:=(1/δ)*(1+Real.log (t/y)/δ)/t
def gL' (y δ t:ℝ):ℝ:=(1/δ)*(1/δ-1-Real.log (t/y)/δ)/t^2
def gR (y δ t:ℝ):ℝ:=(1/δ)*(1-Real.log (t/y)/δ)/t
def gR' (y δ t:ℝ):ℝ:=(1/δ)*(-(1/δ)-1+Real.log (t/y)/δ)/t^2
lemma hasDerivAt_gL {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht:0<t) : HasDerivAt (gL y δ) (gL' y δ t) t:=by
 have hd_log:HasDerivAt (fun x:ℝ=>Real.log (x/y)) (1/t) t:=by
  have h1:HasDerivAt (fun x:ℝ=>x/y) (1/y) t:=(hasDerivAt_id t).div_const y
  have h2:=h1.log (div_pos ht hy).ne';refine h2.congr_deriv ?_;field_simp[hy.ne',ht.ne']
 have hd_num:HasDerivAt (fun x:ℝ=>(1/δ)*(1+Real.log (x/y)/δ)) (1/(δ^2*t)) t:=by
  have h1:=((hd_log.div_const δ).const_add (1:ℝ)).const_mul (1/δ);refine h1.congr_deriv ?_;field_simp[hδ.ne',ht.ne']
 have hq:=hd_num.div (hasDerivAt_id' t) ht.ne';refine hq.congr_deriv ?_;unfold gL';field_simp[hδ.ne',ht.ne'];ring
lemma hasDerivAt_gR {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht:0<t) : HasDerivAt (gR y δ) (gR' y δ t) t:=by
 have hd_log:HasDerivAt (fun x:ℝ=>Real.log (x/y)) (1/t) t:=by
  have h1:HasDerivAt (fun x:ℝ=>x/y) (1/y) t:=(hasDerivAt_id t).div_const y
  have h2:=h1.log (div_pos ht hy).ne';refine h2.congr_deriv ?_;field_simp[hy.ne',ht.ne']
 have hd_num:HasDerivAt (fun x:ℝ=>(1/δ)*(1-Real.log (x/y)/δ)) (-(1/(δ^2*t))) t:=by
  have h1:=((hd_log.div_const δ).const_sub (1:ℝ)).const_mul (1/δ);refine h1.congr_deriv ?_;field_simp[hδ.ne',ht.ne']
 have hq:=hd_num.div (hasDerivAt_id' t) ht.ne';refine hq.congr_deriv ?_;unfold gR';field_simp[hδ.ne',ht.ne'];ring
lemma gL_left {y δ:ℝ} (hy:0<y) (hδ:0<δ):gL y δ (y*rexp (-δ))=0:=by
 unfold gL;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp];field_simp[hδ.ne'];ring
lemma gL_mid {y δ:ℝ} (hy:0<y) (hδ:0<δ):gL y δ y=1/(δ*y):=by
 unfold gL;rw[div_self hy.ne',Real.log_one];field_simp[hy.ne',hδ.ne'];ring
lemma gR_mid {y δ:ℝ} (hy:0<y) (hδ:0<δ):gR y δ y=1/(δ*y):=by
 unfold gR;rw[div_self hy.ne',Real.log_one];field_simp[hy.ne',hδ.ne'];ring
lemma gR_right {y δ:ℝ} (hy:0<y) (hδ:0<δ):gR y δ (y*rexp δ)=0:=by
 unfold gR;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp];field_simp[hδ.ne'];ring
lemma gL'_nonneg {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (hδ1:δ≤1/2) (ht0:0<t) (hty:t≤y):0≤gL' y δ t:=by
 unfold gL';have hlog:Real.log (t/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hty)
 have h1:1≤1/δ:=(le_div_iff₀ hδ).mpr (by linarith)
 have hnum:0≤1/δ-1-Real.log (t/y)/δ:=by
  have:Real.log (t/y)/δ≤0:=div_nonpos_of_nonpos_of_nonneg hlog hδ.le;linarith
 positivity
lemma gR'_nonpos {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht0:0<t) (htb:t≤y*rexp δ):gR' y δ t≤0:=by
 unfold gR';have hlog:Real.log (t/y)≤δ:=by
  have:t/y≤rexp δ:=(div_le_iff₀ hy).mpr (by linarith)
  calc Real.log (t/y)≤Real.log (rexp δ):=Real.log_le_log (by positivity) this
   _=δ:=Real.log_exp δ
 have hnum:-(1/δ)-1+Real.log (t/y)/δ≤0:=by
  have:Real.log (t/y)/δ≤1:=(div_le_one hδ).mpr hlog;have:0<1/δ:=by positivity
  linarith
 exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum) (sq_nonneg t)
lemma continuousOn_gL {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gL y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1+Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.add (hlog.div_const δ))
 exact (hnum.div (continuousAt_id (x:=t)) ht0.ne').continuousWithinAt
lemma continuousOn_gL' {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gL' y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1/δ-1-Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.sub (hlog.div_const δ))
 have hden:ContinuousAt (fun x:ℝ=>x^2) t:=(continuousAt_id (x:=t)).pow 2
 exact (hnum.div hden (pow_ne_zero 2 ht0.ne')).continuousWithinAt
lemma continuousOn_gR {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gR y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1-Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.sub (hlog.div_const δ))
 exact (hnum.div (continuousAt_id (x:=t)) ht0.ne').continuousWithinAt
lemma continuousOn_gR' {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gR' y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(-(1/δ)-1+Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.add (hlog.div_const δ))
 have hden:ContinuousAt (fun x:ℝ=>x^2) t:=(continuousAt_id (x:=t)).pow 2
 exact (hnum.div hden (pow_ne_zero 2 ht0.ne')).continuousWithinAt
lemma ibp_tent {y δ:ℝ} (hy:0<y) (hδ:0<δ) {F F':ℝ→ℂ} (hderiv:∀ t∈Set.Icc (y*rexp (-δ)) (y*rexp δ),HasDerivAt F (F' t) t) (hF'_cont:ContinuousOn F' (Set.Icc (y*rexp (-δ)) (y*rexp δ))) : -(∫ t in (y*rexp (-δ))..y,F t*(gL' y δ t:ℂ)) - (∫ t in y..(y*rexp δ),F t*(gR' y δ t:ℂ)) = (∫ t in (y*rexp (-δ))..y,F' t*(gL y δ t:ℂ)) + (∫ t in y..(y*rexp δ),F' t*(gR y δ t:ℂ)):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hF_cont:ContinuousOn F (Set.Icc a b):=fun t ht =>
  (hderiv t ht).continuousAt.continuousWithinAt
 have hF_contL:ContinuousOn F (Set.Icc a y):=hF_cont.mono (Set.Icc_subset_Icc_right hyb);have hF_contR:ContinuousOn F (Set.Icc y b):=hF_cont.mono (Set.Icc_subset_Icc_left hay);have hF'_contL:ContinuousOn F' (Set.Icc a y):=hF'_cont.mono (Set.Icc_subset_Icc_right hyb);have hF'_contR:ContinuousOn F' (Set.Icc y b):=hF'_cont.mono (Set.Icc_subset_Icc_left hay);have hgL_c:ContinuousOn (fun t:ℝ=>(gL y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL hy ha0)
 have hgL'_c:ContinuousOn (fun t:ℝ=>(gL' y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy ha0)
 have hgR_c:ContinuousOn (fun t:ℝ=>(gR y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR hy hy)
 have hgR'_c:ContinuousOn (fun t:ℝ=>(gR' y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy hy)
 have iL1:IntervalIntegrable (fun t=>F' t*(gL y δ t:ℂ)) volume a y := (hF'_contL.mul hgL_c).intervalIntegrable_of_Icc hay
 have iL2:IntervalIntegrable (fun t=>F t*(gL' y δ t:ℂ)) volume a y := (hF_contL.mul hgL'_c).intervalIntegrable_of_Icc hay
 have iR1:IntervalIntegrable (fun t=>F' t*(gR y δ t:ℂ)) volume y b := (hF'_contR.mul hgR_c).intervalIntegrable_of_Icc hyb
 have iR2:IntervalIntegrable (fun t=>F t*(gR' y δ t:ℂ)) volume y b := (hF_contR.mul hgR'_c).intervalIntegrable_of_Icc hyb
 have hL:(∫ t in a..y,F' t*(gL y δ t:ℂ))+(∫ t in a..y,F t*(gL' y δ t:ℂ)) = F y*(gL y δ y:ℂ)-F a*(gL y δ a:ℂ):=by
  rw[← intervalIntegral.integral_add iL1 iL2];exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>F t*(gL y δ t:ℂ)) (fun t ht=>by
    rw[Set.uIcc_of_le hay] at ht;exact (hderiv t ⟨ht.1,ht.2.trans hyb⟩).mul ((hasDerivAt_gL hy hδ (lt_of_lt_of_le ha0 ht.1)).ofReal_comp))
   (iL1.add iL2)
 have hR:(∫ t in y..b,F' t*(gR y δ t:ℂ))+(∫ t in y..b,F t*(gR' y δ t:ℂ)) = F b*(gR y δ b:ℂ)-F y*(gR y δ y:ℂ):=by
  rw[← intervalIntegral.integral_add iR1 iR2];exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>F t*(gR y δ t:ℂ)) (fun t ht=>by
    rw[Set.uIcc_of_le hyb] at ht;exact (hderiv t ⟨hay.trans ht.1,ht.2⟩).mul ((hasDerivAt_gR hy hδ (lt_of_lt_of_le hy ht.1)).ofReal_comp))
   (iR1.add iR2)
 rw[gL_left hy hδ,gL_mid hy hδ] at hL;rw[gR_right hy hδ,gR_mid hy hδ] at hR;simp only[Complex.ofReal_zero,mul_zero,sub_zero,zero_sub] at hL hR;linear_combination -(hL+hR)
lemma change_var_tent {y δ:ℝ} (hy:0<y) (hδ:0<δ) {H:ℝ→ℂ} (hH_cont:ContinuousOn H (Set.Icc (y*rexp (-δ)) (y*rexp δ))) : (∫ t in (y*rexp (-δ))..y,H t*(gL y δ t:ℂ)) + (∫ t in y..(y*rexp δ),H t*(gR y δ t:ℂ)) = ∫ v in (-δ)..δ,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hL:∫ t in a..y,H t*(gL y δ t:ℂ) = ∫ v in (-δ)..0,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
  have hsub:=intervalIntegral.integral_deriv_smul_comp' (a:=-δ) (b:=0) (f:=fun v:ℝ=>y*rexp v) (f':=fun v:ℝ=>y*rexp v) (g:=fun t:ℝ=>H t*(gL y δ t:ℂ)) (fun v _=>(Real.hasDerivAt_exp v).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    have hcont:ContinuousOn (fun t:ℝ=>H t*(gL y δ t:ℂ)) (Set.Icc a y) := (hH_cont.mono (Set.Icc_subset_Icc_right hyb)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL hy ha0))
    refine hcont.mono ?_;rintro _ ⟨v,hv,rfl⟩;rw[Set.uIcc_of_le (by linarith)] at hv
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, by simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩)
  rw[show y*rexp 0=y by simp] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun v hv=>?_
  rw[Set.uIcc_of_le (by linarith)] at hv
  have hg:y*rexp v*gL y δ (y*rexp v)=(1/δ)*(1-|v|/δ):=by
   unfold gL;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonpos hv.2];have hpos:y*rexp v≠0:=by positivity
   field_simp[hpos,hδ.ne'];ring
  simp only[Function.comp_apply,Complex.real_smul];rw[mul_left_comm,← Complex.ofReal_mul,hg,mul_comm]
 have hR:∫ t in y..b,H t*(gR y δ t:ℂ) = ∫ v in (0:ℝ)..δ,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
  have hsub:=intervalIntegral.integral_deriv_smul_comp' (a:=0) (b:=δ) (f:=fun v:ℝ=>y*rexp v) (f':=fun v:ℝ=>y*rexp v) (g:=fun t:ℝ=>H t*(gR y δ t:ℂ)) (fun v _=>(Real.hasDerivAt_exp v).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    have hcont:ContinuousOn (fun t:ℝ=>H t*(gR y δ t:ℂ)) (Set.Icc y b) := (hH_cont.mono (Set.Icc_subset_Icc_left hay)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR hy hy))
    refine hcont.mono ?_;rintro _ ⟨v,hv,rfl⟩;rw[Set.uIcc_of_le hδ.le] at hv;exact ⟨by simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩)
  rw[show y*rexp 0=y by simp] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun v hv=>?_
  rw[Set.uIcc_of_le hδ.le] at hv;have hg:y*rexp v*gR y δ (y*rexp v)=(1/δ)*(1-|v|/δ):=by
   unfold gR;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonneg hv.1];have hpos:y*rexp v≠0:=by positivity
   field_simp[hpos,hδ.ne']
  simp only[Function.comp_apply,Complex.real_smul];rw[mul_left_comm,← Complex.ofReal_mul,hg,mul_comm]
 have hcont_v:ContinuousOn (fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v)) (Set.Icc (-δ) δ):=by
  have hK:Continuous (fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ)))
  refine hK.continuousOn.mul (hH_cont.comp (continuous_const.mul Real.continuous_exp).continuousOn ?_);intro v hv;exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩
 rw[hL,hR,intervalIntegral.integral_add_adjacent_intervals ((hcont_v.mono (Set.Icc_subset_Icc_right hδ.le)).intervalIntegrable_of_Icc (by linarith)) ((hcont_v.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hδ.le)]
lemma ibp_max_sub_eq_smoothPhi {y δ:ℝ} (hy:0<y) (hδ:0<δ) {n:ℕ} (hn:1≤n) : -(∫ t in (y*rexp (-δ))..y,max (t-(n:ℝ)) 0*gL' y δ t) - (∫ t in y..(y*rexp δ),max (t-(n:ℝ)) 0*gR' y δ t) = smoothPhi δ (Real.log ((n:ℝ)/y)):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;set nr:ℝ:=(n:ℝ);have ha0:0<a:=by positivity
 have hn0:0<nr:=by dsimp [nr];exact_mod_cast (by omega:0<n)
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);let K:ℝ→ℝ:=fun v=>(1/δ)*(1-|v|/δ)
 have hcvL:∀ u v:ℝ,a≤u→u≤v→v≤y → ∫ t in u..v,gL y δ t=∫ w in Real.log (u/y)..Real.log (v/y),K w:=by
  intro u v hau huv hvy;have hu0:0<u:=lt_of_lt_of_le ha0 hau;have hv0:0<v:=lt_of_lt_of_le hu0 huv;have hlv:Real.log (v/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hvy)
  have hluv:Real.log (u/y)≤Real.log (v/y) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv hy.le)
  have hsub:=intervalIntegral.integral_comp_mul_deriv' (a:=Real.log (u/y)) (b:=Real.log (v/y)) (f:=fun w:ℝ=>y*rexp w) (f':=fun w:ℝ=>y*rexp w) (g:=gL y δ) (fun w _=>(Real.hasDerivAt_exp w).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    refine (continuousOn_gL (b:=v) hy hu0).mono ?_;rintro _ ⟨w,hw,rfl⟩;rw[Set.uIcc_of_le hluv] at hw;exact ⟨by calc u=y*rexp (Real.log (u/y)):=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']
         _≤y*rexp w:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) hy.le, by calc y*rexp w≤y*rexp (Real.log (v/y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.2) hy.le
         _=v:=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']⟩)
  rw[Real.exp_log (by positivity),Real.exp_log (by positivity), mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne'] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun w hw=>?_
  rw[Set.uIcc_of_le hluv] at hw;unfold gL K;simp only[Function.comp_apply];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonpos (hw.2.trans hlv)];have hpos:y*rexp w≠0:=by positivity
  field_simp[hpos,hδ.ne'];ring
 have hcvR:∀ u v:ℝ,y≤u→u≤v→v≤b → ∫ t in u..v,gR y δ t=∫ w in Real.log (u/y)..Real.log (v/y),K w:=by
  intro u v hyu huv hvb;have hu0:0<u:=lt_of_lt_of_le hy hyu;have hv0:0<v:=lt_of_lt_of_le hu0 huv;have hlu:0≤Real.log (u/y):=Real.log_nonneg ((one_le_div hy).mpr hyu);have hluv:Real.log (u/y)≤Real.log (v/y) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv hy.le)
  have hsub:=intervalIntegral.integral_comp_mul_deriv' (a:=Real.log (u/y)) (b:=Real.log (v/y)) (f:=fun w:ℝ=>y*rexp w) (f':=fun w:ℝ=>y*rexp w) (g:=gR y δ) (fun w _=>(Real.hasDerivAt_exp w).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    refine (continuousOn_gR (b:=v) hy hu0).mono ?_;rintro _ ⟨w,hw,rfl⟩;rw[Set.uIcc_of_le hluv] at hw;exact ⟨by calc u=y*rexp (Real.log (u/y)):=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']
         _≤y*rexp w:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) hy.le, by calc y*rexp w≤y*rexp (Real.log (v/y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.2) hy.le
         _=v:=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']⟩)
  rw[Real.exp_log (by positivity),Real.exp_log (by positivity), mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne'] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun w hw=>?_
  rw[Set.uIcc_of_le hluv] at hw;unfold gR K;simp only[Function.comp_apply];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonneg (hlu.trans hw.1)];have hpos:y*rexp w≠0:=by positivity
  field_simp[hpos,hδ.ne']
 have hK_tail:∀ w:ℝ,-δ≤w→w≤δ→∫ v in w..δ,K v=smoothPhi δ w:=by
  intro w hw1 hw2;rw[← tent_integral_eq_smoothPhi hδ (w:=w)];have hi1:=intervalIntegrable_tent_step (a:=(1:ℝ)) hδ hw1 w;have hi2:=intervalIntegrable_tent_step (a:=(1:ℝ)) hδ hw2 w;rw[← intervalIntegral.integral_add_adjacent_intervals hi1 hi2];have h0:∫ v in (-δ)..w,K v*(if w≤v then (1:ℝ) else 0)=0:=by
   have:∫ v in (-δ)..w,K v*(if w≤v then (1:ℝ) else 0)=∫ v in (-δ)..w,(0:ℝ):=by
    refine intervalIntegral.integral_congr_ae ?_;filter_upwards [ae_iff.mpr (by simp:volume {v:ℝ | ¬ v≠w}=0)] with v hne hmem
    rw[Set.uIoc_of_le hw1] at hmem;rw[ite_eq_right (not_le_of_gt (lt_of_le_of_ne hmem.2 hne)),mul_zero]
   rw[this,intervalIntegral.integral_zero]
  have hpos:∫ v in w..δ,K v*(if w≤v then (1:ℝ) else 0)=∫ v in w..δ,K v:=by
   refine intervalIntegral.integral_congr fun v hv=>?_
   rw[Set.uIcc_of_le hw2] at hv;rw[ite_eq_left hv.1,mul_one]
  dsimp [K] at h0 hpos ⊢;rw[h0,zero_add,hpos]
 have hftcL:∀ u v:ℝ,a≤u→u≤v→v≤y → -(∫ t in u..v,(t-nr)*gL' y δ t)=(u-nr)*gL y δ u-(v-nr)*gL y δ v+∫ t in u..v,gL y δ t:=by
  intro u v hau huv _;have hu0:0<u:=lt_of_lt_of_le ha0 hau;have i1:IntervalIntegrable (fun t=>gL y δ t) volume u v := (continuousOn_gL hy hu0).intervalIntegrable_of_Icc huv
  have i2:IntervalIntegrable (fun t=>(t-nr)*gL' y δ t) volume u v := ((continuousOn_id.sub continuousOn_const).mul (continuousOn_gL' hy hu0)).intervalIntegrable_of_Icc huv
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>(t-nr)*gL y δ t) (f':=fun t=>gL y δ t+(t-nr)*gL' y δ t) (a:=u) (b:=v) (fun t ht=>by
    rw[Set.uIcc_of_le huv] at ht;have h:=((hasDerivAt_id' t).sub_const nr).mul (hasDerivAt_gL hy hδ (lt_of_lt_of_le hu0 ht.1));exact h.congr_deriv (by ring))
   (i1.add i2)
  rw[intervalIntegral.integral_add i1 i2] at h1;linarith
 have hftcR:∀ u v:ℝ,y≤u→u≤v→v≤b → -(∫ t in u..v,(t-nr)*gR' y δ t)=(u-nr)*gR y δ u-(v-nr)*gR y δ v+∫ t in u..v,gR y δ t:=by
  intro u v hyu huv _;have hu0:0<u:=lt_of_lt_of_le hy hyu;have i1:IntervalIntegrable (fun t=>gR y δ t) volume u v := (continuousOn_gR hy hu0).intervalIntegrable_of_Icc huv
  have i2:IntervalIntegrable (fun t=>(t-nr)*gR' y δ t) volume u v := ((continuousOn_id.sub continuousOn_const).mul (continuousOn_gR' hy hu0)).intervalIntegrable_of_Icc huv
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>(t-nr)*gR y δ t) (f':=fun t=>gR y δ t+(t-nr)*gR' y δ t) (a:=u) (b:=v) (fun t ht=>by
    rw[Set.uIcc_of_le huv] at ht;have h:=((hasDerivAt_id' t).sub_const nr).mul (hasDerivAt_gR hy hδ (lt_of_lt_of_le hu0 ht.1));exact h.congr_deriv (by ring))
   (i1.add i2)
  rw[intervalIntegral.integral_add i1 i2] at h1;linarith
 have hmax_cont:Continuous (fun t:ℝ=>max (t-nr) 0) := (continuous_id.sub continuous_const).max continuous_const
 by_cases hna:nr≤a
 ·have hL:∫ t in a..y,max (t-nr) 0*gL' y δ t=∫ t in a..y,(t-nr)*gL' y δ t := intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hay] at ht;rw[max_eq_left (by linarith[ht.1])]
  have hR:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_left (by linarith[ht.1])]
  rw[hL,hR];have e1:=hftcL a y le_rfl hay le_rfl;have e2:=hftcR y b le_rfl hyb le_rfl;rw[gL_left hy hδ,gL_mid hy hδ] at e1;rw[gR_right hy hδ,gR_mid hy hδ] at e2;have hI1:=hcvL a y le_rfl hay le_rfl;have hI2:=hcvR y b le_rfl hyb le_rfl;rw[show Real.log (a/y)=-δ by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp], show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one]] at hI1
  rw[show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one], show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
  have hKc:Continuous K:=continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ));have hsumK:(∫ w in (-δ)..0,K w)+(∫ w in (0:ℝ)..δ,K w)=1:=by
   rw[intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)];exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ
  have hlog_le:Real.log (nr/y)≤-δ:=by
   calc Real.log (nr/y)≤Real.log (a/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hna hy.le)
    _=-δ:=by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
  rw[smoothPhi_eq_one_of_le hlog_le];linarith
 ·push Not at hna
  by_cases hny:nr≤y
  ·have hcontL:ContinuousOn (fun t=>max (t-nr) 0*gL' y δ t) (Set.Icc a y) := hmax_cont.continuousOn.mul (continuousOn_gL' hy ha0)
   have hsplitL:∫ t in a..y,max (t-nr) 0*gL' y δ t = (∫ t in a..nr,max (t-nr) 0*gL' y δ t)+∫ t in nr..y,max (t-nr) 0*gL' y δ t := (intervalIntegral.integral_add_adjacent_intervals ((hcontL.mono (Set.Icc_subset_Icc_right hny)).intervalIntegrable_of_Icc hna.le) ((hcontL.mono (Set.Icc_subset_Icc_left hna.le)).intervalIntegrable_of_Icc hny)).symm;have hL0:∫ t in a..nr,max (t-nr) 0*gL' y δ t=0:=by
    have:∫ t in a..nr,max (t-nr) 0*gL' y δ t=∫ t in a..nr,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hna.le] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
    rw[this,intervalIntegral.integral_zero]
   have hL1:∫ t in nr..y,max (t-nr) 0*gL' y δ t=∫ t in nr..y,(t-nr)*gL' y δ t := intervalIntegral.integral_congr fun t ht=>by
     rw[Set.uIcc_of_le hny] at ht;rw[max_eq_left (by linarith[ht.1])]
   have hR:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
     rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_left (by linarith[ht.1])]
   rw[hsplitL,hL0,zero_add,hL1,hR];have e1:=hftcL nr y hna.le hny le_rfl;have e2:=hftcR y b le_rfl hyb le_rfl;rw[sub_self,zero_mul,zero_sub,gL_mid hy hδ] at e1;rw[gR_right hy hδ,gR_mid hy hδ] at e2;have hI1:=hcvL nr y hna.le hny le_rfl;have hI2:=hcvR y b le_rfl hyb le_rfl;rw[show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one]] at hI1 hI2
   rw[show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
   have hKc:Continuous K:=continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ));have hlog1:-δ≤Real.log (nr/y):=by
    calc -δ=Real.log (a/y):=by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
     _≤Real.log (nr/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hna.le hy.le)
   have hlog2:Real.log (nr/y)≤δ:=by
    have:Real.log (nr/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hny)
    linarith
   have hsumK:(∫ w in Real.log (nr/y)..0,K w)+(∫ w in (0:ℝ)..δ,K w)=smoothPhi δ (Real.log (nr/y)):=by
    rw[intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)];exact hK_tail _ hlog1 hlog2
   linarith
  ·push Not at hny
   have hL0:∫ t in a..y,max (t-nr) 0*gL' y δ t=0:=by
    have:∫ t in a..y,max (t-nr) 0*gL' y δ t=∫ t in a..y,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hay] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
    rw[this,intervalIntegral.integral_zero]
   by_cases hnb:nr≤b
   ·have hcontR:ContinuousOn (fun t=>max (t-nr) 0*gR' y δ t) (Set.Icc y b) := hmax_cont.continuousOn.mul (continuousOn_gR' hy hy)
    have hsplitR:∫ t in y..b,max (t-nr) 0*gR' y δ t = (∫ t in y..nr,max (t-nr) 0*gR' y δ t)+∫ t in nr..b,max (t-nr) 0*gR' y δ t := (intervalIntegral.integral_add_adjacent_intervals ((hcontR.mono (Set.Icc_subset_Icc_right hnb)).intervalIntegrable_of_Icc hny.le) ((hcontR.mono (Set.Icc_subset_Icc_left hny.le)).intervalIntegrable_of_Icc hnb)).symm;have hR0:∫ t in y..nr,max (t-nr) 0*gR' y δ t=0:=by
     have:∫ t in y..nr,max (t-nr) 0*gR' y δ t=∫ t in y..nr,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
       rw[Set.uIcc_of_le hny.le] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
     rw[this,intervalIntegral.integral_zero]
    have hR1:∫ t in nr..b,max (t-nr) 0*gR' y δ t=∫ t in nr..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hnb] at ht;rw[max_eq_left (by linarith[ht.1])]
    rw[hL0,hsplitR,hR0,zero_add,hR1];have e2:=hftcR nr b hny.le hnb le_rfl;rw[sub_self,zero_mul,gR_right hy hδ] at e2;have hI2:=hcvR nr b hny.le hnb le_rfl;rw[show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
    have hlog1:-δ≤Real.log (nr/y):=by
     have:0≤Real.log (nr/y):=Real.log_nonneg ((one_le_div hy).mpr hny.le);linarith
    have hlog2:Real.log (nr/y)≤δ:=by
     calc Real.log (nr/y)≤Real.log (b/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnb hy.le)
      _=δ:=by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
    rw[hK_tail _ hlog1 hlog2] at hI2;linarith
   ·push Not at hnb
    have hR0:∫ t in y..b,max (t-nr) 0*gR' y δ t=0:=by
     have:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
       rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
     rw[this,intervalIntegral.integral_zero]
    have hlog_ge:δ≤Real.log (nr/y):=by
     calc δ=Real.log (b/y):=by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
      _≤Real.log (nr/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnb.le hy.le)
    rw[hL0,hR0,smoothPhi_eq_zero_of_ge hδ hlog_ge];ring
lemma smoothPsi_eq_ibp_psi1 {y δ:ℝ} (hy:0<y) (hδ:0<δ) : (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y))) = -(∫ t in (y*rexp (-δ))..y,psi1 t*gL' y δ t) - (∫ t in y..(y*rexp δ),psi1 t*gR' y δ t):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;set N:=⌊rexp δ*y⌋₊;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hpsi1_eq:∀ t∈Set.Icc a b, psi1 t=∑ n∈Finset.Icc 1 N,max (t-(n:ℝ)) 0*ArithmeticFunction.vonMangoldt n:=by
  intro t ht;have ht0:0≤t:=le_trans ha0.le ht.1;have hfl_le:⌊t⌋₊≤N:=Nat.floor_mono (by linarith[ht.2,show rexp δ*y=b by dsimp [b];ring])
  unfold psi1;symm;rw[← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
  ·refine Finset.sum_congr rfl fun n hn=>by
    rw[max_eq_left (by linarith[(Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2])]
  ·intro n hn hnot
   have hgt:⌊t⌋₊<n:=by simp only[Finset.mem_Icc] at hn hnot;omega
   rw[max_eq_right (by linarith[(Nat.floor_lt ht0).mp hgt]),zero_mul]
 have hL:∫ t in a..y,psi1 t*gL' y δ t = ∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n * ∫ t in a..y,max (t-(n:ℝ)) 0*gL' y δ t:=by
  have heq:∫ t in a..y,psi1 t*gL' y δ t = ∫ t in a..y,∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n*(max (t-(n:ℝ)) 0*gL' y δ t):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw[Set.uIcc_of_le hay] at ht;rw[hpsi1_eq t ⟨ht.1,ht.2.trans hyb⟩,Finset.sum_mul];refine Finset.sum_congr rfl fun n _=>by ring
  rw[heq,integral_finset_sum_gen]
  ·refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
  ·intro n _
   have hm:Continuous (fun t:ℝ=>max (t-(n:ℝ)) 0) := (continuous_id.sub continuous_const).max continuous_const
   exact (continuousOn_const.mul (hm.continuousOn.mul (continuousOn_gL' hy ha0))).intervalIntegrable_of_Icc hay
 have hR:∫ t in y..b,psi1 t*gR' y δ t = ∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n * ∫ t in y..b,max (t-(n:ℝ)) 0*gR' y δ t:=by
  have heq:∫ t in y..b,psi1 t*gR' y δ t = ∫ t in y..b,∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n*(max (t-(n:ℝ)) 0*gR' y δ t):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw[Set.uIcc_of_le hyb] at ht;rw[hpsi1_eq t ⟨hay.trans ht.1,ht.2⟩,Finset.sum_mul];refine Finset.sum_congr rfl fun n _=>by ring
  rw[heq,integral_finset_sum_gen]
  ·refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
  ·intro n _
   have hm:Continuous (fun t:ℝ=>max (t-(n:ℝ)) 0) := (continuous_id.sub continuous_const).max continuous_const
   exact (continuousOn_const.mul (hm.continuousOn.mul (continuousOn_gR' hy hy))).intervalIntegrable_of_Icc hyb
 rw[hL,hR,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun n hn=>?_
 rw[← ibp_max_sub_eq_smoothPhi hy hδ (Finset.mem_Icc.mp hn).1];ring
lemma ibp_tail_le_one {x y δ:ℝ} (hx:10000000000≤x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) : 4*rexp (2*δ)*(2*Real.log y+5)/(δ*y)≤1:=by
 have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(100000:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ_small:δ≤1/1000:=by
  have:32/√x≤32/100000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hexp_neg:0.99≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ),hδ_small]
 have hexp_pos:rexp δ≤1.01:=by
  have h1:=Real.add_one_le_exp (-δ);have h2:rexp δ*rexp (-δ)=1:=by rw[← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith only[h1,h2,hδ_small,Real.exp_pos δ]
 have hy_ge:9000000000≤y:=by nlinarith only[hx,hy_lo,hexp_neg]
 have hy_pos:0<y:=by linarith only[hy_ge]
 have hlog_ub:Real.log y≤4*y^(1/4:ℝ):=by
  have h1:(1/4:ℝ)*Real.log y≤rexp ((1/4:ℝ)*Real.log y) := (Real.add_one_le_exp _).trans' (by linarith)
  rw[mul_comm,← Real.rpow_def_of_pos hy_pos] at h1;linarith only[h1]
 have hy4_le:y^(1/4:ℝ)≤(√x)^(1/2:ℝ)*1.1:=by
  have hy_le:y≤1.01*x:=by nlinarith only[hy_hi,hexp_pos,hx0]
  have h1:y^(1/4:ℝ)≤(1.01*x)^(1/4:ℝ) := Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
  have h2:(1.01*x)^(1/4:ℝ)=(1.01:ℝ)^(1/4:ℝ)*(√x)^(1/2:ℝ):=by
   rw[Real.mul_rpow (by norm_num) hx0.le,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le];norm_num
  have h3:(1.01:ℝ)^(1/4:ℝ)≤1.1:=by
   have hpow:((1.01:ℝ)^(1/4:ℝ))^4≤(1.1:ℝ)^4:=by
    rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num
   have hnn:0≤(1.01:ℝ)^(1/4:ℝ):=Real.rpow_nonneg (by norm_num) _
   by_contra hgt;push Not at hgt;have:(1.1:ℝ)^4<((1.01:ℝ)^(1/4:ℝ))^4:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
   linarith only[hpow,this]
  have hnn:=Real.rpow_nonneg hsx_pos.le (1/2:ℝ);nlinarith only[h1,h2,h3,hnn]
 have hδy_ge:1.98*√x≤δ*y:=by
  have h1:2/√x*(0.99*x)≤δ*y := mul_le_mul hδ_lo (by nlinarith only[hy_lo,hexp_neg,hx0]) (by positivity) hδ0.le
  have h2:2/√x*(0.99*x)=1.98*√x:=by
   have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  linarith only[h1,h2]
 have hexp2:rexp (2*δ)≤1.05:=by
  rw[show 2*δ=δ+δ by ring,Real.exp_add];nlinarith only[hexp_pos,Real.exp_pos δ]
 have hsq_sx:(316:ℝ)≤(√x)^(1/2:ℝ):=by
  rw[← Real.sqrt_eq_rpow];exact Real.le_sqrt_of_sq_le (by linarith only[hsx_ge])
 have hsq_eq:(√x)^(1/2:ℝ)*(√x)^(1/2:ℝ)=√x:=by
  rw[← Real.rpow_add hsx_pos];norm_num
 have hlog_nn:0≤2*Real.log y+5:=by linarith only[Real.log_nonneg (by linarith only[hy_ge]:1≤y)]
 have hlog_y:2*Real.log y+5≤8.8*(√x)^(1/2:ℝ)+5:=by linarith only[hlog_ub,hy4_le]
 have hprod:4*rexp (2*δ)*(2*Real.log y+5)≤4.2*(8.8*(√x)^(1/2:ℝ)+5):=by
  nlinarith only[hexp2,hlog_y,hlog_nn,Real.exp_pos (2*δ)]
 have hnum_le:4*rexp (2*δ)*(2*Real.log y+5)≤δ*y:=by
  nlinarith only[hprod,hδy_ge,hsq_sx,hsq_eq]
 exact (div_le_one (by positivity)).mpr hnum_le
set_option maxHeartbeats 600000 in
theorem smooth_principal_sharp_bounds (hGRH:GRHHyp) {d:ℕ} [NeZero d] (hd:3≤d) {x y δ:ℝ} (hx:10000000000≤x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) : let S_princ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
  let U:=2/δ;let E_zeta:=√y * ((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1;let L_euler:=(d.primeFactors.card:ℝ)*Real.log (rexp δ*y);y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-E_zeta-L_euler≤S_princ ∧ S_princ≤y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2+E_zeta:=by
 classical
 intro S_princ U E_zeta L_euler;have hRH:=grh_implies_rh hGRH;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(100000:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ_small:δ≤1/1000:=by
  have:32/√x≤32/100000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hδ12:δ≤1/2:=by linarith only[hδ_small]
 have hU20:20≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hU_le_sx:U≤√x:=by
  dsimp [U];rw[div_le_iff₀ hδ0];have:=(div_le_iff₀ hsx_pos).mp hδ_lo;linarith only[this]
 set a:=y*rexp (-δ);set b:=y*rexp δ;have hexp_neg:0.99≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ),hδ_small]
 have hy_ge:9000000000≤y:=by nlinarith only[hx,hy_lo,hexp_neg]
 have hy_pos:0<y:=by linarith only[hy_ge]
 have ha_ge2:2≤a:=by dsimp [a];nlinarith only[hy_ge,hexp_neg]
 have ha0:0<a:=by linarith only[ha_ge2]
 have hay:a≤y:=mul_le_of_le_one_right hy_pos.le (Real.exp_le_one_iff.mpr (by linarith only[hδ0]))
 have hyb:y≤b:=le_mul_of_one_le_right hy_pos.le (Real.one_le_exp hδ0.le);let N:=⌊rexp δ*y⌋₊;let S_zeta:=∑ n∈Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y));have hN1:1≤N:=Nat.le_floor (by push_cast;nlinarith only[hy_ge,Real.one_le_exp hδ0.le])
 have hS_princ_eq:S_princ=∑ n∈Finset.Icc 1 N, (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0:ℝ)) * smoothPhi δ (Real.log ((n:ℝ)/y)):=by
  dsimp [S_princ,N];rw[Complex.re_sum];refine Finset.sum_congr rfl fun n _=>?_
  by_cases hc:Nat.Coprime n d
  ·rw[ite_eq_left hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hc),mul_one,Complex.ofReal_re]
  ·have hz:(1:DirichletCharacter ℂ d) (n:ZMod d)=0:=by
    simpa using ((1:DirichletCharacter ℂ d).apply_eq_zero_iff (n:ℤ)).2 (fun h=>hc (Nat.isCoprime_iff_coprime.mp h))
   rw[ite_eq_right hc,hz,mul_zero,Complex.zero_re,zero_mul]
 have hS_le:S_princ≤S_zeta:=by
  rw[hS_princ_eq];refine Finset.sum_le_sum fun n _=>?_
  have hphi_nn:0 ≤ smoothPhi δ (Real.log ((n:ℝ)/y)):=by
   rw[← tent_integral_eq_smoothPhi hδ0];refine intervalIntegral.integral_nonneg (by linarith only[hδ0]) fun v hv=>?_
   have hK_nn:0≤(1/δ)*(1-|v|/δ):=by
    have:|v|/δ≤1:=(div_le_one hδ0).mpr (abs_le.mpr hv);exact mul_nonneg (by positivity) (by linarith only[this])
   split_ifs<;>positivity
  split_ifs
  ·exact le_rfl
  ·rw[zero_mul];exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hphi_nn
 have hS_diff:S_zeta-S_princ≤L_euler:=by
  rw[hS_princ_eq];have hsub_eq:S_zeta-∑ n∈Finset.Icc 1 N, (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0:ℝ)) * smoothPhi δ (Real.log ((n:ℝ)/y)) = ∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):=by
   dsimp [S_zeta];rw[← Finset.sum_sub_distrib,Finset.sum_filter];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>ring
  rw[hsub_eq];have hphi_le1:∀ n:ℕ,smoothPhi δ (Real.log ((n:ℝ)/y))≤1:=fun n=>by
   calc smoothPhi δ (Real.log ((n:ℝ)/y)) = ∫ v in (-δ)..δ,((1/δ)*(1-|v|/δ))*(if Real.log ((n:ℝ)/y)≤v then (1:ℝ) else 0) := (tent_integral_eq_smoothPhi hδ0).symm
    _≤∫ v in (-δ)..δ,(1/δ)*(1-|v|/δ):=by
      refine intervalIntegral.integral_mono_on (by linarith only[hδ0]) (intervalIntegrable_tent_step (a:=(1:ℝ)) hδ0 (by linarith only[hδ0]) _) ((continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))).intervalIntegrable _ _) fun v hv=>?_
      have hK_nn:0≤(1/δ)*(1-|v|/δ):=by
       have:|v|/δ≤1:=(div_le_one hδ0).mpr (abs_le.mpr hv);exact mul_nonneg (by positivity) (by linarith only[this])
      split_ifs<;>linarith only[hK_nn]
    _=1:=Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ0
  have hle1:∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) ≤ ∑ n∈(Finset.range (N+1)).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n:=by
   calc _≤∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d),ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n _=>mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hphi_le1 n)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (fun n hn=>by
      simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_range] at hn ⊢;exact ⟨by omega,hn.2⟩)
      (fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg)
  refine hle1.trans ((Conjectures.Goldbach.FiniteFixedNonunitMangoldt d N (by omega) hN1).trans ?_)
  have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hNpos (Nat.floor_le (by positivity))) (Nat.cast_nonneg _)
 let T:ℝ:=y^2;have hT3:3≤T:=by dsimp [T];nlinarith only[hy_ge]
 have hUT:U≤T:=by
  have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;have hsx_le_y:√x≤y:=by nlinarith only[hsq,hsx_ge,hy_lo,hexp_neg]
  have hy_le_T:y≤T:=by dsimp [T];nlinarith only[hy_ge]
  exact hU_le_sx.trans (hsx_le_y.trans hy_le_T)
 obtain ⟨Z,hZ_mem,_⟩:=Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 T le_rfl hT3;let M_term:ℝ→ℂ:=fun t=>((t^2/2:ℝ):ℂ)
 let Z_term:ℝ→ℂ:=fun t =>
  ∑ ρ∈Z,((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))
 let E1:ℝ→ℂ:=fun t=>(psi1 t:ℂ)-(M_term t-Z_term t)
 have hE1_bnd:∀ t∈Set.Icc a b,‖E1 t‖≤2*b^2*(Real.log T+5)/T+4*b:=by
  intro t ht;obtain ⟨Zt,hZt_mem,hZt_bnd⟩:=Conjectures.Goldbach.ZetaTruncatedExplicitPsi t T (ha_ge2.trans ht.1) hT3;have hZ_eq:Zt=Z:=by ext s;rw[hZt_mem,hZ_mem]
  rw[hZ_eq] at hZt_bnd;have ht0:0≤t:=ha0.le.trans ht.1;have hlog_nn:0≤Real.log T+5:=by linarith only[Real.log_nonneg (by linarith only[hT3]:1≤T)]
  have hsq:t^2≤b^2:=pow_le_pow_left₀ ht0 ht.2 2;refine hZt_bnd.trans ?_;gcongr;exact ht.2
 have hpsi1_cont:ContinuousOn (fun t:ℝ=>(psi1 t:ℂ)) (Set.Icc a b):=by
  refine Complex.continuous_ofReal.comp_continuousOn ?_;have heq:Set.EqOn psi1 (fun t=>∑ n∈Finset.Icc 1 N,max (t-(n:ℝ)) 0*ArithmeticFunction.vonMangoldt n) (Set.Icc a b):=fun t ht=>by
   have ht0:0≤t:=ha0.le.trans ht.1;have hfl_le:⌊t⌋₊≤N:=Nat.floor_mono (by linarith only[ht.2,show rexp δ*y=b by dsimp [b];ring])
   unfold psi1;dsimp only;symm;rw[← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
   ·refine Finset.sum_congr rfl fun n hn=>by
     rw[max_eq_left (by linarith[(Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2])]
   ·intro n hn hnot
    have hgt:⌊t⌋₊<n:=by simp only[Finset.mem_Icc] at hn hnot;omega
    rw[max_eq_right (by linarith[(Nat.floor_lt ht0).mp hgt]),zero_mul]
  exact (continuousOn_sum_gen _ _ _ fun n _ =>
   (((continuous_id.sub continuous_const).max continuous_const).continuousOn).mul continuousOn_const).congr heq
 have hM_cont:ContinuousOn M_term (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow 2).div_const 2);have hZ_cont:ContinuousOn Z_term (Set.Icc a b) := continuousOn_sum_gen _ _ _ fun ρ _=>fun t ht =>
   ((continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const _).continuousWithinAt
 have hE1_cont:ContinuousOn E1 (Set.Icc a b):=hpsi1_cont.sub (hM_cont.sub hZ_cont);have hM_ibp:-(∫ t in a..y,M_term t*(gL' y δ t:ℂ))-(∫ t in y..b,M_term t*(gR' y δ t:ℂ)) = ((y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ):=by
  have h1:=ibp_tent hy_pos hδ0 (F:=M_term) (F':=fun t:ℝ=>(t:ℂ)) (fun t _=>by
    have hd:HasDerivAt (fun u:ℝ=>u^2/2) t t:=by
     simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact hd.ofReal_comp)
   (Complex.continuous_ofReal.continuousOn)
  rw[h1,change_var_tent hy_pos hδ0 Complex.continuous_ofReal.continuousOn];have hm1:=(Conjectures.Goldbach.GmSmoothingKernelMellin δ (1:ℂ) hδ0 one_ne_zero).1;have hfun:(fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)*((y*rexp v:ℝ):ℂ)) = fun v:ℝ=>(y:ℂ)*((((1/δ)*(1-|v|/δ):ℝ):ℂ)*Complex.exp ((1:ℂ)*(v:ℂ))):=by
   ext v;simp only[one_mul,Complex.ofReal_mul,Complex.ofReal_exp];ring
  rw[hfun,intervalIntegral.integral_const_mul,hm1];have hexp1:Complex.exp (((δ/2:ℝ):ℂ)*1)=(rexp (δ/2):ℂ):=by
   rw[mul_one,Complex.ofReal_exp]
  have hexp2:Complex.exp (((-(δ/2):ℝ):ℂ)*1)=(rexp (-(δ/2)):ℂ):=by
   rw[mul_one,Complex.ofReal_exp]
  rw[hexp1,hexp2];push_cast;ring
 have hZ_ibp:-(∫ t in a..y,Z_term t*(gL' y δ t:ℂ))-(∫ t in y..b,Z_term t*(gR' y δ t:ℂ)) = ∑ ρ∈Z,((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ) * (y:ℂ)^ρ*mellinKernel δ ρ/ρ:=by
  have hL_sum:∫ t in a..y,Z_term t*(gL' y δ t:ℂ) = ∑ ρ∈Z,∫ t in a..y,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gL' y δ t:ℂ):=by
   have:∫ t in a..y,Z_term t*(gL' y δ t:ℂ) = ∫ t in a..y,∑ ρ∈Z,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gL' y δ t:ℂ):=intervalIntegral.integral_congr fun t _=>by dsimp [Z_term];rw[Finset.sum_mul]
   rw[this,integral_finset_sum_gen];intro ρ _;have hc:ContinuousOn (fun t:ℝ =>
     ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (Set.Icc a y) := fun t ht=>((continuousAt_const.mul
     (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const _).continuousWithinAt
   exact (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0))).intervalIntegrable_of_Icc hay
  have hR_sum:∫ t in y..b,Z_term t*(gR' y δ t:ℂ) = ∑ ρ∈Z,∫ t in y..b,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gR' y δ t:ℂ):=by
   have:∫ t in y..b,Z_term t*(gR' y δ t:ℂ) = ∫ t in y..b,∑ ρ∈Z,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gR' y δ t:ℂ):=intervalIntegral.integral_congr fun t _=>by dsimp [Z_term];rw[Finset.sum_mul]
   rw[this,integral_finset_sum_gen];intro ρ _;have hc:ContinuousOn (fun t:ℝ =>
     ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (Set.Icc y b) := fun t ht=>((continuousAt_const.mul
     (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le hy_pos ht.1).ne'))).div_const _).continuousWithinAt
   exact (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos))).intervalIntegrable_of_Icc hyb
  rw[hL_sum,hR_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun ρ hρ=>?_
  have hmem:=(hZ_mem ρ).mp hρ;have hρne:ρ≠0:=fun h=>by rw[h] at hmem;norm_num at hmem
  have hρ1ne:ρ+1≠0:=fun h=>by
   have:=congr_arg Complex.re h;simp only[Complex.add_re,Complex.one_re,Complex.zero_re] at this;linarith only[this,hmem.1]
  have hF'_cont:ContinuousOn (fun t:ℝ =>
    ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^ρ/ρ) (Set.Icc a b) := fun t ht=>((continuousAt_const.mul
    (Complex.continuousAt_ofReal_cpow_const t ρ (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const ρ).continuousWithinAt
  have h1:=ibp_tent hy_pos hδ0 (F:=fun t:ℝ=>((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (F':=fun t:ℝ=>((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^ρ/ρ) (fun t ht=>by
    have ht0:0<t:=lt_of_lt_of_le ha0 ht.1;have hcp:HasDerivAt (fun u:ℝ=>(u:ℂ)^(ρ+1)) ((ρ+1)*(t:ℂ)^ρ) t:=by
     have hslit:(t:ℂ)∈Complex.slitPlane:=Complex.ofReal_mem_slitPlane.mpr ht0;have h1:HasDerivAt (fun z:ℂ=>z^(ρ+1)) ((ρ+1)*(t:ℂ)^(ρ+1-1)) (t:ℂ):=by
      simpa[mul_one] using (hasDerivAt_id (t:ℂ)).cpow_const hslit (c:=ρ+1)
     simpa[add_sub_cancel_right] using h1.comp_ofReal
    have hd:=(hcp.const_mul ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)).div_const (ρ*(ρ+1));refine hd.congr_deriv ?_;field_simp[hρne,hρ1ne])
   hF'_cont
  rw[h1,change_var_tent hy_pos hδ0 hF'_cont];have hmρ:=(Conjectures.Goldbach.GmSmoothingKernelMellin δ ρ hδ0 hρne).1;have hfun:(fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ) * (((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*((y*rexp v:ℝ):ℂ)^ρ/ρ)) = fun v:ℝ=>(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(y:ℂ)^ρ/ρ) * ((((1/δ)*(1-|v|/δ):ℝ):ℂ)*Complex.exp (ρ*(v:ℂ))):=by
   ext v;have hpow:((y*rexp v:ℝ):ℂ)^ρ=(y:ℂ)^ρ*Complex.exp (ρ*(v:ℂ)):=by
    rw[Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hy_pos.le (Real.exp_pos v).le, Complex.ofReal_exp,Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)];have hlog:Complex.log (Complex.exp (v:ℂ))=(v:ℂ):=by
     rw[← Complex.ofReal_exp,← Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp]
    rw[hlog,show (v:ℂ)*ρ=ρ*(v:ℂ) by ring]
   rw[hpow];ring
  rw[hfun,intervalIntegral.integral_const_mul,hmρ];unfold mellinKernel;push_cast;ring
 have hE1_ibp:‖-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))‖ ≤ 8*rexp δ/δ+1:=by
  set Emax:=2*b^2*(Real.log T+5)/T+4*b;have hL_norm:‖∫ t in a..y,E1 t*(gL' y δ t:ℂ)‖≤Emax*(1/(δ*y)):=by
   have hi1:IntervalIntegrable (fun t=>‖E1 t*(gL' y δ t:ℂ)‖) volume a y := ((hE1_cont.mono (Set.Icc_subset_Icc_right hyb)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0))).norm.intervalIntegrable_of_Icc hay
   have hi2:IntervalIntegrable (fun t=>Emax*gL' y δ t) volume a y := (continuousOn_const.mul (continuousOn_gL' hy_pos ha0)).intervalIntegrable_of_Icc hay
   have h1:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hay (f:=fun t=>E1 t*(gL' y δ t:ℂ))
   have h2:∫ t in a..y,‖E1 t*(gL' y δ t:ℂ)‖≤∫ t in a..y,Emax*gL' y δ t:=by
    refine intervalIntegral.integral_mono_on hay hi1 hi2 fun t ht=>?_
    have hgnn:=gL'_nonneg hy_pos hδ0 hδ12 (lt_of_lt_of_le ha0 ht.1) ht.2;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hgnn];exact mul_le_mul_of_nonneg_right (hE1_bnd t ⟨ht.1,ht.2.trans hyb⟩) hgnn
   have h3:∫ t in a..y,gL' y δ t=1/(δ*y):=by
    rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=gL y δ) (fun t ht=>by rw[Set.uIcc_of_le hay] at ht;exact hasDerivAt_gL hy_pos hδ0 (lt_of_lt_of_le ha0 ht.1)) ((continuousOn_gL' hy_pos ha0).intervalIntegrable_of_Icc hay),gL_mid hy_pos hδ0,gL_left hy_pos hδ0,sub_zero]
   rw[intervalIntegral.integral_const_mul,h3] at h2;exact h1.trans h2
  have hR_norm:‖∫ t in y..b,E1 t*(gR' y δ t:ℂ)‖≤Emax*(1/(δ*y)):=by
   have hi1:IntervalIntegrable (fun t=>‖E1 t*(gR' y δ t:ℂ)‖) volume y b := ((hE1_cont.mono (Set.Icc_subset_Icc_left hay)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos))).norm.intervalIntegrable_of_Icc hyb
   have hi2:IntervalIntegrable (fun t=>Emax*(-gR' y δ t)) volume y b := (continuousOn_const.mul (continuousOn_gR' hy_pos hy_pos).neg).intervalIntegrable_of_Icc hyb
   have h1:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hyb (f:=fun t=>E1 t*(gR' y δ t:ℂ))
   have h2:∫ t in y..b,‖E1 t*(gR' y δ t:ℂ)‖≤∫ t in y..b,Emax*(-gR' y δ t):=by
    refine intervalIntegral.integral_mono_on hyb hi1 hi2 fun t ht=>?_
    have hgnp:=gR'_nonpos hy_pos hδ0 (lt_of_lt_of_le hy_pos ht.1) ht.2;rw[norm_mul,Complex.norm_real,Real.norm_of_nonpos hgnp];exact mul_le_mul_of_nonneg_right (hE1_bnd t ⟨hay.trans ht.1,ht.2⟩) (by linarith only[hgnp])
   have h3:∫ t in y..b,-gR' y δ t=1/(δ*y):=by
    rw[intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=gR y δ) (fun t ht=>by rw[Set.uIcc_of_le hyb] at ht;exact hasDerivAt_gR hy_pos hδ0 (lt_of_lt_of_le hy_pos ht.1)) ((continuousOn_gR' hy_pos hy_pos).intervalIntegrable_of_Icc hyb),gR_right hy_pos hδ0,gR_mid hy_pos hδ0]
    ring
   rw[intervalIntegral.integral_const_mul,h3] at h2;exact h1.trans h2
  have htri:‖-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))‖ ≤ Emax*(2/(δ*y)):=by
   have h1:=norm_sub_le (-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))) (∫ t in y..b,E1 t*(gR' y δ t:ℂ));rw[norm_neg] at h1;have h2:Emax*(1/(δ*y))+Emax*(1/(δ*y))=Emax*(2/(δ*y)):=by ring
   linarith only[h1,h2,hL_norm,hR_norm]
  refine htri.trans ?_;have halg:Emax*(2/(δ*y)) = 8*rexp δ/δ+4*rexp (2*δ)*(2*Real.log y+5)/(δ*y):=by
   dsimp [Emax,b,T];rw[mul_pow,show Real.log (y^2)=2*Real.log y by rw[Real.log_pow];norm_num, show (rexp δ)^2=rexp (2*δ) by rw[← Real.exp_nat_mul];norm_num]
   field_simp[hδ0.ne',hy_pos.ne'];ring
  rw[halg];linarith only[ibp_tail_le_one hx hδ_lo hδ_hi hy_lo hy_hi]
 have hre_Z:∀ ρ∈Z,ρ.re=1/2:=fun ρ hρ=>by
  have hmem:=(hZ_mem ρ).mp hρ;exact re_eq_half_of_rh_zero (hRH:=hRH) hmem.1 hmem.2.1 hmem.2.2.2
 let term:ℂ→ℂ:=fun ρ =>
  ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(y:ℂ)^ρ*mellinKernel δ ρ/ρ
 let w0:ℂ→ℝ:=fun ρ =>
  (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖
 have hZ_norm:‖∑ ρ∈Z,term ρ‖ ≤ √y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)):=by
  have hnorm_term:∀ ρ∈Z,‖term ρ‖=√y*w0 ρ:=fun ρ hρ=>by
   have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ);dsimp [term,w0];rw[norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz];ring
  have hw2:∀ ρ∈Z,14 < |ρ.im|→|ρ.im|≤U → w0 ρ≤(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|):=by
   intro ρ hρ hgt _;have hm:=(mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).1;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le (by linarith only[hgt]) (Complex.abs_im_le_norm ρ)
   dsimp [w0]
   calc (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*((analyticOrderNatAt riemannZeta ρ:ℝ)*(1/‖ρ‖)):=by ring
    _≤(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)*(1/|ρ.im|)):=by gcongr
    _=(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|):=by ring
  have hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w0 ρ≤(1+δ^2/8)*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3):=by
   intro ρ hρ hU' _;have him:0 < |ρ.im|:=by linarith only[hU',hU20]
   have hm:=(mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).2 him;have hUeq:4/δ^2=U^2:=by dsimp [U];ring
   have hm':‖mellinKernel δ ρ‖≤(1+δ^2/8)*U^2/|ρ.im|^2:=by
    refine hm.trans ?_;have h1:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)=(1+δ^2/8)*U^2/‖ρ‖^2:=by rw[← hUeq];ring
    rw[h1];gcongr;exact Complex.abs_im_le_norm ρ
   have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le him (Complex.abs_im_le_norm ρ);dsimp [w0]
   calc (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*(1/‖ρ‖)*(analyticOrderNatAt riemannZeta ρ:ℝ):=by ring
    _≤((1+δ^2/8)*U^2/|ρ.im|^2)*(1/|ρ.im|)*(analyticOrderNatAt riemannZeta ρ:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
    _=(1+δ^2/8)*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3):=by ring
  have htail:=zeta_zero_sum_above_14 hRH hU20 hUT (by positivity) (by linarith only[sq_nonneg δ]) Z hZ_mem w0 hw2 hw3
  have htiny:U^2*zetaNUpper T/T^3≤0.002:=by
   have hTpos:0<T:=by linarith only[hT3]
   have hlogT_le:Real.log T≤T:=(Real.log_le_sub_one_of_pos hTpos).trans (by linarith only[hTpos])
   have hlog2:Real.log (T/(2*π*rexp 1))≤Real.log T := Real.log_le_log (by positivity) (div_le_self hTpos.le (by nlinarith only[Real.pi_gt_three,Real.exp_one_gt_d9]))
   have hlog_div_nn:0≤Real.log (T/(2*π*rexp 1)):=by
    refine Real.log_nonneg ?_;rw[one_le_div (by positivity)]
    have hp:=Real.pi_lt_d2;have he:=Real.exp_one_lt_d9;have hT20:20≤T:=hU20.trans hUT;nlinarith only[hp,he,Real.pi_pos,Real.exp_pos 1,hT20]
   have hlogT_nn:0≤Real.log T:=Real.log_nonneg (by linarith only[hT3])
   have hNU_nn:0≤zetaNUpper T:=by unfold zetaNUpper;positivity
   have hNU_le:zetaNUpper T≤T^2:=by
    unfold zetaNUpper;have h1:(T/π)*Real.log (T/(2*π*rexp 1))≤T*T/3:=by
     have:T/π≤T/3:=div_le_div_of_nonneg_left hTpos.le (by norm_num) Real.pi_gt_three.le
     calc (T/π)*Real.log (T/(2*π*rexp 1)) ≤ (T/3)*T:=mul_le_mul this (hlog2.trans hlogT_le) hlog_div_nn (by positivity)
      _=T*T/3:=by ring
    have hT20:20≤T:=hU20.trans hUT;nlinarith only[h1,hlogT_le,hT20]
   have hU2_le:U^2≤x:=by
    calc U^2≤(√x)^2:=pow_le_pow_left₀ (by positivity) hU_le_sx 2
     _=x:=Real.sq_sqrt hx0.le
   calc U^2*zetaNUpper T/T^3 ≤ x*T^2/T^3:=div_le_div_of_nonneg_right (mul_le_mul hU2_le hNU_le hNU_nn hx0.le) (by positivity)
    _=x/T:=by field_simp[hTpos.ne']
    _≤0.002:=by rw[div_le_iff₀ hTpos];dsimp [T];nlinarith only[hx,hy_ge,hy_lo,hexp_neg]
  calc ‖∑ ρ∈Z,term ρ‖ ≤ ∑ ρ∈Z,‖term ρ‖:=norm_sum_le _ _
   _=√y*∑ ρ∈Z,w0 ρ:=by
     rw[Finset.mul_sum];exact Finset.sum_congr rfl hnorm_term
   _≤√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+U^2*zetaNUpper T/T^3)) := mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
   _≤_:=by gcongr
 have hS_zeta_ibp:(S_zeta:ℂ) = -(∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ)) - (∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ)):=by
  have h1:=smoothPsi_eq_ibp_psi1 hy_pos hδ0;change S_zeta=_ at h1;rw[h1];push_cast;rw[show ((∫ t in a..y,psi1 t*gL' y δ t:ℝ):ℂ)=∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ) by
     rw[← intervalIntegral.integral_ofReal];congr 1;ext t;push_cast;rfl, show ((∫ t in y..b,psi1 t*gR' y δ t:ℝ):ℂ)=∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ) by
     rw[← intervalIntegral.integral_ofReal];congr 1;ext t;push_cast;rfl]
 have hdiff_complex:(S_zeta:ℂ)-((y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ) = -(∑ ρ∈Z,term ρ) + (-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))):=by
  have hL_split:∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ) = (∫ t in a..y,M_term t*(gL' y δ t:ℂ)) - (∫ t in a..y,Z_term t*(gL' y δ t:ℂ)) + (∫ t in a..y,E1 t*(gL' y δ t:ℂ)):=by
   have h1:∀ t,(psi1 t:ℂ)*(gL' y δ t:ℂ) = (M_term t*(gL' y δ t:ℂ)-Z_term t*(gL' y δ t:ℂ))+E1 t*(gL' y δ t:ℂ):=fun t=>by
    dsimp [E1];ring
   have hgL':ContinuousOn (fun t:ℝ=>(gL' y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0)
   have iM:IntervalIntegrable (fun t=>M_term t*(gL' y δ t:ℂ)) volume a y := ((hM_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   have iZ:IntervalIntegrable (fun t=>Z_term t*(gL' y δ t:ℂ)) volume a y := ((hZ_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   have iE:IntervalIntegrable (fun t=>E1 t*(gL' y δ t:ℂ)) volume a y := ((hE1_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   rw[intervalIntegral.integral_congr fun t _=>h1 t, intervalIntegral.integral_add (iM.sub iZ) iE,intervalIntegral.integral_sub iM iZ]
  have hR_split:∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ) = (∫ t in y..b,M_term t*(gR' y δ t:ℂ)) - (∫ t in y..b,Z_term t*(gR' y δ t:ℂ)) + (∫ t in y..b,E1 t*(gR' y δ t:ℂ)):=by
   have h1:∀ t,(psi1 t:ℂ)*(gR' y δ t:ℂ) = (M_term t*(gR' y δ t:ℂ)-Z_term t*(gR' y δ t:ℂ))+E1 t*(gR' y δ t:ℂ):=fun t=>by
    dsimp [E1];ring
   have hgR':ContinuousOn (fun t:ℝ=>(gR' y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos)
   have iM:IntervalIntegrable (fun t=>M_term t*(gR' y δ t:ℂ)) volume y b := ((hM_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   have iZ:IntervalIntegrable (fun t=>Z_term t*(gR' y δ t:ℂ)) volume y b := ((hZ_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   have iE:IntervalIntegrable (fun t=>E1 t*(gR' y δ t:ℂ)) volume y b := ((hE1_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   rw[intervalIntegral.integral_congr fun t _=>h1 t, intervalIntegral.integral_add (iM.sub iZ) iE,intervalIntegral.integral_sub iM iZ]
  rw[hS_zeta_ibp,hL_split,hR_split];linear_combination hM_ibp-hZ_ibp
 have hS_zeta_err:|S_zeta-y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2|≤E_zeta:=by
  have hnorm:‖((S_zeta-y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ)‖≤E_zeta:=by
   rw[Complex.ofReal_sub,hdiff_complex];refine (norm_add_le _ _).trans ?_;rw[norm_neg];dsimp [E_zeta];linarith only[hZ_norm,hE1_ibp]
  rw[Complex.norm_real,Real.norm_eq_abs] at hnorm;exact hnorm
 rcases abs_le.mp hS_zeta_err with ⟨hlo,hhi⟩;exact ⟨by linarith only[hlo,hS_diff],by linarith only[hhi,hS_le]⟩
end ModSixteenZetaIBP

end

noncomputable section

namespace ModSixteenRoute

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenSharpTail
open ModSixteenZetaIBP

lemma psiAP_nat_eq_range (x1 x2 x3:ℕ) : psiAP (x3:ℝ) x1 x2 = ∑ x11∈Finset.range (x3+1) with x11 % x1=x2 % x1,ArithmeticFunction.vonMangoldt x11:=by
 unfold psiAP;rw[Nat.floor_natCast];have hsub:(Finset.Icc 1 x3).filter (fun n=>Nat.ModEq x1 n x2) ⊆ (Finset.range (x3+1)).filter (fun n=>n % x1=x2 % x1):=by
  intro n hn;obtain ⟨hmem,hmod⟩:=Finset.mem_filter.mp hn;obtain ⟨_,hle⟩:=Finset.mem_Icc.mp hmem;exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hmod⟩
 refine Finset.sum_subset hsub fun n hn hnot=>?_
 obtain ⟨hmem,hmod⟩:=Finset.mem_filter.mp hn;have hlt:n<x3+1:=Finset.mem_range.mp hmem;have hn0:n=0:=by
  by_contra hne;exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hmod⟩)
 subst hn0;simp
lemma log_ge_nine_of_ge_20000 {U:ℝ} (hU:20000≤U):(9:ℝ)≤Real.log U:=by
 have h9:rexp 9≤(2.7183:ℝ)^9:=by
  rw[show (9:ℝ)=(9:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith[Real.exp_one_lt_d9]) 9
 have h20:(2.7183:ℝ)^9≤20000:=by norm_num
 calc (9:ℝ)=Real.log (rexp 9):=(Real.log_exp 9).symm
  _≤Real.log U:=Real.log_le_log (Real.exp_pos 9) (by linarith)
lemma log_le_three_of_le_14 {v:ℝ} (hv0:0<v) (hv14:v≤14):Real.log v≤3:=by
 have h14:(14:ℝ)≤rexp 3:=by
  have he:=Real.exp_one_gt_d9;rw[show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hpow:(2.718:ℝ)^3≤(rexp 1)^3:=pow_le_pow_left₀ (by norm_num) (by linarith) 3
  linarith[show (14:ℝ)≤(2.718:ℝ)^3 by norm_num]
 calc Real.log v≤Real.log (rexp 3):=Real.log_le_log hv0 (hv14.trans h14)
  _=3:=Real.log_exp 3
lemma log_ge_two_of_ge_14:(2:ℝ)≤Real.log 14:=by
 have h14:rexp 2≤14:=by
  have he:=Real.exp_one_lt_d9;rw[show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hpow:(rexp 1)^2≤(2.719:ℝ)^2:=pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 2
  linarith[show (2.719:ℝ)^2≤14 by norm_num]
 calc (2:ℝ)=Real.log (rexp 2):=(Real.log_exp 2).symm
  _≤Real.log 14:=Real.log_le_log (Real.exp_pos 2) h14
lemma zetaTailPart2_nonneg {U:ℝ} (hU:20000≤U):0≤zetaTailPart2 14 U:=by
 unfold zetaTailPart2;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hl14_lo:=log_ge_two_of_ge_14;have hl14_hi:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 have hdiv:-3≤Real.log (1/(2*π*rexp 1)):=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK]
 have hmul:-3*(Real.log U-Real.log 14) ≤ Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) := mul_le_mul_of_nonneg_right hdiv (by linarith only[hlU,hl14_hi])
 have hquad:0≤-3*(Real.log U-Real.log 14)+((Real.log U)^2-(Real.log 14)^2)/2:=by
  nlinarith only[hlU,hl14_lo,hl14_hi]
 have h1:0≤(1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2) := mul_nonneg (by positivity) (by linarith only[hmul,hquad])
 linarith only[h1,hl14_lo]
lemma zetaSumPart3_nonneg {U:ℝ} (hU:20000≤U):0≤zetaSumPart3 U:=by
 unfold zetaSumPart3;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have h1:0≤Real.log (1/(2*π*rexp 1))+Real.log U+1/2:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK,hlU]
 have h2:0≤(3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) := mul_nonneg (by positivity) h1
 have h3:0≤(11.75+0.4*(Real.log U+1/3))/U:=by
  have:0<U:=by linarith only[hU]
  have:0≤Real.log U:=by linarith only[hlU]
  positivity
 linarith only[h2,h3]
lemma zeroTailPart2_nonneg_gen {q:ℕ} (hq:2≤q) {T₀ U:ℝ} (hT2:2≤T₀) (hT8:T₀≤8) (hU:20000≤U) : 0≤zeroTailPart2 q T₀ U 0:=by
 unfold zeroTailPart2;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hlT_lo:(0.693:ℝ)≤Real.log T₀:=by
  have:Real.log 2≤Real.log T₀:=Real.log_le_log (by norm_num) hT2
  linarith only[this,Real.log_two_gt_d9]
 have hlT_hi:Real.log T₀≤3:=log_le_three_of_le_14 (by linarith only[hT2]) (by linarith only[hT8])
 have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq1:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hdiv:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
  rw[Real.log_div hqpos.ne' (by positivity)];linarith only[hq1,hK]
 have hmul:-3*(Real.log U-Real.log T₀) ≤ Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) := mul_le_mul_of_nonneg_right hdiv (by linarith only[hlU,hlT_hi])
 have hquad:0≤-3*(Real.log U-Real.log T₀)+((Real.log U)^2-(Real.log T₀)^2)/2:=by
  nlinarith only[hlU,hlT_lo,hlT_hi]
 have h1:0≤(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + ((Real.log U)^2-(Real.log T₀)^2)/2) := mul_nonneg (by positivity) (by linarith only[hmul,hquad])
 have h2:0≤(0.35*Real.log (q:ℝ)+6.5)/T₀:=div_nonneg (by linarith only[hq1]) (by linarith only[hT2])
 have h3:0≤0.35*(1+Real.log T₀)/T₀:=div_nonneg (by linarith only[hlT_lo]) (by linarith only[hT2])
 rw[zero_div,sub_zero];linarith only[h1,h2,h3]
lemma zeroSumPart3_nonneg_gen {q:ℕ} (hq:2≤q) {U:ℝ} (hU:20000≤U) : 0≤zeroSumPart3 q U:=by
 unfold zeroSumPart3;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq1:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have h1:0≤Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2:=by
  rw[Real.log_div hqpos.ne' (by positivity)];linarith only[hq1,hK,hlU]
 have h2:0≤(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) := mul_nonneg (by positivity) h1
 have h3:0≤(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U:=by
  have:0<U:=by linarith only[hU]
  have:0≤Real.log U:=by linarith only[hlU]
  positivity
 linarith only[h2,h3]
noncomputable def zetaTerm (x:ℝ) (c:ℕ):ℝ := let δ:ℝ:=(c:ℝ)/√x
 let U:ℝ:=2/δ;rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/(c:ℝ) + (1+2*(Real.log x+2*δ))/√x
noncomputable def chiTerm (x:ℝ) (c:ℕ) (q:ℕ) (T₀:ℝ):ℝ := let δ:ℝ:=(c:ℝ)/√x
 let U:ℝ:=2/δ;rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012 + 7*(Real.log x+2*δ))/√x
noncomputable def chiTermP (x:ℝ) (c q:ℕ) (T₀ P:ℝ):ℝ := chiTerm x c q T₀+rexp ((c:ℝ)/√x/2)*(1+((c:ℝ)/√x)^2/32)*P
set_option maxHeartbeats 1000000 in
theorem psi_err (hGRH:GRHHyp) {d a c:ℕ} [NeZero d] (hd3:3≤d) (hd16:d≤16) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) {x:ℝ} (hx:300000000000≤x) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) : let ph:ℝ:=(d.totient:ℝ)
  |psiAP x d a-x/ph|/√x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x) + zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/ph:=by
 intro ph;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(547722:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hc2R:(2:ℝ)≤(c:ℝ):=by exact_mod_cast hc2
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hc0:(0:ℝ)<(c:ℝ):=by linarith only[hc2R]
 set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_lo:2/√x≤δ:=div_le_div_of_nonneg_right hc2R hsx_pos.le;have hδ_hi:δ≤32/√x:=div_le_div_of_nonneg_right hc32R hsx_pos.le;have hδ_small:δ≤1/10000:=by
  have:32/√x≤32/547722:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hU_ge:20000≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hph_ge2:(2:ℝ)≤ph:=by dsimp [ph];exact_mod_cast totient_ge_two_of_three_le hd3
 have hph_pos:0<ph:=by linarith only[hph_ge2]
 have hd_lt_sx:(d:ℝ)<√x:=by
  have:(d:ℝ)≤16:=by exact_mod_cast hd16
  linarith only[this,hsx_ge]
 have hω:(d.primeFactors.card:ℝ)≤2:=by exact_mod_cast hpf
 have hlog_expy:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → Real.log (rexp δ*y)≤Real.log x+2*δ:=by
  intro y _ hy_hi;have h1:rexp δ*y≤x*rexp (2*δ):=by
   calc rexp δ*y≤rexp δ*(x*rexp δ):=mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
    _=x*(rexp δ*rexp δ):=by ring
    _=x*rexp (2*δ):=by rw[← Real.exp_add];ring_nf
  have hy0:0<y:=lt_of_lt_of_le (by positivity) ‹x*rexp (-δ)≤y›
  calc Real.log (rexp δ*y)≤Real.log (x*rexp (2*δ)) := Real.log_le_log (by positivity) h1
   _=Real.log x+2*δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
 have hsqy_le:∀ y:ℝ,y≤x*rexp δ→√y≤√x*rexp (δ/2):=by
  intro y hy_hi
  calc √y≤√(x*rexp δ):=Real.sqrt_le_sqrt hy_hi
   _=√x*√(rexp δ):=Real.sqrt_mul hx0.le _
   _=√x*rexp (δ/2):=by rw[← Real.exp_half δ]
 have hnonprinc_bnd:∀ (y:ℝ),x*rexp (-δ)≤y→y≤x*rexp δ → ∀ (χ:DirichletCharacter ℂ d),χ≠1 → ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
  intro y hy_lo hy_hi χ hχ1;set q:=χ.conductor;have:NeZero q:=⟨χ.conductor_ne_zero⟩;have hq2:2≤q:=two_le_conductor_of_ne_one χ hχ1;have hq_le_d:q≤d:=Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hq_lt_sx:(q:ℝ)<√x:=lt_of_le_of_lt (by exact_mod_cast hq_le_d) hd_lt_sx
  set χq:=χ.primitiveCharacter;have hχq:χq.IsPrimitive:=χ.primitiveCharacter_isPrimitive;have hagree:∀ n:ℕ,Nat.Coprime n d→χ (n:ZMod d)=χq (n:ZMod q):=fun n hn=>by
   dsimp [χq];simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have heuler:=smoothed_euler_loss χ χq hagree hy2 hδ0;set T₀:ℝ:=TH χ;have hT2:2≤T₀:=hT2 χ;have hT8:T₀≤8:=hT8 χ;obtain ⟨Zlow,hZlow_mem,hprim_bnd⟩:=primitiveCharacter_smooth_split_bound hGRH hq2 χq hχq (by linarith only[hx]:(340000:ℝ)≤x) hq_lt_sx hδ_lo hδ_hi hy_lo hy_hi hT2 (by linarith only[hT8,hU_ge]:T₀≤2/δ) (fun Z _=>Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)
  have hterm:∀ z∈Zlow,‖((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖):=by
   intro z hz;have hy0:0<y:=by linarith only[hy2]
   obtain ⟨hre0,hre1,-,hzero⟩:=(hZlow_mem z).mp hz;have hre:z.re=1/2:=zero_re_eq_half hGRH χq hχq hre0 hre1 hzero;have hyz:‖(y:ℂ)^z‖=√y:=by
    rw[Complex.norm_cpow_eq_rpow_re_of_pos hy0,hre,Real.sqrt_eq_rpow]
   have hk:=(mellinKernel_bound_half hδ0 (by linarith only[hδ_small]) hre).1
   rw[norm_div,norm_mul,norm_mul,hyz,Complex.norm_natCast]
   calc (analyticOrderNatAt χq.LFunction z:ℝ)*√y*‖mellinKernel δ z‖/‖z‖ ≤ (analyticOrderNatAt χq.LFunction z:ℝ)*√y*(1+δ^2/32)/‖z‖:=by
         gcongr
    _=_:=by ring
  have hlowb:‖∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32)*PN χ := calc _≤∑ z∈Zlow,√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _=√y*(1+δ^2/32) * ∑ z∈Zlow,(analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖:=by rw[Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (hlow χ hχ1 Zlow inferInstance hZlow_mem) (by positivity)
  have hztail_le:U^2*nUpper q (x^2)/(x^2)^3≤0.002:=by
   have hqm1:1≤qmaxNat d:=by unfold qmaxNat;split_ifs<;>omega
   have hqm_d:qmaxNat d≤d:=by unfold qmaxNat;split_ifs<;>omega
   have hq_qm:q≤qmaxNat d:=conductor_le_qmaxNat hd3 χ;have hmono:nUpper q (x^2)≤nUpper (qmaxNat d) (x^2):=by
    unfold nUpper;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
    have hqdR:(q:ℝ)≤(qmaxNat d:ℝ):=by exact_mod_cast hq_qm
    have h1:Real.log ((q:ℝ)*x^2/(2*π*rexp 1)) ≤ Real.log ((qmaxNat d:ℝ)*x^2/(2*π*rexp 1)) := Real.log_le_log (by positivity) (by gcongr)
    have h2:Real.log ((q:ℝ)*x^2)≤Real.log ((qmaxNat d:ℝ)*x^2) := Real.log_le_log (by positivity) (by gcongr)
    nlinarith[div_nonneg (sq_nonneg x) Real.pi_pos.le]
   have h2:=primitiveCharacter_zero_tail hqm1 hqm_d (by linarith only[hx]:(340000:ℝ)≤x) hd_lt_sx hδ0 hδ_lo
   have h3:U^2*nUpper q (x^2)/(x^2)^3≤U^2*nUpper (qmaxNat d) (x^2)/(x^2)^3:=by gcongr
   dsimp only[U] at h3 ⊢;linarith only[h3,h2]
  have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hsum_nn:0≤(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
   have hp2_nn:=zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge;have hp3_nn:=zeroSumPart3_nonneg_gen hq2 hU_ge;positivity
  have htri:‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) - (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q))‖ + ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)‖:=by
   set A:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d);set B:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)
   calc ‖A‖=‖(A-B)+B‖:=by ring_nf
    _≤‖A-B‖+‖B‖:=norm_add_le _ _
  have hsqrt_part:√y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3)) ≤ √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))):=by
   have hmid:(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/32)*zeroTailPart2 q T₀ U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
    have hb:(1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/8)*(zeroSumPart3 q U+0.002) := mul_le_mul_of_nonneg_left (by linarith only[hztail_le]) (by positivity)
    linarith only[hb]
   calc √y*_ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
    _≤(√x*rexp (δ/2))*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn
    _=_:=by ring
  have hchi_eq:√x*chiTermP x c q T₀ (PN χ) = √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ)) + √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   unfold chiTermP chiTerm;dsimp only[δ,U];field_simp[hsx_pos.ne']
  have hpen:√y*(1+δ^2/32)*PN χ ≤ √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   have:=hsqy_le y hy_hi;have:=hPN χ;gcongr
  have hsplit:=norm_sub_le ((∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z) (∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z);rw[add_sub_cancel_right] at hsplit;rw[hchi_eq];linarith only[htri,heuler,heuler2,hprim_bnd,hsqrt_part,hlowb,hpen,hsplit]
 set S_np:ℝ:=∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ);have horth_diff:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → let S_ap:ℝ:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else 0
   let S_pr:ℝ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
   |ph*S_ap-S_pr|≤√x*S_np:=by
  intro y hy_lo hy_hi S_ap S_pr;have horth:=smooth_orthogonality ha y δ;have hre_lhs:((d.totient:ℂ) * (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)).re=ph*S_ap:=by
   have hcast:(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)=((S_ap:ℝ):ℂ):=by
    dsimp [S_ap];rw[Complex.ofReal_sum];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>simp
   rw[hcast,show (d.totient:ℂ)=((ph:ℝ):ℂ) from (Complex.ofReal_natCast d.totient).symm, ← Complex.ofReal_mul,Complex.ofReal_re]
  have hsplit:(∑ χ:DirichletCharacter ℂ d,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) = (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)) + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d):=by
   rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (1:DirichletCharacter ℂ d))];congr 1;have hunit:IsUnit (a:ZMod d)⁻¹:=by
    obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime a d).mpr ha;rw[← hu,ZMod.inv_coe_unit];exact (u⁻¹).isUnit
   rw[MulChar.one_apply hunit,one_mul]
  have hsub_eq:ph*S_ap-S_pr = (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)).re:=by
   have hre:=congrArg Complex.re horth;rw[hre_lhs,hsplit,Complex.add_re] at hre;dsimp [S_pr];linarith only[hre]
  rw[hsub_eq];refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, ‖χ (a:ZMod d)⁻¹*∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
        refine Finset.sum_le_sum fun χ hχ=>?_
        rw[norm_mul];have h1:‖χ (a:ZMod d)⁻¹‖≤1:=χ.norm_le_one _;have h2:=hnonprinc_bnd y hy_lo hy_hi χ (Finset.ne_of_mem_erase hχ)
        calc ‖χ (a:ZMod d)⁻¹‖*_≤1*_:=mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _=_:=one_mul _
      _≤√x*chiTermP x c χ.conductor (TH χ) (PN χ):=h2
   _=√x*S_np:=by rw[← Finset.mul_sum]
 have hpr_err_le:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → √y*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+(d.primeFactors.card:ℝ)*Real.log (rexp δ*y) ≤ √x*zetaTerm x c:=by
  intro y hy_lo hy_hi;have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have hsum_nn:0≤(1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002):=by
   have hp2_nn:=zetaTailPart2_nonneg hU_ge;have hp3_nn:=zetaSumPart3_nonneg hU_ge;positivity
  have hsq_bnd:√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn;have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hzeta_eq:√x*zetaTerm x c = √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+2*(Real.log x+2*δ):=by
   unfold zetaTerm;dsimp only[δ,U];field_simp[hc0.ne',hsx_pos.ne'];ring
  rw[hzeta_eq];linarith only[hsq_bnd,heuler2]
 obtain ⟨hsand_lo,hsand_hi⟩:=smoothPhi_ap_sandwich (by linarith only[hx]:(2:ℝ)≤x) hδ0 d a
 have hy_lo_le_hi:x*rexp (-δ)≤x*rexp δ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only[hδ0])) hx0.le
 have hpr_lo:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi le_rfl hy_lo_le_hi).1
 have hpr_hi:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi hy_lo_le_hi le_rfl).2
 have hpr_err_lo:=hpr_err_le (x*rexp (-δ)) le_rfl hy_lo_le_hi;have hpr_err_hi:=hpr_err_le (x*rexp δ) hy_lo_le_hi le_rfl;have horth_lo:=horth_diff (x*rexp (-δ)) le_rfl hy_lo_le_hi;have horth_hi:=horth_diff (x*rexp δ) hy_lo_le_hi le_rfl;have hsinh_ge1:1≤((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:=by
  have h:=sinh_div_sq_ge_one (show 0<δ/2 by linarith only[hδ0])
  simpa[show 2*(δ/2)=δ by ring] using h
 have hsinh_le:((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ^2/8:=by
  have h:=sinh_div_sq_le (show 0<δ/2 by linarith only[hδ0]) (by linarith only[hδ_small])
  simpa[show 2*(δ/2)=δ by ring,show (δ/2)^2/2=δ^2/8 by ring] using h
 have hexp_ub:rexp δ≤1+δ+δ^2:=by
  linarith only[exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only[hδ_small]:δ≤1/2)]
 have hshift_hi:(x*rexp δ)*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-x ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have hprod:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ+2*δ^2:=by
   have h1:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤(1+δ+δ^2)*(1+δ^2/8) := mul_le_mul hexp_ub hsinh_le (by positivity) (by positivity)
   have hδ3:δ^3≤δ^2:=by nlinarith only[hδ0,hδ_small]
   have hδ4:δ^4≤δ^2:=by nlinarith only[hδ0,hδ_small,hδ3]
   nlinarith only[h1,hδ0,hδ_small,hδ3,hδ4]
  have hdx:(δ+2*δ^2)*x=((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hxm:x*(rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2)≤x*(1+δ+2*δ^2) := mul_le_mul_of_nonneg_left hprod hx0.le;rw[mul_assoc];linarith only[hxm,hdx]
 have hshift_lo:x-(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have h1:x*rexp (-δ)≤(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 := le_mul_of_one_le_right (by positivity) hsinh_ge1
  have h2:x-x*rexp (-δ)≤δ*x:=by
   have h3:=one_sub_exp_neg_le_of_nonneg (u:=δ);nlinarith only[h3,hx0]
  have hdx:δ*x=(c:ℝ)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hpos2:0≤(2*(c:ℝ)^2/√x)*√x:=by positivity
  linarith only[h1,h2,hdx,hpos2]
 have habs_ph:|ph*psiAP x d a-x| ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
  have hhi_psi:ph*psiAP x d a-x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*psiAP x d a≤ph*_:=mul_le_mul_of_nonneg_left hsand_hi hph_pos.le;have h2:=(abs_le.mp horth_hi).2;have heu_nn:0≤(d.primeFactors.card:ℝ)*Real.log (rexp δ*(x*rexp δ)):=by
    have he1:1≤rexp δ:=Real.one_le_exp hδ0.le;have hxe:1≤x*rexp δ:=by nlinarith only[hx,he1]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith only[hxe,he1]))
   dsimp only[U] at hpr_err_hi;linarith only[h1,h2,hpr_hi,hpr_err_hi,hshift_hi,heu_nn]
  have hlo_psi:x-ph*psiAP x d a ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*_≤ph*psiAP x d a:=mul_le_mul_of_nonneg_left hsand_lo hph_pos.le;have h2:=(abs_le.mp horth_lo).1;dsimp only[U] at hpr_err_lo;linarith only[h1,h2,hpr_lo,hpr_err_lo,hshift_lo]
  rw[abs_le];constructor<;>linarith only[hhi_psi,hlo_psi]
 have hdiv:|psiAP x d a-x/ph|/√x=|ph*psiAP x d a-x|/(ph*√x):=by
  have heq:psiAP x d a-x/ph=(ph*psiAP x d a-x)/ph:=by field_simp[hph_pos.ne']
  rw[heq,abs_div,abs_of_pos hph_pos,div_div]
 rw[hdiv];have hrhs_eq : ((((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x)/(ph*√x) = (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)/ph:=by
  field_simp[hph_pos.ne',hsx_pos.ne']
 rw[← hrhs_eq];exact div_le_div_of_nonneg_right habs_ph (by positivity)
noncomputable def zetaTermBox (A B c:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let log14_lo:ℝ:=(logLo 14:ℝ)/1000000;let log14_hi:ℝ:=(logHi 14:ℝ)/1000000;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_d:ℝ:=1+d_hi+d_hi^2;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi) + (logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;let p3:ℝ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5) + (11.75+0.4*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + 8*exp_d/(c:ℝ)+(1+2*(logB_hi+2*d_hi))/sA_lo
noncomputable def chiTermBox (A B c q pT:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logQ_hi:ℝ:=(logHi q:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;let logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;let T0:ℝ:=(pT:ℝ)/10;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi) + (logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;let p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo
lemma logHi_le_28377 {q:ℕ} (hq2:2≤q) (hq10:q≤16) : (logHi q:ℝ)/1000000≤2.8377:=by
 interval_cases q<;>norm_num[logHi]
lemma zetaTerm_le_box {A B c:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) : zetaTerm x c≤zetaTermBox A B c:=by
 unfold zetaTerm zetaTermBox;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set log14_lo:ℝ:=(logLo 14:ℝ)/1000000;set log14_hi:ℝ:=(logHi 14:ℝ)/1000000;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_d:ℝ:=1+d_hi+d_hi^2;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlog14_lo:log14_lo≤Real.log 14:=by simpa using (logLo_le_log_le_logHi (by norm_num:1≤14)).1
 have hlog14_hi:Real.log 14≤log14_hi:=by simpa using (logLo_le_log_le_logHi (by norm_num:1≤14)).2
 have hlog14_lo_nn:0≤log14_lo:=by dsimp [log14_lo];norm_num[logLo]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_d_le:rexp δ≤exp_d:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half hδ0.le hδ_half;dsimp [exp_d];nlinarith only[h1,hδ0,hδ_le]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlog1K:Real.log (1/(2*π*rexp 1))≤-2.8377:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hl14_hi3:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 set p2:ℝ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;have hp2_bnd:zetaTailPart2 14 U≤p2:=by
  unfold zetaTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log 14:=by linarith only[hU20,hl14_hi3]
  have hprod_le:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) ≤ (-2.8377)*(logU_lo-log14_hi):=by
   have h1:=mul_le_mul_of_nonneg_right hlog1K hlogU_sub_nn;have h2:(-2.8377:ℝ)*(Real.log U-Real.log 14)≤(-2.8377)*(logU_lo-log14_hi):=by
    nlinarith only[hlogU_ge,hlog14_hi]
   exact h1.trans h2
  have hsq_le:((Real.log U)^2-(Real.log 14)^2)/2≤(logU_hi^2-log14_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:log14_lo^2≤(Real.log 14)^2:=by nlinarith only[hlog14_lo,hlog14_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2 ≤ (-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2:=by
   have hdiv:-3≤Real.log (1/(2*π*rexp 1)):=by
    rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hdiv hlogU_sub_nn;have hl14_lo2:=log_ge_two_of_ge_14;nlinarith only[hU20,hl14_lo2,hl14_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2) ≤ (1/3.1415)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  linarith only[hfirst,hlog14_hi]
 set p3:ℝ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5)+(11.75+0.4*(logU_hi+1/3))/U_lo;have hp3_bnd:zetaSumPart3 U≤p3:=by
  unfold zetaSumPart3;dsimp [p3];have harg_le:Real.log (1/(2*π*rexp 1))+Real.log U+1/2≤-2.8377+logU_hi+0.5:=by
   linarith only[hlog1K,hlogU_le]
  have harg_nn:0≤-2.8377+logU_hi+0.5:=by linarith only[hU20,hlogU_le]
  have h1:(3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(11.75+0.4*(Real.log U+1/3))/U≤(11.75+0.4*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hU20,hlogU_le]) (by linarith only[hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zetaTailPart2_nonneg hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zetaSumPart3_nonneg hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zetaTailPart2 14 U≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zetaSumPart3 U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have h8:8*rexp δ/(c:ℝ)≤8*exp_d/(c:ℝ) := div_le_div_of_nonneg_right (by linarith only[hexp_d_le]) hc0.le
 have htail:(1+2*(Real.log x+2*δ))/√x≤(1+2*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add (add_le_add hmain h8) htail
set_option maxHeartbeats 400000 in
lemma chiTerm_le_box {A B c q pT:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) (hq2:2≤q) (hq10:q≤16) (hpT20:20≤pT) (hpT80:pT≤80) (hpT_lo:logHi 10≤logLo pT) : chiTerm x c q ((pT:ℝ)/10)≤chiTermBox A B c q pT:=by
 unfold chiTerm chiTermBox;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logQ_hi:ℝ:=(logHi q:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;set logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;set T0:ℝ:=(pT:ℝ)/10;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlogQ_hi:Real.log (q:ℝ)≤logQ_hi:=(logLo_le_log_le_logHi (by omega:1≤q)).2
 have hlogQ_lt:logQ_hi≤2.8377:=logHi_le_28377 hq2 hq10;have hq_pos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq_log_nn:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hT2:(2:ℝ)≤T0:=by
  dsimp [T0];have:(20:ℝ)≤(pT:ℝ):=by exact_mod_cast hpT20
  linarith only[this]
 have hT8:T0≤8:=by
  dsimp [T0];have:(pT:ℝ)≤80:=by exact_mod_cast hpT80
  linarith only[this]
 have hT_pos:0<T0:=by linarith only[hT2]
 have hlogT_eq:Real.log T0=Real.log (pT:ℝ)-Real.log (10:ℝ):=by
  dsimp [T0];exact Real.log_div (by exact_mod_cast (by omega:pT≠0)) (by norm_num)
 have hlogT_lo:logT_lo≤Real.log T0:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).1
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).2
  rw[hlogT_eq];dsimp [logT_lo];norm_num at h2;linarith only[h1,h2]
 have hlogT_hi:Real.log T0≤logT_hi:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).2
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).1
  rw[hlogT_eq];dsimp [logT_hi];norm_num at h2;linarith only[h1,h2]
 have hlogT_lo_nn:0≤logT_lo:=by
  dsimp [logT_lo];have:(logHi 10:ℝ)≤(logLo pT:ℝ):=by exact_mod_cast hpT_lo
  linarith only[this]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlogQ_neg:Real.log ((q:ℝ)/(2*π*rexp 1))≤logQ_hi-2.8377:=by
  rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hlogQ_hi,hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hlT_hi3:Real.log T0≤3:=log_le_three_of_le_14 hT_pos (by linarith only[hT8])
 set p2:ℝ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;have hp2_bnd:zeroTailPart2 q T0 U 0≤p2:=by
  unfold zeroTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log T0:=by linarith only[hU20,hlT_hi3]
  have hprod_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) ≤ (logQ_hi-2.8377)*(logU_lo-logT_hi):=by
   have h1:=mul_le_mul_of_nonneg_right hlogQ_neg hlogU_sub_nn;have h2:(logQ_hi-2.8377)*(Real.log U-Real.log T0)≤(logQ_hi-2.8377)*(logU_lo-logT_hi):=by
    nlinarith only[hlogQ_lt,hlogU_ge,hlogT_hi]
   exact h1.trans h2
  have hsq_le:((Real.log U)^2-(Real.log T0)^2)/2≤(logU_hi^2-logT_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:logT_lo^2≤(Real.log T0)^2:=by nlinarith only[hlogT_lo,hlogT_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2 ≤ (logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hd hlogU_sub_nn;have hlT_lo0:(0.693:ℝ)≤Real.log T0:=by
    have:=Real.log_le_log (by norm_num) hT2;linarith only[this,Real.log_two_gt_d9]
   nlinarith only[hU20,hlT_lo0,hlT_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2) ≤ (1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  have hdiv1:(0.35*Real.log (q:ℝ)+6.5)/T0≤(0.35*logQ_hi+6.5)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogQ_hi]) hT_pos.le
  have hdiv2:0.35*(1+Real.log T0)/T0≤0.35*(1+logT_hi)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogT_hi]) hT_pos.le
  rw[zero_div,sub_zero];linarith only[hfirst,hdiv1,hdiv2]
 set p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;have hp3_bnd:zeroSumPart3 q U≤p3:=by
  unfold zeroSumPart3;dsimp [p3];have harg_le:Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2 ≤ logQ_hi-2.8377+logU_hi+0.5:=by linarith only[hlogQ_neg,hlogU_le]
  have harg_nn:0≤logQ_hi-2.8377+logU_hi+0.5:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   linarith only[hd,hU20,harg_le]
  have h1:(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(logQ_hi-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U ≤ (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hU20,hlogU_le]) (by linarith only[hlogQ_hi,hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zeroSumPart3_nonneg_gen hq2 hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T0 U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zeroTailPart2 q T0 U 0≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zeroSumPart3 q U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have htail:((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ))/√x ≤ ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogQ_hi,hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add hmain htail
end ModSixteenRoute

end

noncomputable section

namespace ModSixteenAnalyticTail

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenSharpTail ModSixteenZetaIBP ModSixteenRoute
open ModSixteenLowFinal

theorem nUpper16:nUpper 16 2<9:=by
 unfold nUpper;have hpi:=Real.pi_gt_three;have he:=Real.exp_one_gt_d9;have hl2:=Real.log_two_lt_d9;have h0:(0:ℝ)<2*π*rexp 1:=by positivity
 have h1:Real.log (((16:ℕ):ℝ)*2/(2*π*rexp 1))≤Real.log 2:=by
  refine Real.log_le_log (by positivity) ?_
  rw[div_le_iff₀ h0];push_cast;nlinarith[mul_pos (by linarith:(0:ℝ)<π-3) (by linarith:(0:ℝ)<rexp 1-2.7)]
 have h2:Real.log (((16:ℕ):ℝ)*2)=5*Real.log 2:=by
  rw[show ((16:ℕ):ℝ)*2=2^5 by norm_num,Real.log_pow];norm_num
 have h3:2/π*Real.log (((16:ℕ):ℝ)*2/(2*π*rexp 1)) ≤ 2/π*Real.log 2:=mul_le_mul_of_nonneg_left h1 (by positivity)
 have h4:2/π*Real.log 2≤2/3*Real.log 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le) (Real.log_nonneg (by norm_num))
 rw[h2];linarith
theorem hlow16 (hGRH:GRHHyp) (χ:DirichletCharacter ℂ 16) (hχ:χ≠1) (Z:Finset ℂ) (_:NeZero χ.conductor) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH16 χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) : ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN16 χ:=by
 have hprim:=χ.primitiveCharacter_isPrimitive;have hbig:∀ z∈Z,ZF16 χ < |z.im|∧|z.im|≤TH16 χ:=by
  intro z hz;obtain ⟨h0,h1,h2,h3⟩:=(hZ z).1 hz;have hre:=zero_re_eq_half hGRH _ hprim h0 h1 h3;refine ⟨lt_of_not_ge fun hle=>zf16 χ hχ hle ?_,h2⟩
  have e:z=1/2+(z.im:ℂ)*I:=Complex.ext (by simp[hre]) (by simp)
  rw[← e];exact h3
 by_cases hp:χ 5=1∨χ 5=-1∨χ 15=1
 ·have hTZ:TH16 χ=ZF16 χ:=by
   unfold TH16 ZF16;rcases hp with h | h | h<;>simp[h]
  have hZe:Z=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun z hz=>by
   have:=hbig z hz;linarith
  rw[hZe,Finset.sum_empty,PN16,ite_eq_left hp]
 ·obtain ⟨h51,h52,h15⟩:χ 5≠1∧χ 5≠-1∧χ 15≠1:=by tauto
  have hc:χ.conductor=16:=by
   rcases cond_cases χ hχ with ⟨h5,-,-⟩ | ⟨h5,-,-⟩ | ⟨-,-,h⟩
   ·exact absurd h5 h51
   ·exact absurd h5 h52
   ·exact h
  have hTH:TH16 χ=2:=by simp[TH16,h51,h52,h15]
  have hZF:ZF16 χ=1.5:=by simp[ZF16,h51,h52,h15]
  rw[show PN16 χ=16/3 by simp[PN16,h51,h52,h15]]
  have hcount:=zeroCount_le_nUpper _ hprim Z hZ (v:=2) le_rfl hTH.ge;rw[Finset.filter_true_of_mem fun z hz=>by have:=(hbig z hz).2;rwa[hTH] at this] at hcount
  have hn:nUpper χ.conductor 2=nUpper 16 2:=by rw[hc]
  have hN:(∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)) ≤ 8:=by
   rw[← Nat.cast_sum] at hcount ⊢;have h9:=(hcount.trans hn.le).trans_lt nUpper16;have h9':(∑ z∈Z,analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z)<9:=by
    exact_mod_cast h9
   exact_mod_cast (by omega : (∑ z∈Z,analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z)≤8)
  calc ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ) * (2/3):=by
        refine Finset.sum_le_sum fun z hz=>?_
        have h1:=(hbig z hz).1;rw[hZF] at h1;have h2:=Complex.abs_im_le_norm z;rw[div_eq_mul_inv];refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _);rw[inv_eq_one_div,div_le_iff₀ (by linarith)]
        linarith
   _=(∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)) * (2/3):=by rw[Finset.sum_mul]
   _≤8*(2/3):=by gcongr
   _=16/3:=by norm_num
theorem sum16 (f:ℕ→ℝ→ℝ→ℝ) : ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ 16)).erase 1,f χ.conductor (TH16 χ) (PN16 χ) = f 4 5.8 0+f 8 4.7 0+f 8 3.4 0+2*f 16 2.6 0+2*f 16 2 (16/3):=by
 set s:=(Finset.univ:Finset (DirichletCharacter ℂ 16)).erase 1 with hs_def;have hcard:s.card=7:=by
  rw[hs_def,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ, ← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity];decide
 have hinj:Set.InjOn (fun χ:DirichletCharacter ℂ 16=>(χ 5,χ 15)) s:=fun χ _ χ' _ h =>
  eq_of_vals χ χ' (congrArg Prod.snd h) (congrArg Prod.fst h)
 set G:ℂ × ℂ→ℝ:=fun p=>if p.1=1 then f 4 5.8 0 else if p.1=-1 then
  (if p.2=1 then f 8 4.7 0 else f 8 3.4 0) else if p.2=1 then f 16 2.6 0 else f 16 2 (16/3)
 have hval:∀ χ∈s,f χ.conductor (TH16 χ) (PN16 χ)=G (χ 5,χ 15):=by
  intro χ hχ;rcases cond_cases χ (Finset.mem_erase.mp hχ).1 with ⟨h5,h15,hc⟩ | ⟨h5,h15 | h15,hc⟩ | ⟨h5 | h5,h15 | h15,hc⟩<;>simp[G,TH16,PN16,h5,h15,hc,Complex.ext_iff]<;>norm_num
 have himg:s.image (fun χ:DirichletCharacter ℂ 16=>(χ 5,χ 15)) = {((1:ℂ),(-1:ℂ)),(-1,1),(-1,-1),(I,1),(-I,1),(I,-1),(-I,-1)}:=by
  apply Finset.eq_of_subset_of_card_le
  ·intro p hp
   obtain ⟨χ,hχ,rfl⟩:=Finset.mem_image.mp hp;rcases cond_cases χ (Finset.mem_erase.mp hχ).1 with ⟨h5,h15,-⟩ | ⟨h5,h15 | h15,-⟩ | ⟨h5 | h5,h15 | h15,-⟩<;>simp[h5,h15]
  ·rw[Finset.card_image_of_injOn hinj,hcard]
   exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
 rw[Finset.sum_congr rfl hval,← Finset.sum_image hinj,himg];rw[Finset.sum_insert (by norm_num[Complex.ext_iff]), Finset.sum_insert (by norm_num[Complex.ext_iff]), Finset.sum_insert (by norm_num[Complex.ext_iff]), Finset.sum_insert (by norm_num[Complex.ext_iff]), Finset.sum_insert (by norm_num[Complex.ext_iff]), Finset.sum_insert (by norm_num[Complex.ext_iff]),Finset.sum_singleton]
 simp[G,Complex.ext_iff];norm_num;ring
theorem TH16_ge (χ:DirichletCharacter ℂ 16):2≤TH16 χ:=by unfold TH16;split_ifs<;>norm_num
theorem TH16_le (χ:DirichletCharacter ℂ 16):TH16 χ≤8:=by unfold TH16;split_ifs<;>norm_num
theorem PN16_nn (χ:DirichletCharacter ℂ 16):0≤PN16 χ:=by unfold PN16;split_ifs<;>norm_num
theorem pf16:(Nat.primeFactors 16).card≤2:=by
 rw[show (16:ℕ)=2^4 by norm_num,Nat.primeFactors_pow _ (by norm_num), Nat.Prime.primeFactors (by decide)]
 decide
theorem pf14:(Nat.primeFactors 14).card≤2:=by
 rw[show (14:ℕ)=2*7 by norm_num,Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by decide),Nat.Prime.primeFactors (by decide)]
 decide
noncomputable def penBox (A c:ℕ):ℝ := 32/3*(1+(c:ℝ)/Nat.sqrt A/2+((c:ℝ)/Nat.sqrt A/2)^2) * (1+((c:ℝ)/Nat.sqrt A)^2/32)
theorem pen_le {A c:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hc32:c≤32) : 2*(rexp ((c:ℝ)/√x/2)*(1+((c:ℝ)/√x)^2/32)*(16/3)) ≤ penBox A c:=by
 have hsA:(547722:ℝ)≤(Nat.sqrt A:ℝ):=by exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsx:(Nat.sqrt A:ℝ)≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hc:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hd:(c:ℝ)/√x≤(c:ℝ)/Nat.sqrt A := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hsx
 have hd0:0≤(c:ℝ)/√x:=by positivity
 have hd1:(c:ℝ)/√x≤1:=by
  rw[div_le_one (by linarith)];linarith
 have he:=exp_sub_one_le_of_nonneg_le_half (u:=(c:ℝ)/√x/2) (by positivity) (by linarith)
 have h1:rexp ((c:ℝ)/√x/2) ≤ 1+(c:ℝ)/Nat.sqrt A/2+((c:ℝ)/Nat.sqrt A/2)^2:=by nlinarith
 have h2:1+((c:ℝ)/√x)^2/32≤1+((c:ℝ)/Nat.sqrt A)^2/32:=by gcongr
 unfold penBox
 calc 2*(rexp ((c:ℝ)/√x/2)*(1+((c:ℝ)/√x)^2/32)*(16/3)) = 32/3*(rexp ((c:ℝ)/√x/2)*(1+((c:ℝ)/√x)^2/32)):=by
       ring
  _≤32/3*((1+(c:ℝ)/Nat.sqrt A/2+((c:ℝ)/Nat.sqrt A/2)^2) * (1+((c:ℝ)/Nat.sqrt A)^2/32)):=by gcongr
  _=_:=by ring
theorem box_of_sum (hGRH:GRHHyp) {d a c A B φ:ℕ} [NeZero d] (hd3:3≤d) (hd16:d≤16) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) (hA:300000000000≤A) (hφ:d.totient=φ) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) {S_box:ℝ} (hsum_le:∀ x:ℝ,(A:ℝ)≤x→x≤(B:ℝ) → (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))≤S_box) (hnum:(((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box)/(φ:ℝ) ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))) : ∀ n:ℕ,A≤n→n≤B → |∑ m∈Finset.range (n+1) with m % d=a % d,ArithmeticFunction.vonMangoldt m - (n:ℝ)/(φ:ℝ)|≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 intro n hxA hxB;subst hφ;rw[← psiAP_nat_eq_range];set x:ℝ:=(n:ℝ);have hxA_R:(A:ℝ)≤x:=by dsimp [x];exact_mod_cast hxA
 have hxB_R:x≤(B:ℝ):=by dsimp [x];exact_mod_cast hxB
 have hx3e11:(300000000000:ℝ)≤x := (by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hxA_R
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ)≤(Nat.sqrt A:ℝ):=by exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:(0:ℝ)<(Nat.sqrt A:ℝ):=by linarith only[hsA_ge]
 have hsx_ge_sA:(Nat.sqrt A:ℝ)≤√x := (isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hxA_R);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hlogx_hi:Real.log x≤(logHi B:ℝ)/1000000 := (Real.log_le_log hx0 hxB_R).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 suffices hdiv:|psiAP x d a-x/(d.totient:ℝ)|/√x ≤ √x/(840*Real.log x) by
  have hmul:=mul_le_mul_of_nonneg_right hdiv hsx_pos.le;rw[div_mul_cancel₀ _ hsx_pos.ne'] at hmul;refine hmul.trans_eq ?_;have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hlogx_pos.ne'];nlinarith only[hsq]
 have hcore:=psi_err hGRH hd3 hd16 hpf ha hc2 hc32 hx3e11 TH PN hT2 hT8 hPN hlow;dsimp only at hcore;have hph_pos:(0:ℝ)<(d.totient:ℝ):=by
  have:=totient_ge_two_of_three_le hd3;exact_mod_cast (by omega:0<d.totient)
 have hsh:(c:ℝ)+2*(c:ℝ)^2/√x ≤ (c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ):=by
  have h1:2*(c:ℝ)^2/√x≤2*(c:ℝ)^2/(Nat.sqrt A:ℝ) := div_le_div_of_nonneg_left (by positivity) hsA_pos hsx_ge_sA
  linarith only[h1]
 have hz:=zetaTerm_le_box hA hxA_R hxB_R hc2 hc32;have hs:=hsum_le x hxA_R hxB_R;have hcomb:(((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/(d.totient:ℝ) ≤ (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box) / (d.totient:ℝ) := div_le_div_of_nonneg_right (by linarith only[hsh,hz,hs]) hph_pos.le
 have htgt:(Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000)) ≤ √x/(840*Real.log x) := div_le_div₀ (Real.sqrt_nonneg x) hsx_ge_sA (by positivity) (by linarith only[hlogx_hi])
 linarith only[hcore,hcomb,hnum,htgt]
noncomputable def okBox (A B c φ:ℕ) (S:ℝ):Prop := (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S)/(φ:ℝ) ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))
noncomputable def S16 (A B c:ℕ):ℝ := chiTermBox A B c 4 58+chiTermBox A B c 8 47+chiTermBox A B c 8 34 + 2*chiTermBox A B c 16 26+2*chiTermBox A B c 16 20+penBox A c
theorem sum_le_box16 {A B c:ℕ} (hA:300000000000≤A) (hc2:2≤c) (hc32:c≤32) {x:ℝ} (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) : (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ 16)).erase 1, chiTermP x c χ.conductor (TH16 χ) (PN16 χ))≤S16 A B c:=by
 rw[sum16 (fun q T P=>chiTermP x c q T P)]
 have h4:=chiTerm_le_box hA hAx hxB hc2 hc32 (q:=4) (pT:=58) (by omega) (by omega) (by omega) (by omega) (by decide)
 have h8:=chiTerm_le_box hA hAx hxB hc2 hc32 (q:=8) (pT:=47) (by omega) (by omega) (by omega) (by omega) (by decide)
 have h8':=chiTerm_le_box hA hAx hxB hc2 hc32 (q:=8) (pT:=34) (by omega) (by omega) (by omega) (by omega) (by decide)
 have h16:=chiTerm_le_box hA hAx hxB hc2 hc32 (q:=16) (pT:=26) (by omega) (by omega) (by omega) (by omega) (by decide)
 have h16':=chiTerm_le_box hA hAx hxB hc2 hc32 (q:=16) (pT:=20) (by omega) (by omega) (by omega) (by omega) (by decide)
 rw[show ((58:ℕ):ℝ)/10=5.8 by norm_num] at h4
 rw[show ((47:ℕ):ℝ)/10=4.7 by norm_num] at h8
 rw[show ((34:ℕ):ℝ)/10=3.4 by norm_num] at h8'
 rw[show ((26:ℕ):ℝ)/10=2.6 by norm_num] at h16
 rw[show ((20:ℕ):ℝ)/10=2 by norm_num] at h16'
 have hp:=pen_le (c:=c) hA hAx hc32;simp only[chiTermP,mul_zero,add_zero];unfold S16;linarith
end ModSixteenAnalyticTail

end

noncomputable section

namespace ModSixteenAnalyticTail

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenSharpTail ModSixteenZetaIBP ModSixteenRoute
open ModSixteenLowFinal

theorem n16_1:okBox 404600000000 404800000000 29 8 (S16 404600000000 404800000000 29):=by
 norm_num[okBox,S16,penBox,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem n16_2:okBox 404800000000 405700000000 29 8 (S16 404800000000 405700000000 29):=by
 norm_num[okBox,S16,penBox,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem n16_3:okBox 405700000000 410000000000 29 8 (S16 405700000000 410000000000 29):=by
 norm_num[okBox,S16,penBox,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem n16_4:okBox 410000000000 431200000000 29 8 (S16 410000000000 431200000000 29):=by
 norm_num[okBox,S16,penBox,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem n16_5:okBox 431200000000 548900000000 29 8 (S16 431200000000 548900000000 29):=by
 norm_num[okBox,S16,penBox,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem n16_6:okBox 548900000000 1000000000000 30 8 (S16 548900000000 1000000000000 30):=by
 norm_num[okBox,S16,penBox,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem route16 (hGRH:GRHHyp) (a n:ℕ) (ha:a.Coprime 16) (h1:404600000000≤n) (h2:n≤1000000000000) : |∑ m∈Finset.range (n+1) with m % 16=a % 16,ArithmeticFunction.vonMangoldt m - (n:ℝ)/((8:ℕ):ℝ)|≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 have hb:=fun {A B c:ℕ} (hA:300000000000≤A) (hc2:2≤c) (hc32:c≤32) (hnum:okBox A B c 8 (S16 A B c)) =>
  box_of_sum hGRH (d:=16) (a:=a) (c:=c) (A:=A) (B:=B) (φ:=8) (by norm_num) (by norm_num) pf16 ha hc2 hc32 hA (by decide) TH16 PN16 TH16_ge TH16_le PN16_nn (hlow16 hGRH) (fun x h1 h2=>sum_le_box16 hA hc2 hc32 h1 h2) hnum
 rcases le_or_gt n 404800000000 with b1 | b1
 ·exact hb (by norm_num) (by norm_num) (by norm_num) n16_1 n h1 b1
 rcases le_or_gt n 405700000000 with b2 | b2
 ·exact hb (by norm_num) (by norm_num) (by norm_num) n16_2 n b1.le b2
 rcases le_or_gt n 410000000000 with b3 | b3
 ·exact hb (by norm_num) (by norm_num) (by norm_num) n16_3 n b2.le b3
 rcases le_or_gt n 431200000000 with b4 | b4
 ·exact hb (by norm_num) (by norm_num) (by norm_num) n16_4 n b3.le b4
 rcases le_or_gt n 548900000000 with b5 | b5
 ·exact hb (by norm_num) (by norm_num) (by norm_num) n16_5 n b4.le b5
 exact hb (by norm_num) (by norm_num) (by norm_num) n16_6 n b5.le h2
theorem big_setup {x:ℝ} (hx:1000000000000≤x) : 1000000≤√x∧0≤Real.log x-Real.log 1000000000000 ∧ Real.log 1000000000000≤27.64 ∧ 1000000*(1+(Real.log x-Real.log 1000000000000)/2 + (Real.log x-Real.log 1000000000000)^2/8+(Real.log x-Real.log 1000000000000)^3/48) ≤ √x:=by
 have hx0:0<x:=by linarith
 have hu:0≤Real.log x-Real.log 1000000000000:=by
  linarith[Real.log_le_log (by norm_num) hx]
 have hl:=(logLo_le_log_le_logHi (n:=1000000000000) (by norm_num)).2
 norm_num[logHi] at hl;refine ⟨Real.le_sqrt_of_sq_le (by linarith),hu,by linarith,?_⟩
 have hsq:√x=1000000*rexp ((Real.log x-Real.log 1000000000000)/2):=by
  rw[Real.sqrt_eq_iff_mul_self_eq hx0.le (by positivity)]
  have:rexp ((Real.log x-Real.log 1000000000000)/2) * rexp ((Real.log x-Real.log 1000000000000)/2)=x/1000000000000:=by
   rw[← Real.exp_add,add_halves,Real.exp_sub,Real.exp_log hx0,Real.exp_log (by norm_num)]
  linear_combination (-1000000000000:ℝ)*this
 have h:=Real.sum_le_exp_of_nonneg (by linarith:0≤(Real.log x-Real.log 1000000000000)/2) 4
 norm_num[Finset.sum_range_succ,Nat.factorial] at h;rw[hsq];linarith
theorem big_delta {x:ℝ} (hx:1000000000000≤x) : 0<((22:ℕ):ℝ)/√x∧((22:ℕ):ℝ)/√x≤0.000022 ∧ 90000≤2/(((22:ℕ):ℝ)/√x) ∧ rexp ((((22:ℕ):ℝ)/√x)/2)*(1+(((22:ℕ):ℝ)/√x)^2/32) ≤ 1.00002 ∧ rexp ((((22:ℕ):ℝ)/√x)/2)*(1+(((22:ℕ):ℝ)/√x)^2/8) ≤ 1.00002 ∧ rexp (((22:ℕ):ℝ)/√x)≤1.00003 ∧ 9≤Real.log (2/(((22:ℕ):ℝ)/√x)) ∧ Real.log (2/(((22:ℕ):ℝ)/√x)) ≤ 12+(Real.log x-Real.log 1000000000000)/2:=by
 obtain ⟨hs,-,hl1,-⟩:=big_setup hx;have hx0:0<x:=by linarith
 have hsx:0<√x:=by linarith
 set δ:ℝ:=((22:ℕ):ℝ)/√x with hδ_def;have hδ0:0<δ:=by positivity
 have hδ:δ≤0.000022:=by rw[hδ_def,div_le_iff₀ hsx];push_cast;linarith
 have hU:2/δ=2*√x/22:=by rw[hδ_def];push_cast;field_simp
 have hU1:90000≤2/δ:=by rw[hU];linarith
 have hδ2:δ^2≤0.000022^2:=pow_le_pow_left₀ hδ0.le hδ 2;have he1:=exp_sub_one_le_of_nonneg_le_half (u:=δ/2) (by linarith) (by linarith)
 have he2:=exp_sub_one_le_of_nonneg_le_half (u:=δ) hδ0.le (by linarith)
 have hexph:rexp (δ/2)≤1.0000111:=by nlinarith
 have hlU:Real.log (2/δ)=Real.log 2+Real.log x/2-Real.log 22:=by
  rw[hU,Real.log_div (by positivity) (by norm_num),Real.log_mul (by norm_num) hsx.ne', Real.log_sqrt hx0.le]
 have h22:=(logLo_le_log_le_logHi (n:=22) (by norm_num)).1
 norm_num[logLo] at h22;refine ⟨hδ0,hδ,hU1,?_,?_,by nlinarith,log_ge_nine_of_ge_20000 (by linarith),?_⟩
 ·have:=mul_le_mul hexph (show 1+δ^2/32≤1.0000001 by nlinarith) (by positivity) (by norm_num)
  linarith
 ·have:=mul_le_mul hexph (show 1+δ^2/8≤1.0000001 by nlinarith) (by positivity) (by norm_num)
  linarith
 ·rw[hlU];linarith[Real.log_two_lt_d9]
theorem chi_big {q:ℕ} {T₀ x K:ℝ} (hq2:2≤q) (hq16:q≤16) (hT2:2≤T₀) (hT8:T₀≤8) (hK:8.9≤K*T₀) (hx:1000000000000≤x) : chiTerm x 22 q T₀≤1.00002*(0.1593*Real.log (2/(((22:ℕ):ℝ)/√x))^2+K + 0.4775*(Real.log (2/(((22:ℕ):ℝ)/√x))+0.5) + (8+Real.log (2/(((22:ℕ):ℝ)/√x)))/90000+0.002) + (29+7*Real.log x)/1000000:=by
 obtain ⟨hs,-,-,-⟩:=big_setup hx;obtain ⟨hδ0,hδ,hU,he32,he8,-,hlu9,-⟩:=big_delta hx;have hlx:0≤Real.log x:=Real.log_nonneg (by linarith)
 unfold chiTerm;dsimp only;set δ:ℝ:=((22:ℕ):ℝ)/√x;set U:ℝ:=2/δ;have hq0:(0:ℝ)<q:=by exact_mod_cast (by omega:0<q)
 have hlq:Real.log (q:ℝ)≤2.8377 := (logLo_le_log_le_logHi (by omega:1≤q)).2.trans (logHi_le_28377 hq2 hq16)
 have hlq0:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hKq:Real.log ((q:ℝ)/(2*π*rexp 1))≤0:=by
  rw[Real.log_div hq0.ne' (by positivity)];linarith[log_two_pi_e_bounds.1]
 have hT0:0<T₀:=by linarith
 have hlT:Real.log T₀≤3:=log_le_three_of_le_14 hT0 (by linarith)
 have hlT0:0≤Real.log T₀:=Real.log_nonneg (by linarith)
 have hpi:1/π≤0.31848:=by rw[div_le_iff₀ Real.pi_pos];linarith[Real.pi_gt_d4]
 have hpi3:3/(2*π)≤0.4775:=by
  rw[div_le_iff₀ (by positivity)];linarith[Real.pi_gt_d4]
 have hY2:zeroTailPart2 q T₀ U 0≤0.1593*Real.log U^2+K:=by
  unfold zeroTailPart2;have hin:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2≤Real.log U^2/2:=by
   nlinarith[mul_nonpos_of_nonpos_of_nonneg hKq (by linarith:(0:ℝ)≤Real.log U-Real.log T₀), sq_nonneg (Real.log T₀)]
  have h1:1/π*(Real.log ((q:ℝ)/(2*π*rexp 1)) * (Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) ≤ 0.1593*Real.log U^2:=by
   calc _≤1/π*(Real.log U^2/2):=mul_le_mul_of_nonneg_left hin (by positivity)
    _≤0.31848*(Real.log U^2/2):=mul_le_mul_of_nonneg_right hpi (by positivity)
    _≤0.1593*Real.log U^2:=by nlinarith[sq_nonneg (Real.log U)]
  have h2:(0.35*Real.log (q:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀-0/T₀≤K:=by
   rw[zero_div,sub_zero,← add_div,div_le_iff₀ hT0];linarith
  linarith
 have hY3:zeroSumPart3 q U≤0.4775*(Real.log U+0.5)+(8+Real.log U)/90000:=by
  unfold zeroSumPart3;have h1:3/(2*π)*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U + 1/2)≤0.4775*(Real.log U+0.5):=by
   calc _≤3/(2*π)*(Real.log U+0.5) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 (by linarith)
  have h2:(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U ≤ (8+Real.log U)/90000 := div_le_div₀ (by linarith) (by linarith) (by norm_num) hU
  linarith
 have hY2nn:=zeroTailPart2_nonneg_gen hq2 hT2 hT8 (by linarith:(20000:ℝ)≤U)
 have hY3nn:=zeroSumPart3_nonneg_gen hq2 (by linarith:(20000:ℝ)≤U)
 have hR:((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ)) / √x≤(29+7*Real.log x)/1000000 := div_le_div₀ (by linarith) (by linarith) (by norm_num) hs
 have hA:rexp (δ/2)*(1+δ^2/32)*zeroTailPart2 q T₀ U 0 ≤ 1.00002*(0.1593*Real.log U^2+K) := (mul_le_mul_of_nonneg_right he32 hY2nn).trans (mul_le_mul_of_nonneg_left hY2 (by norm_num))
 have hB:rexp (δ/2)*(1+δ^2/8)*(zeroSumPart3 q U+0.002) ≤ 1.00002*(0.4775*(Real.log U+0.5)+(8+Real.log U)/90000+0.002) := (mul_le_mul_of_nonneg_right he8 (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
 have heq:rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) = rexp (δ/2)*(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + rexp (δ/2)*(1+δ^2/8)*(zeroSumPart3 q U+0.002):=by ring
 rw[heq];linarith
theorem zeta_big {x:ℝ} (hx:1000000000000≤x) : zetaTerm x 22≤1.00002*(0.1593*Real.log (2/(((22:ℕ):ℝ)/√x))^2+0.96 + 0.4775*(Real.log (2/(((22:ℕ):ℝ)/√x))+0.5) + (12+Real.log (2/(((22:ℕ):ℝ)/√x)))/90000+0.002)+0.3637 + (2+2*Real.log x)/1000000:=by
 obtain ⟨hs,-,-,-⟩:=big_setup hx;obtain ⟨hδ0,hδ,hU,he32,he8,hed,hlu9,-⟩:=big_delta hx;have hlx:0≤Real.log x:=Real.log_nonneg (by linarith)
 unfold zetaTerm;dsimp only;set δ:ℝ:=((22:ℕ):ℝ)/√x;set U:ℝ:=2/δ;have hKz:Real.log (1/(2*π*rexp 1))≤0:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith[log_two_pi_e_bounds.1]
 have hl14:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 have hl14':=log_ge_two_of_ge_14;have hpi:1/π≤0.31848:=by rw[div_le_iff₀ Real.pi_pos];linarith[Real.pi_gt_d4]
 have hpi3:3/(2*π)≤0.4775:=by
  rw[div_le_iff₀ (by positivity)];linarith[Real.pi_gt_d4]
 have hZ2:zetaTailPart2 14 U≤0.1593*Real.log U^2+0.96:=by
  unfold zetaTailPart2;have hin:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + (Real.log U^2-Real.log 14^2)/2≤Real.log U^2/2:=by
   nlinarith[mul_nonpos_of_nonpos_of_nonneg hKz (by linarith:(0:ℝ)≤Real.log U-Real.log 14), sq_nonneg (Real.log 14)]
  have h1:1/π*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + (Real.log U^2-Real.log 14^2)/2)≤0.1593*Real.log U^2:=by
   calc _≤1/π*(Real.log U^2/2):=mul_le_mul_of_nonneg_left hin (by positivity)
    _≤0.31848*(Real.log U^2/2):=mul_le_mul_of_nonneg_right hpi (by positivity)
    _≤0.1593*Real.log U^2:=by nlinarith[sq_nonneg (Real.log U)]
  linarith
 have hZ3:zetaSumPart3 U≤0.4775*(Real.log U+0.5)+(12+Real.log U)/90000:=by
  unfold zetaSumPart3;have h1:3/(2*π)*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) ≤ 0.4775*(Real.log U+0.5):=by
   calc _≤3/(2*π)*(Real.log U+0.5) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 (by linarith)
  have h2:(11.75+0.4*(Real.log U+1/3))/U≤(12+Real.log U)/90000 := div_le_div₀ (by linarith) (by linarith) (by norm_num) hU
  linarith
 have hZ2nn:=zetaTailPart2_nonneg (by linarith:(20000:ℝ)≤U)
 have hZ3nn:=zetaSumPart3_nonneg (by linarith:(20000:ℝ)≤U)
 have hR:(1+2*(Real.log x+2*δ))/√x≤(2+2*Real.log x)/1000000 := div_le_div₀ (by linarith) (by linarith) (by norm_num) hs
 have h8:8*rexp δ/((22:ℕ):ℝ)≤0.3637:=by
  rw[div_le_iff₀ (by norm_num)];push_cast;linarith
 have hA:rexp (δ/2)*(1+δ^2/32)*zetaTailPart2 14 U ≤ 1.00002*(0.1593*Real.log U^2+0.96) := (mul_le_mul_of_nonneg_right he32 hZ2nn).trans (mul_le_mul_of_nonneg_left hZ2 (by norm_num))
 have hB:rexp (δ/2)*(1+δ^2/8)*(zetaSumPart3 U+0.002) ≤ 1.00002*(0.4775*(Real.log U+0.5)+(12+Real.log U)/90000+0.002) := (mul_le_mul_of_nonneg_right he8 (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
 have heq:rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) = rexp (δ/2)*(1+δ^2/32)*zetaTailPart2 14 U + rexp (δ/2)*(1+δ^2/8)*(zetaSumPart3 U+0.002):=by ring
 rw[heq];linarith
theorem big_num16 {x:ℝ} (hx:1000000000000≤x) : (((22:ℕ):ℝ)+2*((22:ℕ):ℝ)^2/√x+zetaTerm x 22 + (chiTermP x 22 4 5.8 0+chiTermP x 22 8 4.7 0+chiTermP x 22 8 3.4 0 + 2*chiTermP x 22 16 2.6 0+2*chiTermP x 22 16 2 (16/3)))/8 ≤ √x/(840*Real.log x):=by
 obtain ⟨hs,hu,hl1,hsu⟩:=big_setup hx;obtain ⟨-,-,-,he32,-,-,hlu9,hlu⟩:=big_delta hx;have hz:=zeta_big hx;have h4:=chi_big (q:=4) (T₀:=5.8) (K:=1.5345) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
 have h8:=chi_big (q:=8) (T₀:=4.7) (K:=1.8937) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
 have h8':=chi_big (q:=8) (T₀:=3.4) (K:=2.6177) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
 have h16:=chi_big (q:=16) (T₀:=2.6) (K:=3.4231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
 have h16':=chi_big (q:=16) (T₀:=2) (K:=4.45) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
 simp only[chiTermP,mul_zero,add_zero];have hL0:0<Real.log x:=Real.log_pos (by linarith)
 have h450:2*((22:ℕ):ℝ)^2/√x≤0.001:=by
  rw[div_le_iff₀ (by linarith)];push_cast;linarith
 set u:=Real.log x-Real.log 1000000000000 with hu_def;set lu:=Real.log (2/(((22:ℕ):ℝ)/√x)) with hlu_def;have hL:Real.log x≤28+u:=by linarith
 have hlu2:lu^2≤(12+u/2)^2:=pow_le_pow_left₀ (by linarith) hlu 2
 have hE:((22:ℕ):ℝ)+2*((22:ℕ):ℝ)^2/√x+zetaTerm x 22 + (chiTerm x 22 4 5.8+chiTerm x 22 8 4.7+chiTerm x 22 8 3.4+2*chiTerm x 22 16 2.6 + 2*(chiTerm x 22 16 2+rexp (((22:ℕ):ℝ)/√x/2) * (1+(((22:ℕ):ℝ)/√x)^2/32)*(16/3))) ≤ 290+17.3*u+0.32*u^2:=by
  push_cast at hz h4 h8 h8' h16 h16' he32 h450 ⊢;linarith[sq_nonneg u]
 rw[div_le_div_iff₀ (by norm_num) (by positivity)]
 have hP0:0≤290+17.3*u+0.32*u^2:=by have:=sq_nonneg u;linarith
 have h1:=mul_le_mul_of_nonneg_right hE (by positivity:(0:ℝ)≤840*Real.log x)
 have h2:=mul_le_mul_of_nonneg_left (by linarith:840*Real.log x≤840*(28+u)) hP0
 have hu2:0≤u^2:=sq_nonneg u;have hu3:0≤u^3:=pow_nonneg hu 3;nlinarith
theorem big16 (hGRH:GRHHyp) (a n:ℕ) (ha:a.Coprime 16) (hn:1000000000000≤n) : |∑ m∈Finset.range (n+1) with m % 16=a % 16,ArithmeticFunction.vonMangoldt m - (n:ℝ)/8|≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 rw[← psiAP_nat_eq_range];set x:ℝ:=(n:ℝ);have hx:(1000000000000:ℝ)≤x:=by dsimp [x];exact_mod_cast hn
 have hx0:0<x:=by linarith
 obtain ⟨hs,-⟩:=big_setup hx;have hsx_pos:0<√x:=by linarith
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith)
 suffices hdiv:|psiAP x 16 a-x/8|/√x≤√x/(840*Real.log x) by
  have hmul:=mul_le_mul_of_nonneg_right hdiv hsx_pos.le;rw[div_mul_cancel₀ _ hsx_pos.ne'] at hmul;refine hmul.trans_eq ?_;have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hlogx_pos.ne'];nlinarith only[hsq]
 have hcore:=psi_err hGRH (d:=16) (c:=22) (by norm_num) (by norm_num) pf16 ha (by norm_num) (by norm_num) (by linarith:(300000000000:ℝ)≤x) TH16 PN16 TH16_ge TH16_le PN16_nn (hlow16 hGRH)
 dsimp only at hcore;rw[sum16 (fun q T P=>chiTermP x 22 q T P)] at hcore
 have hφ:((16:ℕ).totient:ℝ)=8:=by rw[show (16:ℕ).totient=8 by decide];norm_num
 rw[hφ] at hcore;exact hcore.trans (big_num16 hx)
end ModSixteenAnalyticTail

namespace ModSixteenAnalyticTail

theorem frozen_on_tail (a n : ℕ) (ha : a.Coprime 16) (hn : 404600000000 ≤ n) :
    |∑ m ∈ Finset.range (n + 1) with m % 16 = a % 16, ArithmeticFunction.vonMangoldt m - (n : ℝ) / 8| ≤
      (n : ℝ) / (840 * Real.log n) := by
  rcases le_or_gt n 1000000000000 with h | h
  · simpa only [Nat.cast_ofNat] using route16 LFunction_ne_zero_of_half_lt_re a n ha hn h
  · exact big16 LFunction_ne_zero_of_half_lt_re a n ha h.le

end ModSixteenAnalyticTail

end

noncomputable section

namespace ModFourteenAnalyticTail

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenSharpTail ModSixteenZetaIBP ModSixteenRoute
open ModSixteenLowFinal ModSixteenAnalyticTail

theorem hlow14 (hGRH:GRHHyp) (χ:DirichletCharacter ℂ 14) (hχ:χ≠1) (Z:Finset ℂ) (_:NeZero χ.conductor) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤2 ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) : ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ 0:=by
 have hprim:=χ.primitiveCharacter_isPrimitive;have hp1:χ.primitiveCharacter≠1:=prim_ne_one (by rw[cond14 χ hχ];norm_num)
 have hZe:Z=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun z hz=>by
  obtain ⟨h0,h1,h2,h3⟩:=(hZ z).1 hz;exact zf7 (cond14 χ hχ) _ hp1 (zero_re_eq_half hGRH _ hprim h0 h1 h3) h2 h3
 rw[hZe,Finset.sum_empty]
theorem sum14 (f:ℕ→ℝ) : ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ 14)).erase 1,f χ.conductor=5*f 7:=by
 have h:∀ χ∈(Finset.univ:Finset (DirichletCharacter ℂ 14)).erase 1,f χ.conductor=f 7 := fun χ hχ=>by rw[cond14 χ (Finset.ne_of_mem_erase hχ)]
 rw[Finset.sum_congr rfl h,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,nsmul_eq_mul, show Nat.totient 14=6 by decide]
 norm_num
noncomputable def S14 (A B c:ℕ):ℝ:=5*chiTermBox A B c 7 20
theorem sum_le_box14 {A B c:ℕ} (hA:300000000000≤A) (hc2:2≤c) (hc32:c≤32) {x:ℝ} (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) : (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ 14)).erase 1,chiTermP x c χ.conductor 2 0) ≤ S14 A B c:=by
 rw[sum14 (fun q=>chiTermP x c q 2 0)]
 have h7:=chiTerm_le_box hA hAx hxB hc2 hc32 (q:=7) (pT:=20) (by omega) (by omega) (by omega) (by omega) (by decide)
 rw[show ((20:ℕ):ℝ)/10=2 by norm_num] at h7
 simp only[chiTermP,mul_zero,add_zero];unfold S14;linarith
theorem n14_1:okBox 422000000000 708700000000 22 6 (S14 422000000000 708700000000 22):=by
 norm_num[okBox,S14,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem n14_2:okBox 708700000000 1000000000000 22 6 (S14 708700000000 1000000000000 22):=by
 norm_num[okBox,S14,zetaTermBox,chiTermBox,logLo,logHi,Nat.sqrt]
theorem route14 (hGRH:GRHHyp) (a n:ℕ) (ha:a.Coprime 14) (h1:422000000000≤n) (h2:n≤1000000000000) : |∑ m∈Finset.range (n+1) with m % 14=a % 14,ArithmeticFunction.vonMangoldt m - (n:ℝ)/((6:ℕ):ℝ)|≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 have hb:=fun {A B:ℕ} (hA:300000000000≤A) (hnum:okBox A B 22 6 (S14 A B 22)) =>
  box_of_sum hGRH (d:=14) (a:=a) (c:=22) (A:=A) (B:=B) (φ:=6) (by norm_num) (by norm_num) pf14 ha (by norm_num) (by norm_num) hA (by decide) (fun _=>2) (fun _=>0) (fun _=>le_rfl) (fun _=>by norm_num) (fun _=>le_rfl) (hlow14 hGRH) (fun x h1 h2=>sum_le_box14 hA (by norm_num) (by norm_num) h1 h2) hnum
 rcases le_or_gt n 708700000000 with b1 | b1
 ·exact hb (by norm_num) n14_1 n h1 b1
 ·exact hb (by norm_num) n14_2 n b1.le h2
theorem big_num14 {x:ℝ} (hx:1000000000000≤x) : (((22:ℕ):ℝ)+2*((22:ℕ):ℝ)^2/√x+zetaTerm x 22+5*chiTermP x 22 7 2 0) / 6≤√x/(840*Real.log x):=by
 obtain ⟨hs,hu,hl1,hsu⟩:=big_setup hx;obtain ⟨-,-,-,-,-,-,hlu9,hlu⟩:=big_delta hx;have hz:=zeta_big hx;have h7:=chi_big (q:=7) (T₀:=2) (K:=4.45) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
 simp only[chiTermP,mul_zero,add_zero];have hL0:0<Real.log x:=Real.log_pos (by linarith)
 have h450:2*((22:ℕ):ℝ)^2/√x≤0.001:=by
  rw[div_le_iff₀ (by linarith)];push_cast;linarith
 set u:=Real.log x-Real.log 1000000000000 with hu_def;set lu:=Real.log (2/(((22:ℕ):ℝ)/√x)) with hlu_def;have hL:Real.log x≤28+u:=by linarith
 have hlu2:lu^2≤(12+u/2)^2:=pow_le_pow_left₀ (by linarith) hlu 2
 have hE:((22:ℕ):ℝ)+2*((22:ℕ):ℝ)^2/√x+zetaTerm x 22 + 5*chiTerm x 22 7 2≤225+13.2*u+0.25*u^2:=by
  push_cast at hz h7 h450 ⊢;linarith[sq_nonneg u]
 rw[div_le_div_iff₀ (by norm_num) (by positivity)]
 have hP0:0≤225+13.2*u+0.25*u^2:=by have:=sq_nonneg u;linarith
 have h1:=mul_le_mul_of_nonneg_right hE (by positivity:(0:ℝ)≤840*Real.log x)
 have h2:=mul_le_mul_of_nonneg_left (by linarith:840*Real.log x≤840*(28+u)) hP0
 have hu2:0≤u^2:=sq_nonneg u;have hu3:0≤u^3:=pow_nonneg hu 3;nlinarith
theorem big14 (hGRH:GRHHyp) (a n:ℕ) (ha:a.Coprime 14) (hn:1000000000000≤n) : |∑ m∈Finset.range (n+1) with m % 14=a % 14,ArithmeticFunction.vonMangoldt m - (n:ℝ)/6|≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 rw[← psiAP_nat_eq_range];set x:ℝ:=(n:ℝ);have hx:(1000000000000:ℝ)≤x:=by dsimp [x];exact_mod_cast hn
 have hx0:0<x:=by linarith
 obtain ⟨hs,-⟩:=big_setup hx;have hsx_pos:0<√x:=by linarith
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith)
 suffices hdiv:|psiAP x 14 a-x/6|/√x≤√x/(840*Real.log x) by
  have hmul:=mul_le_mul_of_nonneg_right hdiv hsx_pos.le;rw[div_mul_cancel₀ _ hsx_pos.ne'] at hmul;refine hmul.trans_eq ?_;have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hlogx_pos.ne'];nlinarith only[hsq]
 have hcore:=psi_err hGRH (d:=14) (c:=22) (by norm_num) (by norm_num) pf14 ha (by norm_num) (by norm_num) (by linarith:(300000000000:ℝ)≤x) (fun _=>2) (fun _=>0) (fun _=>le_rfl) (fun _=>by norm_num) (fun _=>le_rfl) (hlow14 hGRH)
 dsimp only at hcore;rw[sum14 (fun q=>chiTermP x 22 q 2 0)] at hcore
 have hφ:((14:ℕ).totient:ℝ)=6:=by rw[show (14:ℕ).totient=6 by decide];norm_num
 rw[hφ] at hcore;exact hcore.trans (big_num14 hx)
end ModFourteenAnalyticTail

namespace ModFourteenAnalyticTail

theorem frozen_on_tail (a n : ℕ) (ha : a.Coprime 14) (hn : 422000000000 ≤ n) :
    |∑ m ∈ Finset.range (n + 1) with m % 14 = a % 14, ArithmeticFunction.vonMangoldt m - (n : ℝ) / 6| ≤
      (n : ℝ) / (840 * Real.log n) := by
  rcases le_or_gt n 1000000000000 with h | h
  · simpa only [Nat.cast_ofNat] using route14 LFunction_ne_zero_of_half_lt_re a n ha hn h
  · exact big14 LFunction_ne_zero_of_half_lt_re a n ha h.le

end ModFourteenAnalyticTail

end

noncomputable section
namespace ModSixteenGridBridge
open Finset

def j (i : ℕ) := 11955180 + 32*i

def xAt (i : ℕ) :=
  let k := j i
  let r := k % 256
  let q := ModThreeAnchorCheckpoints.anchor (k/256) / 2^49
  (q*(2*524288^2+2*524288*r+r^2)/2^70)*1048577/1048576

theorem xAt_eq (i : ℕ) (h : i ≤ 64283) : xAt i = ModThreeMicroNodes.node (j i) := by
  dsimp only [xAt, ModThreeMicroNodes.node, ModThreeMicroBins.edge]
  rw [ModThreeAnchorLookupSound.anchor_eq _ (by unfold j; omega)]

theorem domain (i : ℕ) (h : i ≤ 64283) : 7000000000 ≤ xAt i ∧ xAt i ≤ 700000000000 := by
  rw [xAt_eq i h, show j i = ModThreeAffineGrid.j (8*i) by unfold j ModThreeAffineGrid.j; omega]
  exact ModThreeAffineGrid.domain (8*i) (by omega)

def PP : ℤ := 2^56
def SD : ℤ := 420*4096*524288
def DD : ℤ := 86822723*2^112
def DEN : ℤ := DD*SD
def logHi (i : ℕ) : ℤ := ((512*(j i : ℤ)+257)*2^28)
def logBound (i : ℕ) : ℝ := (logHi i : ℝ)/(PP : ℝ)

theorem logHi_eq (i : ℕ) : logBound i = ((j i : ℝ)+1/2+1/512)/524288 := by
  simp only [logBound, logHi, PP, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat]
  ring

theorem logs (i : ℕ) (h : i ≤ 64283) :
    ((j i : ℝ)+1/2-1/512)/524288 ≤ Real.log (xAt i) ∧ Real.log (xAt i) ≤ logBound i := by
  rw [logHi_eq, xAt_eq i h]
  apply ModThreeMicroNodes.log_bounds _ (by unfold j; omega)
  simpa only [← xAt_eq i h] using (domain i h).1

def kFirst : PLift (xAt 0 = 7999918423) := ⟨by decide +kernel⟩
def kLast : PLift (xAt 64283 = 404622402961) := ⟨by decide +kernel⟩

theorem endpoints : xAt 0 ≤ 7999999999 ∧ 404600000000 ≤ xAt 64283 := by
  rw [kFirst.down, kLast.down]
  decide

theorem covered (x : ℕ) (lo : 8000000000 ≤ x) (hi : x ≤ 404600000000) :
    ∃ i < 64283, xAt i ≤ x ∧ x ≤ xAt (i+1) := by
  have ex : ∃ i, x ≤ xAt i := ⟨64283, hi.trans endpoints.2⟩
  let n := Nat.find ex
  have right : x ≤ xAt n := Nat.find_spec ex
  have cap : n ≤ 64283 := Nat.find_min' ex (hi.trans endpoints.2)
  have nz : n ≠ 0 := by
    intro e
    rw [e] at right
    have := endpoints.1
    omega
  refine ⟨n-1, by omega, le_of_lt (Nat.lt_of_not_ge (Nat.find_min ex (by omega : n-1<n))), ?_⟩
  rwa [show n-1+1=n by omega]

def psi (a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1) with n % 16 = a % 16, ArithmeticFunction.vonMangoldt n

theorem psi_mono (a : ℕ) : Monotone (psi a) := by
  intro y z yz
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono (by omega)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem adjacent {a u x v : ℕ} {lo hi L : ℝ} (ux : u ≤ x) (xv : x ≤ v) (one : 1 < u)
    (logCap : Real.log v ≤ L) (low : lo ≤ psi a u) (high : psi a v ≤ hi)
    (left : (v:ℝ)/8-lo ≤ (u:ℝ)/(840*L)) (right : hi-(u:ℝ)/8 ≤ (u:ℝ)/(840*L)) :
    |psi a x - (x:ℝ)/8| ≤ (x:ℝ)/(840*Real.log x) := by
  have ux' : (u:ℝ) ≤ x := by exact_mod_cast ux
  have xv' : (x:ℝ) ≤ v := by exact_mod_cast xv
  have xp : (1:ℝ) < x := by exact_mod_cast one.trans_le ux
  have lp := Real.log_pos xp
  have xl := (Real.log_le_log (by linarith : (0:ℝ)<x) xv').trans logCap
  have bud : (u:ℝ)/(840*L) ≤ (x:ℝ)/(840*Real.log x) := by gcongr
  exact abs_le.mpr ⟨by linarith only [left.trans bud, low.trans (psi_mono a ux), xv'],
    by linarith only [right.trans bud, (psi_mono a xv).trans high, ux']⟩

theorem geometry (i : ℕ) (h : i < 64283) :
    xAt i ≤ xAt (i+1) ∧ (xAt (i+1):ℝ) ≤ (xAt i:ℝ)*(1+1/16000) ∧ logBound (i+1) ≤ 27 := by
  have lj := logs i (by omega)
  have rj := logs (i+1) h
  rw [logHi_eq] at lj rj
  have je : (j (i+1):ℝ) = (j i:ℝ)+32 := by unfold j; push_cast; ring
  rw [je] at rj
  have u0 : (0:ℝ) < xAt i := by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < xAt i from lt_of_lt_of_le (by decide) (domain i (by omega)).1))
  have v0 : (0:ℝ) < xAt (i+1) := by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < xAt (i+1) from lt_of_lt_of_le (by decide) (domain _ h).1))
  have d := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1+1/16000 by norm_num)
  norm_num at d
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (Real.log_le_log_iff u0 v0).mp (by linarith only [lj.2, rj.1])
  · apply (Real.log_le_log_iff v0 (mul_pos u0 (by norm_num))).mp
    rw [Real.log_mul u0.ne' (by norm_num)]
    norm_num
    linarith only [lj.1,rj.2,d]
  · rw [logHi_eq]
    have : (j (i+1):ℝ) ≤ 14034300 := by exact_mod_cast (show j (i+1) ≤ 14034300 by unfold j; omega)
    linarith

def TailInput : Prop := ∀ a n : ℕ, a.Coprime 16 → 404600000000 ≤ n →
  |psi a n - (n:ℝ)/8| ≤ (n:ℝ)/(840*Real.log n)

def residue (c : Fin 8) : ℕ := ![1,3,5,7,9,11,13,15] c

end ModSixteenGridBridge
end

noncomputable section
namespace ModSixteenGridMoments
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments
def cap (bits : Nat) := (1 <<< bits)-1
def parts (q z : Nat) : Nat × Nat :=
  let r := z % (q*q)
  (r % q, r/q)
def smallMask := (cap (24*32) / (cap 48)) * (cap 24)
def localMom (z : Nat) : Nat × Nat :=
  let q := cap 48
  let e := parts q (z &&& smallMask)
  let o := parts q ((z >>> 24) &&& smallMask)
  (e.1+o.1, 2*(e.2+o.2)+o.1)
def headMom (n z : Nat) : Nat × Nat :=
  let q := cap 96
  let mask := cap (96*((n+3)/4)) / q * (cap 24)
  let v := z &&& cap (24*n)
  let get := fun (j : Nat) => parts q ((v >>> (24*j)) &&& mask)
  let a := get 0
  let b := get 1
  let c := get 2
  let d := get 3
  (a.1+b.1+c.1+d.1,4*(a.2+b.2+c.2+d.2)+b.1+2*c.1+3*d.1)

abbrev Seed := Nat × Nat
structure Term where
  seed : Seed
  low : Nat
  high : Nat
def ones (n : Nat) := cap (96*n) / cap 96
def leaf (k j z : Nat) (s : Seed) : Term :=
  let u := localMom z
  let b := localMom (z &&& cap (24*(32-k)))
  let n := s.1+u.1
  let w := s.2+j*u.1+u.2
  let nl := s.1+b.1
  let wl := s.2+j*b.1+b.2
  ⟨(n,w),(4096*wl-k*nl)*(420/k),4096*(w+k*n)*(420/k)⟩
def walk (k : Nat) : Nat → Nat → Nat → Seed → Term
  | 0,j,z,s => leaf k j z s
  | h+1,j,z,s =>
    let n := 2^h
    let u := walk k h j (z &&& cap (24*32*n)) s
    let v := walk k h (j+32*n) (z >>> (24*32*n)) u.seed
    ⟨v.seed,u.low+(v.low <<< (96*n)),u.high+(v.high <<< (96*n))⟩
def initial (k z : Nat) : Seed :=
  let n := 11955149-k*1893160
  let u := headMom n z
  (u.1,u.2+k*1893160*u.1)
def term (k b z : Nat) (s : Seed) : Term :=
  let j := 11955149+32768*b
  let f := k*1893160
  let pad := min 32768 (f-j)
  let v := (((z >>> (24*(j-f))) &&& cap (24*(32768-pad))) <<< (24*pad))
  walk k 10 j v s

theorem parts_word (b n : ℕ) (f : ℕ → ℕ) (c : total f n < b-1) (m : moment f n < b-1) :
    parts (b-1) (word b n f) = (total f n, moment f n) := by
  have h := ModThreeLogWordMoments.recover b n f c m
  exact Prod.ext ((Nat.mod_mul_left_mod ..).trans h.1) ((Nat.mod_mul_right_div_self ..).trans h.2)

def digit (z i : ℕ) := lane 24 i z

theorem spread (d n z r : ℕ) (hd : 0 < d) (hr : r < d) :
    (z >>> (24*r)) &&& (cap (24*d*n) / cap (24*d) * cap 24) =
    word (2^(24*d)) n (fun i => digit z (d*i+r)) := by
  let w := 24*d
  have hw : 0 < w := by dsimp [w]; omega
  have hw' : 24 ≤ w := by dsimp [w]; omega
  have mm : cap (24*d*n) / cap (24*d) * cap 24 =
      word (2^w) n (fun _ => 2^24-1) := by
    simpa only [w,ModThreeBitCompact.repeatWord,cap,Nat.one_shiftLeft] using
      ModThreeBitCompact.repeat_eq w n (2^24-1) hw
  have base : 2^24 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw'
  have mv : ∀ i<n, (2^24-1:ℕ) < 2^w := fun _ _ => lt_of_lt_of_le (by decide) base
  rw [mm]
  have lim := word_bound _ _ _ (Nat.two_pow_pos w) mv
  rw [← pow_mul] at lim
  apply eq_word_from_lanes hw (lt_of_le_of_lt Nat.and_le_right lim) _
    (fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos 24)).trans_le base)
  intro i hi
  rw [lane_shift_mask (by dsimp [w]; omega : 24+24*r ≤ w) (lane_word w n _ mv hi)]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases ht : t<24
  · have hs : 24*r+t<w := by dsimp [w]; omega
    simp [ht,hs,w,show 24*d*i+(24*r+t)=24*(d*i+r)+t by ring]
  · simp [ht]

theorem mass_cap (w n N : ℕ) (f : ℕ → ℕ) (hn : n ≤ N)
    (hf : ∀ i, f i ≤ 2^24) (hc : N*2^24 < 2^w-1) (hm : N*(N*2^24) < 2^w-1) :
    total f n < 2^w-1 ∧ moment f n < 2^w-1 := by
  have bound (g : ℕ → ℕ) (K : ℕ) (h : ∀ i<n, g i ≤ K) :
      (∑ i ∈ range n, g i) ≤ N*K := by
    exact (sum_le_sum (g:=fun _ => K) (fun i hi => h i (mem_range.mp hi))).trans
      (by simpa using Nat.mul_le_mul_right K hn)
  exact ⟨(bound f _ (fun i _ => hf i)).trans_lt hc,
    (bound _ _ (fun i hi => Nat.mul_le_mul (hi.le.trans hn) (hf i))).trans_lt hm⟩

theorem pick (d n z r N : ℕ) (hd : 0<d) (hr : r<d) (hn : n≤N)
    (hc : N*2^24 < 2^(24*d)-1) (hm : N*(N*2^24)<2^(24*d)-1) :
    parts (cap (24*d)) ((z >>> (24*r)) &&& (cap (24*d*n)/cap (24*d)*cap 24)) =
    (total (fun i => digit z (d*i+r)) n, moment (fun i => digit z (d*i+r)) n) := by
  rw [spread d n z r hd hr]
  have f := mass_cap (24*d) n N (fun i => digit z (d*i+r)) hn
    (fun _ => (Nat.mod_lt _ (Nat.two_pow_pos 24)).le) hc hm
  simpa only [cap,Nat.one_shiftLeft] using parts_word _ _ _ f.1 f.2

theorem sum_two (f : ℕ→ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.mul_succ, sum_range_succ, ih]; omega

def moments (z n : ℕ) := (total (digit z) n, moment (digit z) n)

theorem localMom_sound (z : ℕ) : localMom z = moments z 32 := by
  have f (r : ℕ) (hr : r<2) := pick 2 16 z r 16 (by decide) hr le_rfl (by decide) (by decide)
  have a := f 0 (by decide)
  have b := f 1 (by decide)
  simp only [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero] at a
  change parts (cap 48) (z &&& smallMask) = _ at a
  change parts (cap 48) ((z >>> 24) &&& smallMask) = _ at b
  dsimp only [localMom]
  rw [a,b]
  apply Prod.ext
  · change _ = ∑ i ∈ range (2*16), digit z i
    rw [sum_two,Finset.sum_add_distrib]
    rfl
  · change _ = ∑ i ∈ range (2*16), i*digit z i
    rw [sum_two]
    simp only [moment,total,Finset.mul_sum,←Finset.sum_add_distrib,
      Nat.mul_add]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem headMom_sound (n z : ℕ) (hn : n≤2^24) : headMom n z = moments z n := by
  let v := z &&& cap (24*n)
  let m := (n+3)/4
  let f := fun r i => digit v (4*i+r)
  have a (r : ℕ) (hr : r<4) :
      parts (cap 96) ((v >>> (24*r)) &&& (cap (96*m)/cap 96*cap 24)) =
      (total (f r) m, moment (f r) m) := by
    exact pick 4 m v r (2^24) (by decide) hr (by dsimp [m]; omega) (by decide) (by decide)
  dsimp only [headMom]
  rw [a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide)]
  have cm := ModThreeIncoming.group_mass_eq z n
  have wm := ModThreeIncoming.group_weight_eq z 0 n
  apply Prod.ext
  · change _ = total (fun i => lane 24 i z) n
    rw [←cm]
    simp only [total,←Finset.sum_add_distrib]
    rfl
  · change _ = total (fun i => i*lane 24 i z) n
    simp only [Nat.zero_mul,Nat.zero_add] at wm
    rw [←wm]
    simp only [total,moment,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change 4*(i*f 0 i+i*f 1 i+i*f 2 i+i*f 3 i)+f 1 i+2*f 2 i+3*f 3 i =
      4*(i*(f 0 i+f 1 i+f 2 i+f 3 i))+(f 1 i+2*f 2 i+3*f 3 i)
    ring

end ModSixteenGridMoments
end

noncomputable section
namespace ModSixteenGridMoments
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments

def seed (F : ℕ → ℕ) (j : ℕ) : Seed := (total F j,moment F j)
def represents (F : ℕ → ℕ) (j n z : ℕ) : Prop := ∀ i<n, digit z i=F (j+i)

def upperScore (F : ℕ → ℕ) (k n : ℕ) :=
  4096*(moment F n+k*total F n)*(420/k)

def lowerScore (F : ℕ → ℕ) (k n : ℕ) :=
  (4096*moment F (n-k)-k*total F (n-k))*(420/k)

theorem extMom {f g : ℕ→ℕ} {n : ℕ} (eq : ∀ i<n, f i=g i) :
    total f n=total g n ∧ moment f n=moment g n := by
  exact ⟨sum_congr rfl (fun i h => eq i (mem_range.mp h)),
    sum_congr rfl (fun i h => congrArg (i*·) (eq i (mem_range.mp h)))⟩

theorem advance (F : ℕ → ℕ) (j n z : ℕ) (rep : represents F j n z) :
    total F j+(moments z n).1=total F (j+n) ∧
    moment F j+j*(moments z n).1+(moments z n).2=moment F (j+n) := by
  have eq := extMom rep
  dsimp only [moments]
  rw [eq.1,eq.2]
  constructor
  · exact (ModThreePrefixTree.total_split F j n).symm
  · simp only [moment, total, sum_range_add, Finset.mul_sum, add_assoc, ←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem truncated_digit (z n i : ℕ) :
    digit (z &&& cap (24*n)) i = if i<n then digit z i else 0 :=
  ModThreeIncoming.low_lane z n i

theorem drop_digit (z n i : ℕ) : digit (z >>> (24*n)) i = digit z (n+i) := by
  simp only [digit,lane,Nat.shiftRight_add, Nat.mul_add]

theorem trunc_moments (z n : ℕ) (h : n ≤ 32) :
    localMom (z &&& cap (24*n))=moments z n := by
  rw [localMom_sound]
  apply Prod.ext
  · change (∑ i ∈ range 32, digit (z &&& cap (24*n)) i)=_
    simp only [truncated_digit]
    exact ModThreeIncoming.padding _ _ _ h
  · change (∑ i ∈ range 32, i*digit (z &&& cap (24*n)) i)=_
    simp only [truncated_digit,mul_ite,mul_zero]
    exact ModThreeIncoming.padding _ _ _ h

theorem leaf_sound (F : ℕ → ℕ) (k j z : ℕ) (hk : k≤32) (rep : represents F j 32 z) :
    leaf k j z (seed F j) =
      ⟨seed F (j+32),lowerScore F k (j+32),upperScore F k (j+32)⟩ := by
  have clean := advance F j 32 z rep
  have tr := advance F j (32-k) z (fun i hi => rep i (by omega))
  dsimp only [leaf,seed,lowerScore,upperScore]
  rw [trunc_moments z (32-k) (by omega),localMom_sound,clean.1,clean.2,tr.1,tr.2]
  rw [show j+32-k=j+(32-k) by omega]

theorem pack_halves (f : ℕ → ℕ) (j n : ℕ) :
    word (2^96) n (fun i => f (j+32*(i+1))) +
      (word (2^96) n (fun i => f (j+32*n+32*(i+1))) <<< (96*n)) =
    word (2^96) (n+n) (fun i => f (j+32*(i+1))) := by
  rw [ModThreePackedRank.split,Nat.shiftLeft_eq,pow_mul,mul_comm (word _ _ _)]
  congr 2
  congr 1
  funext i
  rw [show j+32*n+32*(i+1)=j+32*(n+i+1) by omega]

theorem walk_sound (F : ℕ → ℕ) (k h j z : ℕ) (hk : k≤32)
    (rep : represents F j (32*2^h) z) :
    walk k h j z (seed F j) =
      ⟨seed F (j+32*2^h),word (2^96) (2^h) (fun i => lowerScore F k (j+32*(i+1))),
       word (2^96) (2^h) (fun i => upperScore F k (j+32*(i+1)))⟩ := by
  induction h generalizing j z with
  | zero =>
    simpa [walk,word] using leaf_sound F k j z hk rep
  | succ h ih =>
    let n := 2^h
    have rr : ∀ i<32*(n+n), digit z i=F (j+i) := by
      simpa only [represents,n,pow_succ,Nat.mul_two] using rep
    have low : represents F j (32*n) (z &&& cap (24*32*n)) := by
      intro i hi
      simp only [Nat.mul_assoc,truncated_digit,hi,ite_true]
      exact rr i (by omega)
    have high : represents F (j+32*n) (32*n) (z >>> (24*32*n)) := by
      intro i hi
      rw [Nat.mul_assoc,drop_digit,rr _ (by omega),Nat.add_assoc]
    dsimp only [walk]
    rw [ih j _ low,ih (j+32*n) _ high]
    dsimp only
    rw [pack_halves,pack_halves,show 2^(h+1)=2^h+2^h by omega]
    rw [show j+32*2^h+32*2^h=j+32*(2^h+2^h) by omega]

end ModSixteenGridMoments
end

noncomputable section
namespace ModSixteenGridMoments
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments

def coeff (k z j : ℕ) : ℕ := if k*1893160 ≤ j then digit z (j-k*1893160) else 0

theorem shift_digit (z n i : ℕ) :
    digit (z <<< (24*n)) i = if i<n then 0 else digit z (i-n) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases h : i<n
  · simp only [h,ite_true,digit,lane,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases ht : t<24 <;> simp [show t<24 → ¬24*i+t≥24*n by omega, *]
  · simp only [h,ite_false,digit,lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft]
    have eq : 24*i+t-24*n=24*(i-n)+t := by omega
    have ge : 24*i+t≥24*n := by omega
    simp [eq,ge]

def alignedWord (j f z : ℕ) :=
  let pad := min 32768 (f-j)
  (((z >>> (24*(j-f))) &&& cap (24*(32768-pad))) <<< (24*pad))

theorem alignedWord_rep (j k z : ℕ) :
    represents (coeff k z) j 32768 (alignedWord j (k*1893160) z) := by
  intro i hi
  dsimp only [alignedWord]
  rw [shift_digit]
  unfold coeff
  split_ifs with h h' h'
  · omega
  · rfl
  · rw [truncated_digit,ite_eq_left_iff.mpr (fun h => by omega),drop_digit]
    congr 1
    omega
  · omega

theorem seed_shift (k z j : ℕ) :
    seed (coeff k z) j =
      let m := moments z (j-k*1893160)
      (m.1,m.2+k*1893160*m.1) := by
  let f := k*1893160
  by_cases h : f ≤ j
  · have split := ModThreePrefixTree.total_split (coeff k z) f (j-f)
    have e : f+(j-f)=j := by omega
    rw [e] at split
    have zeroC : total (coeff k z) f=0 := sum_eq_zero fun i hi =>
      by
        have hlt := mem_range.mp hi
        simp [coeff,show ¬(k*1893160 ≤ i) by change ¬(f ≤ i); omega]
    have zeroM : moment (coeff k z) f=0 := sum_eq_zero fun i hi => by
      have hlt := mem_range.mp hi
      simp [coeff,show ¬(k*1893160 ≤ i) by change ¬(f ≤ i); omega]
    have st (i : ℕ) : coeff k z (f+i)=digit z i := by simp [coeff,f]
    have ms := sum_range_add (f:=fun i => i*coeff k z i) f (j-f)
    rw [e] at ms
    apply Prod.ext
    · change total (coeff k z) j=total (digit z) (j-f)
      simpa only [zeroC,zero_add,st] using split
    · change moment (coeff k z) j = moment (digit z) (j-f)+f*total (digit z) (j-f)
      change moment (coeff k z) j = moment (coeff k z) f+_ at ms
      rw [ms,zeroM,zero_add]
      simp only [st,moment,total,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
  · have e : j-f=0 := by omega
    have zc (i : ℕ) (hi : i<j) : coeff k z i=0 :=
      by simp [coeff,show ¬(k*1893160 ≤ i) by change ¬(f ≤ i); omega]
    change (total (coeff k z) j,moment (coeff k z) j) =
      (total (digit z) (j-f),moment (digit z) (j-f)+f*total (digit z) (j-f))
    rw [e]
    simp [total,moment,mem_range]
    exact ⟨zc,fun i hi => Or.inr (zc i hi)⟩

theorem initial_sound (k z : ℕ) : initial k z=seed (coeff k z) 11955149 := by
  rw [seed_shift]
  dsimp only [initial]
  rw [headMom_sound _ _ (by omega)]

theorem term_sound (k b z : ℕ) (hk : k≤32) :
    let j := 11955149+32768*b
    term k b z (seed (coeff k z) j) =
      ⟨seed (coeff k z) (j+32768),
       word (2^96) 1024 (fun i => lowerScore (coeff k z) k (j+32*(i+1))),
       word (2^96) 1024 (fun i => upperScore (coeff k z) k (j+32*(i+1)))⟩ := by
  intro j
  exact walk_sound _ k 10 j _ hk (alignedWord_rep j k z)

end ModSixteenGridMoments
end

noncomputable section
namespace ModSixteenGridPilotScore
open ModSixteenGridMoments ModThreePackedRank Finset
structure S where
  n : Nat
  w : Nat
  low : Nat
  high : Nat
def leaf (k start z : Nat) (s : S) :=
  let u := localMom z
  let b := localMom (z &&& cap (24*(32-k)))
  let n := s.n+u.1
  let w := s.w+start*u.1+u.2
  let nl := s.n+b.1
  let wl := s.w+start*b.1+b.2
  S.mk n w (s.low+(4096*wl-k*nl)*(420/k)) (s.high+4096*(w+k*n)*(420/k))
def walk (k : Nat) : Nat → Nat → Nat → S → S
  | 0,start,z,u => leaf k start z u
  | h+1,start,z,u =>
    let dn := 32*2^h
    walk k h (start+dn) (z >>> (24*dn)) (walk k h start (z &&& cap (24*dn)) u)
def score (k i0 z : Nat) : Nat × Nat :=
  let j := 11955180+32*i0-31
  let n := j-k*1893160
  let h := headMom n z
  let window := (z >>> (24*n)) &&& cap (24*32768)
  let r := walk k 10 j window ⟨h.1,h.2+k*1893160*h.1,0,0⟩
  (r.low,r.high)

theorem walk_sound (F : ℕ → ℕ) (k h j z L H : ℕ) (hk : k ≤ 32)
    (rep : represents F j (32*2^h) z) :
    walk k h j z ⟨(seed F j).1,(seed F j).2,L,H⟩ =
    ⟨(seed F (j+32*2^h)).1,(seed F (j+32*2^h)).2,
     L+∑ i ∈ range (2^h), lowerScore F k (j+32*(i+1)),
     H+∑ i ∈ range (2^h), upperScore F k (j+32*(i+1))⟩ := by
  induction h generalizing j z L H with
  | zero =>
    have a := ModSixteenGridMoments.leaf_sound F k j z hk rep
    have eq := congrArg (fun t : Term => S.mk t.seed.1 t.seed.2 (L+t.low) (H+t.high)) a
    simpa only [walk,leaf,ModSixteenGridMoments.leaf,pow_zero,Nat.mul_one,sum_range_one,Nat.zero_add] using eq
  | succ h ih =>
    let n := 2^h
    have cap : 2^(h+1)=n+n := by dsimp [n]; omega
    have rr : ∀ i<32*(n+n), digit z i=F (j+i) := by simpa only [represents,cap] using rep
    have low : represents F j (32*n) (z &&& ModSixteenGridMoments.cap (24*(32*n))) := by
      intro i hi
      simp only [truncated_digit,hi,ite_true]
      exact rr i (by omega)
    have high : represents F (j+32*n) (32*n) (z >>> (24*(32*n))) := by
      intro i hi
      rw [drop_digit,rr _ (by omega),Nat.add_assoc]
    dsimp only [walk]
    rw [ih j _ L H low,ih (j+32*n) _ _ _ high,cap]
    have split (g : ℕ→ℕ) :
        (∑ i ∈ range (n+n), g (j+32*(i+1))) =
        (∑ i ∈ range n, g (j+32*(i+1)))+∑ i ∈ range n, g (j+32*n+32*(i+1)) := by
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show j+32*(n+i+1)=j+32*n+32*(i+1) by omega]
    rw [split,split]
    simp only [n, Nat.add_assoc,Nat.mul_add]

theorem score_sound (k i0 z : ℕ) (hk : k≤32)
    (aligned : k*1893160 ≤ 11955180+32*i0-31) (bound : 11955180+32*i0-31-k*1893160 ≤ 2^24) :
    let j := 11955180+32*i0-31
    score k i0 z =
    (∑ i ∈ range 1024, lowerScore (coeff k z) k (j+32*(i+1)),
     ∑ i ∈ range 1024, upperScore (coeff k z) k (j+32*(i+1))) := by
  intro j
  let n := j-k*1893160
  let v := (z >>> (24*n)) &&& cap (24*32768)
  have rep : represents (coeff k z) j 32768 v := by
    intro i hi
    dsimp only [v]
    have ge : k*1893160 ≤ j+i := by dsimp [j]; omega
    simp only [truncated_digit,hi,ite_true,drop_digit,coeff,ge]
    congr 1
    dsimp [n,j]
    omega
  have sd : seed (coeff k z) j =
      ((headMom n z).1,(headMom n z).2+k*1893160*(headMom n z).1) := by
    rw [headMom_sound _ _ bound]
    exact ModSixteenGridMoments.seed_shift k z j
  have eq := walk_sound (coeff k z) k 10 j v 0 0 hk rep
  rw [sd] at eq
  dsimp only [score]
  simpa only [j,n,v,Nat.zero_add,show 2^10=1024 by decide] using congrArg (fun s : S => (s.low,s.high)) eq

end ModSixteenGridPilotScore
end

noncomputable section
namespace ModSixteenGridBridge
open Finset ModThreeLogShort ModThreeLogSplit
open ModThreeLogMass (shortMass largeMass)
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

abbrev Bounds := ℕ → Fin 8 → ℤ × ℤ
def prefixMass (f : ℕ → ℝ) (a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1) with n % 16 = a % 16, f n

def LongInput (w : Bounds) : Prop := ∀ i, i ≤ 64283 → ∀ c : Fin 8,
  let v := (DD:ℝ)*prefixMass (largeMass 16000000) (residue c) (xAt i)
  ((w i c).1:ℝ) ≤ v ∧ v ≤ ((w i c).2:ℝ)

def ShortInput (w : Bounds) : Prop := ∀ i, i ≤ 64283 → ∀ c : Fin 8,
  let v := (SD:ℝ)*prefixMass (shortMass 16000000) (residue c) (xAt i)
  ((w i c).1:ℝ) ≤ v ∧ v ≤ ((w i c).2:ℝ)

def kWheel : PLift (wheel.primeFactors.card=11) := ⟨by decide +kernel⟩

theorem mass_bounds (a x : ℕ) (h1 : 1 ≤ x) (hx : x ≤ 700000000000) :
    let s := prefixMass (shortMass 16000000) a x + prefixMass (largeMass 16000000) a x
    s ≤ psi a x ∧ psi a x ≤ s+11*Real.log x := by
  let F := (range (x+1)).filter (fun n => n % 16 = a % 16)
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel 16000000 (by decide)
  have identity (n : ℕ) (hn : n ∈ F) :
      shortMass 16000000 n + largeMass 16000000 n =
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
    have nx := mem_range.mp (mem_filter.mp hn).1
    have eq := hs n (by omega)
    rw [short_expansion _ (by decide) V hV n (by omega)] at eq
    exact eq.symm
  have split : psi a x = prefixMass (shortMass 16000000) a x+prefixMass (largeMass 16000000) a x+
      ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have eq : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := sum_filter _ _
    rw [eq]
    change _ = ((∑ n ∈ F, _) + ∑ n ∈ F, _) + ∑ n ∈ F, _
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [identity n hn]
    by_cases h : n.Coprime wheel <;> simp [h]
  have nn : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x+1)).filter (fun n => ¬n.Coprime wheel) := fun _ hn =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have sup := sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have w := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [kWheel.down] at w
  push_cast at w
  dsimp only
  exact ⟨by linarith only [split,nn],by linarith only [split,sup,w]⟩

def combine (long short : Bounds) (i : ℕ) (c : Fin 8) : ℤ × ℤ :=
  ((long i c).1*SD+(short i c).1*DD,
   ((long i c).2+11*logHi i*86822723*PP)*SD+(short i c).2*DD)

theorem combined_bounds {l s : Bounds} (hl : LongInput l) (hs : ShortInput s)
    (i : ℕ) (h : i≤64283) (c : Fin 8) :
    ((combine l s i c).1:ℝ) ≤ (DEN:ℝ)*psi (residue c) (xAt i) ∧
    (DEN:ℝ)*psi (residue c) (xAt i) ≤ ((combine l s i c).2:ℝ) := by
  have e := domain i h
  have z := mass_bounds (residue c) (xAt i) (by omega) e.2
  have a := hl i h c
  have b := hs i h c
  have g := (logs i h).2
  dsimp only at a b z
  simp only [combine, DEN, logBound, DD, SD, PP, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow] at a b g ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,z.1,z.2,g]

def compare (w : Bounds) (i : ℕ) (c : Fin 8) : Bool :=
  let u : ℤ := xAt i
  let v : ℤ := xAt (i+1)
  let gap := max (v*DEN-8*(w i c).1) (8*(w (i+1) c).2-u*DEN)
  decide (840*logHi (i+1)*gap ≤ 8*u*PP*DEN)

theorem compare_sound {w : Bounds} {i : ℕ} (c : Fin 8) (hi : i<64283)
    (left : ((w i c).1:ℝ) ≤ (DEN:ℝ)*psi (residue c) (xAt i))
    (right : (DEN:ℝ)*psi (residue c) (xAt (i+1)) ≤ ((w (i+1) c).2:ℝ))
    (ok : compare w i c = true) {x : ℕ} (ux : xAt i ≤ x) (xv : x ≤ xAt (i+1)) :
    |psi (residue c) x - (x:ℝ)/8| ≤ (x:ℝ)/(840*Real.log x) := by
  let u := xAt i
  let v := xAt (i+1)
  let K := logHi (i+1)
  let A := (w i c).1
  let B := (w (i+1) c).2
  have eq : 840*K*max ((v:ℤ)*DEN-8*A) (8*B-(u:ℤ)*DEN) ≤ 8*(u:ℤ)*PP*DEN :=
    of_decide_eq_true ok
  have kp : 0 < K := by dsimp [K,logHi]; positivity
  have cap (g : ℤ) (hg : g ≤ max ((v:ℤ)*DEN-8*A) (8*B-(u:ℤ)*DEN)) :
      840*K*g ≤ 8*(u:ℤ)*PP*DEN := (mul_le_mul_of_nonneg_left hg (by positivity)).trans eq
  have a := cap _ (le_max_left ..)
  have b := cap _ (le_max_right ..)
  have lo : (840:ℝ)*K*((v:ℝ)*DEN-8*A) ≤ 8*(u:ℝ)*PP*DEN := by exact_mod_cast a
  have up : (840:ℝ)*K*(8*B-(u:ℝ)*DEN) ≤ 8*(u:ℝ)*PP*DEN := by exact_mod_cast b
  have hu := (domain i (by omega)).1
  have pos : (0:ℝ)<K := by exact_mod_cast kp
  have lg := (logs (i+1) hi).2
  apply adjacent ux xv (by omega) lg (lo:= (A:ℝ)/DEN) (hi:= (B:ℝ)/DEN)
  · apply (div_le_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using left
  · apply (le_div_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using right
  all_goals
    change _ ≤ (u:ℝ)/(840*((K:ℝ)/(PP:ℝ)))
    apply (le_div_iff₀ (by dsimp only [PP]; positivity)).2
    norm_num [DEN,PP,DD,SD] at lo up ⊢
    linarith only [lo,up]

def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,i => f i
  | h+1,i => scan f h i && scan f h (i+2^h)

theorem scan_sound (f : ℕ → Bool) (h i n : ℕ) (ok : scan f h i = true)
    (lo : i≤n) (hi : n < i+2^h) : f n=true := by
  induction h generalizing i with
  | zero =>
    have eq : n=i := by simp only [pow_zero] at hi; omega
    subst n
    exact ok
  | succ h ih =>
    have both := Bool.and_eq_true_iff.mp ok
    rw [pow_succ] at hi
    by_cases b : n < i+2^h
    · exact ih _ both.1 lo b
    · exact ih _ both.2 (by omega) (by omega)

def tile (w : Bounds) (b : ℕ) (c : Fin 8) : Bool :=
  scan (fun i => if i<64283 then compare w i c else true) 10 (1024*b)

theorem tile_sound {l s : Bounds} (hl : LongInput l) (hs : ShortInput s)
    (ok : ∀ b < 63, ∀ c, tile (combine l s) b c = true)
    (c : Fin 8) {x : ℕ} (lo : 8000000000≤x) (hi : x≤404600000000) :
    |psi (residue c) x - (x:ℝ)/8| ≤ (x:ℝ)/(840*Real.log x) := by
  obtain ⟨i,h,ux,xv⟩ := covered x lo hi
  have yes := scan_sound _ 10 (1024*(i/1024)) i (ok (i/1024) (by omega) c) (by omega) (by change i < 1024*(i/1024)+1024; omega)
  change (if i<64283 then compare (combine l s) i c else true) = true at yes
  simp [h] at yes
  exact compare_sound c h (combined_bounds hl hs i (by omega) c).1
    (combined_bounds hl hs (i+1) h c).2 yes ux xv

end ModSixteenGridBridge
end

noncomputable section
namespace ModSixteenGridCursor
open ModSixteenGridBridge ModThreePackedRank
structure Cursor where
  lo : ℤ
  ok : Bool

def point (eval : ℕ → ℕ → ℕ → ℤ × ℤ) (i l h : ℕ) (s : Cursor) : Cursor :=
  if 64284 ≤ i then s else
    let e := eval i l h
    let x : ℤ := xAt i
    let y : ℤ := xAt (i-1)
    let gap := max (x*DEN-8*s.lo) (8*e.2-y*DEN)
    ⟨e.1,s.ok && (i=0 || decide (840*logHi i*gap ≤ 8*y*PP*DEN))⟩

def run (eval : ℕ → ℕ → ℕ → ℤ × ℤ) : ℕ → ℕ → ℕ → ℕ → Cursor → Cursor
  | 0,i,l,h,s => point eval i l h s
  | n+1,i,l,h,s =>
    let sz := 2^n
    let off := 96*sz
    let u := run eval n i (l &&& (2^off-1)) (h &&& (2^off-1)) s
    if u.ok then run eval n (i+sz) (l >>> off) (h >>> off) u else u

def Ready (w : Bounds) (c : Fin 8) (i : ℕ) (s : Cursor) : Prop :=
  (0 < i → i≤64284 → s.lo=(w (i-1) c).1) ∧
  ∀ p, p+1 < i → p<64283 → compare w p c=true

theorem step {eval : ℕ → ℕ → ℕ → ℤ × ℤ} {w : Bounds} {c : Fin 8}
    {i l h : ℕ} {s : Cursor} (r : Ready w c i s) (e : eval i l h=w i c)
    (ok : (point eval i l h s).ok=true) : Ready w c (i+1) (point eval i l h s) := by
  by_cases cap : 64284 ≤ i
  · simp only [point,cap,ite_true]
    exact ⟨by omega,fun p _ hp => r.2 p (by omega) hp⟩
  · have active : i<64284 := by omega
    simp only [point,cap,ite_false,e,Bool.and_eq_true_iff,Bool.or_eq_true_iff,
      decide_eq_true_eq] at ok ⊢
    refine ⟨fun _ _ => by simp,?_⟩
    intro p pre hp
    by_cases q : p+1 < i
    · exact r.2 p q hp
    · have ix : i=p+1 := by omega
      have prev := r.1 (by omega) (by omega)
      rcases ok.2 with z|z
      · omega
      · subst i
        simpa only [ModSixteenGridBridge.compare,prev,Nat.add_one_sub_one,decide_eq_true_eq] using z

def chunk (n i : ℕ) (f : ℕ → ℕ) := word (2^96) n (fun k => f (i+k))

theorem halves (n i : ℕ) (f : ℕ → ℕ) (fit : ∀ j, f j < 2^96) :
    chunk (n+n) i f &&& (2^(96*n)-1) = chunk n i f ∧
    chunk (n+n) i f >>> (96*n) = chunk n (i+n) f := by
  have lw := word_bound (2^96) n (fun k => f (i+k)) (by decide) (fun k _ => fit _)
  change chunk n i f < (2^96)^n at lw
  have eq : chunk (n+n) i f = chunk n i f+(2^96)^n*chunk n (i+n) f := by
    simp only [chunk,ModThreePackedRank.split,Nat.add_assoc]
  rw [eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lw,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt lw,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem run_sound (eval : ℕ → ℕ → ℕ → ℤ × ℤ) (w : Bounds) (c : Fin 8)
    (l u : ℕ → ℕ) (lf : ∀ j, l j<2^96) (uf : ∀ j, u j<2^96)
    (valid : ∀ j, eval j (l j) (u j)=w j c) (h i : ℕ) (s : Cursor)
    (r : Ready w c i s) :
    let v := run eval h i (chunk (2^h) i l) (chunk (2^h) i u) s
    v.ok=true → Ready w c (i+2^h) v := by
  induction h generalizing i s with
  | zero =>
    simpa [run,chunk,word] using fun ok => step r (valid i) ok
  | succ h ih =>
    let n := 2^h
    have cap : 2^(h+1)=n+n := by dsimp [n]; omega
    dsimp only [run]
    rw [cap,(halves n i l lf).1,(halves n i u uf).1,
      (halves n i l lf).2,(halves n i u uf).2]
    let m := run eval h i (chunk n i l) (chunk n i u) s
    by_cases ok : m.ok=true
    · have ih1 := ih i s r ok
      have ih2 := ih (i+n) m ih1
      simpa only [m,n,ok,ite_true,Nat.add_assoc] using ih2
    · change (if m.ok then _ else m).ok=true → _
      simp [ok]

end ModSixteenGridCursor
end

noncomputable section
namespace ModSixteenGridBridge
noncomputable def centerBlock (b : ℕ) : ℕ :=
  (if b < 31 then (if b < 15 then (if b < 7 then (if b < 3 then (if b < 1 then 0x105e0cf3820af5b2e84145463608257c6a41044a36aa207ca29bc40e009f38818db7ae102b6e78c204a45b18407b67ef880c4721e101245d3e2018015544016fb1887ffc01280ff944c521fe6194a43fb35f0d07f3530ee0fe077b2e1fb4990243f508e5907e6fc1640fc7cffa41f8355fb83eee24d607dab54fd0faf4ec201f525fcf43e8c50f987ce7de22 else (if b < 2 then 0x112faabe22251f193044892949888dcd2021114ec144221c82c78441e68b388807b36f10fa544cc21e76199c43b4430c08733a16910dfdb09c21b28aad8434acc4a8866121dc10c598cf8217e2197842e216180858fed4d10ab7934c2149f04b44279e9ea884bfee8810918040021160c22442123d0b083f0de981077abc0420e27e11441ab56aa083237d20 else 0x120a9245a2407372c047f28d1588fad598311eeb371e23cf7eaa847833b6208ecf0fcd11d2f66c02398142784714855d88df1e1a711b75aaa82360f783846a66ac888d15e9c5119be3532232a19ff84638e8f308c3b584311809f60a22f3ae87445cc419088b62454d11658477e22bd879a045601a9d08a8a6827114a903ac2287ab3d844f4649c089b30190)) else (if b < 5 then (if b < 4 then 0x12ee550a825ce153204b7f0fd1096c408d112d14208e25940d7cc4b0b3ce3095dcdbb012b46a6dc255a6eebc4a9820fa094f6e62e1297b50982521221004a25c2fd09412a16a127b3b50024e84c4bc49b44a2b8932ff06f125ee8d7824afaa10c494313a58924db1b11242a6bfe247735ef848d24b6f0916c735012268bafa243f0fb6048621eb98908c5940 else 0x13db76f8e27a7cd6ec4f31699b89e26902a13bd4c5ee276b8a35c4eb9070d09d360ad6139f3f1be272f818d44e41196409c467e8913815d2cc26f3dcd444dca0e1b89b58e40b1363b957626b8a7a404d53bc7789a6c5087134628de6267d970904cddc80409980bce71328bf0b02642d49a04c68658509896622c130b7c7582608607fc4bf39f60097acef28) else (if b < 6 then 0x14d3570222996ce938530deed08a5dca1f714b3b0e802957a35ac528fbf438a4e090631494386122918c59a4521245380a3e61f0f1474fa86828da5f58051959ec20a2ed1e181455e3e18289c501345119c0930a1f5ace61436ff1bc285e993f4509e78990a0ff9d6d14184d33a2821556c050241f150a00b340413f9c935c27e45fc584faa6a1609f1848de else 0x15d65160e2b9c21964571752080adeccda715b55f3b82b5a521745693dc8b8ace64bfa15949fb342b18e79f8561130b80abe132cb1574007302ad7bd96c558f05810aadd31d415538a8082a96e6000550d7edb0a9da8515153345c162a56733fc548cc17c0a8d957fd1513235b42a163fcbc540c82758a7d92bfd14f328b3229d65e4d8538ce7078a6da4416))) else (if b < 11 then (if b < 9 then (if b < 8 then 0x16e5151402db8e03545b4f25900b659352016c28863a2d73dd4145ac565620b546444916a037dae2d2f4d4245a3c56928b43448f4167e010c82ceafad8c59b3f8ee8b3241bc1165c0d1f82ca72c7a4592c87bc0b2159043163a4686e2c63bed0c58a5f2aa8b108e4581618bbc2c2c20beaf858201d1f0affd9c8615f7643042bde32480579b49a78aef47ffd else 0x17ff099182fec102545fb42d120bf20992717db1fb122fa461ce45f251b108be030a2f17b77d4862f5d348245e96ed678bce6d6301793f8bcc2f163539c5e08f6ef0bbcb106217708afa02ecf710545d7baa8e8bab10ad5174d5ca542e89390285cef83330b99917cc172a69b3e2e4369f385c6413220b882c8f01707b1f7a2dfe12ae45bd980428b76dc6f4) else (if b < 10 then 0x1925116b632375a8dc644932ea0c8475c5018ff8f3c031ec6f9c063b394f68c71cbc4118da4a3e831a1fed04631ee5a38c5f3c1f018b53ab583157f8b78628b0b4a0c4cc3efa189051222310e3e63461f7c82c0c3a64d61186ba612230c50e7586165b48e8c282be501847472b8307c768b860d4c2a60c1613b0618232175230343530c604447398c0406dc8 else 0x1a581a7be349ca42f46912272b0d1d634b11a3108770344e9d3a868764f2c0d09ef0501a0a2d5763400f5f3c67db36270cf69292019e37c1f633b3ade686740c7908ce347f7419bcf2fd23366b61ac66a720728cd01d1431996b12de331a56d6c660e96258cbd124e91970a87a632ce553bc6576c6cb8caa1edb7194ac97083282b0f4064dfa1ac8c973d3b5)) else (if b < 13 then (if b < 12 then 0x1b97973ae371adda186e0d2ec30dbc95a961b6f092da36c9d05506d6b31b68da85afa21b46a4bba36792adc86cca1f580d943fbce1b1e78bbc3628e0b4c6c29a7d48d80346421af66cd1235d8ec19c6b8a031c0d6c44ee61ace94f6035894a7d46aeadcca0d58657d51aa6e09683539efb5c6a4c51208d449aedd1a7f5c92e34eb10d6469aedb9f8d30f311d else 0x1ce341e8e39b16c9b07338ad790e61d2f611cb9222e0395d419f4729093a58e4cd73c51c8f377d639098a24c71e95dc08e37f48241c658007238b634b387142d54c8e23295ed1c3bee418386317720709ca9ae0e0e65ea71c1272a4638103dae86ff741ab0df9c3ae01be943a8437be0a9946f532f6c8de548a591bc05c0e8376c55d7c6eafdfe10dd0e278e) else (if b < 14 then 0x1e3d0e77a3c640ffc0789c16140f0e01cf91e11077423c0c18c2077ec53038ef8112921de52f3683bb4839c0773d68578ee23c05a1db996ae63b5d72294768f848b8ecc86b0e1d8e39d523b06d7d7075e28e878eb6f07aa1d631e7ce3ab0b3ca87536690d0ea1701cf1d382bc603a5af9ca0748b4e4f8e8c17e7e1d0d9195a3a05f1c5873e196098e76e87a4 else 0x1fa558da03f33a9e707e395c2d8fc16f8f51f776d2a43ed80255c7d826c768faa9ab091f49d448c3e7cf23987ccc8f680f93e7b4c1f1c7f0a83e22691e87c17bfd28f7d589bc1eef72c8a3dc871b187b640a960f66e51e61ec29403e3d6ec74287ab0c98d8f50836041e95ddd3a3d156dd4479fe42068f3a372701e6951e643cbc768e8794ca9b78f240d58c)))) else (if b < 23 then (if b < 19 then (if b < 17 then (if b < 16 then 0x211b2ad52421e6ec70840d28a9107bb193220eb8254041bf4f614834f4ce290640274720bc3cbe44160f56b48292fb2e104c847e8208d540a2410346fdc81d7d7ed903523118205e99fdc40a5e7d78811d4fa8101ddcfaa20301f4ba40490f5988063b6b81006ab64f2001bf5623fec5bd647faa77838fef85c141fd37e5223f8fe76a47ef1ae7e0fd871612 else 0x22a248cae452bac4d88a25a146113e7dd66227094be444c85c24c895f24ca9125b0ea0223efd0ee446536b6c88990066110cf5a30220d9cdd64402a360487d4248e90f4637de21dc8b35043a0a06c4871068e810dbf54c721abc14f6433f3cb48864e06d890c3b5152217b532f242de84fd8858cdab010ab95cc7214b26ca4427e4335484cc897f909392413) else (if b < 18 then 0x24377433a4855125209076935d1208603cf2403e29b647ee12d4c8fa8c7d911eeb185b23d09fe744787c39688edc93d911d537610239dbf2b647222a3688e11aeff11bbe4213236b251ba46bd0658c8d477d0491a29ea8e233898c9a4657f55ec8c7d8c9791896756923063d48a45f364dd08bb4b86d9170570e422d42fda4458f6d6ec8aecec89115760f66 else 0x25dc793884b9e3789c9707151612da3a7e825a7255f84b33b66889632394812bfa2bff2571fec724ac973d24955dc9bd12a51826b253cef19c4a5f5f7c49489d15c128aa22a125081da6a49f5fa85093b7751d12705f5f424d3a5716498d2364492e5fc2912563690c249f611ae4924b44a4921552dc123c2a12c246b5549448bcad144914578ee922232fd5)) else (if b < 21 then (if b < 20 then 0x27918c8cc4f07370a09dd6d77613b3ea3ac2759f640a4e983e85c9cf930fe13983b4432722a72124e29bdd289c1c6f7e137cad7e326eba14124dbbd965c9b40d63b13613ffc526b4cdca04d4e457749a65fb271345f0f86267e4c2ce4ce17af50998cd2e2132ad4a7f26481f8544c753011c98b4512a130fc9f1626121a8184c095045c97dcf30d92f4ec2fb else 0x29595308652958c53ca4f102659496ddea8291f3e9e0522191e10a4096b239479f803428e589db851ae51678a32329f3145d39dfb28ac2477a513babad8a23e39b79440a6c2728730df0650c9ab8aca15a940094243adcb283a45b0e50582c554a077b05b1407e214f2801a39a64fe714c889f95e7d893ebbb08f27c972cd64f76e95a89eb5e3e393cfc05bc) else (if b < 22 then 0x2b33a8c385648f56e4ac554d66158319eee2af72136655d030f30ab645b891565096032abb1360255583799caa74b00b154720c982a7f548e654e0e678ca9866dc5952965af82a4402de4546a7651ca899e0d6950bdc6b12a08fb82453f488e38a7ae542394ee74b4629ce423de537f4564ca6c40b6c14d1318ea2993c0aa6530a3f154a5da0ba614b3f3be5 else 0x2d216173a5a236736cb4082a5d9679348f92ce2c535659a642bc8b30df2ac1659f00d62ca44a90a59296e57cb2149c82963ace7022c66196a858ad3086cb11c7cb2961bd71112c284057e5831b09dcb025dc7f15fd09b932beab655257b6ccb08af3060bd95de66dc62bad886e0573c8e68cae3c1b2715bfe21602b708272056c28afb8ad48325995a16c714))) else (if b < 27 then (if b < 25 then (if b < 24 then 0x2f218aff65e2256a80bc0350b2177842c242ee03c1cc5d9feea98bafedad49757bd1e02e9f3ea105d1e0cd9cb9fb5aa0173757a712e5e905b05c9cfc590b8f9c9121717372822e1e77d9a5c1d13604b7fa82d716f75e0522ddedbe5e5b9e015e0b6fcb2cc16d7ab1312d9f808465b1f5e2c0b5ff6cbc16b8070772d604926a5aa118e3cb50338b9969889dd0 else 0x3136c9394624bb2d20c453b33298820144f30f3206e061c48e334c345c0fb98604ea1230afcaf60613df9204c238af92183eaf835306c9861e60b7b4eccc12c94fe981d3c5c93029ccca8603246dd0c0220af297fbf2f292fe749cee5fad63664bf18765a97dac82d62fa50c0905f2911078be100a5f97b9c27992f6314ca05ea55a09cbd0924211798f50ba) else (if b < 26 then 0x335ecd878669a424ecccede5371994ec2a133183bb66660d5081ccbd477bb1971cced132d221c2465816853ccabd554c194effc23328cb5b2664f6dcf04c9a8ab99992c756c03247afa48646cf4d20c895368f990a119753202fbdfc63e3aa6e0c782dd4298e7d112e31be9024e635b0f1e0c6720a7f18c5c171e317a8bfea62d32eb50c56299af18a3db13a else 0x35a0128f26b1b86040d5edd0b99ab490e533556d2a4a6a890cc14d4c8f47d1a8ffd083350db61a669f6e6ab4d3a4dfdb1a6b8085534c4d396c696556ef4d28232b71a473f299347c734ce68d4db9b8d161ad5c1a2338ba2343480ea4684523f20d042975f99ff6184333ece2a9e67b616a7ccf24f51299dbbc3b933a5b8cb46727f942cce08f92499b841c7f)) else (if b < 29 then (if b < 28 then 0x37f46c12c6fc2eececdf3a473a1bddd66af37a8cb2386f2bdc84cde0c53c99bb81f35e375d697f86e953cba8dcdf65191b928d4303712658466dff68458dbb402921b6d2800936c79e2a86d69ec17cda89498b1b47ded3c367d2b7d46cd545dd8d96084b79b22d112136332e2706c417b928d839539d9afdf503b35e987e1a6bae50cbcd71321049ad934141 else 0x3a610a798749a8e1f8e8e636849d12ece3b3a1226b5873fcf6e00e7ab60ff9ceb9ae0939c398f2873600206ce671b6b61cc46e93b39755c96072c3cc4f4e539e75d1c9d8a0e33927ad6f2722893cf0e4039cb09c76c4bda38da35db4718dcc044e2ce7d3f1c502ed53388d2acaa70f3f5e60e19b5e889c29dbd9038409afb4705b0943ce069cbe19c03b5ec9) else (if b < 30 then 0x3ce87edbc79a7a2c74f2fca8961e55491cf3c960c2347903185f0f1b440ff9e2c4b9da3c44229fa785f624b4f06d26a59e037192b3bf27fc0677bc450f0ef272f149ddab8f573ba11ee467719afd54ede284b01db23ba593b5055890767885648eca0d90f9d8a165363b0028b4675d85978ceb60ec9e1d6228b313ab06ac12753909c4cea22a73a1d3a6c486 else 0x3f89b42c27ee87eae8fd7b2a711fa4ad97f3f33f56de7e3d31614fc25249e1f7a0258c3edec83507d931da98fad18f889f4fa557c3e8a3040e7cea3ee40f98058a01f25866ae3e36087f27c420d470f830327a9efb89bea3de22a62e7b9a82440f6e167731ed1b9f7a3d8e9123e7af3628a8f59345259ea8014f33d3b3ec3e7a4d0b684f4474a539e7e93ee2))))) else (if b < 47 then (if b < 39 then (if b < 35 then (if b < 33 then (if b < 32 then 0x42431a0fc8459e4ce9085b4819a10056cad41ea9258083a8f79a906f9d5e820d43b96e41927b05682f907a29059a3ef820a84e5c3413aacc8e82499551d043bcad8a07c93daf40e35c198819b3374502df92ffa05118411408c87db680edc897d0184faf72025cc2a94035f46f68040ac1a9002aeb0e1ffa9479f3fdf9c58e7f94278a0fed259621fcf920b8 else 0x451659f8e89feb401913a159872268a9cd844ba604748946f010d12325354223ad9690445edf07688902788d10c536f5220d42ad84403c6b5c87da1c3250f598675a1dfdbf4143a9207a687251ee690deff95421b2ba905434ef36ae8670f18490c87fd13a185c791d42f52aab285bda1bc50b22016da15919f87429bec9fc850b60e5109bdef70a12ca4e26) else (if b < 34 then 0x4804c249e8fd9c97fd1f5463bba3dea8f9747a589d148f1b9e3391dd86f2d23af3274c4746b79688e5e22f851c5dd031a37fec2ea46e8443d88da172e911ae4c7a6a350db133468a3eac68ce58c5e5196d65072321ff011462ca5efa8c2a98fd117f7d6d322f34db1445cf49d308b6ffe36d1683170522c4cb9dd457273a768ab6c9ef1151171882296acece else 0x4b12188f295f2585c92b811a492563b97604aaea0754952bacf8d29f45e97a5323062f4a4bb9a8294663a67d286a1e14a500fa97549e967e8893a1cd3d126e1ab5224cffcc4749879458492de7f8b5255be27c249f5b3db4926779a2921c7b61523d81b42a46ee791648c59bf4e915ad4c112254f54f243e8b13c4864f31549099a637520d2e800240e57589)) else (if b < 37 then (if b < 36 then 0x4e3dce41e9c47f220138288c5526f82dec04dd69eda29b79e0cd9368d401026c4da7e94d70205b49aad2cef934f42d42a691be1e54d09f904899e0ff425335c416ea65ed65454ca44f6d49915ed3dd31c698eca62c2f76f4c3f1ff2e984bd31f13032df3ca5f9c992a4bda761f29782a5eb92ea0ca8b25c78e3274b760cef896b9fb3b92d0ff4fd259583eac else 0x518a16bbaa2dea553945527ef4289cf7826511f3d48ca2091656943a76e1328679ad7150b48e0c6a133d6c9541fd3033a83257bb5504a0f872a05eefb6140539c19a7fd2e00a4fdfe4cc49f8af10793eac3fe627c8582714f76600aa9eb84ee153d07fa0d2793ef5644f0dca26e9de7797e53b66b6f1275fccfe34ea58a6029d17109ad39c64874272bd3f01) else (if b < 38 then 0x54f4e7980a9b209e3952f4c067aa50b187354859d824a8d3bda295138bd772a19419655416e828ca7f69c7614f7ee79e29e2165b753a8b5050a71a896c14dc73ac829ab323d3533b070f4a63f6810d4c11a30a29749406d52cde95e0a56568b7d4a5e1c48a93e3877052616b8fca48cde09d48add33929083cd6e51f585b30a3b52494946fed230a8d271090 else 0x58808ec2cb0c76f06d611bb1aaac1510d2e580d635a6afe15e9dd5f4fcc00abdb994d5579a81efaaefbba6ed5d8542ce2ba269d625728630f0ae17f1a955bbe468cab6999a3756b6e3a62ad353911d59f94be02b310b0be5645d66eeac53464295835b81a2af89e2e755d5269aaab72297415673fd8d2ac07be9c5564ed55aaa91c980554b37e09aa886defd))) else (if b < 43 then (if b < 41 then (if b < 40 then 0x5c2cdb786b81dbd6796fc3a803ade980f645bb518576b72e75f196de5a8b62dadce5695b3ddf17ab6405a46d6c0a4a45ad728a3515ac7a173eb5546d4496a334007ad37be3be5a522ec02b469f14bd685f146a2cfd4836759dd587a6b3803ae31668ba1c72cc2db9e159688ddbab296d43e564b92e2a2c889bbc858f43ab18b1ae93f8962e9582f2c4eb4c38 else 0x5ffc5e3fabfbab24c97ef97940afcfb74b75f809ab78bec39a3897d0c61e82f92377645f05cb3b4bdce4ff557b22047caf54efb9a5e8b40e7abcd956b1579387d902f17cb71b5e111bf6abbe53ede977509374aedad8b275d9749d90baf1c9959756a024d2e9e0df835d1dcd16eb9ff19b4d738575e7ae619c6b95ca518c38b90df82f571a3a3932e2570d75) else (if b < 42 then 0x63f1e8912c7a3859c98ec6878bb1c8c034a6371704eac6a2bf7958cc53fbf3188a632c62f14b3a6c5a294e818ac55d103148b983b62719c652c4a3a558d88c840d331092803b61f29734ec3a5d17a986cd092130c9d423a617418bbac2a936e9d84d49e5a308adcece60f655dfcc1addb09182de308cb04c1623a6078e18c8c0b3450a180e9d243300db29db else 0x680b939c2cfd4435999f22e9d233d3afcea678616296cec9b59919d0ed37e339146e9e67016ac2ecdc08e9999afc96bbb34f05dc6667d05e36ccb82519198ecab3f330d28a5f65f9790cacbb14fc8d96dfcb8db2cba6dc36576b7906caac553c194d69369328a9419364f4baa66c9a8a4ddd92cfb07f3249c10c5647316f4ec8a57596590c9bacdb20912941)) else (if b < 45 then (if b < 44 then 0x6c4f461c8d859415c9b0280fce35f3be12d6bc4f6aced7450598dae00777a35aedf2f16b3b65c9ed6321c48dabdb01fbb56a431046ab24da84d52042119a9b7ed663525ef0086a29c018ed40f54361a796458e34e1bb66769a164888d2feb0dbda5755336b49da8d58691954eecd1eec24b5a355f69bb459d45406891de570d0e04cf71a13a351a3416861d5 else 0x70bba2d7ae12f530a1c1cebe5b3827dd083702bd01f6e00fea3bdbf90577eb7e0226316f9c85158def19508dbd54587b3798b83796f0de5a7eddd4baea9bb1b5d0cb751abf5c6e7fe4330dcb8f8821b8e48423370aeb9cc6df296376db9ed7b59b6b1603936c4a88dd6d664e51eda8696f51b4815a25367eb8dd26cda8ad2cd96f4a6d5b2533a56363903297) else (if b < 46 then 0x75532b35eea5bddbc5d422c9853a71bc31374be4f48ce9326c259d1d08aa73a2785ce67429f928ae809cd5b9cf7f45b8b9dd5e0c67395b440ae6e17b775cd2f4d8639937a73f73021e572e5ba99ad9cae24f4b3949ee01c726f27d6ce49513989c897fbb6b900c98e671dd348a6e371b4541c651fe1c38b81eeac714c09174e24fb5ad9c40ee563b86fd3901 else 0x7a12af37af3d7fa019e715418ebccf5a90279782b2d4f2a3405e9e4ac6d003c82589bd78de52592f17015bbde2474fd4bc35d01a17845764d4f03e9f2e1dfe4e3d6bbe996e1a77ad2ead4ef0e699e5dd85081f3b9db033777159a81aeddfb7db5db288afabb523abb5767ec5a84ecb25dcb1d8ce702cbb0707f2575e8892e2eb863ca15d67703efbabc3ae6c)))) else (if b < 55 then (if b < 51 then (if b < 49 then (if b < 48 then 0x7efb1b8c8fda63867dfaacc3a83f41b17917e5ba0c4afc67de359f8310c13bef25087a7dbd08aa4fb2aff43df5b811e03ea3450067d1f18ef0f9ef63ae5f34144213e547d07e7c81acae4f8b4dbfc1f0ccf0c6be060667c7be4e6010f77b822e9ee5a75f93db7c4e317b4891e16f6436f78debeb8c3d3d6a0d8007aad6387af50d6e4c5e9801d953d1cafc60 else 0x84127fc2107d21a88a0efe738b41cb176ad836cbee4b0686bde560c6864fa41787d3e782c7eca15053dc8f4e09d7b2bac1267b56082240d48d03f657512074988b440d4d769181811026902b0e918a04bf6298c083a0b3080deb9ce5016c627de0236d44d4032a5094803cf3473002944c95ffb14556bfe20207a7f9bd052afee73408dfd2d959b3f919c2f8) else (if b < 50 then 0x895bc890312617607e2416ee86446d6464588afe0b95110a0281621688c884417afc4c8804abacd0fb41166e1ebd92ffc3c268697875a421d90e5f7548a1c14c19c436d5a98686b05ce610d0c3cc16196f95094318df4c28607a0a7f0bbb3d07216ce7f70c2c4d8389855fbfe850a6bb5fba1430459a42712e60784b8b8cab091e461ee11963cfec21e01237 else 0x8edb32b3d1d5cf73d63a075064c72a96ca68e28a37cf1bf857d4a373eca9446d19cadd8d76c52351a94ba45e34780375c678dbda38cc56a34119324522631b3845946205c42b8c14a68a917d134e2e2ef23c50c5c84a34b8b64c28b51672038da2c354d554570de36d8ab63a621151598f96297dc2e8c51a088418a08baf1d13bad6a4e26c89d3b44c3776b4)) else (if b < 53 then (if b < 52 then 0x9489a2bf928b6f9fda50b5c4a449ffb7ad593d179d8527472c3ca4dd7080d49a3fef4a931a4499725d932f6e4afbd5504948acb609263c9ea9246c8041e4822dbf548ed99e6391adaa939230051bf2454ad389c892a1d1c90f7da0192194f9ba64274efadc8380507e9042ebe45202ba406e3fa2e3b2c7ddd33b28f8e9da011ec3665823cd32ced4784005ce else 0x9a67ef6bb347033dea68211ed3ccec42e1499a8d382d32f26e8326526d3704c8d21f1398eae695b317736eba62315826cc2e8fc0b982deb5b12ffd914125f3ee17d4bd0555089771b239d2e85a923e5c5003e9cb729e0f996b6a1a2f2d100cbd65965c010cb156f61e95fc4f7db2b9bc1762567de706cab891df79542d33b92a28fbfb25398cbbfca5bf50c1) else (if b < 54 then 0xa07e6a62d40999f4a6806c9f324ff4c61a09fb8062033f0d2a69e7d54a568cf91dd6779ef25cfe53d824161e7a3fb0534f2f6791c9e2dcb5333bf9afc4a773017b5cecda0a809d6a836e93a73cc7fe74259ff7ce6c77bdf9ca88099f38f04f282711f63d54e0bd40549be790e67376ee80426e1d4997cdaba1d559b274d65535eed1ed26b1e3fa6cd4bdf68b else 0xa6cc031e14d31cdb9299976efed31969d0ca5ffd50a94b99d165a9667e12e52b38cc5aa5343dcb54a02bb872933a2baa524de4391a4691057d486cdc91a900f4eb1d1e89f825a39eab38d46d86725e8ce747c05183c6bdea2d54e981454644c0689c42ff1511f82f12a20d0d1e343b6477d286a4f7c650bba6a8da1455e85742271a17283873e0c50580b2e6))) else (if b < 59 then (if b < 57 then (if b < 56 then 0xad4d386c55a30600aeb38cd3a4d6572b02fac7978a6b588973512b040010cd5edaac36aba6cb7bf56e4c5aeeacf823375584db402aad57b9a75542ace3aa9b4f9e5d51c8ca59aa05038af53a226c3aa674be13d4b4b48c2a935ab8cb5203d06c6a33911b8544d5fd2ba8673a07f50676e80aa000ad9753e66274ca79963fd94ecbec6de9cca4d6f537f9e2f3 else 0xb40ffdbf167b220d86ce88e3fd59b5bf097b334bb7a765fc12016cb1d74c55948568abb25a0328d6446a848ec7b30897d8db2b99ab17ffbf3b629358656c44dd0e1d86ea7ef3b0a740bf160e277a02c0eceef75802a1c3aafcf534bd5f32d21debd8e2866d796e0a10aef80ddc95d850707aba340aa6572bcd37eae223b3bb5bd9ba316b6de260b56c12d988) else (if b < 58 then 0xbb0b1c81175a4a0faeea6654345d307b518ba287563973e003752e6de7a515cbfaa3b9b9471d2cb721ddc372e35b5752dc4f634c1b866c1dd5705d89ad6dfdb37d9dbdf6d448b786f9f156e9e4adbadc5d726bdb6fd30c9b6a7ee6bb6ce0bd086d8e32c745b00a08cab5c9b17db6b247d8aed56b73685a91c5cb2b4ec4d775696a42cdad1f815a4da237b9e4 else 0xc24d3809d84244d283075cc2cf60ce2670dc16180805824d9cf9303b07d1c6058bad75c076f56a580793695f0008f6ea5fe3f49b1bf8dae5717ea6d0cc6fc643bb45f6f56152bea46b0e57cd48adf6f8c0d5fe5efb177cfbdbc2f8d97b0488bc6f521b600de8758318bcd503d6b7936dd46ef187cc4ade144565bbbef2e681776bfd702edf3f73cdda2020d6)) else (if b < 61 then (if b < 60 then 0xc9cd618939320ddec7254df9ace48b4b7d1c8d9c5a8d913a1b3872181379f6411cebf6c7e6f0be18f54810c71db6d9a2e398abaf6c6f4f7f8b8d7138e2f19f16e88e3201cc68c6043d99f8b90c21a316322eee62a867b96c515335ed89b33c133127824d662313b989c427015f787d7422c30ec17883e1ba8d726c339d411585fd4eaaf0b0df56d61442c576 else 0xd18c25aefa29a654a3443912a86867c2c1fd090d3d0ba0a47b033404eed2867eab126fcf96fb3f39eb16f8c33c6a747ce76e4055ece9e5dcc39cc063caf3888276b66f1f9530cda5eee3f9ad01125734a89790e6762b8e4ccae8d9d798e1a977b30ccd924e5fad7f88cbb81f2f596f51bafb2cf3e6e1657fc1336cac22328595099265f291e276f650531ce2) else (if b < 62 then 0xd98aa1173b293a678b64240657ec64291ead8879ffd3b08de7faf60193a016be2d2589d78520ff7ae895c3f35c10f5956b61e23d8d68352439ac860c323580b6752eae170854d58303b6daa864e20f540d99ea6a61d804fd48403219a888ea7db5013a935e9e2a37f0d385be479a68c99e6f4c1be1cce963e222fd2889b239a492ef84f482944b8e8e59d479 else 0x380c5d0d96ffc7fdd5dfb61ee13bee6ad3ef7cc2447fef76e6f36deab29c0dbcd14099778989c46eef1e5679dda18031fbabe9ab137474cf516e6d967d6dc9935f97b8aeda49f7057432c6dea26f68db92eac71b6a31be3f6c40e0496d6784cacda8e085cdb49a39d036831063a6ce5bc4a6))))))
def anchorCenter (k : ℕ) : ℕ := (centerBlock (k/32) >>> (35*(k % 32))) % 2^35
def center (i : ℕ) : ℤ :=
  let k := i/32
  let t := i % 32
  let n := max 1 (min 32 (64283-32*k))
  (((n-t)*anchorCenter k+t*anchorCenter (k+1))/n : ℕ)
def longRad (i : ℕ) : ℤ := (xAt i / 43133 : ℕ)+1
def shortRad (i : ℕ) : ℤ := (xAt i / 120406 : ℕ)+2
def midpoint (i : ℕ) : ℤ := (xAt i / 8 : ℕ)
def longBounds : Bounds := fun i _ =>
  ((center i-longRad i)*DD,(center i+longRad i)*DD)
def shortBounds : Bounds := fun i _ =>
  ((midpoint i-center i-shortRad i)*SD,(midpoint i-center i+shortRad i)*SD)
def lowWhole (i : ℕ) := midpoint i-longRad i-shortRad i
def highWhole (i : ℕ) := midpoint i+longRad i+shortRad i
theorem combinedLo (i : ℕ) (c : Fin 8) :
    (combine longBounds shortBounds i c).1 = lowWhole i*DEN := by
  dsimp only [combine,longBounds,shortBounds,lowWhole,DEN]
  ring
theorem combinedHi (i : ℕ) (c : Fin 8) :
    (combine longBounds shortBounds i c).2 = highWhole i*DEN+11*logHi i*86822723*PP*SD := by
  dsimp only [combine,longBounds,shortBounds,highWhole,DEN]
  ring

-- The inequality takes its node data as arguments, so unfolding it never exposes the
-- node tables to the kernel.
def quickLe (a b : ℤ) : Bool := decide (a ≤ b)

theorem quickLe_sound {a b : ℤ} (h : quickLe a b = true) : a ≤ b := of_decide_eq_true h

def gapOk (u v lw hw k : ℤ) : Bool :=
  quickLe (840*k*max ((v-8*lw)*PP) ((8*hw-u)*PP+88*k)) (8*u*PP*PP)

def quickPoint (i : ℕ) : Bool :=
  gapOk (xAt i) (xAt (i+1)) (lowWhole i) (highWhole (i+1)) (logHi (i+1))

theorem den_eq : DEN = 86822723*PP*PP*SD := by
  unfold DEN DD PP
  ring

theorem gapOk_sound {u v lw hw k : ℤ} (ok : gapOk u v lw hw k = true) :
    840*k*max ((v-8*lw)*PP) ((8*hw-u)*PP+88*k) ≤ 8*u*PP*PP := by
  exact quickLe_sound ok

theorem gapOk_of {u v lw hw k : ℤ} (h : 840*k*max ((v-8*lw)*PP) ((8*hw-u)*PP+88*k) ≤ 8*u*PP*PP) :
    gapOk u v lw hw k = true := by
  unfold gapOk
  exact decide_eq_true h

theorem gap_scale {u v k lw hw : ℤ} (ok : 840*k*max ((v-8*lw)*PP) ((8*hw-u)*PP+88*k) ≤ 8*u*PP*PP) :
    840*k*max (v*DEN-8*(lw*DEN)) (8*(hw*DEN+11*k*86822723*PP*SD)-u*DEN) ≤ 8*u*PP*DEN := by
  have s : (0:ℤ) < 86822723*PP*SD := by unfold PP SD; norm_num
  have e1 : v*DEN-8*(lw*DEN) = ((v-8*lw)*PP)*(86822723*PP*SD) := by rw [den_eq]; ring
  have e2 : 8*(hw*DEN+11*k*86822723*PP*SD)-u*DEN = ((8*hw-u)*PP+88*k)*(86822723*PP*SD) := by
    rw [den_eq]; ring
  have e3 : 8*u*PP*DEN = (8*u*PP*PP)*(86822723*PP*SD) := by rw [den_eq]; ring
  rw [e1,e2,e3,← max_mul_of_nonneg _ _ s.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ok s.le

theorem quick_sound (i : ℕ) (c : Fin 8) (ok : quickPoint i=true) :
    compare (combine longBounds shortBounds) i c=true := by
  have h := gap_scale (gapOk_sound ok)
  unfold compare
  rw [decide_eq_true_eq]
  rw [combinedLo,combinedHi]
  exact h

end ModSixteenGridBridge
end

noncomputable section
namespace ModSixteenGridBridge

-- A walk over consecutive nodes. Anchors advance by one micro-anchor step and the
-- stored centers shift by one block, so a node needs no table lookup of its own.
structure Geo where
  m : ℕ
  A : ℕ
  kc : ℕ
  c0 : ℕ
  c1 : ℕ

def geoNext (i : ℕ) (g : Geo) : Geo :=
  if g.m < j i / 256 then
    if g.kc < i/32 then Geo.mk (g.m+1) (ModThreeMicroAnchor.next g.A) (g.kc+1) g.c1 (anchorCenter (g.kc+2))
    else Geo.mk (g.m+1) (ModThreeMicroAnchor.next g.A) g.kc g.c0 g.c1
  else
    if g.kc < i/32 then Geo.mk g.m g.A (g.kc+1) g.c1 (anchorCenter (g.kc+2))
    else Geo.mk g.m g.A g.kc g.c0 g.c1

def geoOk (i : ℕ) (g : Geo) : Bool := (g.m == j i / 256) && (g.kc == i/32)

def xOf (A r : ℕ) : ℕ := (A/2^49*(2*524288^2+2*524288*r+r^2)/2^70)*1048577/1048576

def cOf (i c0 c1 : ℕ) : ℕ :=
  let t := i % 32
  let n := max 1 (min 32 (64283-32*(i/32)))
  ((n-t)*c0+t*c1)/n

def geoInit (i : ℕ) : Geo :=
  Geo.mk (j i / 256) (ModThreeAnchorCheckpoints.anchor (j i / 256)) (i/32)
    (anchorCenter (i/32)) (anchorCenter (i/32+1))

def GeoInv (g : Geo) : Prop :=
  g.A = ModThreeMicroAnchor.bound g.m ∧ g.c0 = anchorCenter g.kc ∧ g.c1 = anchorCenter (g.kc+1)

theorem geoInit_inv {i : ℕ} (h : i ≤ 64283) : GeoInv (geoInit i) :=
  ⟨ModThreeAnchorLookupSound.anchor_eq _ (by unfold j; omega), rfl, rfl⟩

theorem geoNext_inv {g : Geo} (h : GeoInv g) (i : ℕ) : GeoInv (geoNext i g) := by
  obtain ⟨hA,h0,h1⟩ := h
  have hn : ModThreeMicroAnchor.next g.A = ModThreeMicroAnchor.bound (g.m+1) := by
    rw [hA]
    rfl
  unfold geoNext
  split
  · split
    · exact ⟨hn,h1,rfl⟩
    · exact ⟨hn,h0,h1⟩
  · split
    · exact ⟨hA,h1,rfl⟩
    · exact ⟨hA,h0,h1⟩

theorem geoX_eq {g : Geo} (h : GeoInv g) {i : ℕ} (ok : geoOk i g = true) (hi : i ≤ 64283) :
    xOf g.A (j i % 256) = xAt i := by
  simp only [geoOk,Bool.and_eq_true,beq_iff_eq] at ok
  rw [h.1,ok.1,← ModThreeAnchorLookupSound.anchor_eq _ (by unfold j; omega)]
  rfl

theorem geoC_eq {g : Geo} (h : GeoInv g) {i : ℕ} (ok : geoOk i g = true) :
    (cOf i g.c0 g.c1 : ℤ) = center i := by
  simp only [geoOk,Bool.and_eq_true,beq_iff_eq] at ok
  rw [h.2.1,h.2.2,ok.2]
  rfl

structure Walk (σ : Type) where
  g : Geo
  e : σ
  ok : Bool

def wstep {σ : Type} (f : ℕ → Geo → σ → σ × Bool) (i : ℕ) (s : Walk σ) : Walk σ :=
  if 64284 ≤ i then Walk.mk s.g s.e s.ok else
    let g := geoNext i s.g
    let p := f i g s.e
    Walk.mk g p.1 (s.ok && geoOk i g && p.2)

def wrun {σ : Type} (f : ℕ → Geo → σ → σ × Bool) : ℕ → ℕ → Walk σ → Walk σ
  | 0,i,s => wstep f i s
  | h+1,i,s =>
    let u := wrun f h i s
    if u.ok then wrun f h (i+2^h) u else u

theorem wrun_sound {σ : Type} (f : ℕ → Geo → σ → σ × Bool) (I : σ → Prop) (Good : ℕ → Prop)
    (hf : ∀ i g e, GeoInv g → geoOk i g = true → i ≤ 64283 → I e → (f i g e).2 = true →
      I (f i g e).1 ∧ Good i) :
    ∀ (h i : ℕ) (s : Walk σ), GeoInv s.g → I s.e → (wrun f h i s).ok = true →
      GeoInv (wrun f h i s).g ∧ I (wrun f h i s).e ∧
        ∀ p, i ≤ p → p < i+2^h → p ≤ 64283 → Good p := by
  intro h
  induction h with
  | zero =>
    intro i s hg he ok
    change (wstep f i s).ok = true at ok
    change GeoInv (wstep f i s).g ∧ I (wstep f i s).e ∧ _
    unfold wstep at ok ⊢
    by_cases big : 64284 ≤ i
    · simp only [big,↓reduceIte] at ok ⊢
      exact ⟨hg,he,fun p lo hi cap => by omega⟩
    · simp only [big,↓reduceIte,Bool.and_eq_true] at ok ⊢
      obtain ⟨⟨_,gok⟩,pok⟩ := ok
      have hg' := geoNext_inv hg i
      obtain ⟨he',good⟩ := hf i _ _ hg' gok (by omega) he pok
      refine ⟨hg',he',fun p lo hi cap => ?_⟩
      have : p = i := by simp only [pow_zero] at hi; omega
      subst this
      exact good
  | succ h ih =>
    intro i s hg he ok
    change (let u := wrun f h i s; if u.ok then wrun f h (i+2^h) u else u).ok = true at ok
    change GeoInv (let u := wrun f h i s; if u.ok then wrun f h (i+2^h) u else u).g ∧
      I (let u := wrun f h i s; if u.ok then wrun f h (i+2^h) u else u).e ∧ _
    dsimp only at ok ⊢
    by_cases hu : (wrun f h i s).ok = true
    · simp only [hu,↓reduceIte] at ok ⊢
      obtain ⟨g1,e1,good1⟩ := ih i s hg he hu
      obtain ⟨g2,e2,good2⟩ := ih (i+2^h) _ g1 e1 ok
      refine ⟨g2,e2,fun p lo hi cap => ?_⟩
      by_cases lt : p < i+2^h
      · exact good1 p lo lt cap
      · exact good2 p (by omega) (by rw [pow_succ] at hi; omega) cap
    · simp only [hu,Bool.false_eq_true,↓reduceIte] at ok

theorem walk_all {σ : Type} (f : ℕ → Geo → σ → σ × Bool) (I : σ → Prop) (Good : ℕ → Prop)
    (hf : ∀ i g e, GeoInv g → geoOk i g = true → i ≤ 64283 → I e → (f i g e).2 = true →
      I (f i g e).1 ∧ Good i)
    (init : ℕ → σ) (hinit : ∀ T < 63, I (init (1024*T)))
    (tiles : ∀ T < 63, (wrun f 10 (1024*T) (Walk.mk (geoInit (1024*T)) (init (1024*T)) true)).ok = true)
    (i : ℕ) (hi : i ≤ 64283) : Good i := by
  have hT : i/1024 < 63 := by omega
  have r := wrun_sound f I Good hf 10 (1024*(i/1024)) _ (geoInit_inv (by omega))
    (hinit _ hT) (tiles _ hT)
  exact r.2.2 i (by omega) (by change i < 1024*(i/1024)+1024; omega) hi

def logN (i : ℕ) : ℕ := (512*j i+257)*2^28

theorem logHi_nat (i : ℕ) : logHi i = (logN i : ℤ) := by
  unfold logHi logN
  push_cast
  ring

def fastQuickP (P u v k : ℕ) : Bool :=
  let lw := u/8-(u/43133+1)-(u/120406+2)
  let hw := v/8+(v/43133+1)+(v/120406+2)
  Nat.ble (840*k*((v-8*lw)*P)) (8*u*(P*P)) && Nat.ble (840*k*((8*hw-u)*P+88*k)) (8*u*(P*P))

def fastQuick (u v k : ℕ) : Bool := fastQuickP (2^56) u v k

theorem fastQuickP_sound {P u v k : ℕ} (mono : u ≤ v) (big : 7000000000 ≤ u)
    (ok : fastQuickP P u v k = true) :
    840*(k:ℤ)*max (((v:ℤ)-8*((u/8-(u/43133+1)-(u/120406+2) : ℕ) : ℤ))*(P:ℤ))
      ((8*((v/8+(v/43133+1)+(v/120406+2) : ℕ) : ℤ)-(u:ℤ))*(P:ℤ)+88*(k:ℤ)) ≤
      8*(u:ℤ)*(P:ℤ)*(P:ℤ) := by
  simp only [fastQuickP,Bool.and_eq_true,Nat.ble_eq] at ok
  have f2 : 8*(u/8-(u/43133+1)-(u/120406+2)) ≤ v := by omega
  have f3 : u ≤ 8*(v/8+(v/43133+1)+(v/120406+2)) := by omega
  generalize u/8-(u/43133+1)-(u/120406+2) = lw at ok f2 ⊢
  generalize v/8+(v/43133+1)+(v/120406+2) = hw at ok f3 ⊢
  obtain ⟨o1,o2⟩ := ok
  have z1 : ((840*k*((v-8*lw)*P) : ℕ) : ℤ) ≤ ((8*u*(P*P) : ℕ) : ℤ) := by exact_mod_cast o1
  have z2 : ((840*k*((8*hw-u)*P+88*k) : ℕ) : ℤ) ≤ ((8*u*(P*P) : ℕ) : ℤ) := by exact_mod_cast o2
  push_cast [Nat.cast_sub f2,Nat.cast_sub f3] at z1 z2
  rw [mul_max_of_nonneg _ _ (by positivity),max_le_iff]
  constructor
  · linarith
  · linarith

theorem fastQuick_sound {p : ℕ} (hp : p < 64283)
    (ok : fastQuick (xAt p) (xAt (p+1)) (logN (p+1)) = true) : quickPoint p = true := by
  have dom := domain p (by omega)
  have mono := (geometry p hp).1
  have main := fastQuickP_sound mono dom.1 ok
  have f1 : xAt p/43133+1+(xAt p/120406+2) ≤ xAt p/8 := by omega
  have e1 : lowWhole p = ((xAt p/8-(xAt p/43133+1)-(xAt p/120406+2) : ℕ) : ℤ) := by
    unfold lowWhole midpoint longRad shortRad
    push_cast [Nat.cast_sub (show xAt p/120406+2 ≤ xAt p/8-(xAt p/43133+1) by omega),
      Nat.cast_sub (show xAt p/43133+1 ≤ xAt p/8 by omega)]
    ring
  have e2 : highWhole (p+1) = ((xAt (p+1)/8+(xAt (p+1)/43133+1)+(xAt (p+1)/120406+2) : ℕ) : ℤ) := by
    unfold highWhole midpoint longRad shortRad
    push_cast
    ring
  have pp : PP = ((2^56 : ℕ) : ℤ) := by norm_num [PP]
  apply gapOk_of
  rw [logHi_nat,e1,e2,pp]
  exact main

-- Kernel-facing copies with explicit Nat operations; each equals its counterpart by rfl.
def jmodR (i : ℕ) : ℕ := Nat.mod (Nat.add 11955180 (Nat.mul 32 i)) 256
theorem jmodR_eq : jmodR = fun i => j i % 256 := rfl

def xOfR (A r : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.div (Nat.mul (Nat.div A 562949953421312)
    (Nat.add (Nat.add 549755813888 (Nat.mul 1048576 r)) (Nat.pow r 2))) 1180591620717411303424)
    1048577) 1048576
theorem xOfR_eq : xOfR = xOf := rfl

def logNR (i : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 512 (Nat.add 11955180 (Nat.mul 32 i))) 257) 268435456
theorem logNR_eq : logNR = logN := rfl

def fastQuickR (u v k : ℕ) : Bool :=
  let lw := Nat.sub (Nat.sub (Nat.div u 8) (Nat.add (Nat.div u 43133) 1)) (Nat.add (Nat.div u 120406) 2)
  let hw := Nat.add (Nat.add (Nat.div v 8) (Nat.add (Nat.div v 43133) 1)) (Nat.add (Nat.div v 120406) 2)
  let rhs := Nat.mul (Nat.mul 8 u) 5192296858534827628530496329220096
  Nat.ble (Nat.mul (Nat.mul 840 k) (Nat.mul (Nat.sub v (Nat.mul 8 lw)) 72057594037927936)) rhs &&
    Nat.ble (Nat.mul (Nat.mul 840 k)
      (Nat.add (Nat.mul (Nat.sub (Nat.mul 8 hw) u) 72057594037927936) (Nat.mul 88 k))) rhs
theorem fastQuickR_eq : fastQuickR = fastQuick := rfl

def quickF (i : ℕ) (g : Geo) (e : ℕ × ℕ) : (ℕ × ℕ) × Bool :=
  let x := xOfR g.A (jmodR i)
  ((i,x), if i = 0 then true else (e.1+1 == i) && fastQuickR e.2 x (logNR i))

def quickInit (i : ℕ) : ℕ × ℕ := (i-1,xAt (i-1))

def quickTile (T : ℕ) : Bool :=
  (wrun quickF 10 (1024*T) (Walk.mk (geoInit (1024*T)) (quickInit (1024*T)) true)).ok

theorem quickF_sound (i : ℕ) (g : Geo) (e : ℕ × ℕ) (hg : GeoInv g) (go : geoOk i g = true)
    (hi : i ≤ 64283) (he : e.1 ≤ 64283 ∧ e.2 = xAt e.1) (ok : (quickF i g e).2 = true) :
    ((quickF i g e).1.1 ≤ 64283 ∧ (quickF i g e).1.2 = xAt (quickF i g e).1.1) ∧
      ∀ p, p+1 = i → quickPoint p = true := by
  have hx := geoX_eq hg go hi
  simp only [quickF,jmodR_eq,xOfR_eq,fastQuickR_eq,logNR_eq] at ok ⊢
  refine ⟨⟨hi,hx⟩,fun p hp => ?_⟩
  have nz : i ≠ 0 := by omega
  simp only [nz,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨o1,o2⟩ := ok
  have ep : e.1 = p := by omega
  rw [he.2,ep,hx,← hp] at o2
  exact fastQuick_sound (by omega) o2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q0 : PLift (quickTile 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q1 : PLift (quickTile 1=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q2 : PLift (quickTile 2=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q3 : PLift (quickTile 3=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q4 : PLift (quickTile 4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q5 : PLift (quickTile 5=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q6 : PLift (quickTile 6=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q7 : PLift (quickTile 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q8 : PLift (quickTile 8=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q9 : PLift (quickTile 9=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q10 : PLift (quickTile 10=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q11 : PLift (quickTile 11=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q12 : PLift (quickTile 12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q13 : PLift (quickTile 13=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q14 : PLift (quickTile 14=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q15 : PLift (quickTile 15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q16 : PLift (quickTile 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q17 : PLift (quickTile 17=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q18 : PLift (quickTile 18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q19 : PLift (quickTile 19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q20 : PLift (quickTile 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q21 : PLift (quickTile 21=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q22 : PLift (quickTile 22=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q23 : PLift (quickTile 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q24 : PLift (quickTile 24=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q25 : PLift (quickTile 25=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q26 : PLift (quickTile 26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q27 : PLift (quickTile 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q28 : PLift (quickTile 28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q29 : PLift (quickTile 29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q30 : PLift (quickTile 30=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q31 : PLift (quickTile 31=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q32 : PLift (quickTile 32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q33 : PLift (quickTile 33=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q34 : PLift (quickTile 34=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q35 : PLift (quickTile 35=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q36 : PLift (quickTile 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q37 : PLift (quickTile 37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q38 : PLift (quickTile 38=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q39 : PLift (quickTile 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q40 : PLift (quickTile 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q41 : PLift (quickTile 41=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q42 : PLift (quickTile 42=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q43 : PLift (quickTile 43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q44 : PLift (quickTile 44=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q45 : PLift (quickTile 45=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q46 : PLift (quickTile 46=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q47 : PLift (quickTile 47=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q48 : PLift (quickTile 48=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q49 : PLift (quickTile 49=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q50 : PLift (quickTile 50=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q51 : PLift (quickTile 51=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q52 : PLift (quickTile 52=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q53 : PLift (quickTile 53=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q54 : PLift (quickTile 54=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q55 : PLift (quickTile 55=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q56 : PLift (quickTile 56=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q57 : PLift (quickTile 57=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q58 : PLift (quickTile 58=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q59 : PLift (quickTile 59=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q60 : PLift (quickTile 60=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q61 : PLift (quickTile 61=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def q62 : PLift (quickTile 62=true) := ⟨by decide +kernel⟩
theorem quick_checked (b : ℕ) (hb : b < 63) : quickTile b = true := by
  interval_cases b
  exacts [q0.down,q1.down,q2.down,q3.down,q4.down,q5.down,q6.down,q7.down,q8.down,q9.down,q10.down,q11.down,q12.down,q13.down,q14.down,q15.down,q16.down,q17.down,q18.down,q19.down,q20.down,q21.down,q22.down,q23.down,q24.down,q25.down,q26.down,q27.down,q28.down,q29.down,q30.down,q31.down,q32.down,q33.down,q34.down,q35.down,q36.down,q37.down,q38.down,q39.down,q40.down,q41.down,q42.down,q43.down,q44.down,q45.down,q46.down,q47.down,q48.down,q49.down,q50.down,q51.down,q52.down,q53.down,q54.down,q55.down,q56.down,q57.down,q58.down,q59.down,q60.down,q61.down,q62.down]

theorem quick_all {p : ℕ} (hp : p < 64283) : quickPoint p = true :=
  walk_all quickF (fun e => e.1 ≤ 64283 ∧ e.2 = xAt e.1) (fun i => ∀ p, p+1 = i → quickPoint p = true)
    quickF_sound quickInit (fun _ _ => ⟨by unfold quickInit; omega,rfl⟩) quick_checked (p+1) (by omega) p rfl

theorem compact_point {i : ℕ} (h : i < 64283) (c : Fin 8) :
    compare (combine longBounds shortBounds) i c=true :=
  quick_sound i c (quick_all h)

def NodeBoundsInput : Prop := ∀ i, i≤64283 → ∀ c : Fin 8,
  (((combine longBounds shortBounds i c).1:ℤ):ℝ) ≤ (DEN:ℝ)*psi (residue c) (xAt i) ∧
  (DEN:ℝ)*psi (residue c) (xAt i) ≤ (((combine longBounds shortBounds i c).2:ℤ):ℝ)

theorem compact_middle (nodes : NodeBoundsInput) (c : Fin 8) {x : ℕ}
    (lo : 8000000000 ≤ x) (hi : x ≤ 404600000000) :
    |psi (residue c) x - (x:ℝ)/8| ≤ (x:ℝ)/(840*Real.log x) := by
  obtain ⟨i,h,ux,xv⟩ := covered x lo hi
  exact compare_sound c h (nodes i (by omega) c).1 (nodes _ h c).2 (compact_point h c) ux xv
end ModSixteenGridBridge
end

noncomputable section
namespace ModSixteenGridBridge
open Finset
theorem encloses {old new : Bounds} (ok : ∀ i, i≤64283 → ∀ c,
    (new i c).1 ≤ (old i c).1 ∧ (old i c).2 ≤ (new i c).2)
    (i : ℕ) (hi : i≤64283) (c : Fin 8) {v : ℝ}
    (h : ((old i c).1:ℝ) ≤ v ∧ v ≤ ((old i c).2:ℝ)) :
    ((new i c).1:ℝ) ≤ v ∧ v ≤ ((new i c).2:ℝ) := by
  obtain ⟨l,u⟩ := ok i hi c
  exact ⟨(Int.cast_le.mpr l).trans h.1,h.2.trans (Int.cast_le.mpr u)⟩

theorem finite_mod16 (hl : LongInput longBounds) (hs : ShortInput shortBounds)
    (a x : ℕ) (ha : a < 16) (hc : a.Coprime 16) (lo : 8000000000 ≤ x) (hi : x ≤ 404600000000) :
    |psi a x - (x:ℝ)/8| ≤ (x:ℝ)/(840*Real.log x) := by
  have ex : ∃ c : Fin 8, residue c = a := by
    interval_cases a <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩ | exfalso; revert hc; decide
  obtain ⟨c,rfl⟩ := ex
  exact compact_middle (combined_bounds hl hs) c lo hi

theorem node_le_last {i : ℕ} (h : i≤64283) : xAt i ≤ xAt 64283 := by
  have step (n : ℕ) (hn : i≤n) : n≤64283 → xAt i ≤ xAt n := by
    induction hn with
    | refl => exact fun _ => le_rfl
    | step hn ih =>
      intro cap
      exact (ih (by omega)).trans (geometry _ (by omega)).1
  exact step _ h le_rfl

end ModSixteenGridBridge
end

noncomputable section
namespace ModSixteenGridMerge
open Finset ModThreePackedRank ModThreeLogPackedPrefix ModThreeLogWordMoments
open ModSixteenGridMoments

def pack (n : ℕ) (f : ℕ → ℕ) := word (2^96) n f
def biasWord (n : ℕ) := (1 <<< 94)*ModSixteenGridMoments.ones n

theorem bias_eq (n : ℕ) : biasWord n=pack n (fun _ => 2^94) := by
  have h := ModThreeSampleWords.unit_eq n
  change ModSixteenGridMoments.ones n=word (2^96) n (fun _ => 1) at h
  rw [biasWord,h,Nat.one_shiftLeft]
  simp only [pack,word,Finset.mul_sum,one_mul]

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f+pack n g=pack n (fun i => f i+g i) := by
  simp [pack,word,add_mul,Finset.sum_add_distrib]

theorem lane_signed (n i : ℕ) (hi : i<n) (a b c d e f g : ℕ → ℕ)
    (bound : ∀ t<n, a t<2^91 ∧ b t<2^91 ∧ c t<2^91 ∧ d t<2^91 ∧ e t<2^91 ∧ f t<2^91 ∧ g t<2^91) :
    let w := biasWord n+pack n a+pack n c+pack n e+pack n g-(pack n b+pack n d+pack n f)
    (lane 96 i w:ℤ)-2^94 =
      (a i:ℤ)+c i+e i+g i-b i-d i-f i := by
  let pos := fun t => 2^94+a t+c t+e t+g t
  let neg := fun t => b t+d t+f t
  let diff := fun t => pos t-neg t
  have safe (t : ℕ) (ht : t<n) : neg t ≤ pos t ∧ diff t < 2^96 := by
    obtain ⟨_,hb,_,hd,_,hf,_⟩ := bound t ht
    have more := bound t ht
    dsimp only [neg,pos,diff]
    omega
  have wordEq : pack n pos-pack n neg=pack n diff := by
    apply Nat.sub_eq_of_eq_add
    rw [pack_add]
    unfold pack word
    apply sum_congr rfl
    intro t ht
    exact congrArg (· * (2^96)^t) (Nat.sub_add_cancel (safe t (mem_range.mp ht)).1).symm
  have raw : biasWord n+pack n a+pack n c+pack n e+pack n g-(pack n b+pack n d+pack n f) =
      pack n diff := by
    rw [bias_eq]
    simp only [pack_add]
    exact wordEq
  dsimp only
  rw [raw,pack,lane_word _ _ _ (fun t ht => (safe t ht).2) hi]
  change ((pos i-neg i:ℕ):ℤ)-2^94=_
  rw [Int.ofNat_sub (safe i hi).1]
  simp only [pos,neg,Int.natCast_add,Int.natCast_pow]
  omega

theorem bounded_at (F : ℕ→ℕ) (k n top : ℕ) (h : n≤top) (fit : upperScore F k top<2^91) :
    lowerScore F k n<2^91 ∧ upperScore F k n<2^91 := by
  have grow (G : ℕ→ℕ) {i j : ℕ} (h : i≤j) : total G i ≤ total G j :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; exact Nat.zero_le _)
  have cnt := grow F h
  have wt := grow (fun i => i*F i) h
  have trunc := grow (fun i => i*F i) ((Nat.sub_le n k).trans h)
  change moment F n ≤ moment F top at wt
  change moment F (n-k) ≤ moment F top at trunc
  dsimp only [lowerScore,upperScore] at fit ⊢
  constructor
  · apply lt_of_le_of_lt _ fit
    apply Nat.mul_le_mul_right
    apply (Nat.sub_le ..).trans
    exact Nat.mul_le_mul_left 4096 (trunc.trans (Nat.le_add_right ..))
  · apply lt_of_le_of_lt _ fit
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 (Nat.add_le_add wt (Nat.mul_le_mul_left k cnt)))
end ModSixteenGridMerge
end

noncomputable section
namespace ModFourteenFiniteBridge
open Finset ModSevenGridBridge ModThreeLogShort ModThreeLogSplit
open ModThreeLogMass (shortMass largeMass)

def psi14 (a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1) with n % 14 = a % 14, ArithmeticFunction.vonMangoldt n

theorem psi14_mono (a : ℕ) : Monotone (psi14 a) := by
  intro y z yz
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono (by omega)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem adjacent14 {a u x v : ℕ} {lo hi L : ℝ} (ux : u ≤ x) (xv : x ≤ v) (one : 1 < u)
    (logCap : Real.log v ≤ L) (low : lo ≤ psi14 a u) (high : psi14 a v ≤ hi)
    (left : (v:ℝ)/6-lo ≤ (u:ℝ)/(840*L)) (right : hi-(u:ℝ)/6 ≤ (u:ℝ)/(840*L)) :
    |psi14 a x - (x:ℝ)/6| ≤ (x:ℝ)/(840*Real.log x) := by
  have ux' : (u:ℝ) ≤ x := by exact_mod_cast ux
  have xv' : (x:ℝ) ≤ v := by exact_mod_cast xv
  have xp : (1:ℝ) < x := by exact_mod_cast one.trans_le ux
  have lp := Real.log_pos xp
  have xl := (Real.log_le_log (by linarith : (0:ℝ)<x) xv').trans logCap
  have bud : (u:ℝ)/(840*L) ≤ (x:ℝ)/(840*Real.log x) := by gcongr
  exact abs_le.mpr ⟨by linarith only [left.trans bud, low.trans (psi14_mono a ux), xv'],
    by linarith only [right.trans bud, (psi14_mono a xv).trans high, ux']⟩


def ModFourteenTailInput : Prop := ∀ a n : ℕ, a.Coprime 14 → 422000000000 ≤ n →
  |psi14 a n - (n:ℝ)/6| ≤ (n:ℝ)/(840*Real.log n)

theorem mass_bounds (b a x : ℕ) (odd : a % 2 = 1) (same : b % 7 = a % 7)
    (h1 : 1 ≤ x) (hx : x ≤ 700000000000) :
    let s := prefixMass (shortMass 16000000) b x + prefixMass (largeMass 16000000) b x
    s ≤ psi14 a x ∧ psi14 a x ≤ s+11*Real.log x := by
  let F := (range (x+1)).filter (fun n => n % 7 = b % 7)
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel 16000000 (by decide)
  have rough (n : ℕ) (hn : n ∈ F) :
      shortMass 16000000 n + largeMass 16000000 n =
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
    have nx := mem_range.mp (mem_filter.mp hn).1
    have eq := hs n (by omega)
    rw [short_expansion _ (by decide) V hV n (by omega)] at eq
    exact eq.symm
  have sub : (range (x+1)).filter (fun n => n % 14 = a % 14) ⊆ F := by
    intro n hn
    obtain ⟨hr,hm⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hr, by omega⟩
  constructor
  · change (∑ n ∈ F, _) + (∑ n ∈ F, _) ≤ _
    rw [←sum_add_distrib]
    have eq : psi14 a x = ∑ n ∈ F, if n % 14 = a % 14 then ArithmeticFunction.vonMangoldt n else 0 := by
      rw [←sum_filter]
      unfold psi14
      congr 1
      ext n
      simp only [F,mem_filter]
      constructor <;> intro h
      · exact ⟨⟨h.1, by omega⟩,h.2⟩
      · exact ⟨h.1.1,h.2⟩
    rw [eq]
    apply sum_le_sum
    intro n hn
    rw [rough n hn]
    split
    · rename_i hc
      have h2 : n.Coprime 2 := hc.of_dvd_right (by decide : 2 ∣ wheel)
      obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp h2
      have hb := (mem_filter.mp hn).2
      simp only [show n % 14 = a % 14 by omega, ite_true, le_refl]
    · split <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  · exact (sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
      (ModSevenGridBridge.mass_bounds b x h1 hx).2

theorem combined14 {l s : Bounds} (hl : LongInput l) (hs : ShortInput s)
    (i : ℕ) (h : i≤64972) (c : Fin 6) (a14 : ℕ) (odd : a14 % 2 = 1) (same : residue c % 7 = a14 % 7) :
    ((combine l s i c).1:ℝ) ≤ (DEN:ℝ)*psi14 a14 (xAt i) ∧
    (DEN:ℝ)*psi14 a14 (xAt i) ≤ ((combine l s i c).2:ℝ) := by
  have e := domain i h
  have z := mass_bounds (residue c) a14 (xAt i) odd same (by omega) e.2
  have a := hl i h c
  have b := hs i h c
  have g := (logs i h).2
  dsimp only at a b z
  simp only [combine, DEN, logBound, DD, SD, PP, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow] at a b g ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,z.1,z.2,g]

theorem compare14 {w : Bounds} {i : ℕ} (c : Fin 6) (a : ℕ) (hi : i<64972)
    (left : ((w i c).1:ℝ) ≤ (DEN:ℝ)*psi14 a (xAt i))
    (right : (DEN:ℝ)*psi14 a (xAt (i+1)) ≤ ((w (i+1) c).2:ℝ))
    (ok : compare w i c = true) {x : ℕ} (ux : xAt i ≤ x) (xv : x ≤ xAt (i+1)) :
    |psi14 a x - (x:ℝ)/6| ≤ (x:ℝ)/(840*Real.log x) := by
  let u := xAt i
  let v := xAt (i+1)
  let K := logHi (i+1)
  let A := (w i c).1
  let B := (w (i+1) c).2
  have eq : 840*K*max ((v:ℤ)*DEN-6*A) (6*B-(u:ℤ)*DEN) ≤ 6*(u:ℤ)*PP*DEN :=
    of_decide_eq_true ok
  have kp : 0 < K := by dsimp [K,logHi]; positivity
  have cap (g : ℤ) (hg : g ≤ max ((v:ℤ)*DEN-6*A) (6*B-(u:ℤ)*DEN)) :
      840*K*g ≤ 6*(u:ℤ)*PP*DEN := (mul_le_mul_of_nonneg_left hg (by positivity)).trans eq
  have a := cap _ (le_max_left ..)
  have b := cap _ (le_max_right ..)
  have lo : (840:ℝ)*K*((v:ℝ)*DEN-6*A) ≤ 6*(u:ℝ)*PP*DEN := by exact_mod_cast a
  have up : (840:ℝ)*K*(6*B-(u:ℝ)*DEN) ≤ 6*(u:ℝ)*PP*DEN := by exact_mod_cast b
  have hu := (domain i (by omega)).1
  have pos : (0:ℝ)<K := by exact_mod_cast kp
  have lg := (logs (i+1) hi).2
  apply adjacent14 ux xv (by omega) lg (lo:= (A:ℝ)/DEN) (hi:= (B:ℝ)/DEN)
  · apply (div_le_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using left
  · apply (le_div_iff₀ (by norm_num [DEN,SD,DD])).2
    simpa only [mul_comm] using right
  all_goals
    change _ ≤ (u:ℝ)/(840*((K:ℝ)/(PP:ℝ)))
    apply (le_div_iff₀ (by dsimp only [PP]; positivity)).2
    norm_num [DEN,PP,DD,SD] at lo up ⊢
    linarith only [lo,up]


theorem finite_to_last (a x : ℕ) (ha : a < 14) (hc : a.Coprime 14)
    (lo : 8000000000 ≤ x) (hi : x ≤ 422000929440) :
    |psi14 a x - (x:ℝ)/6| ≤ (x:ℝ)/(840*Real.log x) := by
  have odd : a % 2 = 1 := by
    obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 14))
    omega
  have ex : ∃ c : Fin 6, residue c % 7 = a % 7 := by
    interval_cases a <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exfalso; revert hc; decide
  obtain ⟨c,hc7⟩ := ex
  have short7 := ModSevenFastShort.short_input ModSevenFinalAssembly.short
  have node (i : ℕ) (h : i ≤ 64972) := combined14 ModSevenFastLong.long_input short7 i h c a odd hc7
  have hw : ∃ i, x ≤ xAt i := ⟨64972, by rwa [kLast.down]⟩
  let n := Nat.find hw
  have hv : x ≤ xAt n := Nat.find_spec hw
  have cap : n ≤ 64972 := Nat.find_min' hw (by rwa [kLast.down])
  have hn : n ≠ 0 := by
    intro h
    rw [h,kFirst.down] at hv
    omega
  let i := n-1
  have h : i < 64972 := by dsimp [i]; omega
  have ux := Nat.le_of_lt (Nat.lt_of_not_ge (Nat.find_min hw (show i < n by dsimp [i]; omega)))
  have xv : x ≤ xAt (i+1) := by rwa [show i+1=n by dsimp [i]; omega]
  exact compare14 c a h (node i (by omega)).1 (node _ h).2 (compact_point h c) ux xv

theorem finite_mod14 (a x : ℕ) (ha : a < 14) (hc : a.Coprime 14)
    (lo : 8000000000 ≤ x) (hi : x ≤ 422000000000) :
    |psi14 a x - (x:ℝ)/6| ≤ (x:ℝ)/(840*Real.log x) :=
  finite_to_last a x ha hc lo (by omega)

end ModFourteenFiniteBridge
end

namespace ModSixteenGridBridge
open Finset

theorem target_1bf54398_of_inputs (tail16 : TailInput) (tail14 : ModFourteenFiniteBridge.ModFourteenTailInput)
    (hl : LongInput longBounds) (hs : ShortInput shortBounds) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x1 ≤ (16 : ℕ) → (12 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x15 ∈ Finset.range (x3 + (1 : ℕ)) with x15 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x15 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro q a x _ _ _ he h10 h20 h16 h12 ha hc hx
  obtain ⟨k,hk⟩ := he
  rcases (show q = 16 ∨ q = 14 by omega) with rfl | rfl
  · rw [show Nat.totient 16=8 by decide, Nat.cast_ofNat]
    by_cases far : 404600000000 ≤ x
    · exact tail16 a x hc far
    · exact finite_mod16 hl hs a x ha hc hx (by omega)
  · rw [show Nat.totient 14=6 by decide, Nat.cast_ofNat]
    by_cases far : 422000000000 ≤ x
    · exact tail14 a x hc far
    · exact ModFourteenFiniteBridge.finite_mod14 a x ha hc hx (by omega)
end ModSixteenGridBridge

noncomputable section
namespace ModSixteenGridShortAdapter
open ModSixteenGridBridge ModThreePackedRank

abbrev Words := Fin 8 → ℕ → ℕ × ℕ

noncomputable def raw (words : Words) : Bounds := fun i c =>
  let w := words c (i/1024)
  ((lane 96 (i % 1024) w.1 : ℤ)-2^94, (lane 96 (i % 1024) w.2 : ℤ)-2^94)

noncomputable def join (s a b : ℕ) :=
  (a % 2^(96*s)) ||| (b <<< (96*s))

theorem lane_join (s a b j : ℕ) :
    lane 96 j (join s a b) = if j<s then lane 96 j a else lane 96 (j-s) b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : j<s <;> simp only [h,ite_true,ite_false,lane,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,join,Nat.testBit_or,Nat.testBit_shiftLeft]
  all_goals by_cases hk : k<96 <;> simp only [hk,decide_true,decide_false,Bool.false_and,Bool.true_and]
  · simp [show 96*j+k<96*s by omega,show ¬96*s≤96*j+k by omega]
  · simp [show ¬96*j+k<96*s by omega,show 96*s≤96*j+k by omega,
      show 96*j+k-96*s=96*(j-s)+k by omega]

noncomputable def pairJoin (s : ℕ) (a b : ℕ × ℕ) :=
  (join s a.1 b.1, join s a.2 b.2)

noncomputable def tree (u : ℕ) (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,b => f b
  | h+1,b => pairJoin (u*2^h) (tree u f h b) (tree u f h (b+2^h))

def pick (high : Bool) (p : ℕ × ℕ) := if high then p.2 else p.1

theorem tree_lane (u : ℕ) (f : ℕ → ℕ × ℕ) (high : Bool) (h b k t : ℕ)
    (hk : k<2^h) (ht : t<u) :
    lane 96 (u*k+t) (pick high (tree u f h b)) = lane 96 t (pick high (f (b+k))) := by
  induction h generalizing b k with
  | zero =>
    have : k=0 := by simpa using hk
    simp [this,tree]
  | succ h ih =>
    have eq (s : ℕ) (a d : ℕ × ℕ) : pick high (pairJoin s a d) = join s (pick high a) (pick high d) := by
      cases high <;> rfl
    rw [tree,eq,lane_join]
    by_cases lt : k<2^h
    · have h1 := Nat.mul_le_mul_left u (show k+1≤2^h by omega)
      rw [Nat.mul_add_one] at h1
      have e : u*k+t<u*2^h := by omega
      simp only [e,ite_true]
      exact ih b k lt
    · have h1 := Nat.mul_le_mul_left u (show 2^h≤k by omega)
      have e : ¬u*k+t<u*2^h := by omega
      simp only [e,ite_false]
      have h2 := ih (b+2^h) (k-2^h) (by rw [pow_succ] at hk; omega)
      rw [Nat.mul_sub,show b+2^h+(k-2^h)=b+k by omega] at h2
      simpa only [show u*k+t-u*2^h=u*k-u*2^h+t by omega] using h2

noncomputable def cell (q f a b n t : ℕ) : ℕ × ℕ :=
  let x := ((((q*f) >>> 70)*1048577) >>> 20)
  let c := ((n-t)*a+t*b)/n
  let mid := 19807040628566084398385987584 + (x/8)*901943132160 - c*901943132160
  let rad := (x/120406+2)*901943132160
  (mid-rad,mid+rad)

noncomputable def slot (b t : ℕ) : ℕ × ℕ :=
  let r := (236+32*t) % 256
  cell (ModThreeAnchorCheckpoints.anchor ((46699+(236+32*t)/256)+4*b)/562949953421312)
    (549755813888+1048576*r+r*r) (anchorCenter b) (anchorCenter (b+1)) (max 1 (min 32 (64283-32*b))) t

noncomputable def group (b : ℕ) : ℕ × ℕ :=
  let a := anchorCenter b
  let z := anchorCenter (b+1)
  let n := max 1 (min 32 (64283-32*b))
  let q0 := ModThreeAnchorCheckpoints.anchor (46699+4*b)/562949953421312
  let q1 := ModThreeAnchorCheckpoints.anchor (46700+4*b)/562949953421312
  let q2 := ModThreeAnchorCheckpoints.anchor (46701+4*b)/562949953421312
  let q3 := ModThreeAnchorCheckpoints.anchor (46702+4*b)/562949953421312
  let q4 := ModThreeAnchorCheckpoints.anchor (46703+4*b)/562949953421312
  let v0 := cell q0 550003333520 a z n 0
  let v1 := cell q1 549768396944 a z n 1
  let v2 := cell q1 549801953168 a z n 2
  let v3 := cell q1 549835511440 a z n 3
  let v4 := cell q1 549869071760 a z n 4
  let v5 := cell q1 549902634128 a z n 5
  let v6 := cell q1 549936198544 a z n 6
  let v7 := cell q1 549969765008 a z n 7
  let v8 := cell q1 550003333520 a z n 8
  let v9 := cell q2 549768396944 a z n 9
  let v10 := cell q2 549801953168 a z n 10
  let v11 := cell q2 549835511440 a z n 11
  let v12 := cell q2 549869071760 a z n 12
  let v13 := cell q2 549902634128 a z n 13
  let v14 := cell q2 549936198544 a z n 14
  let v15 := cell q2 549969765008 a z n 15
  let v16 := cell q2 550003333520 a z n 16
  let v17 := cell q3 549768396944 a z n 17
  let v18 := cell q3 549801953168 a z n 18
  let v19 := cell q3 549835511440 a z n 19
  let v20 := cell q3 549869071760 a z n 20
  let v21 := cell q3 549902634128 a z n 21
  let v22 := cell q3 549936198544 a z n 22
  let v23 := cell q3 549969765008 a z n 23
  let v24 := cell q3 550003333520 a z n 24
  let v25 := cell q4 549768396944 a z n 25
  let v26 := cell q4 549801953168 a z n 26
  let v27 := cell q4 549835511440 a z n 27
  let v28 := cell q4 549869071760 a z n 28
  let v29 := cell q4 549902634128 a z n 29
  let v30 := cell q4 549936198544 a z n 30
  let v31 := cell q4 549969765008 a z n 31
  (pairJoin 16 (pairJoin 8 (pairJoin 4 (pairJoin 2 (pairJoin 1 v0 v1) (pairJoin 1 v2 v3)) (pairJoin 2 (pairJoin 1 v4 v5) (pairJoin 1 v6 v7))) (pairJoin 4 (pairJoin 2 (pairJoin 1 v8 v9) (pairJoin 1 v10 v11)) (pairJoin 2 (pairJoin 1 v12 v13) (pairJoin 1 v14 v15)))) (pairJoin 8 (pairJoin 4 (pairJoin 2 (pairJoin 1 v16 v17) (pairJoin 1 v18 v19)) (pairJoin 2 (pairJoin 1 v20 v21) (pairJoin 1 v22 v23))) (pairJoin 4 (pairJoin 2 (pairJoin 1 v24 v25) (pairJoin 1 v26 v27)) (pairJoin 2 (pairJoin 1 v28 v29) (pairJoin 1 v30 v31)))))

theorem group_eq (b : ℕ) : group b = tree 1 (slot b) 5 0 := rfl

theorem slot_eq (b t : ℕ) (ht : t<32) :
    slot b t =
    let i := 32*b+t
    let x := xAt i
    let c := (center i).toNat
    let mid := 19807040628566084398385987584 + (x/8)*901943132160 - c*901943132160
    let rad := (x/120406+2)*901943132160
    (mid-rad,mid+rad) := by
  have hj : j (32*b+t) = 256*(46699+4*b)+(236+32*t) := by unfold j; ring
  have hq : (j (32*b+t))/256 = 46699+(236+32*t)/256+4*b := by omega
  have hr : (j (32*b+t)) % 256 = (236+32*t) % 256 := by omega
  simp only [slot,cell,xAt,center,hq,hr,Nat.shiftRight_eq_div_pow,
    show (32*b+t)/32=b by omega,show (32*b+t) % 32=t by omega,Int.toNat_natCast]
  simp only [Nat.pow_two]
  congr 1

noncomputable def mask := (((1 <<< 98304)-1) / (2^96-1))*2^95
def k64 : PLift (scan (fun j => mask.testBit (96*j+95)) 10 0=true) := ⟨by decide +kernel⟩

noncomputable def leWord (small large : ℕ) : Bool :=
  (small ≤ large) && (((small ||| (large-small)) &&& mask) == 0)

theorem leWord_sound {a b j : ℕ} (hj : j<1024) (ok : leWord a b=true) :
    lane 96 j a ≤ lane 96 j b := by
  obtain ⟨le,bits⟩ := Bool.and_eq_true_iff.mp ok
  have hab : a≤b := of_decide_eq_true le
  have hz : (a ||| (b-a)) &&& mask = 0 := of_decide_eq_true (by simpa using bits)
  have hh := congrArg (fun w : ℕ => w.testBit (96*j+95)) hz
  have hm := scan_sound _ 10 0 j k64.down (by omega) hj
  simp only [Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,Nat.zero_testBit,
    Bool.or_eq_false_iff] at hh
  have half (v : ℕ) (h : v.testBit (96*j+95)=false) : lane 96 j v < 2^95 := by
    have e : (lane 96 j v).testBit 95=false := by
      simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show 95<96 by decide,decide_true,Bool.true_and]
      exact h
    rw [Nat.testBit_eq_decide_div_mod_eq] at e
    have bound : lane 96 j v < 2^96 := Nat.mod_lt _ (by decide)
    norm_num at e bound ⊢
    omega
  have ha := half a hh.1
  have hd := half (b-a) hh.2
  change (a >>> _) % _ ≤ (b >>> _) % _
  simp only [lane,Nat.shiftRight_eq_div_pow] at ha hd ⊢
  have eq := @Nat.add_div a (b-a) (2^(96*j)) (by positivity)
  rw [show a+(b-a)=b by omega] at eq
  rw [eq]
  split <;> omega

noncomputable def compareWords (w : Fin 8 → ℕ × ℕ) (v : ℕ × ℕ) (n : ℕ) : Bool :=
  let d := 2^(96*n)
  let test := fun (c : Fin 8) =>
    leWord (v.1 % d) ((w c).1 % d) && leWord ((w c).2 % d) (v.2 % d)
  test 0 && test 1 && test 2 && test 3 && test 4 && test 5 && test 6 && test 7

noncomputable def reference (b : ℕ) := tree 32 group 5 (32*b)

noncomputable def checkTile (words : Words) (b : ℕ) : Bool :=
  compareWords (fun c => words c b) (reference b) (min 1024 (64284-1024*b))

theorem lane_cut {j n : ℕ} (hj : j<n) (v : ℕ) :
    lane 96 j (v % 2^(96*n)) = lane 96 j v := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : k<96
  · simp [h,show 96*j+k<96*n by omega]
  · simp [h]

theorem biased (x c : ℕ) (xc : x≤700000000000) (cx : c<2^35) (high : Bool) :
    let mid := 19807040628566084398385987584 + (x/8)*901943132160 - c*901943132160
    let rad := (x/120406+2)*901943132160
    ((lane 96 0 (pick high (mid-rad,mid+rad)):ℤ)-2^94) =
      if high then ((x/8:ℕ)-(c:ℤ)+((x/120406:ℕ)+2))*901943132160
      else ((x/8:ℕ)-(c:ℤ)-((x/120406:ℕ)+2))*901943132160 := by
  dsimp only
  cases high <;> simp only [pick,Bool.false_eq_true,ite_false,ite_true,lane,Nat.mul_zero,Nat.shiftRight_zero] <;> omega

theorem ref_lane (i : ℕ) (hi : i≤64283) (high : Bool) :
    let v := tree 32 group 5 (32*(i/1024))
    ((lane 96 (i % 1024) (pick high v) : ℤ)-2^94) =
      (if high then (shortBounds i 0).2 else (shortBounds i 0).1) := by
  let b := i/32
  let t := i % 32
  have ht : t<32 := Nat.mod_lt _ (by decide)
  have iEq : 32*b+t=i := by dsimp [b,t]; omega
  have q := tree_lane 32 group high 5 (32*(i/1024)) (i % 1024 / 32) t
    (by change i % 1024 / 32<32; omega) ht
  rw [show 32*(i % 1024 / 32)+t=i % 1024 by dsimp [t]; omega,
      show 32*(i/1024)+i % 1024 / 32=b by dsimp [b]; omega, group_eq] at q
  have p := tree_lane 1 (slot b) high 5 0 t 0 ht (by decide)
  simp only [one_mul,add_zero,zero_add] at p
  dsimp only
  rw [q,p,slot_eq b t ht,iEq]
  have cx : (center i).toNat < 2^35 := by
    let a := anchorCenter b
    let z := anchorCenter (b+1)
    have ha : a<2^35 := Nat.mod_lt _ (by decide)
    have hz : z<2^35 := Nat.mod_lt _ (by decide)
    let n := max 1 (min 32 (64283-32*b))
    have tn : t≤n := by dsimp [n,b,t]; omega
    have hn : 0<n := by dsimp [n,b]; omega
    change ((n-t)*a+t*z)/n < 2^35
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    have h1 := Nat.mul_le_mul_left (n-t) (show a≤2^35-1 by omega)
    have h2 := Nat.mul_le_mul_left t (show z≤2^35-1 by omega)
    omega
  have xc := (domain i hi).2
  have cc : (0:ℤ)≤center i := by unfold center; positivity
  have ce := Int.toNat_of_nonneg cc
  have h := biased (xAt i) (center i).toNat xc cx high
  simpa only [shortBounds,ModSixteenGridBridge.midpoint,shortRad,show SD=(901943132160:ℤ) by decide,ce] using h

theorem allEight (f : Fin 8 → Bool)
    (h : (f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7)=true) (c : Fin 8) : f c=true := by
  simp only [Bool.and_eq_true_iff] at h
  fin_cases c
  exacts [h.1.1.1.1.1.1.1,h.1.1.1.1.1.1.2,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2]

theorem decoded (w : Fin 8 → ℕ × ℕ) (v : ℕ × ℕ) (n j : ℕ) (c : Fin 8)
    (hj : j<n) (cap : j<1024) (ok : compareWords w v n=true) :
    lane 96 j v.1 ≤ lane 96 j (w c).1 ∧ lane 96 j (w c).2 ≤ lane 96 j v.2 := by
  let d := 2^(96*n)
  let f := fun (c : Fin 8) =>
    leWord (v.1 % d) ((w c).1 % d) && leWord ((w c).2 % d) (v.2 % d)
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp (allEight f ok c)
  have L := leWord_sound cap l
  have H := leWord_sound cap h
  simpa only [d,lane_cut hj] using And.intro L H

theorem transfer (w : Fin 8 → ℕ × ℕ) (v : ℕ × ℕ) (j : ℕ) (c : Fin 8) (lo hi : ℤ)
    (cmp : lane 96 j v.1 ≤ lane 96 j (w c).1 ∧ lane 96 j (w c).2 ≤ lane 96 j v.2)
    (hl : (lane 96 j (pick false v):ℤ)-2^94=lo)
    (hh : (lane 96 j (pick true v):ℤ)-2^94=hi) :
    lo≤(lane 96 j (w c).1:ℤ)-2^94 ∧ (lane 96 j (w c).2:ℤ)-2^94≤hi := by
  change (lane 96 j v.1:ℤ)-2^94=lo at hl
  change (lane 96 j v.2:ℤ)-2^94=hi at hh
  omega

theorem within_of_checked (words : Words) (checks : ∀ b<63, checkTile words b=true)
    (i : ℕ) (hi : i≤64283) (c : Fin 8) :
    (shortBounds i c).1 ≤ (raw words i c).1 ∧ (raw words i c).2 ≤ (shortBounds i c).2 := by
  let b := i/1024
  let n := min 1024 (64284-1024*b)
  have hj : i % 1024<n := by dsimp [n,b]; omega
  let w := fun c => words c b
  exact transfer w (reference b) (i % 1024) c _ _
    (decoded w (reference b) n (i % 1024) c hj (Nat.mod_lt _ (by decide)) (checks b (by dsimp [b]; omega)))
    (ref_lane i hi false) (ref_lane i hi true)

theorem short_input_of_checked (words : Words) (checks : ∀ b<63, checkTile words b=true)
    (short : ShortInput (raw words)) : ShortInput shortBounds := by
  intro i hi c
  have h := within_of_checked words checks i hi c
  exact ⟨(Int.cast_le.mpr h.1).trans (short i hi c).1,
    (short i hi c).2.trans (Int.cast_le.mpr h.2)⟩

end ModSixteenGridShortAdapter
end

noncomputable section
namespace ModSixteenGridLongData
noncomputable def rankBlock (k : Nat) : Nat := (if k < 100 then (if k < 50 then (if k < 25 then (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0x984c241209044221108040201008040200f0783c1e0f078381c0d06834180b0582c160b0582c160a0482410080401c0c06030180c050201008030180c0603010040201008040200 else (if k < 2 then 0x1188844221108844221108440201008040200f87c3e1f0f8783c1e0f0783c1d0e874381c0e070361b0d86c361a0d06832190c86430180c05c2e160a8542a140a05028140a0502814 else 0x1a8d06834198cc6633198cc6431188c46030178bc5e2e170b85c2d168b0582c158a8542a150a8542a150a8542a148a45229148a45229148a04e271389c4e27130984a241208c4623)) else (if k < 4 then 0x2592c94492492090482391c8e47231188c46231188a452211088432110884412090080401f8fc7e3f1f8fc7e3e1f0f87c3e1f0f47a3c1d8ec763b1d8e872391c8e070371b0d86a35 else (if k < 5 then 0x2e170b85c2e170b65a2d168b45a2d164b2592c964b0572b95cae572b158ac552a150a8542a150a65329948a45128944a25128944a25128140a04f271389a4d26934984c2612c964b else 0x361acd66b359acd66b359acd469349a4d269349a0d0683399ccc6633198cc6633198cc6532190c8633198cc46231188c46130984c06030180c0602f978bc5e2e974ba5d2e970b85c))) else (if k < 9 then (if k < 7 then 0x3f9fcfc7e3f1f8fa7d3e9f0f87b3d1e8f47a3d1e8f47a3c9e4f2793c9e4f0783c1dcec763b1d8ec763a9d4ea743a1cce472389c4e270381c0de6e371b8dc6e369b4da6d369b4d86c else (if k < 8 then 0x48a412090482411e8f47a3d1c8e472391c8d46a351a8c4622d168b45229148a44a25108743a190c86432190c8642a150a844220d068341a09048241209028040201008040201007f else 0x52a9548a451a8d46a250a8540a0502813e9f4fa793c9e4ea75389c4e271389c4da69349a4ca6532984c25d2e974ba5d2e964b2592c964b2592c964aa51289349a4d2492492492291)) else (if k < 10 then 0x5b2d96ab45a2d168b45a2d168b459acd64b2592c562b158ac562b0582c160b0582bd5eaf57ab95cae56ab558ab55aad54aa54aa552a8542a150a85429d4ea753a994ca552a954aa5 else (if k < 11 then 0x64b2190c86432190c86432190c863b198cc56231186c361b0d86c361b0d86c361b0d86c26130582c160b0180c06030180bf5faf97abd5e2f178bb5daed76ba5d2e570b85bad96cb6 else 0x6eb75b8dc6e36db6da6d369b2d86c361aed76b359acd56a351a8d46a351a6d369b4da6d269349a2d168b41a0d067b399cce673399acc6632d96cb65b2d96ca6532994c964b2592c9)))) else (if k < 18 then (if k < 15 then (if k < 13 then 0x773b9dced76bb1d6eb75badd6ea753a9d4ea753a9d2e974ba5d2e9743a1d0e87439dcee773b9dcee672b95c8e47238dc6e371b89c4e271389c2e170b81bedf6f379bcde6f379bcdd else (if k < 14 then 0x82412090481c0e070381c0a050280c06030080401fefe7f3f9fafd7ebf1f8fc7dbedf4fa7d3e9f4fa7d3e5f2f87bbddecf57abd5eaf57a3cde6f379bcde4f178bc5e0f0783c1e0ef else 0x8c45e2d168b45a2d158a45229148a44e251288c422110884422110884421f0f8743a1d0e8743a1d0e87436190c8642e170a8542a150984c22110884422110883c1e0f06834160b05)) else (if k < 16 then 0x954aa552a954aa5329944a2512793c9e4f2793c9a4d26934964b2492492492391c8e452290c864320904823f1f8fc7e3f1f8fc7a3d1e8ec76391b8dc6e371b8d46a351a8d46a3318 else (if k < 17 then 0x9f4f67b3d9ecf67b3d9ecf2793c9dcee773b9d4ea753a9d4e671389bcda6d369b4da6d359acd66b359a4ce6732994ca6532994c66130984c2613097cbe5d2e974b65b2d964ae572b else 0xaa54ea753a954aa552a8d46a150a853e9f4fa7d3e9f4ea6d369b4ca652e954aa552a9549a4d269148a45229148a451e8f46a2d168944a25128743a1d0a8542a150a8340a04fe7f3f))) else (if k < 21 then (if k < 19 then 0xb2592c964b2592c964b2592c964b1d8ec763b1d8ec562b0d86c360b0582c15fafd7ebd5eaf576bb5cae572b75badd6eb75bad566b359ac562b158ac55eaf57abd5eaf56aad56ab54 else (if k < 20 then 0xbcde6f379bcde6f177bbddeef77bbddaed76bb5daeb74ba5cee572b8dc6e371b85c2e170b85bedf6fb75badd6db6db6d96bb5daed56ab4da2d168b45a2d168b459ecf67b3d9acd65 else 0xc7637198cc662f178ac4e271388c46231188c46231188c3e1f0f86c36170b85c26130984c26130983c1e0b0582c0e030180c0602ff7ebf5fafd7ebf5f6fb7cbddeef77bbddeaf379)) else (if k < 23 then (if k < 22 then 0xd06833f9fcfe7b3d9ecf6773b9dcee773b9cce673399ccde6b359acce673398cc6633198cc6633198cbe5f2f97cbe5f2d96cae572b94ca6532793c9e4f2592c8e43218fc7e3f1d8e else 0xdaed369b3d96cb65b2d96c761b0d86bf5faed76bb5badd6eb359acd66b359acd66b357aad56ab53a9d46a351a8d46a351a7d3e9b4da6d2e9349a3d1e8f47a2d168b45a2d0e8743a1) else (if k < 24 then 0xe371b8dc6e37178bc5e271389c4e271387c3e1f0b85c1e0f0781c0e06ff7fbfdf6f77bbdde6f379bbddeef77bbddeef77badcee773b9dcee771b8dbedf6fb7dbedf6db6db6db6db6 else 0x3a9d4ea753a9d3e9f4fa5d1e8f43a1d0e7f3b9dcee6f3799cbe5f2b95cae4f2793c9e4f2793c9e4f2791c8e472391c7e3f1f8dc6))))) else (if k < 37 then (if k < 31 then (if k < 28 then (if k < 26 then 0xa05028140984c26130904824120904822110884020100783c1c0d068341a0d0602c160b0502812090482010080402010080381c0e07038180a050200c0602010080200000000000 else (if k < 27 then 0x130984a241209048241188c46231188c44221108440201007c3e1e0f0783a1d0e870381c0d86c361b0d06832190c86432190c86432180c06030180c05c2c160b0542a140a0502814 else 0x1d0e874391c8e470381c0e070381b8d86c351a0d068341a0d06633198c86431188c46030180bc5e2f178b85c2e168b45a2c160ac562b158ac562a150a85429148a45028138984c26)) else (if k < 29 then 0x26934984c25928944a251289248241209048239188c452211088442211088442211088442190c844221104824120904824120904803f1f8f87c3e1e8f47a3c1d8ec763a1d0e8743a else (if k < 30 then 0x2f97cbe5e2f178ba5d2e974ba5c2e170b85c2e170b65b2d168b45a2c964b0582c15cae572b95cae562b158ac552a950a8542a14ca65329148a251289409e4f271389c4e271389c4d else 0x399cce673391c8e472391c4e271381bcde6e371b8da6c361b0d66b359acd66a349a4d068341a0ce673399cce6633198ca6432190c8643218cc6633198cc66231188c46230984c260))) else (if k < 34 then (if k < 32 then 0x422110884422110883412090482412050281401fcfe7f3f9fcfc7e3f1f8fc7e3f1f4fa7c3e1f0f87c3e1ecf47a3d1e4f2793c1e0f0783c1e0f0783b9dcee773b9dcee763b1d4e874 else (if k < 33 then 0x4d26932984c2612e974b2592c954aa552a954aa5128944a251289349a4d269249249229148a452291482411e8f47a391a8d46a31188c45a2d148944a21108843a1d0e87432190a84 else 0x572b55aad56ab55aac562ad54aa54aa552a8542a150a85429d4ca652a9148a45229148a351a8d46a35128542a15028140a0502813e9f4fa793c9d4ea753a9d4ea71389c4da6d369b)) else (if k < 35 then 0x60b0180c05faf97cbe5eaf578bc5e2ed76bb5daed76ba5cae572b85c2e16eb75badd6eb65b2d96cb65b2d96ab55a2d168b3592c962b158ac562b158ac160b0582c160af57abd5eaf else (if k < 36 then 0x6a351a8d46a34da6d369b4da6d369349a2d168b41a0d068341a0cf673399cce673399acd6632d96ca6532994c964b2590c863b198cc562b158ac562b1188c46231188c461b0d84c1 else 0x74ba5d2e873b9dcee673399cce672b95cae572b95c8e371b89c2e170b85c2e170381c0df6fb7dbcde6eb75badc6e371b6da6d369b4da6cb61b0d86bb5dacd66b359acd66b355aad5)))) else (if k < 43 then (if k < 40 then (if k < 38 then 0x7ebf1f6fb7dbe9f4f97c3e1f0f87c3e1f0f87bbddeef77b3d9ecf57abd1e8f479bcde6f379bcde6f2793c5e2f1783bddeee773b9dced76bb5daed76bb1d8ec75badd4ea753a5d2e9 else (if k < 39 then 0x8844221108843e1d0e8743a1d0e8743a1d0d86c32190c8642e170b8542a130984c220f0783c1e0f0682c160b0582c12090481c0a050180c06010080401feff7fbf9fcfe7f3f9fafd else 0x92c92492391c8e45229148a432190c82411f8f47a3d1e8f47a3d1e8f4763b1d8e472371a8d46a33198c46231178bc5e2f168b4562b158a44e271389c4e271389c4e251288c462311)) else (if k < 41 then 0x9c4e26f379bcde6f369acd66b359acd669349a4d2693399cce6532994c66331984be5f2f974ba5d2d96cb65b2d964b2592b954aa552994ca65329944a25128944a24f269349a4d26 else (if k < 42 then 0xa6d36994ca6532974ba5d2e974aa4d269349a4d228f47a3d1e8f46a2d168943a1d0a8542a0d028140a05027f3f9fcfe7f3f9f4fa7d3e9f4fa7d3d9ecf2773b9dcea75399cce67138 else 0xb0582c15fafd7ebd5daed76bb5daed72b95cadd6eb55aad56ab55aad566b358abd5ead55aad52a954aa54ea753a9d4ea552a954aa351a8d46a351a8542a14fa7d3e9d4ea75369b4d))) else (if k < 46 then (if k < 44 then 0xb9dcae572b8dc6e371b8dc6e370b85c2df6fb7dbedf6eb75badd6eb75b6d96cb65aed76ab55aad369b4da6d369b459ecf67b3d9ecf66b3596c964b1d8ec763b1d8ec763b1d8ac361 else (if k < 45 then 0xc2e170b85c2e170b85c2e130983c1e0f0782c160b0582c0e03017fbfdfefd7ebf5f6fb7dbedf2f97cbddeef77abd5eaf57abcde6f379bc5e2ef76bb5daeb75ba5d2e974b9dcee773 else 0xcee773b9cce673399bcde6b3399cce633197cbe5f2f96cb65b2b95ca6532993c9e4f2592c96472190c863f1f8fc7e3f1d8dc6e33198cc662f178bc562b1388c46230f87c3e1f0f86)) else (if k < 48 then (if k < 47 then 0xd96c761b0d86c361afd76bb5dadd6eb357abd56ab55aad56ab53a8d46a351a8d3e9b4da5d269347a3d1e8f47a3d1e8b45a2d168b45a2d168b45a2d0e8341a0d06833f9fcfe7f3d9e else 0xe1f0f87c3e1f0b85c2e0f0783c0dfeff7fbfdfefb7bbddeef379bcde6f379bcde6f377bbdd6e773b9dc6e371b8dc6e371b8dc6e371b7dbedf6db6db6d76bb5da6d369b4d9ecf67b2) else (if k < 49 then 0xecf63b1d8ebf5fadd6eb757abd5ea753a9d4e9f4fa7d3e9f4fa7d3e9747a3d0e87439fcee773b9bcde6f3399cbe572b95cae572791c8e472391c7e3f1f8fc7e3f1b8dc6e2f1389c4 else 0x3cbe4f2793c9e3f1f8bc3e1f0f87c3e1f0f87c1e0f0783bfdfeff7bbddeeef77b9dcee773b9dcee773b9dcedf6fb5daed767b3d9)))))) else (if k < 75 then (if k < 62 then (if k < 56 then (if k < 53 then (if k < 51 then 0xa85028140a05028140a050261309048241108040200f078381a0d06830180c06030180c06030180c0602c160a048241209048200e07038180c05020100603018080402008000000 else (if k < 52 then 0x130944a251209048241209046221108844221108844211088442201007c3c1e0f0783c1e0f0783a1d0e874381c0e06c361b0d86c341a0d06832190c86432190c86430170b8582c16 else 0x1c0e070381c0e070381c0dc6e371b8dc6c361b0d46834198cc6632188c46231188c46231180c0602f178bc5e2e170b85a2d160ac562a148a45229148a05028140a05028140a04e26)) else (if k < 54 then 0x25128944a2492490482412090482411c8e472391c8c46231188a452211088442190c864221104804020100803f1f8fc7c3d1e8f47a3d1e8f0783c1d8ec743a1d0e8743a1d0e47239 else (if k < 55 then 0x2e170b65b2d968b45a2d168b4592c964b2592c964b2592c160ae572b95cae572b158ac562a954aa542a14ca65329144a250281409e4e271389c4e271349a4c26130964b25928944a else 0x399cce472391c4e070381bcde6f379bcde6e371b4da6d361b0d86c359acd469349a0ce673399cce6632994ca6532990c66331184c26030180be5f2f97cbe5f2f178bc5d2e974b85c))) else (if k < 59 then (if k < 57 then 0x44a211087432190c864321508844220d068240a0500804020100804020100803f9fcfe7e3f1f8fc7e3e9f4fa7c3e1f0f87b3d9e8f2793c1dcee773b9dcee763b1d8ea753a1d0e874 else (if k < 58 then 0x4e271389c4da6934994c26130984c2612e974ba5d2e964b2592a954aa552a954aa51289449a4d269249245209047a3d1e8e46a351a8d46a351a8d4622d168b45a2d148944a251289 else 0x592c962b0582c15eaf57abd5eae56ab55aad56ab156ab55aad56aa54aa552a954aa150a853a994ca652a9548a351a8944a250a8542a050281409f4fa793c9e4f2753a9d4ea75389c)) else (if k < 60 then 0x63b1d8ec6633198ac46231186c36130984c260b0580c06030180c0602fd7ebe5eaf578bb5dae974ba5d2e974ba5cae572b95cae170b85badd6eb65aad56ab45a2d166b359acd66b2 else (if k < 61 then 0x6c361b0d86bb59acd66b359aad56ab55a8d46a34da6d269349a4d269345a0d06833d9ecf67b3d9cce673399cce66b3198cc6633198cb65b2d94ca6532994ca64b2592c964b2190c8 else 0x74ba5d2e974ba1d0e873b9dcee673399cce572b95cae572b91c8e371b8dc6e371b89c2e170b85c2e06fb7dbede6f375badd6e371b8dc6e371b8db6db6db4da6d369b4da6cb65b2d8)))) else (if k < 68 then (if k < 65 then (if k < 63 then 0x7ebf5fafd7ebf5fafd7ebf1f8fc7dbe9f4f97cbe5f2f87c3e1f0f87bbddeef77b3d9eaf57abd1e6f379bc9e4f2793c9e2f0783c1e0f077bb9dcee76bb5d8eb75badd4ea753a9d4ea else (if k < 64 then 0x88c421f0f87c3e1f0e86c361b0c86432170b85c2e170b85c2e150a8542a150a84c22110783c1e0d068341a0d06834160b0582412070381c0e070381406030180c0600ff7fbfdfcfe else 0x91c8e472391c8a45229148a452190c86432190c823f1f8fc7a3d1d8ec76391c8e472371b8d46633198cc6631188c46231188c45e2f178bc5e2d158ac562b158a44e27138944a2511)) else (if k < 66 then 0x9bcde6f379b4da6b359acd269349a4d2693499cce6732994ca6331984be5f2f97cbe5f2e974ba5d2e96cb2592b954aa552a954aa552a954aa5529944a2512793c9a4d2692c924924 else (if k < 67 then 0xa552a954aa4d229148a45229148a451e8f47a351a8d45a25128943a1d0e8542a150a8541a0d068340a05027f3f9fcfa7d3e9ecf6793c9e4ee773b9dcee773a9d4ea73389c4de6f37 else 0xae572b95cae56eb75badd6eb75bad56ab559acd62af57abd5eaf57abd5eaf56ab556ab55aa552a953a9d4ea552a954aa351a8d46a350a7d3e9d4ea7536994ca652e974aa552a954a))) else (if k < 71 then (if k < 69 then 0xb85bedf6fb75badd6db6db2d96cb65aed76bb5daed569b4da2cf67b3d9ecf66b359acd66b3596c964b1d8ec763b1d8ec561b0d86c160b057ebf5fafd7ebf5fafd7abb5daed76bb5c else (if k < 70 then 0xc2e130783c1e0b0581c06030180c05feff7fbfdfeff7fbf5fafb7cbe5f2f97cbddeef77abd5eaf579bcde6f178bbddaed75badd6eb74ba5d2e974b9dcee773b9dcee572b95c6e170 else 0xcc6633198cc6632f97cbe5b2d95cae572993c9e4b2592c96472391c8e472390c86431f8fc763b1d8ec763b1d8dc6e33178bc56271389c4e271188c46231188c3e1f0f86c2e170b85)) else (if k < 73 then (if k < 72 then 0xd7ebb5dadd66b359acd66b357abd5eaf57aad4ea751a7d3e9b4da6d2e974ba5d2e9749a4d269349a4d1e8f47a2d0e8743a0d067f3f9fcfe7b3d9dcee77399cce673379bcd66b3599 else 0xe0f0781c0e070381c0e07037fbfdfefb7dbedf6f77bbddeef779bbddeeb75badd6e773b9dc6e371b8dc6df6fb7db6db6db5da6d369b4da6d367b3d96cb65b2d96cb63b0d86c35faf) else (if k < 74 then 0xebf5fadd5eaf57a9d4ea74fa7d3e974ba3d1e8f47a3d1e8f43a1cfe773b9dcde6f379bcde673399cce673397cae572791c8e3f1f8fc6e2f178bc5e2f1387c3e170b85c2e170b85c1 else 0x3c7e3f1f8bc3e1f0f83c1e0f0783c1e0f0783c1e0eff7fbfdfef77bbbdcee773b9dcedf6fb7dbedf6fb7daed767b3d9ecf63b1d7))))) else (if k < 87 then (if k < 81 then (if k < 78 then (if k < 76 then 0xb0582a140a05026130904824110804020100803c1c0e070381c0d06030160b0582c160b0502412090402010080401c0e07030180c05028140a040200c0402010040200000000000 else (if k < 77 then 0x140a05028140a050271389c4c261289048241188c46231188c46231188c462210884401f0f8783c1e0f0743a1d0e070361b0d86832190c86432180c06030180c06030180c05c2e16 else 0x1b8dc6e371b0d86c361b0d86a341a0d068341a0cc6633198cc6432190c46030180c06030178bc5e2e170b85c2e168b45a2d168b45a2c160ac562b158ac562a150a8542a150a45229)) else (if k < 79 then 0x269349a4d26930984c2592894492492490472391c8e47231188c452291488442210c84422110482401f8fc7e3e1f0f47a3d1e8f47a3d1e0f0783b1d8e8743a1c8e472391c0e07037 else (if k < 80 then 0x30984c26030180c05f2f978ba5d2e16cb65a2d168b45a2d168b2592c964b2582b95cae572b958aa552a950a8542a150a85329948a45228940a05028140a04f2793c9c4e271389c4e else 0x399cce673399cce673391c8e471389c0e070379bcde6f379bcdc6d369b4da6d369b0d86b351a8d269349a4d0683419cce6733198ca6532990c8643198cc6633198cc46231188c261))) else (if k < 84 then (if k < 82 then 0x442210e8743a190c8642a150a8441a0d068341a09028140a01007f3f9fcfe7f3f9fcfc7e3f1f8fc7d3e9f4f87c3e1f0f87c3e1ecf67a3d1e8f2783c1dcee773b1d4ea753a1d0e873 else (if k < 83 then 0x4e26d369b4da6d349a4d26530984ba5d2e974b2592c954aa5528944a24d269349a4d249148a45209047a391c8d46a351a8d46a351a8d46a351a8c45a2d168a45229148a452251289 else 0x56ab55aad562ad56ab55aad54aa552a552a9542a150a853a9d4ea65329548a45229148a45229146a25128942a150a8542a150a8540a05027d3e9f4fa7d3e9f4f2793c9d4ea71389c)) else (if k < 85 then 0x6030180c0602fd7ebf5f2f97cbe5eaf578bb5daed74ba5d2e974ba5cae572b85c2dd6eb75b2d96cb65b2d96ab55aad56ab55aad168b3592c962b158ac562b158ac160af572b95aad else (if k < 86 then 0x6a34da6d369b4da4d269345a2d168b41a0d068341a0cf67b399acd66b359acc65b2d96cb65b2d94ca64b2190c763b1d8ec6633198ac56230d86c361b0d84c26130582c160b0582c0 else 0x753a5d0e8743a1d0e8743a1cee773b99cce673395cae572391c6e271389c2e170381c0df6fb7dbede6f379bcde6eb71b8db6db6db6da6d369b4da6cb65b2d86bb5dacd66b355a8d4)))) else (if k < 93 then (if k < 90 then (if k < 88 then 0x7f3f9fcfe7f3f9fafd7ebf1f8fb7dbedf6fa7d3e5f2f97c3ddeef77b3d9ecf57abd1e6f3793c9e4f178bc5e2f178bc1e0f077bb9dcee773b9daec763b1d8ec763add6eb753a9d4ea else (if k < 89 then 0x88c46231088442211088442211088442210f8743a1b0c86432190c85c2e170b8542a13088441e0f078341a0d0582412090482412070381c0e07028140a030180c0601007fbfdfeff else 0x92492472391486432190c86432190c86432190c8643208fc7e3d1d8ec72391c8e46e371b8dc6e371b8dc6a351a8cc6633198c46231188c4622f178b4562b158ac56291389c4e2512)) else (if k < 91 then 0x9c4e26f379bcde6d369b4d66b3499cce673399cca633198cc2612f974ba5b2c964b2592c964b2592c964b2572b95cae552a94ca65329944a2512793c9a4b2592c964b2592c964924 else (if k < 92 then 0xa6d32994ba5d2e974aa552a9349a451e8f46a351a8b45a2d128743a1d0a8542a150a8541a0d0281409fcfe7f3f9f4fa7b3d9ecf67b3d9e4f2793c9dcee773a9d4e673399cce67338 else 0xb0d82bf5fafd7ebf5eaf57abd5daed76b95cadd6eb75aacd66b359acd62b158ac55eaf57ab55aad55aad56ab55aa54ea753a9d4ea752a954aa351a8d46a350a8542a150a853e9d4e))) else (if k < 96 then (if k < 94 then 0xb9dcee773b9dcae371b85bedf6fb7dbedd6db6db6db6db6db6db6cb65b2d76bb5daad56ab55a6d369b45a2cf67b3d9ecf67b3596cb65b2592c964b2592c763b1d8ec762b158ac561 else (if k < 95 then 0xc46231188c3e1f0f86c36170b85c2e170b84c26130783c1e0f0783c16070381c0602ff7fbfdfefd7ebf5f6fb7cbe5f2f97bbddeaf57abd5e6f379bc5e2f178bc5deed76badd6eb74 else 0xcee73399cce673399bcde6f379acd66b3399cc6633197cbe5f2d95cae572994ca64f2793c964b2592c96472190c8643218fc7e3f1d8dc6e33198cc5e2f178bc562b1388c46231188)) else (if k < 98 then (if k < 97 then 0xd7ebf5daed76bb5daed6eb75bacd5eaf57aad56a753a9d46a351a8d46a351a8d46a34fa7d36974ba5d269347a3d1e8b45a2d168743a0cfe7f3d9ecf67b3d9ecf67b3d9ecee773b9d else 0xe070381c0dfeff7dbddeef377bbddeef77bbddeef77bbddeef77bbdd6e773b9dcee771b8dc6e36fb7dbedb6db6daed769b4da6d367b3d9ecf67b2d96cb63b0d86c361b0d86bf5faf) else (if k < 99 then 0xebf5badd6eaf53a9d4e9f4fa5d1e8f43a1d0e8743a1d0e7f3f9fcfe7f3f9dcee6f3399cbe5f2f95c9e4f2793c9e471f8fc6e371b8bc5e2f1789c4e270f87c2e0f0783c0e070381c0 else 0x3cbe5f2793c9e4f2793c9e3f1f8bc3e1f0f83c1dfeff7fbfdeef77bbbddee773b9dbed76bb5daed767b1d8ec763b1d8ebf5fafd7))))))) else (if k < 150 then (if k < 125 then (if k < 112 then (if k < 106 then (if k < 103 then (if k < 101 then 0x90482412088402010080401e0f078381c0e068341a0d068341a0d06830160b050281409048241208040200e070381c0e07030180a050281008040201008030180c0401008000000 else (if k < 102 then 0x1188c462211084422110080402010080401f0f87c3c1e0e8743a1d0e070381b0d86c361b0d86c361a0d06832190c86432190c86030170b85c2e170b8582c160b0542a140a0502612 else 0x1c0dc6e371b0d86a341a0d068341a0cc6633198cc6432190c46030180c0602f170b85c2e170b4582c160ac562a150a85228140a05028138984c26130984c261309448241208c4623)) else (if k < 104 then 0x2411c8c46231188c452291488442210c8643211088442209048040201007e3f1f8fc7e3e1f0f87c3d1e8f47a3d1e0ec763b1d8ec763a1d0e8743a1c8e472381c0e070381c0e07038 else (if k < 105 then 0x2c964b0582c160b0582c15cae562b158aa552a950a8542994ca65329148a45229144a0502793c9e4f2793c9e4f279389a4d26130984c26130984b2592c964b251249249241209048 else 0x371b4da6c359acd66b359acd46a351a8d469341a0ce6733998cc6633194ca6532190c66231184c26130180c05f2f97cbe5e2f174ba5d2e970b85c2e170b65b2d96cb45a2d168b45a))) else (if k < 109 then (if k < 107 then 0x40200fe7f3f1f4fa7d3e9f4f87c3e1f0f87c3e1f0f87b3d1e8f4793c9e0f0783c1dcee773b1d8ec763b1d4e874399cce672391c8e472391c8e271381bcde6f379bcde6e371b8dc6e else (if k < 108 then 0x4aa552a944a251269349a4d269248a45229148a411e8f47a391c8d46a351a8c46231188c45a2d168b45a2d148944a21108843a1d0e8642a150a84422110683412090482412090280 else 0x542a150a753a9d4ea753a9d4ca652a9148a351a8d46a351a8d46a351a8d46a250a8542a05027d3e9f4f2793c9e4f2793a9c4e271369b4da6d369b4d26934994ca6130984ba592c95)) else (if k < 110 then 0x5daed76bb5d2e974ba5d2e974b95cae570b85c2e170b75badd6cb65b2d568b45a2cd66b3592c962b158ac562b1582bd5eaf57abd5cae572b95aad56ab55aac55aad56ab55aa952a9 else (if k < 111 then 0x6633198cc6632d94ca6532592c964b2592c964b2592c96431d8ec662b1588c46230d86c361b0984c26130984c26130582c1602fd7ebf5fafd7cbd5eaf57abd5eaf57abc5e2f178bb else 0x6f379bcde6f379bcdd6eb71b8dc6e36db6da6d369b2d96cb65b0d86bb5daed76b359aad56ab55aad56ab51a8d369b4da6d269349a4d269345a2d168b45a2d168b419ecf673399ccd)))) else (if k < 118 then (if k < 115 then (if k < 113 then 0x7b3d5eaf57a3d1e8f3793c9e4f2793c9e2f1783bddeee773b9daed76bb5d8ec763add6ea753a9d4ea753a5d0e8743a1d0e873b9dcce572b95cae57238dc6e371389c2e07037dbedf else (if k < 114 then 0x84422110783c1a0b0582c160b0481c0e070281406030180402010080401feff7fbfdfeff7f3f5fafd7ebf5f8fc7e3f1f8fc7e3f1f8fb7d3e9f2f87c3e1f0f87c3ddeef77bbddecf6 else 0x8e472391c8dc6e371a8d46631188bc5e2f178bc5e2f168b4562b158a452291389c4e251188c46211088442211087c3e1d0e87436190c86432190b85c2e150984c261309844221108)) else (if k < 116 then 0x974b65b2d96cb2592c95cae552a954aa552a954aa5529944a25128944a251289449e4f269349a4b2492492492491c8a45229148a432190c8641209047e3f1e8ec763b1d8ec72391c else (if k < 117 then 0xa05028140a04fe7f3f9fcfa7d3e9ecf6793c9e4f2773b9dcee773a9d4ea75399cce26f379b4d66b359acd66b359acd6693499cce673298cc6633198cc26130984c2613097cbe5d2e else 0xabd5aad56ab55aab54aa54ea753a9546a351a8542a14fa7d3a9d4ea6d369b4da6532994ba5d2e954aa552a954aa552a9348a45229148a3d1e8f46a2d168b45a2d128743a1d0a8541))) else (if k < 121 then (if k < 119 then 0xb55a6d168b45a2d167b3d9ecd65b2d92c964b258ec763b1d8ec762b1586c361b0582c160b0582c160b057ebd5eaf576bb5cae572b75badd6eb75bad56ab55aacd66b158ac562af57 else (if k < 120 then 0xbe5f2f77bbddeaf57abd5eaf579bcde6f177bbddaed76bb5daed76badd6eb75badd6e974b9dcee772b8dc6e371b8dc6e170b7dbadd6eb75badb6db6db6d96cb5daed76ab55aad56a else 0xc96472390c7e3f1d8ec76371b8dc6e33198cc6633178ac562b158ac4e271389c4e271187c3e1f0f87c361b0d85c26130983c1e0b0582c160b0581c0e07017fbfdfefd7ebf5f6fb7d)) else (if k < 123 then (if k < 122 then 0xd168b43a1d0e83419fcfe7f3d9ecf6773b9dcee773b9dcee773b9cce673399ccde6f379bcde6f3599cce633198cbe5f2f97cb65b2d96cb6572b95cae532994ca6532993c9e4f2592 else 0xda6d369b3d9ecf65b2d8ec763b0d86c35fafd7ebf5fafd7ebb5daed76bb5badd6eb359acd66af57abd56ab53a8d469f4da6d369b4da6d2e974ba5d2e9347a3d1e8f47a2d168b45a2) else (if k < 124 then 0xe572793c9e4f2791c7e3f1f8fc7e3f1f8fc6e2f1789c4e271387c3e1f0b85c1e070381c0e070381c0dfefb7dbedeef77bbddeef779bcddeef77badd6eb75b9dcee36fb7db6d76bb4 else 0x1d8ebf5fadd6eb75badd6eb75badd5eaf57a9d3e9f4fa7d3e974ba5d2e8f47a3d0e873f9dcee773b9dcee6f379bcde6f3397cb))))) else (if k < 137 then (if k < 131 then (if k < 128 then (if k < 126 then 0xa8542a140a05028130984c24120884020100804020100803c1e0f078381c0d06030180b05828140a048241209040200e06030180a05020100804020100803018080402008000000 else (if k < 127 then 0x148a04e27130984c25128944a241209048241188c46221088442211088440201007c3e1f0f0783a1c0e06c361b0d86c361b0d86c34190c86030180c06030170b85c2e170b85c2c16 else 0x1d0e874391c8e470381b8d86c361b0d86a351a8d46a351a0cc6632188c46231188c46231188c06030178bc5c2e170b45a2d168b0582c160b0562a150a85229148a45229148a45229)) else (if k < 129 then 0x271389c4e269349a4d26930964b2592c964a2512892492492490482411c8e46229148a452291488442210c86422110884412090080401f8f87c3e1e8f47a3d1e8f4783c1e0f0783b else (if k < 130 then 0x31184c26130180c05f2f178bc5e2f178ba5d2e170b85c2e170b85b2d96cb45a2d164b2592c160b0582c15cac562b158ac562b158ac552a950a8542994ca65329148a2502813c9e4f else 0x3a9d4ea743a1cce472389c4e270381c0e070381bcdc6e371b8dc6e371b8da6d369b4d86c361b0d86c359acd46a351a4d269349a0d06733198cc6532994ca6532990c8643198cc462))) else (if k < 134 then (if k < 132 then 0x442211088442210e8743a190a8542211088441a0d068341a09048240a01007f3f9fcfc7d3e9f4f87c3e1ecf67b3d9ecf47a3d1e8f2793c9e0f0783c1e0ee763b1d8ec763a9d4ea75 else (if k < 133 then 0x4e26d369b4d269349a4ca6532984c25d2c964b2592c954a25128944a251289449a49249148a45209048241209047a3d1e8e472391a8d46a35188c4622d168a45229148944a211088 else 0x56ab558ac562b158ac562ad56ab55aad56aa552a952a954aa552a8542a150a753a994aa55229148a351a8d46a351a8d44a250a8542a15028140a05027d3e9f4fa793c9e4ea75389c)) else (if k < 135 then 0x6231188c361b0d84c160b0180c0602fd7ebf5fafd7ebe5f2f97abd5e2f178bb5d2e974b95cae572b95cae170b85c2e16eb65b2d96cb65aad56ab459acd64b2592c560b0582bd5eae else (if k < 136 then 0x6c35dacd66b359acd56a351a8d369b49a4d268b41a0d067b3d9ece673359acd66b359acc6633198cc6632d94ca6532994ca6532994ca6532992c96432190c7633198ac562b1588c4 else 0x74ba5d0e87439dcee773b99cce572391c8e371b89c4e271389c4e270b85c0e07037dbedf6f379bcde6f379bcdd6eb75badd6e371b8dc6e371b6da6d369b4da6cb61b0d86c361b0d8)))) else (if k < 143 then (if k < 140 then (if k < 138 then 0x7ebf1f8fb7dbedf6fb7dbe9f2f97cbe1f0f77bbddecf57abd5eaf57a3cde6f379bcde4f2793c9e2f178bc5e2f1783c1e0ef77bb9dcee76bb5daec763b1d8ec763b1d6eb753a9d4ea else (if k < 139 then 0x87c3e1d0e874361b0c86432170b85c2e150a8542a150a84c2613088441e0f078341a0d068341a0d0582c16090481c0e07038140a050180c060301803fdfefe7f3f9fcfe7f3f9fafd else 0x92c964b249249247239148a4521904823f1f8fc7a3d1e8f47a3d1e8f47a3b1c8e46e371b8d46633198c4622f168b45629148a45229148a45229148a44e25128944a251188c46210f)) else (if k < 141 then 0x9c4de6f379bcde6f369b4da6d369acd2693399cce6532994c6633198cc6633097cbe5f2f97cbe5f2f974b65b2d964b2572b95cae552a94ca65328944a251289449e4d26934964b25 else (if k < 142 then 0xa5d2a954aa552a9549a4d269148a45228f47a3d1a8d45a2d168b45a2d168944a25128944a25128943a1d0a8542a0d0281409fcfe7f3e9f4f6793c9dcee773b9dcee773a9d4e67138 else 0xaf57abd5daed76bb5daed72b95badd6eb55aad56ab55aad566b358abd5eaf57abd5ead56ab55aad56aad56a954aa552a954a9d4aa552a8d46a150a853e9f4fa753a9d4da6532994b))) else (if k < 146 then (if k < 144 then 0xbadd6eb74b9dcee772b95c6e170b7dbedf6eb75badb6cb65b2d76bb5daad56ab55aad369b4da2d168b459ecf66b359acb65b2d92c964b2592c964b1d8ec562b1586c160b0582c15f else (if k < 145 then 0xc4e230f87c361b0d86c2e170b84c26130984c1e0b0582c160b0380c06030180c05feff7ebedf6fb7dbedf2f77bbddeaf579bcde6f178bc5e2f178bc5e2f178bc5e2f177bbddeed76 else 0xcce673198cc65f2f97cbe5f2f96cb65b2d96cb6572994c9e4b2592c964b2591c8e472190c863f1f8ec763b1d8ec763b1b8dc6e371b8cc5e2f178bc5e2b158ac562b158ac562b1389)) else (if k < 148 then (if k < 147 then 0xd6eb359acd5eaf55a9d4ea753a9d46a351a7d3e9f4fa7d3e9f4da6d36974ba4d269349a3d1e8f47a3d1e8f47a2d0e8741a0d067f3d9ecf6773b9dce673399cce66f379bcd66b359a else 0xe170783c1e0f0783c1e0f0783c0e06ff7dbedeef77bbdde6f379bcde6ef75badcee371b8dc6e36fb6db6db6db6daed76bb4d9ecf65b2d96cb65b2d96c763b1d86c35fafd7ebb5dae) else (if k < 149 then 0xe9f4fa5d1e8f47a3d1e8743a1d0e7f3f9dcee773b9dcee6f379bcce673399cbe5f2b93c9e4f2391c8e472391c8e47238fc7e3f1f8fc6e371b8dc6e371b8bc5e2f1389c3e1f0f87c2 else 0x1e0f0783bfdfeff7fbfdeeef77bbddeef77bbddee773b9dbedf6fb5d9ecf67b1d8ec75fafd6eaf57abd5eaf53a9d4ea753a9d4)))))) else (if k < 175 then (if k < 162 then (if k < 156 then (if k < 153 then (if k < 151 then 0x984c2613098482412090442211080401e0f0783c1c0e068341a0c06030180c0602c140a0482412080402010070381c0c06028140a040201008040200c0402010040201000000000 else (if k < 152 then 0x148a050271389c4c251289048241209048241188c462211084402010080401f0f0783c1d0e870381c0e06c361b0d86c341a0d068341a0c86432180b85c2c160b0582a150a8502814 else 0x1d8e872391c8e472381c0e06e371b8d86c361b0d46a351a0d06833198cc6633190c86432188c46231188c06030180c0602f178bc5c2e170b85a2d160ac562b150a85229148a45229)) else (if k < 154 then 0x271389c4e271349a4d269349a4c2592c94492492090482412090482391c8c46231188a45221108843211088441209048241200fc7e3f1f8fc7c3e1f0f87a3d1e8f0783b1d8ec763b else (if k < 155 then 0x3218cc66231188c26130980be5f2f978bc5d2e170b85b2d96cb65b2d164b2592c964b0572b95cae572b95cae562b158ac552a950a8542994ca6532994ca45229148a2512813c9e4f else 0x3a1d0e673391c8e471389c4e070381c0de6f379b8dc6e369b4da6d369b0d86c359acd66b359acd66a351a8d46a349a4d269341a0d068341a0d06833998cc6532994ca6432190c864))) else (if k < 159 then (if k < 157 then 0x42a150a8542a1508844221108844221108844220d068341a09048240a050280401fcfe7f3f1f4fa7d3e9f4f87c3e1f0f67b3d9ecf67b3d1e8f47a3d1e4f0783b9dcee763b1d8ea74 else (if k < 158 then 0x4ca6532994ca6530974ba5d2e974ba5d2e964aa5528944a24d269349a4924914824120904823d1e8f47a391c8e46a35188c46231188c45a2d168a45229148944a25108843a190c85 else 0x562b156ab55aa954aa552a954aa552a952a954aa150a7532994aa552a954aa552a954aa552a9548a45228d46a35128542a150281409f4fa793a9d4ea753a9d4e271389b4da693299)) else (if k < 160 then 0x5fafd7ebf5fafd7cbe5f2f57abc5e2f178bc5e2f176bb5d2e572b85badd6eb75badd6eb75badd6eb65aad568b359acd66b3592c964b2592c962b0582bd5eaf572b95cad562b158ac else (if k < 161 then 0x6bb5daed66ab55aad46a34da6d369349a4d168b45a0cf67b3d9cce66b3198cc6633196cb65b2994ca6532592c964b2590c763b198cc6633158ac56231186c361b0982c16030180bf else 0x753a5d0e8743a1d0e873b9dcee673399cce673395cae472391c6e371b8dc6e371b89c4e170381bedf6fb7dbcde6f379bcdd6e371b6db6db6db6db6db69b4da6d369b2d96cb61b0d8)))) else (if k < 168 then (if k < 165 then (if k < 163 then 0x7ebf5fafc7e3edf4fa7d3e9f4fa7d3e9f4fa7d3e5f2f97cbe1f0f77bbddecf57abd5e8f479bc9e4f2793c9e4f2793c5e0f0783bddeef773b9dcee773b9dcee76bb5daed763b1d6ea else (if k < 164 then 0x8843e1f0f87c3e1f0e8743a1b0d86432190c86432190b85c2a150a85426130884422110783c1e0d0682c160b0481c0e070381c0a030180c06030180c060100803fdfeff7f3f9fcfe else 0x92c964b259248e47239148a45229148641208fc7e3f1e8f47a3d1e8f476391c8e46e371b8dc6e35198cc6633198c45e2f168ac5629148a452271389c4e27138944a231188c422110)) else (if k < 166 then 0x9d4ea73389c4de6f379b4da6d369acd6693399cca653298cc66330984c2612f97cbe5d2e974b65b2d96cb6592c964b2592c95caa552994ca65128944a24f2793c9e4f269349a4d25 else (if k < 167 then 0xa652e974ba552a9549a4d229148a45229148a45228f47a3d1e8d46a2d168b45a2d168b44a25128944a1d0e8742a150a8541a0d0681409fcfe7f3e9ecf67b3d9ecf2773b9dcee773b else 0xb057ebd5eaf576bb5dae572b75aad56ab55aad566b359acd66b157abd5ead56aad56ab54aa552a953a9d4aa351a8542a14fa7d3e9f4fa7d3e9f4fa75369b4da6532994ca6532994c))) else (if k < 171 then (if k < 169 then 0xb95cae371b8dc2e170b85bedf6eb75badd6db6db2d96cb65b2d96cb5daed56ab55aad369b4da6d369b45a2d168b459ecf67b359acd65b2d96cb64b2592c964b258ec762b0d86c160 else (if k < 170 then 0xc2e170b85c26130783c1e0b0582c16070381c0603017fbfdfeff7fbf5fafd7ebedf6f97cbe5eef77bbddeef77abcde6f379bcde6f379bc5deef76bb5daed75badd6e974ba5cee772 else 0xcb65b2d96cb65b2d95cae572994ca64f2592c964b2592c8e472190c863f1f8fc76371b8dc6633198bc5e2f178bc5e2f178bc5e2f178ac56271188c46231188c46231187c3e1f0d86)) else (if k < 173 then (if k < 172 then 0xd5eaf55aad56ab55aad4ea351a7d3e9f4fa7d3e9f4da6d36974ba4d269347a2d168b45a2d0e8341a0cfe7f3f9fcfe7f3f9fcf67b3d9dce673399cce66f359acce633198cc6632f96 else 0xe06ff7fbedf6fb7bbddeef77bbdde6f379bcddeef77bbddeeb73b9dcee773b8dc6e371b7dbedb6db6daed76bb5daed769b3d9ecb65b2d96cb65b1d86c361afd7ebb5badd6eb359ab) else (if k < 174 then 0xea753a9d4e9f4fa7d2e974ba3d1e8f47a3d1e8743a1d0e7f3f9dcee773b9dcee77379bcce5f2f95cae572793c9e4f2391c8e3f1f8fc7e3f1b8bc5e271389c4e1f0f87c2e170b83c1 else 0x1e3f1f8bc5e1f0f87c3e1f0f83bfdfeff7fbfdeeef77b9dcee773b9dcee76fb7dbedf6fb5d9ecf63afd7ebf5fafd6eaf57abd4))))) else (if k < 187 then (if k < 181 then (if k < 178 then (if k < 176 then 0x90482211088442210080401e0f0783c1e0f078381c0d068341a0d06834180c06030180c06030160a0502412090401c0e070381c0e060301408040180c0603010080401008000000 else (if k < 177 then 0x128944a241209046231188c46221108842211088440201008040200f87c3e1f0f8783a1d0e8743a1c0d86c34190c86432190c86030180b85c2e160b0582c160a8542a140984c2612 else 0x1d8ec763a1d0e8743a1d0e470381b8dc6e371b8dc6e361b0d86a351a0cc6633190c86231188c06030180bc5e2e170b85a2c160ac562b158a8542a148a45028140a04e27130984c25)) else (if k < 179 then 0x25928944a25128944a2492492482412090482411c8e472391c8e46231188c46231148a442190c8442211088442211088441201007e3e1f0f87c3e1f0f87c3e1f0f87a3d1e8f0783c else (if k < 180 then 0x30984c0603017cbc5e2f178bc5d2e974ba5d2e970b65b2d164b2582c160ae562b158aa552a950a8532994ca65329948a25128940a05028140a0502813c9e4f271389c4e26934984b else 0x3a9d4ea753a1d0e672391c8e472391c8e471389c4e270381bcdc6e371b4da6c361b0d86b359acd66b359acd66a349a4d068341a0ce673399cce6733198ca6532990c86431988c462))) else (if k < 184 then (if k < 182 then 0x4622d168b45229148a44a2512884421d0c8642a150a8441a0d068341a090281401fcfe7f3f9fcfc7d3e9f4fa7d3e1f0f87c3e1f0f67b3d9ecf47a3d1e4f2783b9dcee773b9d8ec76 else (if k < 183 then 0x4d26932994ca6130984c26130984c26130974ba592c964b2592c954a251289349a49249249245229148a452090482411e8f472391c8d46a351a8d46a351a8d46a351a8c46231188c else 0x582bd5eae56ab55aac562ad56ab55aa954aa552a952a954aa550a853a9d4ea6532994ca552a954aa55228d46a351a8d44a150a8540a04fa793c9d4e271389c4e271369b4da6d369b)) else (if k < 185 then 0x6331588c46230d86c36130982c160b0582c1602fd7ebf5fafd7cbd5eaf178bc5daed76ba5cae572b85c2e16eb75badd6eb65b2d96cb55aad568b45a2cd66b3592c962b158ac160b0 else (if k < 186 then 0x6bb5daed76bb59acd66b355aad469b4da6d269349a4d269349a4d269349a2d06833d9cce673399cce66b359acc6632d96cb6532994ca6532992c964b2590c86432190c863b1d8cc6 else 0x76bb5daec763b1d6eb75ba9d2e974ba1d0e873b9dcee773b9dcee773395cae572391c6e371b8dc4e271389c4e170b85c2e170b81bedf6f375badc6e371b6db6db6db4da6cb61b0d7)))) else (if k < 193 then (if k < 190 then (if k < 188 then 0x7f3f9fcfe7f3f5fafc7dbedf4fa7d3e5f2f97cbe5f2f87c3e1eef77bbd9ecf67b3d9ecf67abd5eaf47a3d1e6f3793c9e4f2793c9e4f2793c5e0f077bbddeef77bbddeee773b9daed else (if k < 189 then 0x87c3e1d0e8743a1d0e86c361b0c85c2e150a8542a150a85426130884422110783c1e0f0783c1a0d0682c160b048240e07038140a050280c06030180c0201007fbfdfeff7fbfdfefe else 0x92c92492391c8e452190c8641209047e3f1f8fc7e3f1f8fc7a3b1d8ec763b1d8ec76391b8dc6a351a8cc6231188bc5e2f178bc5a2d168ac562b1489c4e271289446211088442210f)) else (if k < 191 then 0x9dcee753a9cce673389c4e26f379bcde6f379b4d66b359a4d269349a4d269349a4ce673298cc6612f97cba5d2e974b65b2d964b2572b95cae552a94ca65328944a2512793c9e4d26 else (if k < 192 then 0xa753a9d4da6d32994ca5d2a9549a4d269147a3d1e8f47a3d1a8d46a351a8d46a35168944a250e8743a150a8341a0d068341a05028140a05027f3e9f4fa7b3d9ecf67b3c9dcee773b else 0xb0582c160afd7ebf5fafd7abd5eaf576bb5cae572b75aad56ab359ac562b157abd5eaf57abd5aad56ab556ab54a9d4ea753a9d4aa552a954aa552a8d46a350a853e9f4fa753a9d4e))) else (if k < 196 then (if k < 194 then 0xb95cae371b85c2e170b85c2e170b85c2df6fb75b6db6db6db6db6cb65b2d76bb55aad569b4da6d168b45a2cf67b3d9ecf67b3d9ecd65b2d92c964b2592c964b1d8ec561b0d86c160 else (if k < 195 then 0xc361b0d85c2e130984c1e0f0782c0e070380c0602ff7fbfdfafd7ebf5fafb7cbe5f2f97cbddeaf579bcde6f379bcde2f178bc5deef76bb5daed76bb5d6eb75ba5d2e974b9dcee772 else 0xcc65f2f97cbe5f2d95cae572b95ca6532994c9e4f2793c9e4b2592c96472391c8e472190c86431f8fc7e3f1f8ec763b1b8dc6e371b8dc6e33198bc5e2f1589c4e231188c3e1f0f87)) else (if k < 198 then (if k < 197 then 0xd76b75badd6eb359acd66b357abd5eaf55aad4ea753a8d3e9f4fa6d369b4ba5d268f47a2d168b45a2d168b45a2d0e83419fcf67b3d9ecf67b3b9dcee773b9ccde6f3599cce673399 else 0xe1f0f87c3e1f0f87c3e170783c1e0f0781bfdfefb7bbddeef77bbcddeef77badd6e771b8dbedf6fb6db6db6bb4da6d367b3d9ecf67b3d96cb63b1d8ec361b0d86bf5fafd7ebf5fae) else (if k < 199 then 0xeaf53a9d3e974ba5d2e974ba5d2e8f47a3d1e87439fcfe7f3b9bcde6f379bcde6f379bcde6f3399cce5f2f97cae572b95c9e4f2793c9e4f2391c8e3f1f8dc6e37178bc5e2f1389c3 else 0x1e1f0f87c1e0f077fbddeef77bbddeeef77bbddeef77b9dcee76fb7dbedf6fb7daed76bb3d9ec75fafd7ebf5fadd6eb757abd5))))))))
noncomputable def rank (a j : Nat) : Nat := ((rankBlock ((if a < 4 then (if a < 2 then (if a < 1 then 0x0 else 0x19) else (if a < 3 then 0x32 else 0x4b)) else (if a < 6 then (if a < 5 then 0x64 else 0x7d) else (if a < 7 then 0x96 else 0xaf))) + j / 64)) >>> (9 * (j % 64))) % (2^9)
noncomputable def wordBlock (k : Nat) : Nat := (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0xdf7061ca8e6c3a1888becc3f3706568f0efe2947d109a8be6a51469a80db5d6b0042585dec0899f445662526deeab09787b10ad8103e5488ca90d74e0f0b1371d0ef0875244b93768ca02fbb6dc7910c100bfa63769aa0d33fec9044755b2188504451c02b35317fbaacc7710d4b0770e431aab0cf3267f463f1c0b2082b6c57ec90ee4b934c3c87510e87885460d53ac0cb2804507f8074b888069451c1bbb12f88e30e87310d43327ea985fab0c71e433e975a374787e1bc57ec3fa54d6dc61f07110e892548f2934ac0c3166ec808b0b30c87bcec5e15cd4bbe944c9446f10fd407f5fbdd8ad0bf0fe6e2baea78ac07980c643eb4a98f492e1cc6d111224ab710acdae0bb0a068c4996d3678773346a67483ff1c4c51706b112724427317c3af0b70577eb40b8c480874e54708f32fba00590e2c69113c5b89792487b00b302ea784085661d87297c76b61d2049f1046c4671151e88b129ba6b10af02665d8354a4cb8704ac709037a7c186e092065113c030ef6e535b00ab060e83ac75ec7e06dfcc76b406ffd6c801110631152a24bd97813b10a70a6c242625060f06baf470909264e9cdcaa8461113be2e5656ba3b00a310f04f99cd844106960c76b2f3ba59cb4fe7c5f115304f690b462b109f18e8b75438c1fc06712c7cd49af1a667756285d116a6aafd32644b209b2317866991b83d864c5482f526f5458cbe99c5b118238d82ea6b0b309730491910be6aa3062774891431971bc829bf459119a980c115426b40933f02f5b479a5fa06029c8f327813f3bc506bc5711b34264842d52b508f50123435c970b085ddb4954f93dfdce62f6905511cc60e8969fbbb608b61eb053be565be85b8d49b6c4ae283a9f93a45311e5a71a8b5e79b70877cc30c220868b78593fca184824a3a6a3c15c511200c4714a3afeb80839f77e6568f58b9056f24a798cb4849f8886d04f121d9988273420b907fc3143a10955b97054a4ca184f606fd29c6aac4d1200901e19d1cab807bec40d429fa3bf5052574a79603251a491ad3c4b121ee3c0c06122b907817564951a92ed90500a4ada61bd5b04365b9849123dac147104abba0744362ef2c84d0ba84dbccb3b5b8edeca75920c47125cb013f4f4adbb0707163a0ca7e045804b6ecb9c45c00477c83aa445127c2e2bd282c3bc06ca363e7c698e337049314bfd0ff47f340d88ac43129cac13b510a9bd068ddc892b0e6f7d3846f34c5d9705da7eb928cc4112bf5d9c2d687bbe0651943f87d9341ba844b5ccbe15615eb6731e943f12e25b035ebfd2bf0615b7b73d86d265604277cd1e5ddc367cc03ebc3d13073c53e6beabc005da39860c2e6c1898403acd7e772b81c60faa1c3b132ddab993c65dc1059f329801e9248ea03dfd4dde54d93985cfb418391356c9ef76ac4dc205646a013c7efe08c03bbf4e3e135b4ed7ff3c0c371380fd0958032dc30529f79a7dd2bdede83982ce9da6c560cb3b8e703513ad00799cc88dc404eff64d4cdc2c6f7837464efd01a2abe3a092a03313db83a7946cfbc504b63bfc32b30a89b835094f5c3901eb954dca7c31140baac75e40f8c6047ce44fdb3e2e445832cccfbb3f0ec9ecd832242f143e322e33d141c70443d9dec4cc3308a0308ed01a1e7e07c2f215042d1472aab304e173c8040b049545409348402e50d078e3597a25de3a382b14a8846a3c9fd2c903d24a66577ad362b02c13d0d79aa7a3a5da71fc2914df15c9847531ca0399e3bfb4b00940e829d6d1362831a7a85bc7dc271517ecb6336ac2cb03628e51056eaba01827a9d1942d1fb1e626dcc0251558e047949729cc032b7ae3488c7e0140257c51f2110d42f459f0ac23159bf474a62571cd02f4cea214b862e690234f524fc1648f7b83c2802115e27fe440bd01ce02be8f06f0bae357902121d2ad3b68d4175fce801f162ce3450401e0cf028965e17c731d5e981ef4d30a2a3240d85f0f781d16821c320a551ad002554dd38cfd79dcb81cc7d366906feb304d14e41b16e37d31a8f41bd10221998ac3490136601a9bd3c2c4cb02a7a5ac84191749bab2a88dded201ee84a9f6369fbb28186ed41ea9721bcdf2ae9c1717b83ecc8f83f1d301bba7cd8e3864c1a01642d47a7217026a2c6fd4151829d36e0ed993d4018acc9ebd622e93e81426d4d539e51d7263caa41318bbc92ac79496d5015a3bbfcc3f450b381209d52fdc8b48a0f4d2f8111953239fd78b21d6012a481dbfc121d7400fedd58a3093017d22b0e80f19f692117a5625d700fb5996f1c4acc2480dd1d5e4020d1b18797f580d1ab03997a4661ad800ccca0f4e15b479900bb5563da4079f8d11e7ac0b1b72b19db8264bd900a0658d4d78945ba809995696307f5278be3a94091c71b29cb9254cda007484b016843b6288078c56ee7b24a09006faa0071d81a19dc9144edb004a6ab2c6319ea1e005805745e259fb56719e68051ed5323258554ddc0024990211ca97ed380385d79b25690827113ba403211929227c94bddd000000000000000000018ad7efcc20c3a979752c0123bcca1fd8f3c0de000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1f123bcb3565e147a922b13696a735303db91bf4fd0ee9dc984e8cab861ecb4463699cb37029205336fc7d1fc8bf6c4db8fb0ef3109d56ff6c871e845f78f552b5ed691df4b76249cbb581875520f90efc5a0043bc34881e3d8888c44a1eebb91b9536fc841cea601fa134f70ef300555dd9a5871df6baf7b943e609c91936b762451c2280585834f50efc64fac62a5e881daff21a6268ff2cc916d8b7c803c1808ae80cb8f30f05cf2720574f891d694f3f7a2d11b201147b382daf65a745fb101cf10f0f6679965b488a1d22c95ec52af1ed01121db8934c8cb46427389cef0f1920c8da7d2e8b1cdc5222e5fd9aa1a10fbfb8f8e2615697ef2450ed0f22ecf6eec5e68c1c95dfce9e6fcb2be90d61b95e75c22cfbf32530eb0f2cbf28933cd48d1c4f8b27b3c4412fd90b02b9c3fa4c54eed46944e90f36b60ce688b18e1c094581278024afa108a43a2977564dadfeef68e70f40bfb22b58d18f1bc309ea91deaefc29064639c3ff54504027e298e50f36a964dc6c538e1b7cd360ba8ffe42d103e7ba2974cfee849c854ce30f40c6122ff73f8f1b36a6f9fa08ac231101893a8ee53a016561db34e10f4aef97d81426901af089e01a44ef5e00ff2b3a297c765ee6674598df0f40b2900b97368f1aaa7c3096de8d6170fccd3a8edd84d336b489e4dd0f4b036573d613901a6473ab288c61a848fa6f3af43bfe3cfce6ac7cdb0f555ae5cbbdd6911a1e852a9d3f530720f8113b598d7535408a4314d90f5fd43fc421ab9219d8b65478e3069138f5b33af44bd3707547d50cd70f55311dfc0f63911992f78305e8423e10f354bb598572dc8fc644a8d50f5fe9a1a6206492194d6983ad96f508d8f0f73af4643c7dca0376f8d30f54eee81d4526911907e1039517545b60ee98bb5982b33ca6f013bcd10f5ff12f9611299218c279cf3d26749020ec3b3bbe90841b3c7c3f5ccf0f6b21a8922d4f93187d23754eb79c1f80e9dcbb598b207167f3d3f8cd0f5fd98441f86d921837d86b8092b56d98e77ebaf48b64d7b86447f0cb0f54816073c76b9117f2c113f638389d08e520ba8fa5825fee09ac94c90f48deff1b1ce89017adaf8fbafe8b1b08e2c2ba2ac2898fb416b880c70f3d3421e15e448f1768af9f0c5ac22d28e0643a8f9cb899a3177578c50f48f8bd9f5b6b901723c168dda7046170de06baf46e0a639a12a154c30f54d78a7a66c89116def11743227b9f48dba93b593069e379734868c10f60e3056b94a892169a32eb66c5155b78d94b3bbde9b6844542b054bf0f6d09f219b260931655998861072d96e8d6ed3c22909eb9c152d8a0bd0f7969403faefe941611065767e3db5188d48fbc87346de8f0184150bb0f85d226fe31659515cc85d992c7b37a08d231bcebcee3861b487314b90f925831a8567a96158824e8be1752d750cfd3bd505992a310950a74b70f9f10025cc65b971543fe03b0438f2d58cd763db4c73bdc97932570b50fac256c6958ef9814ffddac05a6818c68cb183e19319e6483363becb30fb9459225c56d9914bbe516f752659d00c8b9bdb4db1d2abc0c1124b10fabe38d3bc7a09814780e3db0ed820788c65b3e1920c0808b9a21e8af0fb97e783dbf049914343e34c614d5ba48c3fdbe7d62fba8950c8e88ad0fc724feb847d89a13f09095c6a2f54ba8c1a03ee19401daeb190bd8ab0fd506bcac3e169b13acf7e4acde262510bf42bf45ba911a6a9ce524a90fe30cfb7433229c13696639c7064e7ec8bce53fa9dd9d3ff3a4fe48a70ff11f8ffc4ed79d1325ff37923dd7f708ba87400deb550cf4fc882ca50fff7df8457fbb9e12e2ade03713217478b829c071ee376d27740f74a3100e038020bdbc9f129f6b1ba1d4adac00b5cc40d5e9d06a63ca39b0a1101ca3943cd963a0125c6b3c10064fced8b36d4139c3f6e5e8156e509f102bbff89563bfa1121982276e1e5b9ed0b10ec19d92b7e9792bcc5c9d103b07a7e2cdefa211d6a0ba4c1bd6d0e0aeb142015da52d178a79549b104a5dfcd70080a31193ceb245a43272a8ac53426520dfe2f078ee74991059d1f1f97824a411511bce77c540fa98a9f5c2c8d4887c7d0df07c971069828415c8cca5110e8096679508e2d8a797c32c7c5b373246426095107961c79a8704a610cc0d7032d47c46a0a54a43901025042fa8d5fc931089915344cb2da71089a265de970a81e0a2fc432c80692773d3c088911079515754ca2aa6104747ac1dbce6dbc8a0adc39007fcba7e01d91c8f1089b298c96ebca7100505aa47de7194989e5fc32c8cc51cf1ab02708d10791e6c7d8862a60fc2e516419eb84cf89c11438ff745d2aea3ebc88b1089f8711925a5a70f80f7b2b3a0b833d099c243f3482e4c4ac03de889109b3fa58a43d1a80f3f1ba91da9765fc89773c4569069c9e37d6d748710acac7c5c0c24a90efd59eddab922c8689524c3f3555575ce376eb085109b05fa99f638a80ebba10aba676a22e892d7c4568bfdb8943006ec8310acc00a872088a90e7a02eb457ba7edd89088c3f362b74b8132b95081109aca48afad68a80e3876d5d9c178b0e08e3a445682f8b3fb669d547f10ace8b7ce52e2a9) else (if k < 3 then 0x314095a8074ee78bb9bd2d2b5bfbb08ce5268b117d0e172e19e2f02c6a30f67d4ef5e2088aa9babdabc36213c838b252297b0e1d6787c2b2b56b30ac6813368569cea9b84eac2ac6e85a841df6b5790e23a3627481f56c30625915c0e244b241b5e02bc36532ed156f356d770e1d62a86ee3ce6b3018537ee61e89f959b3712c2ac2350d1468d86d750e23aabfcafaad6c2fce5a8221cc740559b102ac9218ea21da9018f5730e29fcc416b9996d2f8467d9e23f2e1309ae93acf96c74f43e4f58a9710e3053caa6cf656e2f3a785dc6ec0969a1ac242d60be69b484fdf3ed6f0e36ad5554631a6f2ef08f3dbcb9be1dd1a9b62dc80d306c3b3fe0596d0e3d0bee3f7656702ea6a94da17099c8f9a747ae2f5a5f2c7cee514d6b0e436d114f560b712e5cd36058c9ef2fa9a4d9ae969f8c836d5fe479690e49db05b4e6fc722e1300aaafdd21d5e1a26aaefde31e0a80e2d7e9670e504b908f9908732dc94b2473bd6271619ffcae96ae2439d3e6f295650e49c35c823a3e722d7f9c2917ce0171199d8dae2f7c6fd93f1a3f5d630e4335ceb97780712d35f7081f63a24b799b1fadc84fa8aa6cce7979610e3ca029d3ef00702cec65c0a1676f91b198b12e2f72831c08041ce55f0e434639766fc5712ca2e88459766030e196432dc859ae45726039695d0e3c8f6c6bde01702c5978c0fd4ff887e193d52e2f6bc6a622b0546d5b0e4351918a25de712c1013274a9c6642919166ae9678ca321995bd9d590e4a1c51ff4f56722bc6b45b3c1a6860d98ef82e2f6f2d783b7a99ad570e434bc86d7626712b7d58f82c577106918c89ae967715b2ba128d59550e4a1f3a417753722b3407d8da4e57ffa98a1bae2f744f571869d6d1530e434300b1a459712aeabd98b486ffa57987ad2e9673a61c99324a71510e4a252155fb25722aa17db26f25137361853eaefd6dcff1e744aa054f0e51102fbd6023732a5852a86fecefbbc182d02f645d8ba42072cc5d4d0e580d5fdf029b742a0f35a5156eb742198061aefd74d344443a5c754b0e5103e41732547329c61fae50dc1239717df3af645a05592aa9274d490e581395f9927c74297d2294f730e087397b852efd8141f9b7f41b1d470e50edcf52aa5c7329342ca4977bbf2a117916af645670dc2fa11039450e5819fe8150bb7428eb417dc11f18bc1976a8aefd86a6be6431a629430e50e41cde34e07328a259f2abc948bb09743aae96b8aa811c2d728d410e49aaf9e8acae72285979a3fe2b7356a171cc2efd83088a88346b493f0e50eaa85c421a732810a7e1e041a132096f5dae96bff0c8f62f25e93d0e499dbf16b4587227c7e11aa5c92d86f96cefaefd7d8b18cf8541f53b0e50f4b456531873277f255d7584d5d2816a81ae96c575ce103d34a5390e4993974f51ea7227367104cba793092968132efd79d8d59bfadfd9370e50fb89312cd47326edd3030b560fd14165a52f6423106861d8c251350e5878465cc8567426a538c08a1ce8231963372fcaca685b9b88dfe9330e5ff8861ee64875265ca9c65980765df960c8b0316c1c2686de0901310e6783617faf1a7626142624797f61a3d15e59b0980823c92484aca12f0e6f18f6aaabef7725cbaa1bc9498cc2b95bebb0fea05ed3dc8b63b12d0e76b5c35f1c94782583450a569207df41597d31652d1e3fd56a1bf52b0e7e688a065ec579253b02e93ecf653739570f31cba8657e53d7b67d290e863d399b2fa27a24f2c4b3747086767954a0b23221b71620635d65270e8e15c035f4f27b24aa8e5a0c1a3918a1523231cbac53af58207b65250e86358037ed027a246263d9c57ec2d5794fc332321bca8542f7e385230e8e2172f973277b241a4941296b549dd14d553298834d85e9cb45dd210e961d353a40ba7c23d23aab302c81fde14af632fee4cf352650dbe11f0e9e24fcc38dbd7d238a404204f04eef814897b3653c3a7d6186a9191d0ea6411e5808c87e23425621a484bab4214637b3cb8b8160346d0cdd1b0eae6dd2d309747f22fa808b4e8bbcee6143d9b431d0833dce0835c1190eb6af9f2748cd8022b2bb89b440450419417bb4980d3abd90e070e9170ebf029a5fa28c81226afedf6cda25fae93f1e34fe45c693e10c3b81150ec75e47f7bf058222234ec8870c4f66f13cbfb5647808b96513cb85130ecfc72367dcfb8321dbaf951f386bb6213a6234fe4e3852de05c009110ec74c7452a1cb82219418e0e804eefa593803b49828a784a72b2f110f0ebec8bef5239381214c866fade39f30f935a534fe4c16d454ef59c90d0ec750feaebf86822104fc8b4382a845e9334635646b3fbc2287155d0b0ecfe261b737358320bd90dc75f713970930e835ca7b4dd5856db2d1090ed8945cc1b60a84207632434e7346a5b92e8a363084d11be470717d070ee1549c33820485202edc6f33271143a12c2c369689f1dc27a7688d050eea1e78b42d65861fe798423c90c365a129cdb6fc863f0a0fea9d95030ef2fbcf3cd11d871fa06a5d8994ee0161276eb6969515fdf4e3b861010eea05a570b22b861f5940f52d349253e9250fb6fc8400dec22dd528ff0ef300d7032ac987 else 0x44193e9cad68e44eea58d8a196b4058eec7da389fd0d9d5b34185f085243ccdc4123a4c4d90a5669212e28a1176d51b585fb0d98ae48c9ac7451438080ec0f995b3fc253fa20c5a0bfdaca80b5cdf90d93fd40988f275043342ca3a209f2d85a518b212e251ac42f51300df70d98b26ceed7b85142e7df6e16ac67a6624f1c2196a5ec3c7b330f95f50d9d6bc4c0574052429b96f348bc139b7a4cae21ff24605610795b8df30da227e85652b453424f5f1c39687c21ba4a3fa2679a829057615ef5f10da6edef62b91d5442032c0c9e4908c4fa47d0a2d00e4110843753e1ef0dabb6d15025205541b6fb61cfc555f5024560a33880cd2a632d0271ed0db08121f64eee56416acf82c1a128224a42f223a0f0f36412603255eb0db54e52a2434e57411ea60aa81d5d2eba408324095fe6237161f2a9e90dba1cf49cd13b5840d288a033813f60a23e14a471c8d2105c8d203de70dbef2da34bd705940866da10f4b868e023ba5a4da3088551485d019e50dc3ca365c269b5a403a5ec58283e829b23936a542922cce157148cde30dc8a8f0ad3aad5b3fee5259b1d6812dc236c725aaf2996909410d55e10dcd8926eb96235c3fa24d418c6c0aecba3458254295d6a3b6e9b9bddf0dc8a4777311de5b3f56546e81b3b788e231e8a5aaec76dbb02fb239dd0dcd90adfbde025c3f0a5e11f3425413e22f7a261341dbd585fdb341db0dd27e68b6a7955d3ebe6f1d6982debad22d0b267b938ccd02d4a655d90dd770b5a790615e3e72851cb4d1cdda4a2a9d26e3e2c3d9f8795d1dd70ddc66137565f65f3e269d9711746a764a282e267b94ca55acab7809d50dd76f2bcbcfa75e3ddac2845bd8ee141a25bf26e3dc8a631785efadd30ddc6dd328b39e5f3d8ef90025b68c10da2350a74c1b8330c5d337d5d10de1777cb0dbc3603d433ea744cf11991220e1a6e3e4200db4f9c8ddcf0ddc643cad0d535f3cf791089e6411ba8a1e73267bb31a07e25da685cd0dd748e334e6de5e3cabf2cac2b340fe321c05261389c4676cd91545cb0dd223af35f26d5d3c60571feafe641a121996a67bb1d085e463cdddc90dd74a8b544b565e3c14c09d98c67c87721728a6e3d748619d73ddb1c70ddc74bae6dd875f3bc931de50a5554fe214b9a74bf8deb84b23c005c50de1a3efbcf701603b7dad8430359bc0ea124b27b415427b201cce09c30de6d9e585270b613b32363b9d058b27ba0fdd281c2b1d7755416125c10dec18656310cc623ae6c6d4aa365446720d6ea7b419334b5089bd6dbf0de6d4b8620451613a9b5a0ffcda92a80a0affa81c29cc549b86d32dbd0dec1a215f8683623a4ff29275ceb579620891a88437c1cabe91b105bb0df16305c5d5a9633a049da99150a1098a0622a8ec3c6cef9ab82f7db90df6b83ea9fb936439b950c484aa9d950203b429543d16288ad63049b70dfc12d204ef4d65396e0beb5fa28674aa014628ec4072e369ae6d09b50df6b2d968e524643922cc740240f437f9fed7a9543a6544b793d1e9b30dfc1670e9bf666538d795162062e04f39fc6929bc304ae843ba0cd1b10e017f7ff0882266388c606d3b396b2689f9fa2a2424d60d7590e7b5af0e06ea63f11fd367384133e8cf75db2481f78baa8c154ef5f4752f41ad0e0c5ace5841556837f60cd6a848bb8e81f51daa24278f2fc0c9312dab0e06e6aebb1a136737aaedf6e2182c1aa9f2af2a8c1135c5762d31a1a90e0c6067ad901968375fd1d47068a22339f0402af3f97db0eb0e73e5a70e11dc00f60470693714c635cab345d9d1edd12a8c1977ab73441c1da50e0c550a7075306836c9c8748a19beaa41eb62aaf3f28efe5d23fa6da30e11e59d8ea69f69367ed310840187ba19e8f3aa8c1da648b3ec4f45a10e0c4f35f84a36683633e612804d1987b1e6852af3ee5bfd2b3faf019f0e11eb7e4ade7f6935e901835962126a71e4162b5bbada433ddf842d9d0e178db3c496196a359e1fc5cc4535a3f9e1a6abc385efbc696a2df99b0e1d31e5bf40e26b35534c2f39515681d9df37ab5bc1edc0525e69d5990e1783b017ca1b6a35087b7042625dc521dcc8aaf3ff57923dc5d865970e11d3756e6d296934bdb0638ccc65a281da5a2b5bbf149fa5de303d950e1787be6d834a6a3472f68619fd115cb1d7ec2bc3763a0baaa499a9930e1d48556cfefd6b3428483222d5c68b69d57e2c2b279ab9db6648d1910e23113e154c2e6c33ddab4bd3da94a791d3102bc37ef0dfc0b123d18f0e1d3bad6f62ed6b33932ebd291fbcec19d0a12c2b176ee7bb3948198d0e232904303fb66c3348b525b66dc682c9ce332bc3806c7bc521e05d8b0e1d397a8808406b32fe41800233a81a79cbc52b5bec62ef0af67921890e17458628818b6a32b3d0d4d60c9607e9c9552bc37eef37bb9bc8fd870e1d3bb25ba53f6b326966220fdaf76631c6e6ab5bef5f2205b0450d850e1741118823466a321f22abfb40aed4b9c478abc36b50deeff0d44d830e1d594de8395e6b31d4e550768700a279c2092b5bf26c69f5fd8819810e173c6957e73a6a318ab4381bfbcb2791bf9b2bc3652f49d8b48c117f0e1d62b3c347d26b)) else (if k < 6 then (if k < 5 then 0x576b8e8c68d1b21312f5d593a7bd6dbdcf6c63f67d0d0c227eefbf6630571d723d1f0470321af355941125cc1553299b867b0d0fe7177acf043156cf57d05a4fd6f47af0d6147a8d392a4a928166790d13ac93643d333256814c87d07b601f12ee5714112d5e32c33ae39e770d0fdfed58747831563346f4485d899022ebd893a7d05dbc17336912750d0c1090762d103055e549031d5d025742e95a1411298d0434934c8a730d0fe391d9d49231559754a730e20f9a4ae6db13a7d5285b59fdbafa710d0c0bf8fd43f330554962374beb780d1ae45b94112897007265c8a26f0d0fe47e450ef43154fb73a0d92cab87dae1dc93a7d7151475e352ee6d0d0c0a1ed136453054ad86f7d1936356d2df5d941127a04adfa3b27e6b0d0fe56c0686f231545fa5e91784e52d32dcdf13a7dce23b3b486a9a690d0c0482d3c1e6305411ce92898b7f1392da60933e970041a1792ab6670d081ee0725cd62f53c3f92f098bd3363ad7e212d55217cf048708f6650d04384ad9177e2e537627b312e7d85982d563926c0f2321156d6786630d004fcd6b9e0d2d532861f93465cf9812d2e512d54c36c2f38e0f46610d043e0d91f0ff2e52da9e36b3ce02408ad066933e884eb5dc9102125f0d082d4528d16a2f528ce64a97ad82229acde813a7be7b7689ed58125d0d0c22536d5bdc30523f325484b2ea390acb699410f2ad32a45593e25b0d101957c77fa33151f184532f48dfc67ac8eb147a23e48ff6771432590d141350e9e77e3251a3dc4b09eb63deb2c66c14e3521f5542514f22570d181043405d4c33515636419d622741a2c3ed954c7f5abe240be4b2550d1c0e345011343451089637593f280e0ac17f15b5a99692d2a7c506530d200f24885e673550bb0238f30f1957a2bf10161ecdcc7887cb66c6510d241620a5a12736506d72428cd4a0f712bca095b5ab9a92cd73036a4f0d200d1c805de535501fe85bf82a7ac64aba31161ecac48fbfa2625e4d0d2419308c3130364fd26aa2dfad3b0faab7c19687e3d7ce9b5e843e4b0d282b726b96fd374f84f5127297d827dab55316f0f8d6b7c32c3eae490d2c41dd5e212b384f3783997c251441e2b2e4175a0bc9e599aa7836470d305a600c2aac394eea1a55bf8903b21ab07517c31aa27684cf06a6450d347718a5796f3a4e9cb73f79d036f3f2ae06182c26644bfe51ac46430d3896ff62142c3b4e4f584a2b64b1df92ab9597c31cb2f22b72ef02410d3474f72647c53a4e01ff8a517d687b9aa927182c234991bc33e7863f0d389a35c4e0ab3b4db4ad04c16ed8f9e2a6b9189526c30c6097eee63d0d3cc2afc89d093c4d67691a2962ffba2aa44918fe22ef0b03a0d5563b0d40f2c8202a863d4d1a2b7a2e866d615aa1da99671bf5bb0f064846390d45262ce502cc3e4cccf20eb32927f7b29f6b19d012e22b5ac543aa370d495bc781e8cd3f4c7fbabe4c06ff7fa29cfc19671d03452c94d48e350d4525111974883e4c328dfda292092a4a9a8e19d00d9a4c842c45be330d49615b4977f93f4be56dfbf9b3beb0c2981e9a38f7d1d3906dc912310d4da46a6b94b6404b98501c211b942a2a95af9aa1e0f872799f52ea2f0d51e89c7bd02d414b4b36819e370bd1a293401b0ac7fc6688ffc5be2d0d562f163ab714424afe1f0aa15bd2c92a90d01b73adee9793b8908e2b0d5a76b4bb2437434ab1124ddecc297eb28e619bdc8e83ab78a97c52290d5ec4143cc362444a6407b8161412a3028bf29c456e054271d130b6270d63129c3403de454a1707ede69edb3c9289841cae48210cc9892a76250d6766f7de08924649ca0a4e3006d5f8e287149d1721279ab2a812de230d6bbc7fc3e4b747497d11052e4e91a4ca84a41cae4a4c673969b5be210d67649d7d594a46493019e8693c34bed282349d1720117c5fb46f4a1f0d6bbdade9c6544748e33674825a36682a7fc59d7fec02226dcfe12a1d0d70217ad0092c48489657659d2469b5da7d579de8b5c047a5d280d61b0d7487b1b351fc4948498c3b56346ec45a7ae81e51758c1dbaec4026190d78f8e6b6499b4a47fcc349f8c36e8df278791eba343b7f1088a1e6170d7d6b57cc815e4b47b001070e7174f34a760a1e5178e3574a6fa17e150d78f52e5ae4654a4763433b8c85105b72739a9eba31ffcaddbe33fa130d7d6dd62b3ea94b47168e665d7d1a99f2712a9f22e6a114fed55b4e110d81eb831f3a624c46c9de101e93b749e26ebc1f8b9902e710a349de0f0d866bb6e18d9d4d467d3d8a2bb1758af26c4d1ff4437c931ee06fe20d0d8af4d905cd9c4e4630a3d4d24575f21a69df205cea8df271fc82d20b0d8f81d9ede4cb4f45e40eadc59a807b6a676fa0c58f582b649384ba090d94117305f69c50459780610d1fa39eca6500a12e30b53a3f1e3996070d98a4f5f6c04051454afb409acdcf8bca629220c593ee4e7917fd02050d940c30bbf1dd5044fe81a65e842a871a6023a12e2af21f3b06c5e2030d98ab99eb2a395144b20efe430ae1eeb25db520c597675ee146469a010d94082b855fad504465a34e5574c41b3a5b47212e277608497176d9ff0d98afa6260da151 else 0x6b206aa9c6d4c4dc4b95948d0ad9e1b518e51e1afd0cd582eeb89e86206ad0e6358afd42371393158ca0bd70e49007986afb0cd259e29600ee1f6a816b42163e97884b90968d0ad521518c7936daf90cd586b2015f41206a31f37c12614c95c38e178ca0bf079d00b78a82f70cd2589f7f37881f69e27d4d403d5923bb8b988d0ad455b8afcd8a92f50cd58753ed290a2069930f172898ace8ab89198ca0c303fa405b39f6f30cd255721a50041f6943a27a2ab6ea0ac3869a0c36b27ec8b25d97eef10ccf22ecd6a19a1e68f442b185ee2c1f93841b8ca0bc99cdb3d8d48eef0cd25a96df5a811f68a4e484df97b367ab819d0d0ac5e6d37c31778aed0cd592e6aad3ec2068559007025ec9a4ab7f1d0ca0c1713242a062f6eb0cd256aecf1f7f1f680643a3ca3a1bb23b7c9e0d0ac1d980f213a33ae90cd5962f52ab542067b6f8e07c8ff8eceb7a1e8d74c171da64414cf2e70cd8d658c4bbc3216767b15e0196977e13779f8ddebf69ca7e0e4b6ae50cdc17d4e216262267186b7c6f1848741b75208e48bc91465a521772e30cdf59fabc89e62366c928ddac8246258b72a18ddec10b327234bd16e10cdc16809827a3226679ecc8895233978b70230d74c8c9ee3d0f4302df0cd8d05a9c52f821662ab8e6f7e04181bb6da38ddebcf169932494fadd0cdc19dd9203632265db89f5307d6569b36b250e48aea0ffe1aee806db0cdf656870b6ff23658c5ff640e98c156368a60eb29dd72a48b7d93ad90ce2b2fdbc6a0c24653d3aed3aae1ec53366270f1c8a9260038ac85ed70ce6029ffdc8322564ee178c3173ba90eb63a88f867679973dd9298ad50ce952f1ccabd626649ef9252ee3f2353b61290f1c8d0f6358d8c89ed30ce6008f9fda4e25644fde113f3eeb66d35eaa8f8674d00dc87876dad10ce954537989b3266400c4a75dd4df893b5c2c0ff05bbbb11a9aacaecf0ceca8c89811012763b1b89a73def262db59ad105a3bf8d8b2ad86eacd0cf002d24f092a286362b3446de2dc1ecb572e90c418da8e4dd4effacb0cf35fad5bb630296313b14bf8133dacfb54af112df40d7bd2c06ff2c90cf6bdf2dacc192a62c4b102d26ae9f883522f9197ce68c14406913ec70cfa1cee05a2072b6275c50d4cb7797b234fb012019e9a36badb16fec50cfd8484cc16222c6226e355161a5a1a434d309197d38768cf2f337ac30cfa188fa683b62b61d80509902ca44ccb4ab192019ce3de63266142c10cfd85fc15512c2c61892be3d481ed748b4832926b63ad6ed59e146ebf0d00f59dce6be62d613a59a051993be58b45b412d52705e2e71322f6bd0d046835b0cb1d2e60eb8c8a5f23a4151b4335126b6644370f2b07aabb0d00f361d3a0852d609cc4a55946114ae340b612d5246d6c9b10b3d2b90d046a7492d4f22e604e0038267c6d37cb3e37126b68002099227732b70d00f1e0f28e3a2d5fff41018398cf5c2b3bb81201ae2e1c8a37564eb50cfd77098cdd7a2c5fb08c423c982d557b39391197f997c66cca1fe2b30cf9f7a1b302ff2b5f61d942da7af8a7c336b9112e45e162c11395f2b10cf67775f0e0052a5f132b8573ed781a5b343a90c494cbfcdd371c2aaf0cf2f4fc723637295ec48693106ac8b03b31bc112e417be13bab1842ad0cf67b5399fd452a5e75ec3ab59bd94b4b2f3d90c49a1901371732b6ab0cf2f04d8dabf2295e2753a810110ce8db2cbe112e4099069999aafea90cf67c1ca0bef72a5dd8c068e69f5f0ae32a3f9197e46f4def8ce102a70cfa0a48e021a42b5d8a30b8b3e8fdac4327c09201867e19e7d9d75ea50cfd9a0a536c2c2c5d3ba661ecd093f8fb2541126b25e030112af812a30d012c2e3ad12d2d5ced23329f7f00f31322c292d4c1ae895710c20ea10d04c1850e60062e5c9ea39976b0dd1c9b2043933e5bb1d05b3ef4569f0d0858777f323e2f5c5029648a3d3639531dc412d4c460a7844f4f9e9d0d04bf18ec0e122e5c01ba0309666bf5531b45126b3279347bcdfa8a9b0d0120d8380d002d5bb34c70dd4ee9216b18c692d4c378fd24abab86990d04bfea90f8f52e5b64e44f25b0bfb71b1647133e51c08b90dca7be970d086174138f9e2f5b167fcfcac78bf57313c812d4c54a2b7f2693d6950d04be43ec3b262e5ac81d223ce6a65a731148926b39bcb1f1979342930d011a3fe246ab2d5a79c393ea85122c730eca12d4c0ba8dbf7df14a910d04c26d0633df2e5a2b6f83be25520f9b0c4b126b3c7bc4f281afca8f0d0117bc3f0d3e2d59dd285352ccfcd7db09cc12d4ba4aad3bc892b68d0d04c8585fdb6b2e598ee4d45db0862f53074d933e3640da67202e028b0d087aa8f9f4ec2f5940a32ec791e811d304cf13a7b14a58138b83ca890d0c2dd46819b83058f2653d382bb39ed3025094112a79d263c20452870d0fe2b6ae7f1a3158a42eb8deba1c5322ffd193a7b500f30dda2b66850d0c2a61ef3475305855fdcaf7813f2b32fd52141127ae994765066e830d0fe550c14a94315807d635d90455227afad3947a95afdb22f651d2810d13a49dd2aa973257b9b0809943ebb9d2f8551411289e88a5a56a6a7f0d0fe46fe077c131) else (if k < 7 then 0x7f28fea8ab1ad8150c356084ba598031795db5b37d0c9afe9b45699e0c7ed8454d40a63519cc32e1852510649950cb7a5f7b0c9db66199f14d0d7e878d4dd6eb48dd643062858fc69b00cb5ddf9f790ca06e9e32f77f0e7e36d963d2b7e6bf4c2de385fa7ac6b5822b35b7770ca3283e8b31270f7de629914abbc9e85c2b6406652ce6ac1d55e83f750ca5e3440ee34a107d9584b25455d5cf9c28e486cfd98cd9ed6c3baf730ca8a2090c16cc117d44e132de96e26a442664873a8583476a02356f710cab6146b1cd40127cf445f5635ca5142c23e507a52d58b7a43d278b6f0cae235bb42948137ca3ad7a76f84305b42164873a86e48ed4efed3b6d0cab6052eec66e127c531d4cf24511eb4c1ee587a5293203cba4c17b6b0cae263af331d8137c0295757bfa995f541c66080fc754718dfd4e87690cb0ef08360d71147bb20f028b5801c24419e687a529e4469f954ceb670cae25bed2315c137b618b59606cc349641767873a8dd8fe8cd9dd67650cab5b7caa74c2127b11091575bc56a2b414e907a52931a6822c77c7630cae263b753eb8137ac08dcf755077963c1269073a9157f3af20be77610cab590aec7ee7127a7013f02c9186aff40fe986cffa319cb28c183f5f0ca88b5cba2fe7117a1f9e46847065ee4c0d6a866565261604df84575d0ca5bc348271211079cf2b6c82e8c9d18c0aeb86cff8c9c965c9d9c35b0ca88c599b5a5a11797ebccbd64c389334086c86656742c07a650783590ca5bab7e28d3110792e5266bab89b2ce405ed86cff6ac00e15001b7570ca88dd7ce6cee1178ddf4c1d2b8bd35a4036e073a7fb5277e5b4467550cab657bdfca5d12788d9888dd16374a0400ee87a5080854ecba8147530cae3da14b76ae13783d4095433bd8a813fe70080f8e38d477061947510cb1174bda93e81477eceb7bd60b4c864bfbf1087a12fc3dac6871374f0cb3f1fabe0bee15779ca0660eea99297bf971080f933aa77ef28fbb4d0cb113b6f54e0014774c582f0f52ae9d2bf6f2887a118cd9e8041ceb4b0cb3f3025da8bf1576fc14482a4023ba73f47308e48db6ff0e65d557490cb6d3da991d321676abd1d1d272bd35c3f1f3887a1245208a965feb470cb3f27db80b3515765b923d5c63cc5efbef7388e48c460e2f2b1263450cb6d4e473d24a16760b586fc9420b4a8becf5087a152892012e5517430cb3f067c1e2c41575bb25e0b48298a43bea74880fa1aa550458cedb410cb1094b5a6dd414756af921f4dcfcdb5be7f587a5311442946eb7573f0cae2012250a8c13751acf4cf62391cec3e575080fa035748e4084bb3d0cb10a5ae8fed81474caa9d896ef746c9be2f6087a0d2656c56b7cdb3b0cb3f63c76ac2815747a8a3e1e18bdc5d3e07708e4772a45cde3174b390cb6e441cbf1de16742a73728cd5ead453ddf8894edcc6c10c68d713370cb9d582b3a8961773da640581af97fdc3db7989b93eb3f93cae8967350cbcc97ab82e2a18738a5612957156a92bd8fa094edd83d08071ac07330cb9d4f713d5ed17733a4c8fa97f8b2b73d67b89b93c7bf91673b1eb310cbccb1ecdc6d21872ea477f3558e2ed3bd3fd094edfbd0c66035fbb2f0cb9d3512ab03a17729a4fd5111eea1d03d17e09b935c8d1201c0ee32d0cbcd01b9d373418724a612655309acf2bcefe0a238756e1b45ffce32b0cbfd0429f324e1971fa75785076f759fbcc7f09b937492cba720f37290cbccefb13bbed1871aa8e4d7c9d6d79dbc9ff894ee97d103090ec13270cb9cc0122b8bd17715aaba866aca9d263c78089b935064dc60f06db250cbcd0af64f57618710acf0ef5712fc933c5018a237d89b900e8527f230cbfd7a66b4f131970baf57d0e00c16fa3c2810a8dc4895f563bc65f210cc2dfc3201ee41a706b1d6f59b318b8ebc0020af80ac6ec1a2c68c71f0cc5e872ffb20d1b701b486ae8b0f5517bbd830b624f7fd7385a638b1d0cc8f249dc7b041c6fcb77f686d357c43bbb048bcc91f0bac44571331b0ccbfddcda29341d6f7bac14cfc8663bcbb8850b6251c92ca1b079e7190cc8f08bbf46e71c6f2be1b9e692035f1bb6068af81265056962d87b170cc5e2a57e71de1b6edc1bf52712c07393b3878a8dd54bf30ca52fa3150cc2d2fe7558571a6e8c5940a4b0d4847bb1088af810dce6dab76e3b130cc5e3d1cd41d41b6e3c9814b197e80af3ae890a8dd6103ab124fe63110cc2d267f78ff21a6decdb84309da31bcbac0a8af80e8f2dcb63bcff0f0cc5e596a1ab1e1b6d9d2cd606fb66eaa3a98c0b62401cf5399e1c9b0d0cc8fe201b43de1c6d4d82ce051df8871ba70c8bcc6f57a8c571956f0b0ccc1876ac0eea1d6cfddbe0f405074fe3a48d0c369d04e3ef06781b090ccf3401cc2a7f1e6cae399e8fcb98c80ba20e8bcc71acff3533011b070ccc16a61296451d6c5ea24a60d33da43b9f8f8c36978dc94e7cda0f050ccf3846268ca21e6c0f0e186efa873e5b9d108ca0bbdd74d7f4540b030cd25b207ae81f1f6bbf7e9c273e6e3e139a918d0addd24b531d1b3b010cd57fd3fee425206b6ff0b260cf617c1b98130ca0bca6b57e7a872aff0cd25a824451cb1f else 0x85cc89889c04cb9e1c69d085fa66354b4b5dd577a70ca33572e3ed080f857b747e42291c40f46751858f81796bc069f3cfa50ca09c22942c380e852a635ad43abcc57c64d285fa6441d554b5f897a30ca336b7b5a5740f84d95384cbfebca3f46253866546638c0fd25067a10ca5d1b9638d8a108488464a32265bc2cc5fd506d027378b991f08039f0ca86d949484e41184373cfa566aaeb7f45d55073b06162c1411d4839d0cab0ab71493451283e634f92745f87dfc5ad607a5e44d764389388b9b0cada846f6557613839530e546889622e45857073b080cd347bbd7eb990cab096e187e0f1283442f70aca04d6b7c55d807a5e2fdd2d8fc7aab970cada922fce4061382f32f4c08b711dfd45358873b08b4ce474281c3950cab08ffdf0e571282a231c7f64f59d4a450d986d02fbc12764a4917930ca867ffe1af5711825138365d02b3061c4e5a066558bc9332daaebf910ca5c5b3844d5c1082004bdb24a01864444bda05fa88584464712abf8f0ca31f09e9ceb60f81af6623548ffb84b4495b058fbb45a9bf4687e38d0ca0762c3fe46d0e815e8469cffa3ae16446db85fa86591ea743209b8b0ca3205e1c65610f810dac096dffbec114445b86654cc002419d77d7890ca5cdaef465cd1080bcd7ae079d5716bc41dc05fa885b9c734d6f97870ca31f057291bf0f806c0b62ac7eb2ca843f5d066548b7fc9fbbdcbf850ca5d0645c320c10801b4322652400c46c3cdd85fa8a61265546a69f830ca31da8b078aa0f7fca7d954e0ac2d27c3a5f058fcd63e82b8b7a93810ca06a03bf0bc30e7f79bc16b57b932c0437e08525126de946d774437f0c9db4ffbd0ed50d))) else (if k < 12 then (if k < 10 then (if k < 9 then 0xdf5f0038e64c9c1f08c18c42f04353ca73f4b547e0b3ecd991a617ca80db5206608583b6bf889ca4491c63ab24aa2bbd87c0b52ab24dbfdb2a90d746eccde1ac5deb0877c44f4793dfa0679c8007a0b66d3c6c251f4aa0d33dbaa5dcaab53f0852dc5571d05eccba352e8780b7b49beed28f4ab0cf352c969bd8befc082e045b9bbad196f4f4a80760b8fda030b0a97ac0cb2e8fced644017308092c5572c9028a58d2b24740b7af93f4fdf9dab0c72d4739d4d23f0587e4445b9910b834e378418720b90bd38d9b189ac0c32e0d399899d25007bf6c61be51237cd172f44700ba6db76318fabad0bf330a793d3d459c879a945b9b2c582551696946e0b8fff9ffb7346ac0bb38bf1ab1e912858775b461bdf57294cd474d06c0ba6fc4d766082ad0b73fe59b624775d18750d467e0059d666fd9ff46a0bbe3bc7c96125ae0b347c69f869d4a5d872bfc6e01b8867e16b4114680bd59d3af46570af0af541d947646345e87072c74213077301403688660bedd2f222d477b00ab62bec921a268f186e2547a3f83480437ad770640c06788abc1a44b10a772ecbbb95b144d86bd7c7421f6d626423ff3c620bed8616614795b00a38576f2d2c0c1b08698a47a3e5525c3612d9a4600c06ef67e009f1b109f9a68c8c24cf6210673d480597fa5f56cd7b9c5e0c20d418ad912db209bb2a1dcbc92106e864efc86730687221c0eeb05c0c3b64c05eb3bcb3097cd5ec92ac21cca862a2c805ac1922f6251e7c5a0c204d26cff060b2093eaac75a3ebfa6606055c8671be271c9f2771c580c3bf128f8c08cb309009b76532f99d9785e0748c87dc1a7eea1a318560c57f5f9cca4f8b408c2e1f9ce096009905bb9c929b4b69d1edad08c540c752dc968351fb5088563c67a76ca8b20596c498ace06f98541d544520c93414a0da063b60848133182e63887e8571ec9ebd08827eaa71c60500cb2023864d787b7080ae1992f78f2b8f054d1ca4cc38b043e6649584e0cd13b2d4b9879b807cdbfaca5cd0254b85284caadaeb7fbb17ac0f04c0cf0b18780ef1eb90790edf4db2eff774050464b0e71ca939d9874b44a0d116992c032fcba07542ca9e73e1220684e07cb6f2ca6c0332b6528480d3265105e0669bb0717bf88601b1f26184bc94bcfbd6e3661c12758460d54c2c3d964c9bc06dbbc2f72e1dfc800498b4c3019515f9b7d1b68440d78f2d3ae6bb7bd069fefda173e476dc0474e4bcfd8efff2c94bb34420d53c689ea8957bc06643630997c672b584510cc300ffb70aaa12168400d7949fb7b7625bd0628b595deecf800c042d44c902a7f808f74fbac3e0d9fdcbddafd9bbe05ed5bec145021a7a84096ccf0318b187afc6d383c0dc72d0ef0a4d8bf05b23e185f8a2a10d03e59cd501aaba57b147da03a0defa7c2e218c0c005775de7cdd7f039783c1d4dafe4faa0f14dae44380e195f15802960c1053cbd440a8c2ea48839dfce0f8f8335344abdbc360e4466fbf3788cc20502748c624696b21837a24e6f0e15bbf432fbf4340e71521aa8328ac304c8593fd34d8a02b035654ece75f2b60dd598a4320e9f3f1687e7e9c4048f17cd7ca6274b303327cf2d70e293fea33964300ed253a3ccbe9cc5045675a20f1c8971f830ea4f8c1c2efd608e6b002e0f0989c5e027a4c6041def41c285dffc002eadcfeab995d648ff6af42c0f4181073df0fdc703e5be9939992a39c82c7150492c20cd5c7691082a0f7bdcab255254c803adc92550cc883db02a3450a78111745fe3d410280fb7ee8070a4b1c90376f596d73501c7b82807d105450f63c8c35384260ffd22acc61118ca0340b156d67f319f2025db5162c16616c0c7ac482410475aeb6585efcb030b58cec935770af823aed1bfc7e0d002c13ad422109aa0db21dd1dcc02d68128597efd92582181d21c8deaba7b1a3ba02010f34f72dc94b7cd02a2330c1900ee8b181f5552790f2f8d573e03b81e115227110e3994ce026e460ba32067cef01d28d2d55fe67ae49da6441c11b599aa1c9925cf023a8b618d51fa3a581afcd33197723868f0b5041a121b85c1ffeebfd00207e0d30ad7b6a2d818cfd38d46f02c432ec54018128fed6e556ae2d101d57150304a0b14a816a353e8d8e84c2720d0d0161307bcc21b6276d201a3bde55d289446b81485d4440cd46854f87bc814138b126eff2b0ed301729236b0a77e06d01269549efce271329fdfb412141767f31bac6dd4014244a76bd33653c0104c54f97de0c639dffd381014b3d109b6dcb2d501147411de8abefe980e30d552c0623f7b37ebbc0e158949f3331c12d600e90dc5acae9bac680c25d5aacdbf0b0665d8400c16a9fe63f99820d700be3d2aad6db7ba000a19d60290433d43f414e80a17e09743377895d80094bd668c4f270d18080e5659aa5c007058aecc08194eb6b9ebac12d9006bfd66715b7c1a48060256b06492c0874a6ba8061ae0c66e88ba35da0044fcfefd15eb589003f6d7063efd2d472f0ff4041cd50cc86d5e5ddb0021a335e25022582001fad75a46186d472fd320021feaa3ea5adcd3dc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1efac84c92a4ab2b3922c5b6110a6168da690ad8fe0957ac611cc3d4841eb42e74991d238d1120683676b184183b491fecfc09614e876b902a851e6db69bfd0e1ac9391e0ab6dc47a718dfe9c7d8fa096b19f5925bf1861e274894d305a8a9211bac3741d8e160813f1decf80974f17066a5e9871de0f84b1cc0536871194d37a75b3cee41060450f6097eedc5bf4f5b881d9aad0120a875c9f916ef380cdb189eea111990f40988f05a69a345891d5470c92c8dbb84891491b7a762c5f23f97c3c4f2097edad88aa5ad881d0e43bfda1fe2fad11233b80cd3814e13a04ea4f00989038fb8cca6891cc83fc1fbfaedc1390fd538722fb6efc3373178ee099360ecb884198a1c82605e1f04acda410d7738d7799f90db73eaf8ec099dee22825b4b8b1c3c8b8e735e3665290b19b8723501086b1c7d58ea099352ef82110d8a1bf6bc0e23f76dfea108bbb8d776f7e2bb9cf6a0e8099df52f0fc0e28b1bb0f7372ba4943099065d393cb39a11822623ace609a8a5a3f9bfa28c1b6b47dde1214a38c103ff39a1e57d6960e7659ce409b372f6b88e7a8d1b25b3b3e17ea7375101a03a0709c91bcf552c60e209be653cee84d18e1ae030063c02bb60d8ff423a6c25d6a12a675da0e009c96e2925854b8f1a9ab1def495281a80fce23ad13f20f77e4d46e0de09d47eb6e99dac901a553ecfe8d53ad518fa83ba6c2b62bf013a7118dc09c95ec63588a48f1a0fdc8245dd4d4aa8f824bad136c0431a4d7c5cda09d4961c36d9219019ca7fd246071801f0f5c63b363f4ef5a28466c0d809dfd55494b0a09119853412fdafeb6460f3683b9b3f654c6b36fb8cd609eb2c7716d6a392194004e03ff328f778f10a3b364d953aefb99204d409dfac93d68ec49118fadb6f85ca31cc20eeacbb9b3c844aa1516db0d209eb34c0e27ebb9218b5bd8f50778c6288ec4e3c0025ab17e7c06884d009f6cda5915c14931870b702c5ccc40478e9f0bb9b482e1ff5400668ce09eb12be8a41eb92182bcdffc0f8f6a0c8e791bc0016e654fc42fe4ccc09f6f9451246c19317e6f6ea8e249223a8e5323b9b512508f4f48ca8ca09eaf7f4ed82bc9217a225d84501a59570e2d3bc0013e4e0238719ccc809f7024dd1e70393175d79378b3a03ada0e075bc64c46befa47453b8c60a0343fddd6499941718f1b1684e9ad518de16bc0026722b91a3b460c409f6c8f0a7219d9316d4899c5f2b916a40dbb83c64b4b362c044afd4c20a03756c06228e94169034a0c997f6aca0d95abc002ffee5595b1df0c009f6aa8a74c52993164be60d34c27f46f0d6fc3c64b17f62613316d0be0a037fae990ff4941607aad0a3dae673b0d49ebcc929545d721bc670bc0a1073fe25486e9515c3831a4a18880868d2413d2d97663cf0674214ba0a1d8811f7b67996157f7c59aaac7e6648cfe33d91f4fd3f43885928b80a2ad2776990c997153ba4a6c128436bd0cd853d2daeed17e44ea8d8b60a1d38fe737fe59614f7da98ece9234ba8cb273d91ee2ab4a0fafef0b40a2ae9bd42e3509714b42c1bdda26a4280c8c9bdf61f9feee173c984b20a38c9f9f7ece99814708b8b21b6799bc0c66b3e5a4a1eff748862ecb00a46c2720734ad99142d000abc8f6ecab8c40d3ebe6a15e4a52a1174ae0a54dfe371c8ff9a13e99f544efd0a9610c1afbf2274a7ce0b7871c8ac0a63499f18611f9b13a65ba5c5da353ae8bf513f8670b5c539ff6564aa0a71e80798c0259c136326a310eaec8b48bcf33fea656dd24ec00338a80a80a157f2039d9d13200f49b5ddb18bf8ba953f867f8a722b06507ca60a71b10a73719d9c12dd0e786c0e1a2158b8363fea5a29c9afee4bd8a40a80cba6540e529d129a1cd0123b6768c0b5d7bf86871eea2978bc78a20a71945015687d9c1257421b875c6ff4c0b3793fea4eafe23610bc80a00a80f78d17df629d12146f1c507e24b9b0b11b404e1266304252a00c9e0a9069a4dd77f99e11d1ab9e2dccb1bc68aebd40b1ce5bf4382864b49c0a9ff9c8dacb339f118f1f5554d98495e0ac5fc1156eb7134edb3df89a0aaff6c96ab039a0114cab2c37bc971ac8aa1141790302547a6e410c980ac0244962997aa1110a47410c47ebc668a7c341dc8f2e9cd1e030c0960ad072c30c1931a210c7eb814819e1d3a0a575424017453186016fa8940ae0d1ec2b1d7aa31085b9198899650ac8a327c2a38aafc3e35c1994920af1868d387e1fa410438f1078f952ffe0a0d84306f9eafe50816498900b024cb1c861d1a510018f6633875107589e8a42a39fdf28fa6435408e0af12cc9544171a40fbf98507a9a6177689c3b42404a1d99e6d03a348c0adffa791f975ca30f7db27fa8123fe7a899edc2a3973cb5c7fd47948a0af15210874e33a40f3bd55f57a655b008979f42404e75daf4ebf8b0880adfe798a88128a30efa63806ec9fa06c89551c2a3619c02003612d0860af241c7d44e67a40eb90410e26938cbf0930343066b8a7acdb2f5c4840b04c672413edaa50e77c098ffbc2b261890b54369677d1ec1560e34820b178c4b63a351a60e36d3661e94b000a88e67c3cc384d41f22fe66c800b2b20e856dd5fa7) else (if k < 11 then 0x310dc3b9706e7dd6d9bca22a0dc2da008aae9bb97e086ca6720a15536630c3f70f91fc07eb99ba3329a6824e5eb45773057c0866310772412065307a341bb5e4a15831b7c4aa0dbdfeff5d2703417a086cae4dd731bd66303077a7c369115649b556aa74f66fab380b4ab978087330dc180a32672fe6c4fda0d9b88bf1b2e82a0dc2e3e75342b27976086ca651dc4cf0662f9d260b55f36ff371b079aa74ec93bf63834541740873410f609f30672f538a6718790dc329ae0b2adc149c90bdd0a3ed720879de87ec28d7682f09f8b53c45e1be79ab9cab4337ac317482eccd700880843f2a5931692ec071022ed9a11029a92dabaa55bc6ac7bf8a816e08873249c25dff6a2e76fa13c25b065719a6be2b43400e81eb55fae56c08807630302ce8692e2d9adaae26d5af01a44fabaa49e1bea28a95796a0887465ce652546a2de44274af059b9e11a1e12c11504b70d043e47968088e1c5bfde6736b2d9af4564670f922599f732c78519157b7b168d9660894fb296757f26c2d51a9a801955484b99d042c11520382acc2e6f564088e196780739c6b2d0865de76171278919a962c784e1efb0900338d620895011a0918b06c2cbf3a64a6ea42c3999827ac115e2b60d57c25fd60088e044b9374756b2c7623fcea57256dc995b9ac784395f1bc2717695e08951399c1f3426c2c2d1f4f06198a04f1934b2cdf2023967811125d5c089c329dd8c29c6d2be41e316efb8723e990dcad45fae914a42ec9695a08a354ceb9057d6e2b9b32973dc46a9e298e6dadaccaecdfdcd952d55808aa8a4866a0496f2b524e35c7acef70298bff2e1397544d85b3305d5608b1c646ee7096702b096d73227077134989912e7a61ec52c10ba5515408b9058c5135e7712ac093f30cea894ad18722aee128e310211ed0155208c04b6859bbc5722a77c5633872f8d1e184b4af47ea61acfa0353115008c79b3cefbd8b732a2f0ce12bd32c330982462faea0d965e705e9054e08ceff5588df697429e65812064540d0c17fd82f47ec3b2082f404cd4c08c797d15389c573299daaadd43cce25217d69afae9d23ec2449a1254a08cf06364959697429550101b1d841f7517afb30154c30aff3abfe954808d678106c4dfc75290c6dca856e7d4941788cb07bf002f8c5aa9c254608ddfeedef59037628c3ed7ac70a032129761d30e28a618a9503f6c14408e597a9b6baac77287b70f84da7f6344973af307bf1e99b46e14d3d4208ddfb50e1ddd8762832ffe88689af7391714130e284a8317320f41d4008e5a2959d04157727eaa5efbfe7a1be396ed231490bdb47614415553e08ed60113e8fcd7827a2579ba7abe51c896c6431af8d3c061c3eacb13c08f528d8f5d3c379275a111423246feae169f5b2160ab67afd158c0d3a08fcf93b1fa4f17a2711e22061361acea96787327c7c670e915c60b1380904e0c6c795627b26c9bf10c2ca257ef9651932e2e8259064734f0d36090cd41af965fe7c2681abf7af4abc870162b933494be8ccc144111d340914d75c4bef867d2639a0e5e30fcb5c09605b33afaba8657bd8ec9d32091ce2ac344e4c7e25f199dac1f5e59df95dfc33494dec2251c9da81300914d34eea798f7d25a99eefd8bc9178615b9db2e2f63ffb180394a12e090cb7b0d80ac67c2561ac24ac2c308a99593eb27ca2a3b232b6eaa92c090493d2cdad1a7b2519c598a799f33f3156e132165526fd4c7c11e12a08fc6375247ddb7a24d1f7c3c25e9541295482b27c964822874756ed280904ad4695d7617b248a42f3469ba6c3495223b21661a93208b3e4e92608fc496132b2f87a24429efc47b6722ad14fc4b1b03576fff8fd65992408f3d3bd42f5107923fb07bfd9b4dbad014d6632165b4be996e4ea892208fc56e1abe5cd7a23b38a35f28df9d4f14b08327c74478fc7721c95200904f589f56f597b236c154f5bd6d0c82948a932165f9d91cec1631d1e08fc4d8e042d737a2324ad6f53f55541e1464b327c6dc4485c9b6c451c090503ad86f36f7b22dd49eb8bd1bca98143ecb2e279bcdf0b83fe7d1a090dbe8dd8cb667c2295f38ad7911343c1418eb3487f23ebc8f4f76118091687cfea29337d224eaa62ed7a1849913f3033ae7dee93718eba8116091f5fa36c490d7e22076a17bdb516dfd13cd23348839248f1f1d28d1409167dfeaa6bad7d21c02e3e9c4ab41bc13a73b2e28b6f059fa43d7112090d97691786237c2178fb5107b31e9141381533487f1c82888b48b910091687f0dc94247d2131d5d7885b2c078135b6b3ae6c0ff4d1a0d3a10e091f878de0d4f67e20eac2719fde03daf1335834144ff99bad512ff10c09289b97192e547f20a3b824eb2593d80130fa347a2f56a8a6a5776d0a0931b9f95684b580205cb268b4a471ea112e9ab4145241dac8f84d610809289661b90c707f2015d18f64197016e12c3cb47a1ce535ab957cfd060931e47e70190d801fcef55e7cc7e0c82929df34dfe5345bf1796a5904093b3807ac5173811f8830a0a9256612712781b545a1c9f85fd30b35020944a70f72d4dc821f417a15f3d3a218a12523b5ab574605a5d14e2100094e26e4b3953983 else 0x43cb06a2be954554d258539c446982ff03ef663dfe07acc1c63e402644437efeca6f933232a255e49cacc7a5d922153de1fc07b1a4c74b0560454333033300bfab36da53769d151fa84328f50249fa07b68f4a38b85f4642e70efebe71d5a4ca51071caccb576f64ee062df807b1a03b0dccbf45429b1d42652c598c624e979d151e6c4ea4c858f1f607b690d02c624b46424f32f25c27c2dbe24c291d7d6dcb05c42ff7b9f407bb85fccfe9384742034d9909acb14d0249ba9de5baae619ed505b1f207c07e3de27d444841b76abc3a9a7e8632474b9e4e06537bc50aafa5f007c5780a9c61a149416b9bdf89f3336e8244dd1eb647f886b5cc8205ee07ca7e5782ce904a411fd715c8310d0e62426f1f1e84941a33fbf899ec07cf8afc2b17f04b40d419e2958e4df59240001eb64bc3ce4580391dea07ca798b25226f4a408861c26f9910b6523d919f1e820a93dd3b1f45e807cf8e342868c04b403cb144eac244d4fa3b229eb64f951ed4b8fb85e607ca74af776f304a3ff112b4bd7910788a38b31f1e7913e8166f704de407cf99ae85a45d4b3fa5794b3768e7c96a36449eb6522872713ee5a9e207ca715e6b88484a3f59e7a1e9802e508233d49f1e7533cc02b7e8b1e007cf9eb023e7404b3f0e588fafbfa631d231661eb65373fc8557a645de07ca6fb10d2a174a3ec2ceae23b9637f722ef71f1e729b7525954601dc07cfa20e2561cb4b3e774f3818252388ba2c889f868c8d2d8cd187e5da07d4db347167974c3e2bdf7cec413a188a2a1a9fee9ea1761be28681d807da1eaa076f724d3de077aad8adc67f8a27ab1f869081b9b50c86edd607d4d5fd7a2c8d4c3d95152331229a744a253c9f1e850733525a4e39d407cf89d1316a5d4b3d49ba91c0f1c4405222ce1f868c869e07e1aebdd207d4db45cc64074c3cfe7004ac9cb6d9e2205f1fee8c03dacf84a881d007da376ae634d64d3cb328261dd8b924c21df020568a29d4ce9fc99dce07df955c4410bd4e3c67e85888cfb6d29a1b8220be844751f03d3935cc07e4f8b9b209cb4f3c1cb60ec15a7e527a1913a05690ebbb9884c611ca07df8c3a520a794e3bd1941b1ac1d5c45216a520be7c1c4181f553adc807e503d86c23764f3b8674e3bae1c2dfca1435a12665eea40f1b0c81c607ea7d556af65d503b3b5b27b8644e16c211c6218e4d0357eaf1b795c407effa940d0605513af0442acdda5b86c20f5521f632b87fcd074631c207f579b5703dd3523aa53dbc5d97d215ca0ce6225e10266a8b684539c007fb0442c86736533a5a3fa215bbcfc3f20a76a2c5e96a411685b4b5be08009497fa7fc6543a0f49e4ab1dab1b120808a32dbe7fa902b44fa9bc08062ac122c2fd5539c459bf5debba2b7a0599239590c90238c90e05ba080bc4d3bc54bf5639797205996e00a37a032aa32dc2b56d5cd016f1b8080624d8a8507155392e92c043b9dedfc200bca2c5f8dc0fe5a30201b608007ee8964f845438e3b64e65c88dcd31fe4ea32dc14bb17b67d1cdb4080626d7cbc15e553898e80cebb0cb6349fbdea2c5fff441d26a69c5b2080074d792cd5c54384e1ca4f3936f72a9f970232dbfdef07e34a89db0080628df81286455380359cf9d99ff92e9f701a3957b804e1808df05ae080be3074810a85637b89cb67d31310c11f493a3fd344390e98c68f5ac0811a14b9df1be57376df3d0b792dd1289f224a464e2ed2655d2ac45aa08176e22db752d58372353a2f35cf5cc79efb6a4cc8d3abb0de295d1a8081d414fcba4de5936d8c212709e87b641ed47a5343039af0a35e779a608231f2a88858b5a368e4524f2a9a7a939ead9259bc8e720a1c23485a408290c3b09c8845b3643ce26b82ee9ab31e86a26035e9cf07c3d7a15a2082efdb29379d15c35f96017ac4de55d89e5fb266aefdb2909dbe775a00834f5d0fb54b35d35af040524b01b2c79e38ca6d2781b1f75dd46859e083afb6a2fc3725e3564aaf5fade2efb81e11da739fed966fbefa58d9c0841034873c0265f351a6413002423a1f1deaea7a17c8196f61198e19a084718e955a31b6034d02347f7cee392d9dc3fa808f71dcdbdcde6f998084d332e6b0528613485e58aa721fccef9d9d1a870703328b15d8f6d9608534fc842f5b062343badec47249b48f1d763a8d7e6390b4d2a98f59408597110fbd16a6333f18299e72c32a711d4f5293f5618ede67b306d92085f9bcd1f91256433a7608cfeaab6c0f9d28628d7eadbc708a10a4d90085969e735af4c63335d44b46358df0fb1d017a87082b8c6c298fe958e0853333181d9ec6233132bf7bd79d05801cda928d7e94dcc4f3ca0f58c08596c51e94fa76332c91976a4e88ffd71cb39a93f4cc50b34f914cd8a085faa4d6046f364327f19c58bfef3c9e9c8caa8d7f2b5cc230ec7f58808595d92d863e4633235303f9ac703bd19c65c2870a3bc20e9fa8e79860852ff4b0d868c6231eb4d1a7b947edd19c3ee28d7ef8563205944fd84085962a8a777076331a16d27ae96450399c17fa93f39b57c3c92784582085fc89435cc5b643157939d5d7e509029bf10a9a680b15765a8f88980086633a1d2de3c65)) else (if k < 14 then (if k < 13 then 0x570735f0d3f2ca4ef2f484168855e8472eb5b7427e077053c4dcfa363656b96e013f842d894af20596f19416c40320611e7c077440ef35d7ef37566bb3db9a958e291aef8716885ccd3eeeb47df27a07704cfa83679e36561dfdaae4af436a6aed0816f1921c4c7ef6245678077442e43439493755d04975626a8b4b02ea8996885dcad8bf7de18e7607704bff4a033e3655829b346e6b53f3f2e80a161f2c73ac22c602f274076c5225c67ab6355534f0ee5132b17f7ae58b16885bcd6d5c33843a7207704dfa2428a43654e74ca42ef50e0ed2e30c961f2f71a9a04598d270076c4f29ca0368355499b05badb70eba22e09d968857cc9cdc6189b66e077051fbc5a85836544c1e208786cfa8cade2e161f3478572725cdf66c076c4a1c65604c3553fe8de9920e84c1cadbbe95b6122629cde427626a07684138cffb2a3453b109d678ca097062d950154cf5e5ea8e8a4b9a6807643231279fb83353638fef6770b9e83ad6e195b60d1025d84e5636660768466539886d3453161c28fc5854270ad471954cf8f63daeff428a6407642f102862a23352c8ae87ec9abdd14ad20395b609fd782ae6b3ee620768498b09564734527b4710f4930d9292cf94161f17efa6cbdb19da60076c673095ce1635522de1a9131fa7821acd24968824da4a22aa68a65e077085e571c5873651e08271a541ac4652cab616f12eacb3aec44d125c0774a7cb851c2a375193296f788369663ac845168827f4eab286a9f25a077082af442694365145dad0ce4b116c12c5d716f1297af26bceed8a580774ad30f780863750f8927458b5de6172c368175a27dfdfd384b966560778daf64cec253850ab4c2f0bb0f3886ac0f797c3253938f3166c8254077d09d350fdba39505e0c328169c0e562be89182c1f6e30b3cc048e5207813bfad125973a5010d6ba407debb76abc1997c32a7b5da0c53a7e50077d044b9bd9ec394fc3adf3192fd74052b9ab182c1915a3e4ebbc924e078142b10705ac3a4f76874b6cad9a968ab73c189506a02cc32658024c07858236e4bd063b4f296b49a1c3a46aaab4cc982c1e6894b10f0efe4a07813d05c4c2e63a4edc516ab8679a6d1ab25e9895058ebbfc30544a480785835af678cb3b4e8f3bd349055b1812afef98fdea91264a6c455a460789cbfa20d2c93c4e422cab5e5de6166aad80189508c67e599591724407857fe76531203b4df526203a4b05786aab1198fde642c3002226fa420789d09ce803ef3c4da82610c647119d2aa8a31966c0812f9f385b2240078e24d315fa073d4d5b2a56b4b3baa7daa63499cf9894eb06001c523e07927b6235c0023e4d0e30c83604daa5aaa3c61a386f92dcfa8c63f23c0796d31ec3178f3f4cc14adc8d5c29b1caa1579aa13cbf63ec01246a3a079b359134b6b9404c746b8745edc9c89a9ee81a3872de0d97b4fcbe380796cf8105272a3f4c27909944b3c896229c791aa13a8bc0d1d1dc8636079b37fdb02cef404bdab7dfcf97bf7b129a0a9b0a011f2dfcf2b09634079fa1b199a0dc414b8de5c7a6eb2804ba979b1aa13ddc67098ac25632079b3453eb6d91404b41181e15fb0c843a952c9b09fee7e21eb4c91e30079fa4262a4569414af4511f069e182f1292bd9b72bc9e1c6a4b3a3e2e07a417ac619958424aa7930bfb7488446a904e9b0a035de4386711d62c079f9f2c8c1217414a5ad972b063424a228ddf9b72ba613c5e2655862a07a41a2d5ea73e424a0e2694bad429030a8b709b0a06bb8ef97d7ee628079f9b65c9d6254149c175f679f2b6048a89011b72b94162075344b62607a41b7109f246424974d9b238c5a2a62a86929bdb619a353af93a6e2407a8a6fda2b47043492841facf3623d9ba84239c4407ac9c9fd4e7322207ad3520c2b7494448dbb364dfdb43d95a81b39caca92e46ea612df62007b1c879d2d1e245488f3047849417a4527f451d1544f3a72b138f021e07b662672ab188464842af7774b8fc72ba7cd61cacaa54eca069c3221c07b1c726b1c62c4547f6437d10d361bd5a7a671d153a88d13053645e1a07b66e76013adc4647a9dc2b5741054a9a77f81d7dc86860969de44a1807bb187bdf163e47475d7e331def103c7a75881d153f359150872a261607b668ff5bac66464711274537890095f273191cacb987eb806323ce1407b1b5616e5ea94546c4d50c514a69540a70aa9d153cdb113ccb0b4a1207b66bc45b0f4e46467889e820bc282efa6e3c9d7dbca3dc2107e4561007bb2654ea668c47462c412191f921a40a6bcd9d153e09e222686bca0e07b66a5e29847d4645e00439b61093eda2695e1d7db6b482b3cb8d8e0c07bb2d60602a85474593c9b3b607d4431a66ef1d153f3ad0124f85360a07b668f2f38ae44645479b21b11f7c55b2647f1caccdbb1b01075b6e0807b19d60b76a4d4544fb73c4454b017a2262109d153ba08388610fbe0607b66d468cf8944644af4ecf2913f4fa625fa21cacceef42cfbe9cca0407b19bedc797e84544632eacd99729b28a5d319c4464a768743cc5ca0207acc7ac82d5c344441715cc358684f6b25ac29caccb4e6d19ab6a420007b1a05121edc045 else 0x6aa969c7ab5d27934b94488afc5d14964645c736fe070adfaf6ef7201a6a5a2a38c136fb45db91c90b665712bdf67834fefc070e24699530ea1b6a0aef926f7cd94c3b8f4a0afc5f88e27c4b051afa070addad6ce7191a69bbbb7c46886c156b8cca8a926b471b64f8369ef80707944013040a19696c8c55c7255a869b8a4c0afc5d110db39d450ef6070adfb53b2efa1a691d6221feeb532f9387cd8b664c61a46dbd379af4070e2d34b56c501b68ce40343b208f5753854e8bd0378f38f03b6ac6f207117e205bd6321c687f24eb0fef0a7bd382cf0c3a1f6a81261a1f96f00714d1ce12198a1d68300cf643bbb6da23804f8bd03939686f541baaee07117cbd9ac32d1c67e0f6ac2c34d510137dd08b6653ddaa0ec7038eec070e26fb53f8d01b6791e564492584acfb7b518bd036b84e338b7c26ea07117ed4c6f55b1c6742d774f28ef6049378d20c3a17e6ac1bef176ae80714d814776db31d66f3d03aea91b961c376538ca3f5ba62b7a9afdae6071834242987081e66a4d16b759d9e18f373d40d0dcf58cfced39b52e4071b93be897c7e1f6655d7ad0296159c1371540d77a66ebbefb420d6e2071ef57c833985206606e9cd72b85fcef36ed58de17795367bab4e6ee007225c42d578952165b80109ad8c2a86eb6c570e4b462dcbaee2397ade0725c535e666a422656920d0d60f1a77a369d70eb51080ea0a868832dc072931cf147b0e23651a4ae46836031f8367588e4b4b540080dea90eda0725c0ca9a783c2264cb76b0ac00b8a05364d98de187036fc91d3662d807224f0877ad1921647ca7a93ecf7a0bfb62598e4b48bdd8fed8c7a2d60725c3057fffa622642ddc168da53ddc7b5fdb0eb508bde43113266ad407293880bcbb752363df15b5c4c58dd75b5d5c0f1ec624fb3e077006d2072cb03bb5599024639059c2f64948c3635adc8f887e551519464112d007302c7ef73b6c2563419f8e7a0c976143585d0ff235a605d4bb3932ce0733a984c1ca0a2662f2efd7ed7967622b55dd905be7b7febb6f7fcecc07372b20bee2b52762a443a3c1d144cebb535d8ff23767364a420302ca0733a7faac410226625599315a91fea7cb50de8f8887f7500d82bc76c80730240f0cfae2256206f243a4e408f2c34e600f1eda49c2996baedec6072c9e974f8e422461b85b3e50796270db4be10eb5349065c6fc3ad6c4072912180d6adb236169c5ff6e179dc54349618f1ed9668994fad7b2c2072c9f60fdb9aa24611b344e9ebcec1dfb46e18eb536576f4a85d0fac007291083a3fb3d2360cca7f5e3f4e7cf2344630f1ed6ba7f4ba43f6ebe072ca1c240231824607e20f8d2074443fb41e38eb5390543b7b646c6bc07290e1f30642623602f9bc5c4d4fde74b3f640f1ed5d57cedf5bc2eba072ca28f1d5f94245fe1215743476278cb3ce50f886d437051dfba7ab807303bd3c90af4255f92ac507bc6ce914b3a658f1ed88959f47993a6b6072ca01fd6f7df245f443ae638c5b69b2337e70f886b752e1221d5c2b407303d7522a9a7255ef5d62cabadbc03c335678f1edee1b4e90856feb2072c9a5f70e340245ea77517082e308cf332e90f8869a33945ea596eb007303f1d304cf5255e5915d3f8b043a4bb306a8ff1f37b73a1fd1492ae0733e4af878273265e0aba3750928c875b2deb905b7b807a4df4ea4eac07378bec318ecf275dbc606e7c34ae14d32b6c90c5029b971a006a9eaa073b33fe972b5f285d6e0a4e906a1a67a328ed112e87e23f9c668846a8073eddbd998074295d1fbb857f73d5844b266e1198097d7ab4a540fea607428ada7307dc2a5cd175f28221cec67323ee9201867dabfac4e6faa407463c355752012b5c8337c5a5730189232170126affcaccef47ccaaa20749f0fc2449cc2c5c3504bede48c6e9131ef112018c10b6bd0e498ea0074637078653072b5be6d750fad9f4511b1c72126afcfe5b1193dc969e0749f3987e1b552c5b98af7fe86c9c0dc319f312d46b1d96e55c454e9c074db2c97ac8cd2d5b4a8d4f99cd3ba2a31773933dd66c70d228c1ee9a0751749e2f2fb72e5afc748966e413088b14f492d46fd2a4c07841ce98074dae5afb2f302d5aae63534c69e6b3931275933dd2a4649aaab3569607517831568cf02e5a605b9b697ca43d930ff692d47491c086ed454294074da9d978ec7a2d5a1255caec78e6e6a30d77933dd1b0b1a5e837c6920751791953c7cc2e59c459863ee412ad6b0af913a72a09bb0d6e9b6a9007554ce7a19d122f59765f2bb317d121cb087a1410816db390aba8468e075921a088c9883059286e6ab5c263d81b05fb9479d404e4d87e94268c075cfaf50bb6273158da7f969df9dd3a73037c94e325a5a359de2a068a0760d536cf6cc632588c949db5bb510e9300fd954c7558ca16408702880764b1546c1ff533583eab9317ec8812aafe7e95b5c414cb9ac14c028607688e60a1ab8b3457f0c6667572bfd41afc00161f10e1cf74c1b25284076c6d4b633d233557a2e70a4f82ddfe0af98196885ac69509cee4628207704f075d991e365755099f43dfbae56af702961f11da5c9b2124fe80076c6c5a1173c835) else (if k < 15 then 0x7e9feb8737d931306c341481d8e1284b27a480437e06c92d866db8ae047e4f7b50c879715c443194016e4ed660daa8631b7c06c65c739ffe27037dff0c8302407473142f1501d8e073f694431ebf7a06c92e0574c435047daea1f0b52dc1056c2c9602436ff3cfbab91c9f7806cc01156bc373057d5e441e536e0ea19c2a1782adf913b337ae958f7606ced8a9551233067d0de92406f3e5fc842798831880c78c11df2f277406d1b140158355077cbd8f9626443500e4251a038307c52f06d3f3ff7206d48a5886a218087c6d3a4f0ea7c80ccc229a83ed8c9f6d7226b51b7006d764f71f635d097c1cf4c9d9defde63c201a84580998ba73a80f776e06da453a5986cc0a7bccb396341effd3141d9b84c284693ff0c360176c06dd270b72b60d0b7b7c76b673793988041b1c852cfd0fd2e0c2ccab6a06e00a6c19dd870c7b2c3e2cf08786c574189e0597738b46f6b874fb6806e2ef5e00a7340d7adc0b6f6a886c2484161e852cfff5d15a0ef16f6606e0085272fc380c7a8bdd0da5955acb1413a00597715d6670b3e52f6406e2f0f33ef5440d7a3bb19508ed8bd1541120052d016a657fb0353b6206e007435387af0c79eb8791662fd832340ea0059770a2e97ba64bdf6006e2f17b18c6bb0d799b64daa290abf5440c21852d0510d50ef3fa535e06e00499294cc00c794b439a72284dbc8c09a284c29a3a0a3da8aae35c06dd172e3534300b78fb26bf9721f41174072284583195ea1d5fa2435a06da282705c5970a78ab0cd44d216f362c04a384c298c241babe56f35806dd184203bd950b785af461332a9b3c1c0224852cff328153449b075606e008e734ff550c780adedf48d3a35033ffa58597642a291bdcd8075406e2faa1656a9d0d77bad23770eeb182f3fd27052d039f8a8c47be535206e005a36ae43c0c776ac70a3b0506d9ebfaa78597636cd81e3959e75006e2fb2d661b270d771ac3464bd2d47ddbf8288601bf8582546ecefb4e06e5f376705f7c0e76cac0fea471e9908bf5a9066c1ae008a2008cb34c06e8ec4cb3f6950f767ac1b060cb2e5143f32a0601c102343186b9fb4a06e5f25b601a410e762ac3df3941f96e7bf0ab066c1a217a933d726b4806e8ecda8b23bd0f75dac9091ef8a7e33bee2b8601c27fbad17879b74606e5f13f1317870e758ad8aa7aa7741ac3ebac066c14e5bf972ea5034406e8f0c426c7600f753af8da484f2a03e3e92c06d65f048b606ff7874206ebf68416e9311074eb1a8d1a7e0e4de3e6ad866c15a741dac5e9734006e8f031e11abf0f749b43d34f55db609be42e06d65b3ada0bfba7273e06ebf962b3e8ee10744b732e34dcc0148be1ae07409dc419e5a594433c06ef04e326183f1173fba5952f53f29c9bdf2e07aadec74f4728974f3a06f2118cba3e6a1273abdc90776ed253d3dcaf0740a00e40b77c3fd73806ef0323c9772f11735c19aae86dc658dbda3087aadbb7bad51e845b3606f213e455b59912730c59d6b0792ae4ebd7b1081515d8896c8885633406f525d208d6b01372bc9b8b951641c66bd53287aadc7c491df7c30f3206f2134d6b868212726ce1dd94f227cb1bd2b388151389fbcd2107c33006f5279823eba513721d2b4477632d7d2bd03507aade06ba6887adb72e06f2121d8b0cee1271cd7ad8b0eab9bdb3cdb5881510735041ddd4832c06f529faa5d69813717dcf120f1280b773cb36887f408d53cb169eaf2a06f843a40f1cfe14712e2665b0940494fbc8b788e96f1a35a770f6f72806fb5e8181228d1570de8262f9d7d5c6a3c63889539b5243a2a4a52f2606fe7b2ec19fd016708ee30ca42a11867bc3b989bdc5342116a30c4f24070199adef154817703f48656c07603a6bc13a0a27ecbe6fc517f967220704ba012bbd77186fefaf4e84a03cc98bbebb8a9213809615c5f8df200707daf0e77f0a196fa01aea65bf9be513bc3c8afc37e9582332b2271e070afdb7909c801a6f508e611164106aabb9bd8a92176dfb5850c1df1c0707d7db33351a196f01036ad2df7ad5c3b73e0a27f7bc2978e9c4571a0704b1602a5c07186eb17b9bae5829f4abb4bf0a9215da6e59ae7bef180707d91945d4e6196e61fa1e7a77bff203b2400afc30cfbae6ffc44f16070b0351798eed1a6e127d62040deaafebafc00a92183acd14f8f02f140707d7375a67d5196dc303d248f1354eb3ad418afc2f395d406fe7d312070b0494002a731a6d738bd9648d90cdf3aac20b66456c820f5e6f4310070e3292495f601b6d2418a6ea20ad9d43a8430bd0593c71e2ec4ea70e07116276ff490b1c6cd4ad7025df070f4ba5c40c3a690e86a0dbdcaf0c0714958b7b51321d6c8543d314d38b2fd3a3450bd05a094b7e01b9df0a071161d313c05e1c6c35e8abcb3e09440ba0c50c3a61d3a2e5def6d70807149b5a607a251d6be690beaf8399f0539e458bd05ba6626b8b19e70607116085ca3d9d1c6b973f49d9fe028ee39bc68b6658b5450ba3361b04070e23137716a51b6b47f5f2bed5d660e399470bd05797853cd5942b02071163d0f233e91c6af8ae3c2cc436fae396c80b6659858996e9ae1700070e226a07a1641b else 0x8a9d39f26f62f0cdbc92f60103005518459faf33ca06c40ca38fb092028a4c1f8daacac34b349077009818ec035c6cbadbc806c1750fdcc39e0189fb0a59bc5627900c8df70102fdbcad33d6df83c606c40e52aaa5f50289a9f7bf7cd39c2df48b7880981a38dad574fb63c406c174377cf612018958e67265ff9e6ab488f98102fd1618dc90240fc206c40ebf0f5d58028907df963ac2cc523c867980981f7150a10ae4bfc006c170cf5ac3e30188b6ddf7a5fa63165c83fa8102fa774da25bc9bbbe06c410767a8690028865e049840167a6b4817b809821698a08c1ded3bc06c16f844f60ca018814e68dc65dea95cc7efc002d4a54f899e7234bba06becd45d1e21d0087c3ef74b64d20082c7c7c00982018333f68b12fb806c1706292309201877305961fd46aabdc79fd0102ef3e3118dfa663b606c417df44cfee0287221e5f76dfb5116c777d016dbd10383056baafb406c6c03db32b300386d13b265a2cb24bbc74fd81d888e37926f46497b206c969efd4e43a0486805d4268583c2354727f0243520c24ae4bbfd3b006cc1568f6d12505862f8360ad275d43d46ffe02ae1933b4e3d776afae06cec238e8457b0685deac2c347ffcbec46d7f02435362c5f30b0113ac06cc1483ad2a5f05858dd8fd4e51196ac46b0002ae1730eba798f21faa06cec391f7337406853d09d60135cf0cd468810318d8fb44d25a6823a806d173faac20790784ec40115520f09aac660182ae19e23c2acefbfba606cec1c1f2830806849b811cd7777d8d2c63818318d3932d9ca4c9cfa406d177a2140dbe07844ac3836744fec6e4610282ae1a8fc2e6493397a206cec14c5322750683fa08a0c2a15d46945e83824362e7bdf75c405ba006cc0a0adbab5b0583a951d20a129842c45c0402ae1885ccdbdb09539e06cec2af11a0730683589c5fc1411f3ff4598582436395f5d60254d79c06cc09944bac37058307eb042be4f91fec570702ae167a732131abe39a06cec413b43d980682b73dc16204059da454888318c7528aaec7b40f9806d17ff92d0f00078266933af54f18b96c520982ae17d8a1b7350edf9606cec3243285ee068215ea13111551e4ac4f8a8243690dfcfd35716b9406cc05d7399e310581c547c75d6d673dd44d0b01d8bdb1708c23eaeb9206c9462fde736e048174a6db9baeeac1dc4a8b8243685e04087e6ff79006cc06502fef2c0581240cd320f42cd564480c82ae0f98f402f9ad3f8e06cec8cfc2ec7d0680d37b1670a795684c458d82436c83e93f91c39f8c06cc03720eb6c2058082ed82e1b3b7f214430e82ae0d8463569cc5c78a06ceca4110d4320680326152d91afe9b1c408f02436d35ac6d23e7378806cc02f69f3ca1057fe1d94ed67861ef843e1002ae0b6e605b8e840f8606cecbb46101c0067f915843b7227b41943b910318a62aa2a39e22138406d196e05e2b68077f40db6a73202964ac391282ae0d874e0559008b8206ceca3cff9d46067ef062c53eab5c66643693024376fe012dd64e538006cbfc20b4cbec05)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0xdd9c7cd80b32daed08bb7437b203b9edea717507e0466f9dca0a8cca60d98b29cb8b9d646008969c3de050ab5786f11387c047a2d8ab83630a70d57a70b8f458753e0871cc37b250b6e212b65147a0466e2b572f48da60d16d630492479cfa884ce43dde7afc3cece6cb878047abd2c6a096aa70cd62354ae2bf09460827fc4409b5443e82f4fe476048ee2a210cb7ba80c9584b811bf928a38803244a344d944bb7a9a787404a33b54bbac68a90c552e9665f141a2e87de3c505ca20cd3fbf53a87204b84fab5b4060aa0c14f8525eff8a0a887b9545683f798355b765607004cdb8a0e7007bab0bd524bdab58570e187947c5ca837a8fc66d29186e04e43028d8420aac0b958a1ca6162938f076f9c62cab01c504a059306c04fb49e079b0c3ad0b56126e1a78a1fff074abc68ec10fbd70803b346a0512c95f3c7794ae0b16a687f7595e5d08725ec62cb0e5f943c236ac6804fb272afbd80ead0ad752673697bfdc307011468eb52d0c41adbc9866051310016c1b4dae0a9822750ee7d582986dc3c6f0a75cd2b6bf2ee464052b65f0e1b28caf0a58feb729467ce2d86b75c7529372782487c448620543e11c959391b00a1a3f5117034f81d06927c7b44d5c33e33aba5060055d96fe410359b109dba6d9fb4fcb1f4066d94752a6e9f36c5c55f45e054362ca416c2ab0099d4379ed4c6a3d58648c47b432d0ad0b290c645c055e4729a36e7ab1095f08d77bf8dceb18623dc815aa5898520bfb0c5a0579b5db4e5927b20920e9d331825e6ab05ff048771411702a6780c058059583e514c897b308e2d8c20e6faed6a05da2c8d876d0b450db90485605b182952487dbb408a4e3e10a498d0a305b554939cb77e90108bc005405cde49794f411b50866fd3dacaa93a4a05908499b19004a6da1b4445205ea794d56a7edb608295f54cb5362abd856bac9fc422b6db65676285006081682e5fbccb707ec4b37ee4573c400546cca5d26708eda6a2f984e0627c35d290bc3b807af4701406ef7c548521f4abe02c29862c474744c0647af69a140a2b9077262f6fac91b02784fe04a5d3686c2f2b9dff84a062741f842a149b80735b0272109640d104da24abdea25626fb19fb0480648795fac1e3db906f9637f02912c7d084b654b1e6ab02448e9acb046066b63b02423b2ba06bd285f34881145c84927cb7ee276bdea938d5044068e9ad98bff62bb06817f30255aac49e046ea4bdf1144f81e6250444206b46bdfe61b74bc06462311b631d6fd7844ac4c3f198ae24fe93b7c4006dbb0218c3936bd060aee99268287d3e8426e4c9f0dfddcc4ad15483e0703b8e376a47ebe05cfce3e2cd11776a040304cfef8620c3a8188f03c072c26ce4d1b92bf05955658e38a5079083df34d5e8e8b637b014cb83a07580c0e99ecc3c0055b382e088687b3803bb6cdbdf7d7839a01f474380785e896092cb8c105215ffc89ea15f8b03979ce1d3e26f5855716d83607b55d2f864d29c204e80201c2964a6648373cce7c475b0bcc5925083407e7bcd112fe42c304af0b563892fca1d835004edb1ce7836b1c4c3832081cb7a49456a1c40476f45edcab90f50832c34f398299e3fbee679c300857cfe185557ac5043efb2ab7c99770403085cf97d96aa90a076f002e0893c5934ac78bc604073ed173645c90102e494ff611cdfdd9c124102c08d18a38543081c703cfe1486ddb80fdf82c1d50541ac9333b4b31902a09123c2195a480c80398a45a751b5e5de829f050b21376e23878c614280953f7d48daec6c90362a6e4cfd303346827c3510f6c686779c29f502609a0cc5033a5c6ca032cf7be1261cf2f982595d16c9e3278cf78e6382409f09f697570c4cb02f7c3f891ea275298236951c9924beba8691930220a456771683183cc02c2bb08f7f39c11f8213cd22670fa6b40cafdf8200a9bfa3639dcf8cd028e384248429d6bf01f1052830c9475b66695741e0af8696c069749ce025a14117228b83df01ce352df78e393607570f01c0b593721277d32cf022620dc3b95386f081ab6d33bccb4e147519cdc1a0bbc5cb26384f1d001f2c80c84681b71801889d397d3536f7afc601c180c2745ba52d088d101c270bca254e4e878166e53f259321321b3e890160cc2f098e11ab8d20192bb538c155af1281451544c8e1d50de952834140d6b69afe9a8dfd301635bef0a6ccc83981235d4a69806444ff8a2ec120e1b1cd18af24fd40135eaf0b431e47df81019d4ffaabc220a88e9b0100efac8f0ff26bcd50108ecf3d0483e6ba00dfe555883f1469c7836cc0e0fe76082181ab9d600dd74b09261ace9900bf2d5b09a49982cdd3b440c11058f75cc1641d700b330b04159656ac009e7d6081680734e1d3e180a12523afe3e7138d800899a2aa4cc4718b807dc565f3bf9f431c8aa8c0813bc4ecb53a862d900619215a49478c1f005d156b59a3b26eacc195c061574258f314b9bda003ca651565d04634003d6570a6a5400a3a28ba00417fd049bdda6dbdb001ce328ee3ac7baf001ead75ca61ee751dd2238021cd18bdaa8850cdc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1ee773966bc2c2baf12290b55b366c77d62c0cf4fe02870d49dfd7eb821ea104f1d01a7cb731203235c0c7f578476b54dcfc0290e4030b00da831e5aaf0c21b48056b91dd436264d1f021785cb1cfa029ad95a737310841e14682479f57981111b7635c0cf747b9ae62d34f80290d147f490f7831dce35664a009c7e611917b626430a463270f494f6029af2c297d88e841d880cd0043ddf7d4116ba35c0d48870b3f640f0f40290c463623233831d41e9528d65877869145b3626407ddebd3e8968f2029af941373795841cfbd0107cb5269c9111fd368ba75599b28b3d58f002a53b3546717c851cb5bbf10ba0d787d10f9e36f10b9c04d9cf0dc4ee02af83c1109dc1861c6fc6e7544bd9a6090d3fb756605793216a44b0ec02b9f48feba015871c29e1963ba1bc9f810ae1b7bbad36d213950df8ea02c479f7724dc4881be406d17baed775a10883b820f4cfe4aa23e8ece802cf0d4776ee38891b9e414f8331242e110626388631c7938619d2b4e602d9bcd7ee7a598a1b588684448749a4a103c838eb6963e578235d70e402e47ac18655178b1b12dbe6341cd3bb79016a395098e9a04a7a9808e202ef4e79a0628a8c1acd36b3d579448210ff0c39b5c5b982395e7ac0e002fa298a4aaf208d1a87a1dab8f0012548fcae3950a1164157a09948de02ef3833a5c6158c1a422e19b5e08a9578fa4f38eb8cff0d32c91e4cdc02e4193a6187028b19fcc57f6e19669da0f7f0b9509b82e3b3776040da02ef47bee6d5968c19b76dbc9aeea79a20f59239b5a19affe5f32808d802fa8de672ec508d19722ca619b86b3c80f3333a1a9c5cf31e2d9ce4d60305f42f35c8bc8e192cf6fe083668b348f0d43a7f9167ae7c4b278cd403116acda322408f18e7c7135488f9c3e8ee75bae48393baf01ee544d2031ce9a88055389018a2a2afc605794960ec173b496ffc34cefb6890d00328791ff1a24e91185d84160acf538df0e9b93bae597fc5072a8c4cce033410f7baedcc92181882aceb4ea56490e75a3c13346b07649de708cc033fd369ed2ec19317d387272f1cbc2a48e4fc3c780c64981aaeca30ca034b9e871669dc94178ea9541739a82d90e29d3cdcd584d6a9550e98c8035795bd8a6caa951749d17ed8645f9da0e03f3c780f6384a194938cc6034b958d89aca794170505b2d2e2719cb0dde13c134f46cf43816000c4033f8341cee5929316c03ff23b455b9628db83bc780c5dcdaf28a944c2034b9eaff472a694167b8656446ae196e8d925bcdcc3627bb981eee8c00357cc8ca784f7951636df141485ec6ae0d6c7bd41713a464918caf0be036416795b6f459615f25d05a5452eff70d469bda60c78308693c6acbc03709a112383379715adedd2c203c09670d20bbe0a9e4854c4674130ba037d3b4b4e0a1998156991a84816ec0108cfadbda615fc6530e0c368b803707be1172a1e9715254f2599fe0abb20cd503e0a91746eda6dac5cb6037d646eadfb2d9814e1201754ee8b5338caf23da61fb699b591c554b403705c56a70ee197149d18821a34df3df8c8943e0a7db7e9af8415f8b2037da55af5bb479814594d9945bec9a3a0c6363e6ebd630687ab2928b0038b54a3126246991415906b7b24f9bc40c3d7be0a84956e9da70264ae037d8dc9faf9649813d1fcfe743743ea18c179bda660a83889afe63cac036f7e4ceb360797138e85e24917ab8b60bf1bbe0a766d00b6985b9caa037dbfe6c93db798134b24454cc5a782f8bcbdbe6e8172317cb6a5d4a8038c280326358f991307d11d754fb1b300ba5fbed2853ccfd4cdd3d4a6039aaa403ea2d49a12c493d6c9be5b5e08b801be6e8c62c76f067644a4038c001e7288f09912815de88d55237d20b5a3be0a9734f69d4e52bca2037d487f7d491298123e36bf8a23fc3468b345be6e85002ad2fe3d1ca0038c1b63c0aff89911fb25f1fde402b000b0e83ed2679da3901745509e039b17ef8c78019a11b81ca63c1e2b7498ae8abf36467a37101f29049c03aa2292115ffa9b117540fb8c3a56f678ac2d3f9a0e86419f25ae149a03b983f5bd80e79c113274c11bfcf27d08a9cf3ffdceda2c5af430d09803c903248889339d10efbfe7795b240d90a771bf9a1a36a86cf0c6009603b9566a26b1009c10ad22b3bfab147758a5143ffdc30737e214d71c9403c931bef299779d106abdc3bd38dc2e28a2c640614fb5ebb84d41389203d97e251149509e10286930d1cdb4eb00a077c0c4d436140afd28549003e9ec03d2f8959f0fe64ef10d8ca79a589e2941283b8ca8c8a016308e03fad362b5b834a00fa45f64e39548fe909bdb418b8d8970616ba9988c040c15ee45ccb4a10f6292a923b078b7b8998cc1eece1e02f0f0128c8a041da43aab0525a20f20d78f0fe1f24fb0973ec25205e1bf754f8c1488042f5962fe93fca30edf402e9b0293e64094f042b52bc8ac821b06548604415e50577a4ba40e9dc4039afd343e0092a2c252137c79e24eff2084042f1bb14724b3a30e5c5a3030f04e4f409053c2b5229ce185de3c0c820441885e4bad72a40e1af9986f55788c988e05c3182d1f74f06562e48004540a5b4259f2a5) else (if k < 19 then 0x30f0aa696668301589bc6627c31126ed9578f99d7e0172f45cb0fef36030a725a3066623c9c9b9f6a75bf48d0af756a0a97c016c43e084fe035f305da43597a9ff7a51b78727c30f7a74f2850ef57a0172f729d4a324603014297e421f863961b519282a270cd254ddf5f1780179b0147b61f1612fcab22416dd6581f1b2aa28913cf09a930a98357601806bd35b87d2622f814188817da58ea1b03ba82a2a6c1d460e6b79740179aa64ddddb1612f37e8b52556851769adcda7c323cbbc9561fcc9720172d4c336fb3f602eeea10a367e9d3e99ab5ea75c25bf928c51dd4d70016bf0694bb6165f2ea563bc824ae54c31a8f0a7c31e9d1f434a1d056e0172ddb6c39b76602e5c30d9878a19f471a682a82a12454f40cc0f696c0179d40f270995612e1301727b18220e89a413a891042f8816e448e96a0180cd706fb19e622dc9dc885d8d2b2891a1a4a8f7f0db49797c0271680187cffc5c86a8632d80c22900fdecd7899f35a8910974e894c0a6d9660180c42d92fef0622d37b97aaad732c8699cc7a8f7e802c64539f4ed640187dfa2a64a7b632ceebb7ca51bccc1019a58a95ec1387bc0093f2d62018f049d0a41e3642ca5c111e8fb61a58997ea29c598a48c6d5b13716001962cc98c16ab652c5cd16aaa10759c19957baa2c6aaede7fed5eb15e019d5e9da60e85662c13f3d4543262aa69930daa9333b0bc0c131e0d5c01a4a0c378bf9d672bcb19dfe43a1e0399909e2af9fae1a6a551b8055a01abe635bd164d682b82522dd8906bc9998e2fab60b8f15f17471b8d5801b33c53999bd9692b398e27b3614b15a18bc0aaf9fcb799e29a8e7d5601abe2d707e180682af0dc967fbe8b36e189522b60afb6e65116c4655401b34d5bffbd95692aa82ebb6ada2b659186e42bc760db236062f3915201babb5289b5a26a2a5f9388efb895d1d184762c2e08ab138e4a03f55001c23ab1573f5f6b2a17039d71e7c1226182072c94aad78513d0a2394e01c9c4a94594026c29ce7777d3ad4334297f982cfb4b2106ce2bdfe14c01d152303fd3356d2985f6ae8d2784b1a97d29ad61e5bc5cae2767a94a01d8ea78a345296e293d7d812c37adf6397abb2dc87c89bfc32f0be94801e089fdb7034b6f28f50824768e5c78f9784bae2f116ecd34f411194601e82d26516e287028ac9a6e91166ba39975dd2dc8805d27dbdf73554401e082ac33c8e46f28643840ae56160ed9736eae2f0baacbd926843d4201e8383b08922d70281be1ab85782477a971002dc8862984cd1185914001e0777745432a6f27d39aa6fe9eda51c96e922e2f03e27ad6d2df053e01e8475f588c6f70278b5b7632cf0104016c23adc88a136251ca050d3c01e06fced99afc6f27432c03fc0db4c2e969b5ae2efc03304f8c6c1d3a01e856dd93216c7026fb106bf79fe743896746adc894007b7b8979593801e05c1a2362c26f26b30ce85684868c3964e8ae2eeff8fea6561b053601e86f067d559470266b0d6f30aea7d371628a2e9549ec442e61bd713401f08607e960d47126231611262b5c12e1602baefb9fd1fc0d23e3c13201f8a53fe89de77225db22c3bfde56cb915dccaf61f3af61d0c2cd75300200c899759a507325934805f3974cf8195b6caefbac19c91021b0a52e01f88c1d4599cd72254b81fa0b35efcf61590eaf61e9566fddec8b052c0200de037795d6732503c872c2403dc57956af2fc82050c6f5e1d6092a02093cf8a4ced57424bc2c6dfe042302315450b02e4889dbb10b7db5280211bb07d656047524749d307fc045d85151f230946a5f4d701658ad26021a46b283d9e876242d1aced17d599ef94f92b0fa85c6d72ea8bb69240222e0248ecd507723e5a10b37c99745814d34b1609cdf56a5a62e2922022b82def7711f78239e2b9a260203ac394ad731c6b1ce92268c40cd2002342a4516e140792356bed52bfa4478214878322cc267c1c78820e51e023cdb11dcba367a230f5f240fab9507f14619b1c6b85881031435b91c02341c04926b057922c803d3ac6f63f4b143bbb22cc037653e49055d1a023cdfdc71d2bb7a2280cbe05f62cd2901415db292b667be61b0b139180245cac9402f0b7b22399863c74d52eb593eff32f8aa5cbd098a161516024ebab13b6f987c21f27b5e60fa7b51993ca1335e931622d01228f9140257c3d57b1c047d21ab62ded3d621fc413a42b3c4798c9bff5b19ad120260d216ec20ef7e216465b89548bd808937e4335ea0c2ca1b8ca8bd100257a4ab1f9bb87d211d71c50a2c2fe941358633c474f34246efba650e0260dcaa425bcd7e20d6826ed3148e93c13327b35ea311741e02dc910c02579f584b61b07d208faa538288759ce930c9b3c46955cf012b9e010a0260f7a5aea28e7e2048d6e5b685d4ec512e6ab42a2d43679f983c5908026a556b8237de7f20021190f7f69748d12c0b348fea247984535429060273c3c158711e801fbb55b022b95265d129ac34f5a24b96c0120bb504027d3d428c5e06811f749e8d75b70838a9274d348fec838da1d0c20d020273be21b7e188801f2df0ef90fa2f8f9124ef34f59d89329d595c9d00027d4895ec34de81 else 0x43a73a62e1b502448a580b1fabd39100f4beb28dfe00fb1b45fa180a4c435b3e7ccc3544e352559c1f437b674397c3ceddfc00f630f3605ff74b430f47828c7edeb6ea532e1edb25b3711f748595fa00f14399c87fd74a42c366d352de575f8250bf9e72db2521b214a6cdf800ec487212203a4942778da054302eaa624e511edb21f553a64547e5f600f1484513b52c4a422bb6eda310a0d2a24be09f4367855ed3287a5df400f649a87645834b41dfe53de6d96402ba49719edb2476ce1a6ddf55f200f145216060c24a41941d9d896d48822247031e72e66fecc743ebf5f000ec3a470464c749414862a246f579c8da44939edb1e2440a0478f29ee00f14d200893504a40fcb1d32b73aee2ea42259f4350c280fe4948a5ec00f66670b82b1b4b40b1061f014d0c7fea3fb69fab80d348aeb6c0b1ea00fb8303704e694c40656219623676de823d481f435499c6864fbce9e800f66185d5708b4b4019c0a4eb50ff4c623ad91fab7f8ab49627cc85e600fb84a92c26a34c3fce26e8e1e8c11012386a1f435875fd44ec7b49e400f65c8e42da324b3f829a1b8a1b6c3c4235fb9edb37d89ec125de4de200f12c1695121b4a3f370fe6d9f3b31412338c9f435729a9721eb8f1e000f65e3dac64354b3eeb92ba22bde9708a311e9edb3e5c9b3a1db419de00f12398ff963c4a3ea0182b2b55d83ca22eaf1f4355dac98b42949ddc00f65ff3b96a594b3e54a57a996c1838d22c409edb424bcdf9465fa1da00f11e7019bf1a4a3e09380d45e27fa18a29d21f4353392a5b2ef1cdd800f66369fcb9324b3dbdcd42de742f3b9a27631fab62d510af736b51d600fbaa20b7bdab4c3d726a6675e570fcc224f4a0136e79f793eed145d40100f614e2081d4d3d27177dc6c4ec2f922286207b722501c14d7e65d201064ca362b0444e3cdbd1f8a9e1d86f5a2017a0e36f1e42cff3a509d0010bac2879abd74f3c909486e6b398c23a1da9214b680dd7042fc221ce0111111cd29803503c455f30ac600911e21b3b21b35cefa6cb13e0d1cc01167b8b76f866513bfa34b6ab1ee4216218cd221b4c635a08c29f95ca011bed593af3e4523baf1aa2d6995c1eaa165da28333a3f6e8a2e781c801216a5b9c27ed533b64060de74417f60a13ef22eb18252130614259c60126eb2478cb63543b19020c72f3f2c36a1180a352f45c8df5902231c4012c7760327e5f553ace00d197b9be4dfa0f11a2eb19886dbb59b465c20126e9375b6622543a830d863ec51da5020ca32352ed64ccd2c64f69c0012c8115f8ed66553a381d07525f9c39c20a3323babfdaf5a2a34b9dbe01321ae9d2556f5639ed34f3902ad022ba07c42352f19a61eb210d05bc012c7b2e031aa05539a2528184c2f751320555a3babd0a1a3c29bc51ba01321ee0bbed94563957788981859ecefa02e72352f5d76600614821b8012c75311eac7b55390cb27c1b0d2e4f92007922eb389a00270cd559b60126bd56d2f3df5438c1f507186eb33c59fe0b22837fa8cc3ab318a9b40120ff547246e353387748dec3df5b32e9fb9ca2eb2ff3a91f7b63e9b20126c9cf18b89554382ca56ae1f826d341f92ea2838403058ec50101b00120f903e9fde55337e2108e423c55c0f1f6c0221bdf5e0313c044c5ae011b1d93b084a85237977e9fe3f8b5b961f451a283828be4d2ac8f15ac0120fb299aef4b53374cfb68fd7f74c521f1e322eb1e5e0aac694fbdaa0126e393c322ce543702840badc1310f09ef7522838878b0302b419da80120f262db05485336b8159d2233b80a31ed06a21bf70ab7cc528c1da6011afa8bb32dc152366dad28a8cfabe4d1ea98a283857ba71b74e551a40120f6d9fadd8353362356bd5fb5e78be9e829a2eb0ae7fe45735851a2012700b6143ef55435d9035796a85a8e41e5bb23528ed19569561dada0012d0cda7549cd55358eb9092ca50a4e21e34c23ba0e2f7d081a84499e01331fe213265a5635447df8d1c4ff6f81e0dda42185ee5d153c3a219c01393e878bcc8b5734fa555998aecc3401de6e2488f474ac3d721e719a013f6b58d2b1125834b02fd160e9f4cf51dc0024f0616f7abcfa174d9801459a8d1fe6635934661cec6b109d7229d9922557c518a846c20c6596014bd83aad139c5a341c136978007cf701d72425bf2410d46bee907d9401521d3e5fc8cb5b33d21ccbcf3e266641d4b6262679965b6a361f6192015871229772c75c3388360f99bef927b1d24825bf2c018e0d834d0590015210a2415c035b333e58e9e14a1fbec9cfd92557e337ff35fa657d8e014ba878cf8feb5a32f48566315f492c79cd6aa5bf273089c881f52d8c0152185ddb00cc5b32aabb90316d57b749cafc262666523c5e96f64d8a01589011414c095c3260f4f6b2ad34bc31c88d25bf28ceca616945ad88015215bf85f8d05b3217381a99f3943359c61f26266173895b55d09d86015897f908a0f95c31cd81c361fc293421c3b1268d96d5d7f42796bd84015f1f827bc9675d3183d885f11f9033a1c142a6f4c5ab42ff905d85820165b1c5fe6af85e313a35dd782c90d681bed4a75bf13632162c529980016c4973cb2be75f)) else (if k < 22 then (if k < 21 then 0x56e38ddc47a41288c2f446184d76d24b4e5f52127e00ac000b73b04b3a5695bfcc7a0fbb728af1c718b6b810e4b5a7243a7c00afea35427aca3b5647f79e13f2371e6aef48991ff65eca618595527a00b3d740c6df943c55fa335db0461ab95aecc9998932b5aed4b00ee67800b7c63a7634b83d55ac7505f1351cd0c2ea4b191ff9531caf14e7867600b3d457f4ac353c555ec28ca33fb8c752e7cc98b6c5dfc31746afba7400afdc96d208323b551116092edad7d182e54e184d95675647ba01be7200abe1dfcd1abe3a54c36b83555a407eb2e2cf18b6c4e0f5a521f2327000afdd946e5ce33b5475c4fa2eaac62c52e050191ff25c3b99fb626e6e00b3db45c3d7793c54282c7534cd669212dde098b6cbe30c0e2f623a6c00afd6903f1ff23b53da97f5f327886712db71184da76cb89e2419a66a00abcfd4fe0f2a3a538d09831322aa20c2d90218b6c8dcdb3daf835a6800afd99cadac7c3b533f893ef8fcd93f3ad693984dae841b8daadf826600abc8a5e82c8b3a52f20f16a56c990ffad42498b6c5cef7f2e73dae6400afdcb8b4b3323b52a49b0ec60ee7cc42d1b5184db19455a6f268be6200abc5851c0d663a52572b1f2660b4d502cf4617e49f65d332bcba0a6000a7ac38fa2c4d395209bd3c700272c6a2ccd7184db08de0fefa07c65e00abc6922f0bd93a51bc5bb2471c7ae792ca6798b6bb89a80f123dde5c00afe7453961ba3b516f04808b60462c0ac7f9191fc159388a48e22a5a00b40d523896723c5121af621b07d3fbaac58998b6bc934dc0f396e65800afe63190eaac3b50d45e6bdfa6b47f8ac319991fbf451e0e9f9b8a5600b40f7b37ad3f3c50870f8a8e68d2a69ac0a99988c0ec794aacce965400b839da35ef8a3d5039d7b354e9c2f60abe3a991fcaca29ee08c33a5200b4036ace616a3c4feca1f79a272c33dabbcc1988bfdeb9ec706ada5000b83af671ac493d4f9f7291b25ab92faab95d19f1b1c8606fc6337e4e00bc75da4dea7b3e4f524767cd1a467152b6ee1a5aa19405ad1bd9364c00c0b2fbeee8483f4f05229c22763037f2b4801ac38e308d9c433c6a4a00c4f37eae9ccf404eb7fff1019025442ab2109a5aa2a44a8c218f724800c0b1da5c7a213f4e6ae3aae4b7ecc182afa11ac38afe0b955a17564600c4f6e70532aa404e1dd2188cef849b4aad311b2c6dfdea16aa71064400c941adc3b173414dd0cd70f15626a95aaac19b954a886a8075b08e4200cd936837bd43424d83d5c90eefe54d02a8539bfe20930e50b2a53e4000d1ec2d0b4dcf434d36e04dda94d93f02a5e51c66f5875b1b54f2c63e00d646207ffdf9444ce9f15c3e8030d8b2a3771ccfc736dbc2c56c723c00daa3a3b6d917454c9d06c956f59f56f2a1089c66f7b6b56060787e3a00d643bd6a4219444c5022c8fb47f416929e999bfe2b7fd4ec6ea53a3800d1e03d93f358434c034794737a2412ba9c2a1c66f350cb7072edb63600d648936339f4444bb670c978c13923b299bb1bfe2db49b76e1431e3400d1ddce962d8d434b699c342e87ec411a974c1c66f235f330a3faf63200d649cbe45f32444b1cd2b487e596daea94dd9ccfb12c791eeaf4963000dabbede54f46454ad018d38e085215a2926e9d386853a8aaa99dc62e00df36c6930b6a464a836a2d902250533a90009da119dd5a3ac6c57e2c00e3b7ed9e88db474a36bdc876facf1d6a8d921e09ca46996ba3a6ee2a00e83a59ab91dc4849ea1cb164f868d9628b239da11f845dcd5451d62800e3b189cb981947499d7ddf0d33fec7aa88b51e09c9243c4ca5a13a2600e83ba302b02a484950e5dec2be782d3286469e726f5b14248534fe2400ecc99ca4251349490454b65b30c43f2a83d81edb1225fa887b728a2200f15b7d54a79a4a48b7c82122f565370a81689e7271a4abcdafbb662000ecc6fee0d45549486b3dd67dec4ec5927ef91edb1100b0ef573ab21e00f15ccd56379d4a481ebf0a9b4d09f2ba7c8a1e7277640d02989e321c00ecc063800a554947d2428d42b4b58c8a7a1c1edb0fd96bebdf17ce1a00f15e21e65a944a4785ccff889302f02a77ae1f43a4d6fb99d4ac821800f5ffe29c27604b47395e67759a6ed152753f1edb13543f806e6a021600f15a189a28244a46ed027c46094831fa72d09e728b27f51abee7421400eca9686d4e904946a0b4af95458270aa70621edb0c450019be0e721200f1626701a9fe4a4654693fbd140ab6126df11e728c566163e5fe121000eca80329a192494608228baef5072bd26b831edb09e71b108409b60e00f1653403ec2d4a45bbe2f6947e03a2e269141f4383e85ae92214ba0c00f6269e9fed254b456fb417d7e1c7ae0266a51fabf58e6bd45c55b60a00faf202e0e0784c45238c6d6f226ae7d264351f43878284d791bf8a0800f6224b599cde4b44d7699430e37fb29261c59edb1bdf331afff1d60600f14fad4af4ca4a448b553ff1ebc71bc25f569e72b77e610207735a0400ec744684630b49443f4359c4c77163da5ce89edb1aa82a314e95d20200f15127319fd04a43f33da50f6a0db4ca5a799f4377b9377d1cb3e60000f63576ea63084b else 0x6a8a37663e5a1d97a394050d91e06d90caa98b5efe0050449ae9c889206a3aeddb180389b9f391858dfbdf69d6930fc146fc005385433bcf1e2169eba791437153d3038f068e65dcc5737946fbcafa0056c73ea081a222699c62e8970ad328cb8c870ecfd9507c49a397f6f8005a09e3f62de923694d266ab1c935cd5b8a070f39d1c621878e8cc2f6005d4fdf13c1332468fdeed7478ea3f62387880fa3c7c68941f3bf6af4006097ddbe81be2568aebdd68d311ebb3b85098f39d50f797614eee2f2005d4d2bcee37824685f91c764728ef59b828a8fa3c54dc0727918bef0006099e71e9c522568106905a569e850db800b8f39d6b62e5109934aee005d4bced27db32467c141eb1e3ee8affb7d8c8fa3c47a2483a5aac6ec00609a9609079e2567721e200d89574b3b7b0d8f39d85de98bc0c552ea005d4a7024563724672300f808a0c5cb23788e8fa3c1289e9d25cc6ae800609d56cf8a452566d3ec23982cce96bb76100f39dc87b3c60dff22e6005d46f8b66124246684e1588b24e815d373908fa3bc23ece71d86a6e40060a18951481b256635db96ec9ad6f69371118f39df0c6b04f8c3f2e2005d44db7d7cb12465e6d783d2378368e36e928fa3bb4caad3bed1d6e00060a23e51565e256597d87e64537ab8cb6c13900d95061462df70eede006401c1ef40ff266548de89d6234f886b699490776c370e1811502adc006763690a0df92764f9e9a95eeba8de33671590e140ddfc5100ec52da006ac73659b3ef2864aaf82d6d132d90636496114b13d2a7da5ada4ad8006e2c73fc75c529645c0d7eda01b2cd53621691b4e360a4003482e2d600719495f288532a640d2b5927ad17d9135f97921eaeaa2fc79e440ed40075005c4584b42b63be4ae98758bdb5a35d1812887918b28ee79cd6d200786cde00e8552c636f6de72485de49bb5a99921eb060ce885bb3ced00074fee483aff92b6320929bed84b29f73581a91b4e884806aa9ab96ce0071902eaca2b72a62d1bfea1a9850946b559c121eac141c7df6f822cc007502970625bd2b6282f7963563303b8b531d12886a74c1b5a36b9eca00787979c0a8102c623430fdf19458ee1b509e921eacf1ed311b91d2c8007501d6d4258d2b61e56dde1145518fa34e20128868b88ff5bb8816c600787afb1efbc72c6196b5306cda43e1cb4ba112f21f4614c85ea60ec4007bf8ab66c4402d6147fe41d1599008bb4922135bd4f41525d4d9a2c2007f771ed6962d2e60f94c929b3ade4b9b46a312f221e5c7795fc7fec0007bf65fedf1a62d60aaa0263df6ef47634423935bd252a8b873912abe007f796d5517cd2e605c01d27a3a0a298b41a492f228f2143ce4cf2abc007bf02a53170f2d600d65438a0a30a1533f25935bd1703ef1edda52ba007f7a359406d82e5fbed1929e39781f7b3ca612f22d61166c756652b8007bec3be1cfab2d5f704892c14ba22bc33a27135bcc17b7807ca73ab6007f7ef8e60a592e5f21cc1e4aa27afc7b37a893c56488a5722c85e6b400831754aff1d42f5ed355102fc77eb67b3529942efa46657cc6eff2b20086b21e84e2d6305e84e19daee522927332aa94988e36588b114902b0008a4e88dfcf54315e366ff9976056a893302b9502213f16ea9384feae008debc40adafa325de80ea9a8d937f1132dad156bac1dc0cb3f27c6ac009190673e19d6335d99b0ff322131c4e32b2e15d53529aec45e84eaaa009536b3e9b083345d4b58d00ec77e0a9328ae963ebb77f30e54a922a80098df81a39e30355cfd062002f6491993263015d537e93a889dfd8ea60095342f694873345caeb8f2d8082f834323b1156bb71bf27474ff52a400918655355825335c607324c5e20ff383213295d53439ae24a10e3aa200953794d46b5f345c1236972a435707c31eb3963eacb72e9119cb26a00098ed1c14d24d355bc3fbe48954e4651b1c3515d535272b7cc446be9e009536b88317d3345b75c4e928c0ef0ed319b6156bbf72c895ad68869c00917e9b1b6f58335b279383e72832bf7b173695d5325c1bff27d7429a0095395248606a345ad963fc38d07c804b14b8156bc06192363084969800917dbc5fe916335a8b3a0fe1dad8e383123995d52f8e704e1e9a029600953bf0ec36d0345a3d13e29fe05c1cbb0fba963e9cdbc3e8794472940098fbe69c532c3559eefea7148ac2ae4b0d3b96a801b03c306242b692009cc3d5f35c953659a0eb4fba18b9db9b0abc971165929c0682f31a9000a08caa3ca083375952e72a157cf49303083e177ac1dc20f181de6e8e00a45cb56fc16a385904e8be8df7d00a8305bf1711686faa91d3671a8c00a089ee8869c33758b6f0114009140ee30340977abefd04264dabf28a00a45f7511fda9385868f94ef0358a003300c197e41494dead2efa568800a835e70801c539581b08505e84f0e372fe43184d674ada2297cfbe8600ac0f1deadb8b3a57cd1d19b55af40362fbc298b6b71ce154b286de8400afeb1dbc8b8e3b577f3b8ee1e8ba5bc2f94399200218fdaaeba1ba8200b3cbcac6b5743c573161c92d49e55082f6c518b6baff70be64e9068000afe757c4bf573b) else (if k < 23 then 0x7e83d0d916a0bb0bb433cb86ed16b7d77d52f12f7e001ff69653285a107e335ad58b71a46624314c8757abf04fb1fa8b037c0022c59efb3e09117de2ea720b63f7bb942ecd07c23e58c255ed275b7a002596a1eb3c1a127d92811c2dbe460da42c4d882ccd3a63c5e245637800286a21a32ae2137d4219302feb3a056429cf08975b67154c84908b76002b3e213d5af1147cf1b418b1c96b0684274f882ccea4a39e80de07740028692156d7f1137ca154ad35b58737d424d107c244b832f772c39b720025921eb5ca82127c50f9856050ef30d42251082ccc82d046db0e2f7000286aa543645a137c00a57e070bc8ffec1fd207c2484871072bc2a76e00258f94905fb4127bb055c06cd20e261c1d52882cca5df0c125769f6c00286c2d880049137b600a4edf46b582441ad308974a4d6a23ee0f9b6a002b4a506a149c147b0fc04c841585ff4c1853082ccb1589ee3a1b0b6800286ba9dba5d6137abf7eeac1c8da534c15d3889745fd1db1ac381b66002b4d6a58499c147a6f406b44fa2258d413548901bf738eb6247c6364002e3034f787e5157a1f0a98dab8e6759c10d5896c34937673deb50b62003116228389641679ced63988da9e9f9c0e560901c02d1ae79e96f760002e2fae7b9b3f15797ea6351443dca2fc0bd7896c326607d01bdc4f5e003117b71c74dd16792e7a8ddd2515d6b4095809d6a27055fc9b89835c0034015610228a1778de51d0ccd5dfe1e406d88a41110590c152cafb5a0036ec04dc9a2c18788e2a8935f885e0c404590aab7ee00ecd1c129b580039d73bdfda0919783e0c081273ad851c01da8a411568ca6d93b1b3560036e8cf7bc61d1877edf4de5b3dea7a8bff5b8aab7b3458a5917e07540039d9edc398cb19779ddf2d55ce9c473bfcdd0a4116252350ce314b520036e844e9191f18774dcc6e840808c5ebfa5e0aab79bb3ed13438ff500039db038226fa1976fdbb293456df56c3f7de8a4116e1e45b834e574e0036e7b9bcff701876adacd7b9d2e8385bf55f89d6b582747c6b8c0f4c0033f35905717817765da2f60b1b211f83f2e08a4114a9fe756b5f874a0036e95dabc4c618760da1fb5c87b5401bf0618aab6f5e085c3d9647480039e2afac94f31975bda9f1a13a8c09d3ede30a41192278188cc80f460036e608eb876218756db66421b55b1e2beb648aab6d1fea784184eb440039e45cdaa4d119751dc455f0041ba24be8e58a4119e21f028593e7420036e5797109021874cdd6c756fa7fa3a3e66709d6c8e41fe09b617f400033e4e654e09f17747dec39e1685abf2be3e8096c7966b27a6cbc2f3e0030e3325df1c216742e07b217754ef7ebe16909022cec1ae3caa57b3c002ddf3a242db71573de262ed75eb3048bdeea896c77e46d8c34e6333a0030e455c7edaf16738e4934898cd9f42bdc6b09022f3094062c2aef38002ddd8367c2ef15733e724a2beaef659bd9ec096c74dc75743db943360030e6a1cc0e361672ee9e6980433ef453d76c89d6b9037de53238f7340033f0e781989f17729ecf198a642d0803d4ed096c7724d0588d0fbb320030e4e52c66d616724f014fbad6e46d6bd26e89d6b8406abc4da40f300033f17c27cace1771ff3cb0ef1285da73cfef8a40f4c6833b9934972e00370193b37fd01871af7cab98d98325fbcd7009d6ba8d2581fba7472c0033efb8d9924217715fbfb8b467096ccbcaf08a40f33d4a5854caef2a003702c1b35ebe1871100763b200a8a7fbc8718aab299e7e28a1746328003a1791412b721970c050993d6048cbc3c5f20a40f402913b5553332600370229ad31471870709ce4c89e80aa53c3738aab28137e3955aaf324003a18c1fd9574197020ef5fe81c7ea063c0f38b15590ca11772f6ff22003d31be8ac44b1a6fd14b2b672739d8dbbe748b7f855d942f31a1cf2000404e586d2e5c1b6f81aba32a22458bdbbbf40be9af58654ec80f671e00436cc425e2f61c6f320f39f4a0c0d70bb9758c53d7c3b2aca6b0d71c00468c679c985a1d6ee27dc6fa693e6afbb6f68be9b4d382f3c947bb1a004368798582361c6e92ef788c3c2163ebb4770b7f937599401e911f180040434f5e6a451b6e4362bcdab94913d3b1f88b1572e10de19635ff16003d1d86d20d5e1a6df3d9279070dc292baf798b7f91e265a2e8f25f140040448ce4340f1b6da45125f0f7192543acfa0be9b019e7fce6bb631200436c3217296d1c6d54d10b545df6b84baa7a8c53ca5de8e69438ef10004696f69f19191d6d055a76ae345f94aba7fb8be9b4dce334ac740b0e0043686ab223a71c6cb5e8a946f62baab3a57c8c53c7fa4970e2b0130c004698ddb5574b1d6c66787441ee70125ba2fe0cbdda4b7e91dcc3470a0049c9f396d84c1e6c17103df0fa4b0bcba07f0c53cbf9a37aae0ceb08004695ab8b546a1d6bc7a9a1ed22dae7139e008be9be74eef1d9c77b06004360bf190a2f1c6b7847d6bebce1d46b9b818c53c99138c1f297db040046979a4bfa871d6b28e943110474200399028cbdd311c23b45b91b020049cfc0a082e61e6ad98c4b9ff0b6225396840d27dbc42d6240fefb00004d088ce9dbf11f else 0x89e01c73448058e95c8db101eb8a5544bc3481afc60000000000000004898f047cf8ef5a42ac8b32025670871d21d01c13c40002985d81e93105893dedd2f712cf1ddc88b282c15612d0ad31f58bc200053126d7a2f00688ecdb0f1649ba5cac8633032c39ab73aed89d33c00007cb347b367007889bd6a75c280e0e3c83b383971616035ccb0b7bbe000a69f1e25e3408884ad77ed4ede765948133832c3c4b0d229b8413bc0007c97c01b4730787f9daf732134c433c7eb4039714c5912d055c4fba000a6acef8585d0887a8dfc05462e1065c7c35032c3cf36fb7b38acbb80007c90d402a8e078757eb20912719ca9479b60397117a03f2b36fbbb6000a6cfae45a35088706ffc3e82fd5741477368401e15f0b0b71e20bb4000d13f8df26bf0986b6170eaddaa91b0c74b7046caff05ad324559fb2000fbbd84177500a866533aaf676fd852c72380401e407cc8432579bb0000d12344dfd2809861452f1548f98d3b46fb88397197448f363cbcbae000a67ad2fb1670885c376387d906536646d390401e207671019e183ac000d138a2aac7d0985729ad5b19d306af46aba846ca9ef7fa6d08e43aa000fbfd96608f90a8521c3765e14e7d024683c04d76fd5dc081122b3a800126d80480a360b84d0f01c8774a129b465bc054233b979f550bcffa600151c802a85380c848020ca3441b98c2c633c85acf599562be0d2d3a40017ccda695a150d842f5428af15ec346c60bd85423511e0f8ddf3dfa200151b9880018a0c83de90f921cc66269c5e3f05acf0e05a3abd41cfa00017d00a0fd15c0d838dd07e7b3c7ba6145bbf8617ab54601fcec9239e001a85660da8d70e833d115ea00679b82459410682651b0057ec07239c001d3b377e14be0f82ec565087c162634c56c206ed1cd8bf1793f89b9a001ff26a3572e910829ba20f515e32342c5443068268817148dfadf798001d38e7905f980f824af5fed2c8776a3c51c386ed18c06330d959ff96001ff535bdc9c21081fa4b4c993bca15dc4f448682693093cd667cbb94001d386fc029760f81a9a3579dacd3591c4cc586ed1761c431fe222792001ff625d95deb108158fcc19b3ba11ae44a460757c4e37807b38853900022b4543e1a9f11810858ea3faaddfe5447c786ed18c117a235c6f78e001ff534c667191080b7b932a33d7b14e445478757c2d398760382c38c0022b5bf118c5a1180671adb6a45083eec42c906ed1971495cade4b38a001ff4bb81fcc01080168369b255c7dd8c404986827381bac7f180ef88001d3157280d5a0f7fc5ed59cb21d19cdc3dca0617ce431490da2d8386001a6d788dc9fa0e7f755a0e3cf9cb05243b4b0682721f8e41f9c06b84001d324c27a4ec0f7f24d07976d2f7878c38ca86ed1120a3f27fc64f82001ffa7e7df3b6107ed44b12132f0632bc364b0757ae0b086194b7c7800022c42516f2e011))) else (if k < 28 then (if k < 26 then (if k < 25 then 0xdf82ff3f2a6f1b7708be9c5b31a0f0b89fe2e087e0d9321c23bcf09ac0db6fcfa225570a248899b46160dc2a64fdafe247c0da60e76e79be2ad0d75dd038c80202490874cc5b32390a8c8168c347a0d92f492cf6f1eac0d35010527a5a037f884fe4615ebc68dd272c808780da6b3796f18bbad0cf442dc79b035043882afc678a511976a44a770760dbabc8d8c35edae0cb398d620c225d57880614615f5d7b85620dcfc740da680cd17de5bad0c730d638dd1a70b807e14467895c7b46b7c8774720dbb0a77e4c3ceae0c32ab6f32211774507bc646160a96d3f61888c8700da6153167d5bcad0bf269292898db28387977c67885f08b5752f45c6e0dbb5e1c3433dbae0bb25ccd82d5c642f87729c6dae65510d5f9ac806c0dd1386158d2a1af0b7293132974a17eb074dbc73d2568f023a854286a0de7cba60af4acb00b32d4aa70842be138728e479f5ed3ff38ff6864680dfe7ef2369543b10af35b840f78c3f88870404801759de25bcfa240660e15fa2173654bb20ab41ded39f002ddf06df2c8636e9fffbd4c750c640e2e26b3a0e937b30a7504ec694999edd86ba5c8c555571aad9d3294620e46c2d2019eb7b40a35f84328268a43886958492735e26ddc414d3c600e5f850543acd6b509f73741e113933988670ac988f099c402d917bc5e0e7935bde9dc01b609b89d27ad048e351064bcc9ea97dd90a777df7c5c0e936495b7f2b6b7097a459438012260b8626fca4c1dddfdc64a0f245a0eae70bc2d3965b8093c4eed4605ea8de860214aad73682961023e14580ecacc74d67cdcb908fe74d4c7cec1d6e85dd3ca4c2c2537a851af80560eae0accae0c88b808c0f2dfe605a72d205b85c9eb10f41426a82788540e900567b5e7f2b70883cd05883a334f805938ca4bfe17f5a97e5bd4520eaf6c51ffbff5b80846d6d25ed94b072856f9caacd3683cf70ec50c500ecf907aad8371b9080a5452e9b9ae07a054bcca4c37f1cfca2412344e0ead8e1682786bb807ce057c725d5b5d40527f4aacb993be1569ac644c0ed06ee36b2c43b90791d9d3af7f2d478050424b0d299ed2219cfc404a0ef3ea623d928eba0755bffc7551506f884e04cb6d90c121d5a7ad3c480f17b5411ac23cbb0719dc8ce742748d884bc5cbcddcaf9b7a31e348460f3c76cc3b59dbbc06decdf5af13ad2d984988cc2dbe31ea2eb1d83c440f653ee1e5a55ebd06a3d3dcaac3f963d0474b4bcde6eeb569bbc044420f3c0dce6d732bbc0669036037a1409c80450ecc2da963a1983468e4400f66175495d852bd062e480454d12852b042d1cc8d6148459d5cd2c83e0f909071f395a0be05f3b793e42d9391a840954ced03b7308c4378443c0fbbefd4b9cf92bf05b97fc63c37655c303e58cd4c79d4b72476d7f83a0fe93a5036e446c0057f8d0f4e04ad39b03c1acdabcd66e0daef2e3c381018129adf9b43c10545c9bbf257b0814039ddce0b0947414e89cf70361048039f8e24b9c2050c4f9d18f137938037a14e6a208d609ee28b48341079b3457fc7f4c304d2ee7cf5f2fe94003564cec92b5424bb1b50003210abff1bd8fa73c4049a0f20fde2ed8e8033274f27f538d3604017c03010e1953132c6f5c504624eec5d555c628830ea4f862f89d64424f2b82e111f3c15fc1bf9c6042acd5111abc8c9782ead4fe44a8e2eb60b043c2c115eccd8a77026c703f3ad5965075f81482c80504234c0b7a55becd02a11a178351b115bc803bcaefd9d25e611282a5350a00e254e3334e95c2811e53df7284dfbc9038618e6944fc08ae8282650fdb367853b63f0f826122c8de9c9507dca034fcb64e8c50dae6025f9d15b345f0d9dd9a3b42412767079840c17cb0319efd39f549783d023cbd1b87c5e64f330fd802212c48d280c2210cc02e43bb13de97c07c0219fd215b0a64845dafffc2013142e9856c96acd02af58fca24a9c23d01f72d2727c3748b26736701e136c62f76f3ff1ce027aa2dd8c849207981d45d2cf317d86328889081c13c6884ae3ce34cf0246db800e0a6cde781b18d32b6f62f80cb762141a142bd313199defd00213476af57309639818eb538793a436f5856404181493af5f5f65f3d101e01dec0bc8df515016bf53e3829a5e67b6b19c161501181494d214d201ae5a274455b1571814a2d43ebeb374be69f2b01415836262f5853bd3017cd896a5787e7a801286d499d9b276ca1fa4f0121609f485a7322dd4014c2b889e3afb4e80106ad4f48a702d05fd7ee410169f3d6a3ed036d5011d1a7d4a27ed77800e4ed54e6d2c89aca0ae580e1755ca9b72de7ad600ef2f64be4af2c8900c32d5a7bcef82383a49c40c182884a3ae22cdd700c29b9f40071fca700a1756006108f3f7400cc40a1921b455cf3b23d8009842ef0cd784c150080c5657e797c02c29d4c0081a6b07f40a682ad9006f51484f6bd607300600d6aebaa1d17f1d7540061bf3765315232fda00472de4b2fbd5644003f5d705268a52543a0a24041da579b71beb3ddb002219f7e849ad8f4001fad75a0ab76a4a6a3790022021bf4eb8805edc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1efb2146698c8c1f19227fb6075c4ba129067df8fe0b6a7a5f36f236841eb4ad1aeee8df24712020b66cf0981117f94158fc0b744a4ea80e28851e6e519d34795426b91dc2b6d2788da0ecdb0638fa0b7e38b1e411ba861e280512fed678a8191b643737f9096e5b650b90f80b8839b5fe7c69871de1dbd9d99a86bd691906b6d28a3629204fe324f60b7e0c26080720861d9bbcd4c34dcc57d916a8b66d207ceb5cd67d48f40b73d19297b5f0851d55ad3653b5f6a141144ab6d28282d5c5dd9e98f20b7e1fea1d012e861d0fa2c0b972cf291911ed3737e1f455848da0acf00b8874e958b23d871cc9a2a6d0321ae7e10f8f379d3c37fcc204074cee0b92d751ebb356881c83b22fc1b1f1ad590d3038028eaa369f34ea9cec0b9d4e1a4a3418891c3dc6f5ce1b6f2a090ad23867de7de307927248ea0ba7cbbf11b14a8a1bf7eb87e0254dc4a9087438cd266b8c9fbf6afce80bb25e2f7ac0888b1bb220056754dce5d10615393266637ba5142074e60bbd05be9bac448c1b6c8506e70be9d70103b639978e196e66a9ede8e40bc7eeb054d7f38d1b26fa76a546228971015739326e9a9ae6aa140ce20bbcef3f4d95528c1ae17aed6ab7d5d160fef939978895eacaecb618e00bc7fde3b145558d1a9c0c0b7012671698fc9ab9fc9a3d9abac05984de0bd323a48d6ef68e1a56bee1638dd1dce0fa3c3a619b09539a273c68dc0bde78c5002cdf8f1a117763e9ea0f2fc8f7ddb9fc9d13e42b29b2c8da0bd31b980879ef8e19cc52476c4943d390f57f3997b04ef2bda7d198d80bc78d2bc85fef8d198738c1bbc3b6e708f32139fc97487d9d8a8de0d60bd32c61da147c8e1942250dc393da7dc0f0c33a617b592c52950888d40bded40f2c9efb8f18fd1d09fe6a0f36f0ee65bac65991c18496f1f0d20bea8cd0374a239018b82c9a5880c89ac0ec07bb2b2c00471656860cd00bf668509038669118734e07d628bc3818e9a9bb8ff5803adf78fd64ce0c025e68c42d6092182e817ab50615bd90e74c3bf4b5fd7e0de880a8cc0c0e6f91299d9c9317e9c107df491708d0e4ee3c59706d9b8984210cca0c1a9308cb29a29417a512df1509919dc0e290bcbe21b8b346631c94c80c26d26064352a951760772a86ae7d2370e0333d22c9c9ad11099fbcc60c332e19235ffc96171c00e0185f7456f0ddd5bcbe346dc34c690668c40c26980c41cece9516d7a3e9b1f6967a70db77bc59abbbdd7adde514c20c19d9e6ecbd6f941693670ec10bf562b8d919bbf53317b268712624c00c0ce8361b351193164f444170302550c8d6bc3c599eb50d7375751cbe0c1a045366068594160b2e9b064ada0220d45ebcbe03bef503376270bc0c27360fe184069515c71f90347e4849f0d200bd22657b10869c848cba0c3472b6ca4ca69615831dcd09332377b0cfa2bd86c09358c94b33b0b80c41c5691702cd97153f22b5fe9cc01c18cd44bdeb185590b1992780b60c4f233cb57a299814fb3507fec2bccc40cae6be4f6963433bb71570b40c5c978b1f532a9914b776fdd273649028c8893eb3a29f0c007f797cb20c6a5ce8c691159a1473dbabfb7351d8c0c62b3f17ca7eaa1da51b34b00c785e8cf7cedb9b1430475e090ee218e0c3cdbf7beedc55ecf94124ae0c866c7ecdc1229c13ecd68100f1732400c16fbfe001818c98cd0198ac0c94b93ebbe1339d13a96ccd8ca3b716d0bf10c0441091f95cc74e3caa0ca312d1e05efd9e136618bd9e834b1180bcb2c0a814d0a30a1996e8a80cb1936a269ddf9f1322f0a77ac8c92840ba54c10c0312678476d18ca60cc064971f7f5fa012dfd7704dcd91b7d0b7f6c16fe9e4b09f2ecfc8a40ccf5168c6104fa1129cd4bbe981314a80b598c10c0e53cbdbe2660ca20cc03a5c926d72a01259d9969c62ee05d0b33ac16fe61d2508204e68a00ccf5fb196fbada112170c64483a0db648b0dd41d3a6ed01b9acbc2c9e0cdedd004eccbaa211d4568fe94c0718b0ae7f416ff1cc1fa58d3a4c9c0ccf32311593e0a11191d04830d70ca938ac30c10c547190cdf3cf7c9a0cbf292c02b946a0114f727cca7bd7c798a9e1c16fdd8df698aa85d8980ccf842611ac6fa1110d2d5fc6c2815888a793c10c60c8c21ee31b3c960cbef66869be8ba010caf08decec30cab8a546c16fd96861a727a7a0940ccf95583f2745a11088c46c5f0555e920a2f7c1d349afdb37b15df8920ce057187dfdd6a21046b1954176f84ad8a0a9c236ad521c9bfc72a0900cf14e2635c1eea31004a73e2d355b0ad09e5bc29a0cb45959e758288e0d02574416bf56a40fc2c7f0d993e51f109c0dc2fd5691b5c7be938c8c0d13bcfffe8ddda50f8102e70d5c44db3099bf4360934d4e80aafb048a0d255c378b75fba60f3f587820c82beb709771c3c3c2bb7767d3b864880d37366b915195a70efdc8fdb8ae59bed895244426e4af5e11d91430860d494d2c2f98aba80ebc4293d195da5d1892d4c48a021b043b350aa0840d5b787758b096a90e7ad799b1ee0a57f89086c4ed11cec6ac3952b4820d6de27dd1f6ddaa0e397f1eeaca6616588e37c5501842dcdb27b910800d80774957bc13ab) else (if k < 27 then 0x310ac4db4cea0dad99bc56aad445c1f022dd8bdd7e0a88ff10819c116830c10117d28c798841b9e82b3b81da5feec3e5117c0a8f7bae8535316930774a5824a7e80b01b778aba2b770e97e28ea417a0a9602e2b84f966a302d9a225647edd0a1b50a2c09e9c2834b424df9780a9c8f6f031ce96b2fe3ed3379cb2e0e89b29aaba2b914626fc639d9760a9600336325ee6a2f9a4a2188b2ab0481b02c2b3b8d54b7466881c1740a8f68dc7df357692f50baee34b72d73d1adbdaad46b845aab8d8655720a88c1125bff5a682f0735bccfbe3ff8b1ab4e2a6d4eb4f591fa95b1700a8210efaa4b61672ebdb73e5ab3e13861a8df2ad4682ae2b4463c656e0a88c6ae668a2f682e7442d6ddef436309a670ab3b7c9553b3b16d996c0a8f84e8edaa30692e2ae2c3cfbe539501a402aba286d58d69459b216a0a96545c0a0cd56a2de19aaa9e3f9a97e1a194ac098518d8c5be6035680a9d3856faa08d6b2d98597861136af9d19f25ac707fe8a9f8f275c9660aa42246658c536c2d4f1bbbdb07d2a2519cb72cd778fd9f9bdae811640aab0f33eb6e9f6d2d05e4ef43a4b0dd419a492d3e6e9a9dea88111d620ab20225739dbf6e2cbcc69a3dc8d3024197daada557fbd375934525600ab90a784dadd96f2c73af50a3e4c785d1956bad3e722053e67153d95e0ab1fbf165f6d86e2c2a9b8f14e00b3af992fd2cd78e08d9c6f6fb595c0aaaea4c5b007c6d2be18ee24c42571a61908ead3e6e95f0b2ed522d5a0ab20235f787266e2b989799c0a17666998e20acd798baf84560c535580aaad73b42423e6d2b4fa3e7801c6276e98bb1ad3e6ccacb25070399560ab2056d77454d6e2b06c23cff53ef6cc98942acd7a1bed823b14b75540aaac6fa12731d6d2abdeb77936fbf2e4986d4ad3e675840b2e5b139520ab20f51b0d1476e2a751fa627169e57c98466ada52777a97c9262fd500ab961a8b13f1b6f2a2c6286dffeec441981f82e0be03dffa587b35d4e0ac0c17f3628707029e3b07f077c8627497f892e7293789e83d708514c0ac82b963533c471299b05e4b7adac78a97d1a2ed942fc790860262d4a0acf9c92bfae607229525f03c3e78b33117aab2e7295554c8833504d480ac8281e9d8d3d712909d62cbf9e4c08c1783c2ed933f78149ef2c01460acfb8c584ef8e7228c1511ef3fc73721975cd2f3fd0b519b7f7bde1440ad74d01cbdef3732878d7779e5d06c631735e2fa667bf7724ca5a61420adeec12ad2d577428307c87373fd338b970efaf3fe01090f9146091400ad72f8692b4287327e82d3a15320ceaf16e812fa661edd49d13cdfd3e0adef75c05dcdb74279ff95721db6ea4996c12b00cd61600e57f37b13c0ae6da09125677752757d150f93dda57d969a4b073444fc7d165a4953a0aeec8701db53d76270fb13d28c13367296736b0d9ae9062acd56371380af6bebbf14b5f7726c7a125de5a3bac3164d7314010d2ba7d6d86fd360afec500d71eed78267fa53791cc6d72f9627931a66900936170e99d340b06df981769e3792637b57a6dbc6f42b1601ab20cbb15d8068c47c9320b0f06927476c97a25efc9d1d10bbafeb15dbd31a66b0ad71115f2b5300b06db6e9f38997925a7e65886a15225895b5fb1401f177f3ec5530d2e0afea7eb0cc8cb78256013572b20f6b3d1590131a662cedf9c0f51f12c0b06ec620608e67925184cc628afd3387156a2b20ca04e1371bd55a92a0b0f3dbdcfd6cc7a24d092b8f4c8457c515443b1a66910c6e0da4485280b06df54be8bb5792488e54342263b1b6151e4b140381f3af2b8e0f9260afe73b52f2b2c7824414cf681b348b3894f8431a65e7c4dc94e5afd240b06f5b7e8d00c7923f9b8ebe48cbe95594d26b20c82b84ef9afb015220b0f7c432eb7347a23b231b55bebba1e714ac8b272a08a45e74e318d200b18108544c4467b236ab317b24d327931486a32d8ba0fcd53ae4a351e0b20ae0482ec987c232338c9f19be1aab1460bb33ed16d604972f77d1c0b295029cf71bd7d22dbc72302244c0e0143adb3a4e4778aa25a0bd91a0b31fbaa55d4067e22948a2d21d3f94419414f333eebc5e7dd1473d1180b2916517b0b857d224d51ab2af2a7c8193eefb3a4e23d95ead977e1160b32009f47b6727e22062693e29fdb66293c92333ef27b3f245713d5140b29075148e78f7d21bf1696373b7d87093a3433a4d4b0c773a24969120b321f392167b87e2178144815b7c4443137d5b40ab00e8ad29b30dd100b3b46bcb0435b7f21311b26b89acd3f893577347086d5ebfe32f9390e0b4478c5f4b0b28020ea2fdc5b28ae3a61331934d656b1cd545ec1d10c0b4dbac57314ba8120a35281186c356d5130ba34708dcd79590628350a0b446897efd28080205c832d5ffc728df92e5b34d64fae082e03dded080b4dcb2c69636c812015b88c52a514da512bfb353c0f354176cefdd5060b57334565e5cb821fcf05925890cf5dc9299cb4d65b8191cf900c7d040b4daf336833c8811f88575bd240d9f6a1273eb53c0cd38794a70615020b5738f19bfdaf821f41b780c3a97028c924deb5a1b6f7c17d783315000b60d3dd4f999583 else 0x43c7ce9db1e40014e258082117de15ed6a010dadfe0a0324fa63058850437bd7549e187fab025599a0af883ab0e724a5a9fc09fe37d156fe874f432feee0bd274285aa5329a04739ca0dd169dfe9fa09f9417d7c71884e42e40de1d2984531c250bb20af848035b604d065f809fe3c739576394f429831df6ba2b43c6a4e4ba117ccb81bcde991a1f60a033a8554994f50424c5fdf688ce44f524bdd21800feecff5edceb5f40a083eda11c09a51420092e54d930a9912496ea117cf3b0fdbe4c081f20a03375dedff645041b4cd79fd9b48d98246ff21800c276a74e1e6d9f00a08439ca21a4a5141690a9532ff2d62b2449021e847d082600be8cdee0a0d5173878c9452411d4f48c492eeb5424221a2507fad6c3347860dec0a126419120aa65340d19b9bef2d32aba23fb321e84ba04ee34d4e29ea0a0d4c9bb4b309524085ed0836a5fc0a623d4521801a1fc00295ca75e80a0831dea4544951403a410244f5db0b823ad6a1e84a596b77c2906de60a0d4e3d1cb683523fee9a1a545dc8b39a3867a25078041660e802ede40a126de1871b96533fa2fae58dd046c3f235f8a2b8a1d52c44c5414de20a179276c0956e543f576b2d7ae4300eba3389a320c3e7e857ece275e00a1cc10a65a828553f0be33f0e945bfa3a311b22b8a5b9ff92e6a521de0a178d68ebe279543ec05deadf53c7891a2eaca320c29ac9d04d2439dc0a1cc2bbde1c75553e74e5a6a3a0fb368a2c3d2388d8f39a46cf9411da0a220096cec67c563e297001c364882e1229cda3f0edfcbd02255eddd80a274029e79a39573dde0a2b2f6204d532275f2458fb1eb9a08351d5d60a2c8a25d06163583d92ac4786e45fd49a24f024c10447407c7218add40a31d965ac8a74593d475bb50d7190bc5a2281252906c72fd2f5eb59d20a3731839171ad5a3cfc0dcf1548aa04d2201224c1059d8121665c81d00a31d79c1bbd23593cb0d56d910f2148e21da32528fc04f5db470105ce0a373ffb9692f45a3c65a52cbb99cb00821b342590ee5c13330e6bc1cc0a3caddc53eaf25b3c1a7fcf0ccd1e154a18c5a5f8db419d368127e5ca0a4223259b93ca5c3bcf62a57f475aeee21657a660c40d16967f019dc80a479e0a9d39c15d3b844af8b81e2eb76a13e826c8aa1a2cc83163e9c60a4d1cb33111a95e3b39360bbe1f9c96421178a660c56cfd2bcc2041c40a479c26e317e55d3aee2963db5eea48d20f0926c8a5f7a129418d89c20a4d226633b18b5e3aa32244211e0acda20c9b273083be30e6cd91a5c00a52ac78c473c55f3a582377d6587f996a0a2c27985d5b08e6af724dbe0a583c522e7f76603a0d2fd3016e84903207bd2800316425f8c93d75bc0a5dd3f23d2d7b6139c24a3582555606c2054ea798645eb3cf15c5a9ba0a58327b178b5060397767693dbebb991a02dfa73098c1dee6ac5bc1b80a528f07f73bac5f392c8a4269e5a436d2007126c8cff7c25d047789b60a4ce798ac840d5e38e1b8727a28d37041fe03273093166cd8892155b40a5297114a1be55f3896f4e5e769443a21fb94a7984f1368d56d02edb20a5850b5e9126460384c39f46ae52da239f926280006c2d9b4949569b00a5e10867a99b461380181e35b0109cc69f6b7a867bd021443c2c6d9ae0a63d268a8582c6237b6cf9640a46bccd9f44828cf705f540f2e0d31ac0a699872892d1363376c25f6e886f96201f1d92867c158f56358a4b1aa0a63cc21d0b94c6237217f3e3f5f2622c9ef6aa8cf6eebfc945e8ad5a80a699a8d2fded66336d6e13ff8689f2681ecfc29371821d2acbe4f81a60a6f6f51b6ce6a64368c51e2f52f8be9e1ea8d299eba0706e664345da40a754ec9e7130e653641cb5a0380ff9641e81f29371c8bdb7201d779a20a6f68d2fb01166435f750a5bacf220de1e5b1299eb41cb2680ce22da00a7557895b8bc26535ace7d17ec3c49e59e3432937257be1c541f7559e0a6f5b82b7f46564356284fb87805bda39e0d428cf99da33867162319c0a695afeac9b6c6335182526627f763431de64a93723fb78a4007bc59a0a6f5dc3f38a1f6434cdd4665975121a41dbf628cfa164c181b23bb9980a694f9ee9038963348386adf5bf0f0799d98828682051dd09947f51960a633f2e57da036234394b3bb2de9d7af9d719a8cf9841b116e98c29940a695d88ed3b136333ef15ea22c32c39f9d4aba8682362366c14b895920a633a7cc5d2016233a4e3aaaf8778a729d23c28cf96b8a2a70ac88d900a695fe46a96c763335ab793018bf8baa9cfcd293706fb2c41e705598e0a6f8a087d2ddc64331097d925ac0e4969cd5e299e710ecccef884858c0a75bdbb72fad76532c681724327db3ba1caef29370ba4a8efc2ca8d8a0a6f82c9c898dd64327c7148c09f9ee721c880a99e6df01cd0fd3b55880a75c2995a1036653232643fc23f61b3d1c611a9370d34eb03c26e99860a6f8057fa01596431e866ebc8a5bd83a1c3a2299e66159a6db0cd41840a75ceef4b93d165319e73134e7746ba19c132aa05ba388a22087895820a7c2504d421006631549253ce427b4029bec4aa6d04cefcd98a7c11800a828a4cb459c367)) else (if k < 30 then (if k < 29 then 0x5703c298c960a6debaf42e1743f8af97cf1833ea7e099a6a502262d53856b5f25591cecf8192f1af97ad3b07e6352029867c099e536663fa8139566825fc657a597ba2ef311743faa49d6dc8f37a7a099a6865dad96f38561a656ce5ba368782ecb217ad35230feaf6b49678099e59308c93853955ccacc2dfbb54a3baea3398166baec58783ed827609a24de0e4588e3a557efa0a16afa5f6b2e7b5187f9f41dcaa778b0e7409a645828b5c433b55314b49eb7390255ae53618e8d0d8a4e59ebac67209aa3f1cd70a773c54e3a87f7b46e0ce42e2b7987fa53cba322adc267009a63f8ccacbce3b54960bb6a3cee7cccae04898167ca19bd91228566e09a23cfb257de93a544876f6f778539a72ddda97ad580b1310abdc166c099e36604f76c63953fae8437bfd5fd492db6a9816799b836b42059a6a09a2400762e1313a53ad5d9aacc7192d2ad8fc17ad5a106933027ed268099e345594e9d239535fd4f7f7fb3664ead68d98167898763610297a6609a2410d869ce93a5312567b7c765fb852d41f187f920d669597c64e6409a652ebfb55633b52c4da083277ef58c2d1b098e8aa7dbe31ec3c9e6209aa65d3b6b6f43c527763b39aba74dc6acf42187f951cbfb612cb5e6009a64fccfa67da3b5229f1761536129f7accd318e8a87235156030625e09aa67eb0b84a83c51dc8144e1d289ea02ca649951bac1816440d1a65c09ae811594b7223d518f152de610f8d77ac7f619bacb03b1e225a1725a09b29c5aab82813e5141ab24d05a9bcc82c5881951bbc87469dae8e25809ae80077e5f7c3d50f457d7b32475e6c2c31999babfa5b5a20a224a5609b2a819cef02f3e50a70cdf0f45d4b42ac0aa9951bff2b1159d55ea5409ae7bb146a5fa3d5059c613eb0015f212be3c19babd8ef5d598fd7e5209b2aa4851592f3e500c87aa572b078082bbcd1a23b6fa725d3c7cd25009b6dd433fd04e3f4fbf4f8fb7d16999fab95e1a8cad3e74a727b6a24e09bb138f2a6c95404f721bac80a46a5ccab6ee1af5a166c2dac39bce4c09bf4c13fd0058414f24e9e5d32fc38e42b47f1b5e9480cc3233499e4a09c385b624e8b6424ed7c917a1b20b2e1ab2109bc77f1e978e2bc03a4809c7c85855ab5b434e8ab0d3416b9bd96aafa19c3065777a4e7fb11e4609cc0f88fb2d86444e3d9cd73708514792ad331c9949ac321d4140924409d0590484ae6c454df08b0033fabb7572aac29d022cce664128703a4209d4a3a66c4e89464da3976c9428890872a8549c9958cde3baf306a64009d048a9a37b2a454d56a606bea97c3a22a5e51d022bb7811795b45e3e09d4a4d642d3d9464d09b8fe4661ca197aa3759c995afc9256a070f63c09d0464804992c454cbcce2561a49a2012a1061d022a9fb75254b43a3a09d4a6080c40bd464c6fe7ad6f7bd8f00a9e981d6af8126303d192c23809d9082d9d66b3474c2309fe99adfd19129c291dd3c1208087dbc4ca3609dd6f262b3c4c484bd63dff23e646040a99ba9e3c8156ee08d395d63409e1dfe4d436c4494b8978ab937901bcea974c1dd3c4767335153f323209dd6b70a75122484b3cbc45e53e692cb294dc9d6b0c0ce97aacc4023009d8f200c6eac9474af00d57d62c4e014a926e9dd3bdbaa3a0d6a03a2e09dd72ff3f144f484aa362ec0a9b93de0a8fff9e3c6d273c064ff8662c09e1f68843e495494a56bac2551c0faeda8d909ea51b72c9632e568a2a09e67b57a2a0ed4a4a0a1deca785c326928b219f0dc41452cb70e13a2809eb06919f65f24b49bd835ce9939eecc288b29f766b92e4619f44ae2609ef931652950e4c4970efa2dd44e0e22286431f0dc77f2b9d240c4a2409eb02ad1019814b4924607a8803a3af6283d31f76694a08dadeec3e2209ef95b267d0bf4c48d7d831adbb68e3ca81641f0dcaeee919a5535e2009eafebd52edc64b488b6ba2655591309a7ef61f765b6d3fe9ad737a1e09efa5b60962314c483f0166efee7439d27c879fdeeac1ad3a5835661c09f44e096f778d4d47f29bd52988e9b9827a191f765dc2176a76c22a1a09efa2fe4b3bf64c47a638993ff0f91c0277a99f0dd1ed70016240561809eaf69617188c4b4759e114eb53b7e182753b1ea54bf49315a570021609e643508f22fa4a470d92fcac0b7ddbe272cc1f0dcd376556deb95e1409eafc2289dc804b46c1499ea40a82729a705c9ea54e51aeb944d1a61209e64085693afe4a4675029ec44526e05a6dee1f0dcc0851390ee14e1009eafd895a7f464b4628c05d503a0d1fd26b7f1f76475fbddbb8081e0e09efbd5d6c15a44c45dc853ec831fa128269109fdebf25b47cddd54e0c09f4816ff6edc94d459051498f95afc27a66a11f764af465919c7a360a09efb9175643684c45441fb8deda38af0264329fdebdf3708c744a7a0809f482de5d6d494d44f7fc92782e7d224261c3a04729bd567f6e57660609f9554de965ad4e44abe58346b998b14a5f551fdec3ff0b27dfebd60409f47b8f3472c54d445fd5be0459097b925ce7204726185ef543cd360209f959bb4825e04e4413cfbb0b7ef1960a5a77a0af83508dff6c068a0009fe3ddb2685854f else 0x6aa5ef9569a83a6d3b93ed1324cb8200fa2c8d72fe0975b729eaa7832e6a56bcbae206a9049b916e938ebf25f7681188cafc09790118fc02b02f6a078ed0c701e46f038eef9324cdfa3748930aeafa0975b5217bdcc72e69b8643351929a1ce38c7112bade74c9f3d1aec6f8097267cda12a572d696940333f2e5a4aeb89f21250f23e0e249592b6f6096f17bdafdd9e2c691a1f83ec82896533877312badccc6a179a4c9ef40972692d60060f2d68cb057a3b5f28bb2384f39324c407f54666e8b6f20975bd5ffc177c2e687bf07065bbd15aeb827412badf4c57d79f0586f0097267182909942d682ce3c2a044f1db337ff49324bfd9ed302b0c72ee0975c0de7dee1b2e67ddd8c1eae750a01b7d76138e9f90fa7c17f106ec09791b589a90b22f678ed11c63c615e9937af69324c187844e5e62aeea0975bf760bfe9c2e673fce82474ffef35b7877138e9d0b45268624dae809791d777e633c2f66f0cd9758f3af326b75f713f877b76ef1ca4c66e6097c7c2e7fd94e3066a1d51da6e8022c5b7378938ea143e34ed7964ae4097919e73316ff2f6652de554656c673fb70fa1324cba900691d8706e20975b6e88925792e6603eaf09c2756d7f36e7b938e9f92081df19c12e009791b56d6b80c2f65b4f93e572d23e1cb6bfd1324cc823303bbedeade0975b6304250a82e6566100d7686e49c8b697d92bafdb31013801836dc09724d6bb1cb7c2d6517289126ad726b6366fe9324cba7ea9d5577d6da0975b6ea61b43e2e64c84ec68353cecc2b647f938e92c3eee7438e7ed80979264549b3102f64797a2491d1561d6b620093f8574b9a459c2cead6097c97d7faa4c430642aaaaea7fa10a5eb5f81138e9559f2bcdd3e16d40979240aa1ad9a2f63dbe22355594d13c35d0213f853d64eaa5b4e36d2097c9ad55bc9e230638d1ecbe38697a52b5a83938e97f3e323e463d6d0097921c930a63f2f633e5eee3f0f48f3bb580493f8521967fca8039ace097c9c57f44d293062efa9871b7716d1a3558614620703ac65dd5baecc09801b766d1fb83162a0f5dfb809c76543530793f852f9481219726aca097c9b942c22e13062524779e1a1e79673508894620462e5e325a0dec809801dc3c8ccfd316203a3a18cc706ccfb4e0a14cbb085c2edb24ca2c60983a4973f18753261b5089f27e51047634b8a9535583da7fbc9d67ec409872f51ffd34b33616674b55d435a0783490c159efc693fe9c13d76c2098abd326d8fbd346117e45a3d698a68ab468d15355a04fd5fbd3af6c009872dbd0f79bd3360c955c70afadeda4b440e14cbb884b18b4b40b2be09839d7cb1ef2432607ad02172ff06c5e3418f1535558e30265391f2bc098731b95f03cb33602c51a78a183918c33f0e94cbbc1a8915d0884eba09839a4601411b325fddd8929f71db65db3c8f153552dbb1061ba8d2b8098734262f9e42335f8f631864b420904b3a1014cbbde7e10a220af6b6098398a64e4801325f40f3093f184d222b379195355026267528090eb4098736987ce0cb335ef284c946f02a8a93351294cbbecf77c3fa8a2eb2098397d4cceafa325ea41f9b5a7070c7db329394623201cee70175beb0097ff4f401be2a315e55c1b67fc2ca5c93301514cbbb2aeedaf0f26aae09839b260a702e325e07694cd063b5c27b2d96153541967927978682ac098743d8fcdfcf335db916621046409d132b16959ec5428bd36e6046aa098aef104ad27c345d6acca8a078b52453289796084455f6575063b2a8098e9e81418216355d1c84c71f826027d32619159ec62e833f09b25ea6098aee36caa2d7345cce47fe2c4bbacd6b239a15354d9357069ad216a4098738cb0d37ea335c8010c74abe98516b211b159ec3657a6a485722a2098af0cccb78bc345c31e2e1d8ae3cacc31e9c1535523c0ec4fe51baa009873473a99a18335be3c03952ff9bb33b1c1d94cbe6b1195091a1e29e098372d768dd58325b959f71d3ea89f5d3199e1535514b8b7836c7a69c09873555a00e71335b47826db57f2c3e1b171f14cbe892c9a56bb8b69a098371123cc8d5325af9674bf18e8958c314a09535505a5e3ad9726a9809873638d64507335aab4ff037eaafa88b1222159eb63eeda9e2918e96098afd271e0129345a5d4025ee2174b4030fa315355423162828e43694098732a46a22fc335a0f360d6ec11bfecb0d24159eb36608757185de92098affdae640dd3459c12fc30d62b040db0aa5160810c1ebc1c3abe290098ecee0b772c03559732b6068fc49a203082616716d29f09213425a8e09929eced8c6843659252ace9b88ac341b05a796dac7a989e8fe40568c0996708ee719153758d72ff97c4aa5abd303281671700847acdec91e8a09929c10b0ca003658893ae52b739e545b00a916081b476ca43eea4e88098ec4d05f2bea35583b47bcb5d0d541c2fe2a16716f125a12bfbaa68609929cfcf170aa3657ed5a5a981adde772fbab16081e2a989aa7da6a84098ec208f21a4c35579f7891bac8909dfaf92c96716945b9e0eac62e820992a297eab25b3657519aaa5d41f34f8af6ad96dab2701b4155b4728009968508d7691d37) else (if k < 31 then 0x7e9d0ac454b1f4c69c33b987860c8064f550772f7e091ff2986fc4b4127e4c8ac5776bdf806c313b07f0a6b6863577614f7c0922be2220648c137dfc0c2c7e41a7f90c2ebb885b4039b567af6c0f7a09258a28e684f4147dab906009262380e42c3c08c5d856a2928def33780928572a5b06b6157d5b15fa34294e6bfc29bc085b40ed05770731ab76092589ab4d7625147d0aaf4b0eaae05fb4273c08c5ce7b4ad35a7ee37409285e1af2baea157cba4a06410afad32424bd09305b546440698c3772092b330acf27e5167c69ebd8eed305a524223e099ae4a1bff9806a4370092e0a7e6a8032177c19935c898f77a91c1fbf09305e2cdaba9d392b6e092b3104968e94167bc93f277fc19ac2f41d4008c5d9dba3369293036c09285604329d87157b78ef3c1c7b6b9e241ac0885b57af3ef65ecd876a0925797b9b957e147b28a22dc4ed60b334184208c5d86d1d5a808a07680928570a9423f6157ad85adc99caf3af9c15c28930564c6588d352e366092b36a8853634167a881abdb5269f0f2c1343099ad0928a7819ea2b64092e18dd59620c177a37def34b860584d410c38a0548ae71e582f667620930fca227ae9b1879e7a49ae5b77fb8fc0e44099ad14b8c6123dd6760092e1857a59edc17799772f41703d2af8c0bc58a054455a65816a9275e0930ffc8597db118794748932f6d30f1f40946099ad4ee7fefa997475c092e15b28f56c81778f726f553cab5af7406c78a053ff4205e037f8f5a093102fb3d94971878a709bc9a0530269c04488a6fa8c72fdde28b07580933f1e0016a79197856edfb750fcfbb7c01ca0a0540afeac616226356093102717c4022187806d6a2ac8006995bff4b8a6fa69301ab16fa7b540933f37e7552591977b6c23b7b7e1e6633fccc8ada0afd4cc9275b1b520936e5a0ba04fd1a7766b240b6be6f11a3fa4d8a6fa8c937cc337dbf500933f1dd0425c4197716b1167398758893f7ce8ada03950bfc4c89534e0936eb1d552ddd1a76c6b2e5fe61942c3bf54e8a6faa461ec3bfa8134c0933f0c1a4e2dc197676b632da805793cbf2ce8ada02d663517a3b5f4a0936ebab53faf81a7626bdf95555da87bbf04f0b445929d883d50877480939e8403d8ba61b75d6c8bcf3f110267bedd00baeadfebbd356802346093ce5f302f9b91c7586d7fe613c9c1873eb508c190094b7caacce3744093fe55423ddea1d7536ed40d0fba9ad53e8d18c83502a3288424ad3420942e6f606c41d1e74e70585735ec24af3e6520ced9e3e93f3d24313400945e9b99043551f74971f4b9bcd9b163be3d38d57eb9232598224773e0948ed0e3ee05d2074473c15aa5006a3dbe1550ced9fc086fd9bb8333c0945e896a1cacf1f73f768045ae0dbf113ded58d57e3ffe1524d58a73a0948f2c9dbae0d2073a79b9029ddf581d3dc560ceda38f1633bdedf3380945e5b0a05c661f7357d8488524b5814bd9d60d57df699b2d7a354b360948f64b97f7ee2073081b2470bbd68b33d7578dc2183257ff05f75f34094c09418af9cb2172b8629e21f47f71c3d4d78d57e1b87dfe3e3793320948f484f9d4e8207268ad2d27c6ede46bd2588cedacc94e4a593dd3300945de983059471f7218fc5e680f673c0bcfda0d57df6760c338d90b2e0948f64f075bf92071c950349371144be3cd5a0dc20fb2fdaf7e98332c094c0fd2005313217179a597a6c2a6ff7bcadb0d57e02dd4bb2bbeeb2a0948f5b52fc36a207129ffa3403bd0ccbbc85c8cedb2fceedaa47277280945d9c971af6d1f70da5e5a17d61a1c43c5dd0d57ddd835aa9c11c3260948f7863a3d4f20708ac1bee8b94363abc35d8dc2065c7fd623b51f24094c17162df10921703b2cf67378c297f3c0df0e2c2af76d1380620322094f39b5837672226feb99bf7539d30bd3be600e964ec99ed0146f1f2009525cf23e7eeb236f9c0e6469cf383af3bbe08f006eadd7227e1e9f1e0955834596a04a246f4c87c4411a8b93b3b9618f6a8c349e19f0b94b1c0958ab7639cd9c256efd02b8589a81156bb6e18fd4a8f144f7123f831a095bd44673a902266ead80d5e0349c9d13b4620f6a8dc9562703d043180958aa364f12a8256e5e03b3e90ada9e83b1e18fd4a69104590116a316095bd6282f618e266e0e8cec5ac46d56cbaf62103ebc2b7e1954018f14095f049fdd5b91276dbf1953e64acbdf4bace30fd4a828913f6712bb12095bd4e3c6b434266d6fa753787f1fdd93aa64103ebb5f7ac2595aa310095f054272aec6276d2043b9a31263c9cba7e510a8c7631815d3ab930e09623b63d78e05286cd0e4f2739a7e340ba5669112d0fd626ee2bd7b0c09657375722e4b296c818963fbb4d50a4ba2e7917cd8fb50fed399670a0968acd3289b2f2a6c3237877a849d8633a06911e6dc2044340ba27b08096bea1b802bbb2b6be2ea886036264b739de91250dcd683f86386ef06096f295cbbf3432c6b93a74cfcb6c0c0cb9b6a11e6e1021f9b948e8704096be6227a92162b6b4465b360f1eac5d398eb9250dc05a01b1bd30b02096f2a072f06422c6af529011ca9e189e3966d12bad49574dc3cb80b0009726fecdf1dc92d else 0x8a9be81ce82e9c127492968285eebece149f55cfca08ff05fd9794f6068a4aceb10a18e159849017821b07d22c6ca5c643c808fc6e193a2e7a0589f9be5df55dace5e48d9901b02571ef71ef595fc608f9d34045144c0489a8b0a6264002a8048b1a021b0684899de0bf5bc408fc6ef2a2ab23058957a43c4b8a04f68c889b0285e6f02995fbdf23c208ff0b11e9b1fb0689069bbd9543e25254861c021b087a1bd5ce59f3c008fc6dab10c3c90588b595dcb354b59574839c8285e5a13f6a80ff73be08ff0becfda3c4068864953a0cb660f89c811d82f0c0294556c794ebbc0901abe6c1b2930788139888551b09686c7e9e835b98b8d3c18fa40fba09044d2be2b4a40887c29e785163c39b2c7c1e82f0c17a1f48d08a5bb80901ab09234622078771a85c7bc23a2364799f0285ec3581daef9b63b608ff0798e41dd4068720b3927a1bb955547720021b1799ce6a930147b408fc63b93102a80586cfc564e23cebf98c74a101b0464c4fde10204fb208f9bdaa10a84604867ed88a6e013583147222014575a8632318b1ffb008f7172a9e73e903862df3a76e446b09cc6fa301b04250959e9a35afae08f9c04f0c3fad0485dd156e0f13da79d46d23821b0ba3f7d3fec4bbac08fc6babac5eb605858c3b36bbaeba43dc6aa381b044519b845276abaa08f9bef859579404853b6255de938961c4682481457daa7a599dd28ba808f711d27e3f200384ea8d79bc74a40b8465a481b0424f3e062cc4bfa608f9c050d7e464048499bb4c8bd7b706646326021b059c88f1bf8e57a408fc6fb59bf2de058448ea772a7703985c60a78285c83dec3f358c63a208ff1f8dcf40670683f81c5214e622eecc5e2882f0898729a4c22837a00901d04d55828d0783a7579d2cc0e486ac5ba9835b461850547da3539e0904843b4d0ade0883569b082d455ca25c592a83c5fe9982af5ddc879c09073ae95fad5e098305e12a51c866b06c56ac035b4773e253c6b07b9a0904834f5a79f20882b528a860d9b969dc542d03c5fdeb8d68399acf9809073b5f951ad009826472def68a051d1451ae0430b306f52d30083f960909f45cb346de0a8213c12c131d3608144f2f049b66171980b3d9cb94090caebe55b11d0b81c310d67e49e0fea44cb00506187896877aa58f92090f69971ff54c0c81726756f2513b26944a30849b69821dee0b867390090cac682a7f360b8121bf361bd8e657a447b2050617c93bc75234f38e090f6a0f3d287b0c80d119d364c07c55f445338570c4b149f0a37cd38c091228a705d6d80d8080788fa0dbeef48c42b385db6f89de8006749b8a0914e8a915d8650e802fdccdc5f88499344034064617a17e8ed7e957880917aa907658460f7fdf452fd83dceb6543db506b0bda728094f21d386091a6de58b3530107f8eb055b9da0dd2d43b36071b624ae9d84bda9f84091d322f4070d1117f3e1cdddef311f8cc38b70786063d89e8e60eaf82091ff6f3855a77127eed8d8e3ec6190b2c363807f0a81c0c9c7ecc8b800922bd2878510d13))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 0xe192ea4afe0a7c0588c8ec29707896bfb9f79147e08dea0814a2d59a40dd7b031af4552dfe88a4042fa20f99ee6662ed47c08f0ddec17cdbca50d96568db0fb6d939887f1c35d280250a8751a847a090370057b8c73a60d552bdfbb7b3a558885a443c0178ffe05aaff0c78091670647d677da70d140ab79e2fca28d883574423025abf487f5ae0760929876f4d749da80cd323a586552be590810943c0349b00be140628740915e3cce54696a70c926e45a20a7b7eb07ebbc422e981a580887f1872092a02ed0b00f3a80c51d74dee640e88f87c6e44858f3431f0db3f7470093e6f1a095414a90c11a9154d9a4c95807a20c4e8008734f2d87eb06e0953eda1e30ab3aa0bd19b5c215a1fb22077d2c54a619a7db00b35e46c0969c42c97b7b3ab0b91a39784e59acbd0758545acb7b37e8769ee8c6a097fd6f899712bac0b51b6e3f26b7e89b07338460f0843fa6194551868099608629f82aead0b120ddfd1fea7804870ea467136fcbd351c1f506609acf8b457a5ceae0ad29f05f3d8038d086e9cc6d348a05ee58a5e706409c492319f75dfaf0a9353e18d83e3c6a06c4ec735486944acb687286209dc95f2358d53b00a5414c81359e484c06a014797422cb45ed26d986009f4bdf4794d8ab10a1512fb248f9da48067b347f91d49de6112233c5e0a0da1db31d737b209d61da9e14ffb67086565485af229329dff877c5c0a26acb6e71ad0b3099767edd7acbc6960631847f93d147b2f43d5945a0a0cd7b35efb55b20958bf26c843e513d060ca485aebaeb580cbc5e0580a26d6af6922f0b3091a3dbe74c7ab93c05e7cc8bc869991dc04cb68560a4156d7295e91b408dbd7028f713b8d205c2f491e142e3724591438540a5c2fee8c79f1b5089d98f303d4f55f3859e2497f8d6caf8f9870a8520a7792e31a1dbab6085f68a0b80787acb05794c9e0ffcc88136b8f6c500a932508cbed44b708217e6b8fab28d8a055474a424f1dcedeb73ef44e0aafad00c5af86b807e3a2872a98b1429052f94aa39746b4050f4f804c0acc683482cbb2b907a63ce94ed4c72e6850ab4b04a44c5484209f184a0aead8b02bc211ba0768e6923d95f5fb784e5e4b65a9ae8fc0a57e0c480b098383ba317abb072bbec1aebd33e2104c10cbc697cd89ca22d040460b28e2bbbb2c74bc06eef749f5ecaf66d049d2cc2755c018cf8152e4440b49c4cdf89293bd06b250f89f8fab03784794cbc6a860bb03e2ee24420b28595d92398bbc0675dd681db51041b84557cc273c5fae8e4c9400400b4a9b79236bbabd0639e5663b2bc222504319cc87929752700fe8b83e0b6efef9359d7bbe05fe24b72de53842b840dc4ce7cd258bb0711d843c0b94618c1efacdbf05c289c321baad41503e9e4d47f4d64462d2e33c3a0bba76132fc9ddc005873c6be91c2cf1003c60cda7f5b8934f2f5064380be203213eedddc1054c2b48976ee472503a22ce07d880eec2efd4c0360c0abe3cc55f77c20511c3ea4cf9f4476037e4ce676666c69a842f3c340c36fe8a35e6fcc304d7a005eddefdb43835a7cec6d28fa8c51bbdcc320c64ba4c0aab7fc4049e22ccb43ce92270336a4f25eb62f833424bb0300c9656b009e50ec50464d7cc3a35687c28312d4f84eb19e7d41ee3d02e0cc92e5f022633c6042c2b4d5332737a082ef04fe39b900df2b5a9dc2c0d001d6b3d5fedc703f3efbb106c819fc82cb35042138fe1f2cadbf82a0d3a29a9d29366c803bbef0bb5ecf47b902a7650a06e1e41cfadb310280d75e76358c28ac9038449fdf9221049d02839d0fe9adbd2d23c10e8260db460ebc4236dca034cc46a9d8365e04025fcd15cb7dc333ead8aac240df3d22cf17d63cb0315e3ecd6309b29c023ced1ba8251c9852f2a70220e3896cf316c32cc02df261c1a9fce759821a252183b70d9eab1c8fc200e7e880e4e1c25cd02a91f11a50041a0201f74d275992cc7579478381e0ecb00bcc16a1dce02738e129f35638f501d48d2d2bbe2fcda1fc5141c0f1c02f3d0eb8acf023e7a57f7cda7f7f81b1b532f9ff7032b19d5401a0f72213a75c17ed0020b14363cb7997a7818eed38bad3e93533d5878180fdc58d38fe52dd101d7e3e3b23628e66816c253e79f9e8b3111e6f81610496453c66aeed201a5239f4fa3b470301495d44359f76f1768668c1410bc91c4b3f8a7d3017317d8a2197442101269d49eba117879a4c21012113a5bb7ed75f4d40142187ea0a77e86b8104cd4f993f52bcfbbe3b81011c9c359d173b7d50111fc67ef922ff5400e315553fc3736f77f70640e1269ff7059e6e3d600e4042e8eb5dc62300c1555ad528a9a02c57de00c133b60c4980fc9d700b6e8d4dd558ff0e809f956063a6e255007fa780a14249a29b7f2a2d8008b4d1ad0db23353007ed565e6281de2a5a9bc808153ddf61c0bcccd90063f0fbdb3021feb005e1d6b46ac80b9cf77a7806171c3cd0004535da00400841abd30c150803e65708b95bd5e89eb23c0419fc98db81b564db001db565458eac4b5801ebd75c3d00bba7ead9fc021d7e59bbf1ed81dc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1f3fb5bcb93f0010c12382353cbf4da1e0ef7cf0fe07264e30b73144821ef8c53eed3e0eb9c1212334d6ecd809435a9e5cfc071d123408c013811eb1d960752f1702b11ec4b4711cb21a9ec28fc0fa0713d0dfe7ec5d801e6b04c7065e70a7891c66b4d6e13584a4320358f8071d2d4705cc43811e245abdda423a00991a08b53c9070cd4f699cd4f60726bc01781d6e821dddb57d7953acdac117a9b5a23d47b063cc75ccf407305074e07bbc831d971ea8bcea1f55d1154b3607e2e8c135af7e4cf20739f63c930051841d50917f9e1af4f17912edb66d83b4033a60f678f00743a7b4cb0a51851d0a17d113530ee469108f3607eca60b3951bcdcee0739de85bca10b841cc3acddd72b8cc3710e31b5a25cf5ba8874794cec07300340db50b1831c7d5ab508f3a0a3310bd33607e040d44186cf74ea0739fd40778cb5841c370d8ac9501041390975366d610ca6b06b4674e80743fd7c78f4be851bf0ca670b338501690717b6d2dcd5385bcd2c5ce6074e0a48c51dbb861baa9664c590079a4104ba3738510d0dcaa825f0e407582a2921809b871b6486217722eefab1025c379db365679e50bbbce2076277ac4a4554881b1e803253f1bd4300fffeb8031093abd405dd94e0076cd2855686db891ad87f724ae4dba010fda0b79db5fcf4b078d908de076270f45e075d881a929e14326ede93b8fb41380300e2b38893a544dc076cfb8ec8594f891a4cdc95115f379998f8e2b8683bd8f6ad83685cda0777b07c2bd8aa8a1a0725d20e44a46cb8f684b8cd71712ad7e944d0d8078273d123e6758b19c1747285d5065d30f4263932a457a1acd4929cd6078d3e6878eca88c197be3b4f792042cd8f1c838cd81c227ee37475cd407824772060d578b19366e903441bc1160ef693932968b3c33779b24d2078d647ceb87068c18f0fefbe5525997c8ed0bb997a88c1648451df0d007988945550b508d18ab9a9428f14b57f8eaad39fcb4f6a715e883e0ce07a3bda94c77348e1866470cc2fbe5b7c8e84f3a61b8f10cadb799fccc07af09c93fc1918f18210a3dc1da13c268e5f13ac6b18f3fdbbcdab0ca07ba762cab12d39017dbdea3c9ff542928e393bb2ba192ee6638ed50c807c5fb3ca497fb911796be9735659daf28e1363b908bcfeb50307050c607d190fb34c599921751a45799ef8d4e30ded8bbf573266ba854e6ccc407dd2f233bab8193170c95be9e467cdb98dc7abb9091a33b36b07a6cc207d180036bdde59216c798bfa1309182e8da1d3b2bb8ed0a0e9e9b00c007c5b71232d45e911682ad81b2bdfb7120d7be3ac6e9176038375f08be07b9d3dc78f28d90163dda2dca6cd42d90d5603b2bacf806fde746d4bc07c5dad07e057c9115f912e9e9abbf05d8d3023b906ad0a9fb8e20b4ba07d1f3f4bd59169215b463fd33520dff00d0a3bb2bb9239c31996a34b807c5b5c907610791156fd3e70e06d6ca40ce463b905b656174514a94b607d22381a956d592152b5cd348cfa15500cbe73bf4f125f6ad084b40b407deb851d7bb959314e70bd819c2073278c9893c5973da40d0f1a288b207eb899b17c5329414a2c7b88398d47b28c72a3cbdf020be82a7443cb007f86f8eb2cd1c95145eb13f08cc7edcd8c4ccbd2255942e85ee5964ae08059fef248e5c96141aa800d9a2b3d6f0c26e3d86b469f8b7f02260ac0812e632089b6e9713d6b2c4ffd51e0528c0103deb093e983bd75148aa08204dd21b09eb981392d1be0592057c40bdb23d86be84687d2ed9c0a80812c42b79bff097134f051f76e30539e0bb53bdeaff0a6271cb40f8a60820708721164e98130b5408c870d871e0b8f63e4f31cc6c47fdeaf8a4082e4c420dde9a9912c7c5e34dfec27700b698beb35315dc1e252e68a2083c65099ca7989a12843ecd54090f7720b43abe4f35542c862f7b64a0082e3fcb8f4864991240c5e9287594b468b1dc3deb1eab641f55e6f49e0820015df2e0e79811fd8e242e4baefc78af7dbe4f14c493d16508f49c082eb59b4ad0d29911ba5dbcb5b77b4008ad203eb3072f02b89b2d2c9a083d7768731bfe9a11773c24b7722e54b8aac2bf16f231b4785de8d498084c54a0d430d79b11344f3f12e744f370a8653f7ac2db395aeedf7896085b9507c6e7be9c10f188d67193402350a6073fde80463ca20d8d8c94086b1f80954ed39d10aeca36d52e052e88a3a9404239ccbd71c74df492087ab9206c5b909e106c232024ec7091a8a14bc0a5e78ec82fade26490088a80e8b2e0579f1029a3df73f22c3e709efdc1098165d349ec51848e089a9809f2ac0ca00fe72cae61e922fd989cb0416d17350eeb8d37708c08aabf69ec9d49a10fa4de470a8fdec4e89a62410995cab0a1cee8048a089a44da60fedfa00f62a8be09aef5a2b09814c16d0ac5e3af5fbea08808aaf2f38780cca10f208c61a0f43cffb095c6c1d0732acaa9d855a48608bbd5dca3eed3a20ede898204b4d96a8893784233ced14b66a665c08408cceee8540dd1a30e9ca91e683de61e889129c2971939cc3f3c51488208de52473752a0a40e5ada312bcbaa04d08edc4233d78c7b690211588008ccc8ca554253a3) else (if k < 35 then 0x31609786f225c3d9b9bdc2aa06a105897a791f1d7e064ad2f354373c6631168d3b68725a5101bb542a6e006200f14a2a017c06511759db34856730cc8612af47d629f1b8e62a06a296f1beebe3657a064ad07dec5e47663082982d1ef73e84f1b677aa6df3c06c8453fc6d7806512b4b688ed5673038b7074cd2d0b791b4092a06a8f6d0d500e2a976064ac655532075662feee5edf01a3cfce1b19aaa6debba31ce670689740651382c308304672fa52b830c56205ea9af2caa06b44e0d4f3c845972064ab3f5b74ba7662f5b7ae477df9dbbd9acbe2a6de6d40a279a1c49700651402c3f01ca672f11dab541f719e369aa502ad5112257b8f84f056e0657d9e4355004682ec84472c574149ef1a7e22a6debca66da5979b56c065137f6e9ff43672e7eb82961af752919a5742ad50c25cb59c57b256a0657e22e0e437a682e352f35cb5d6b1e01a3062b3c2ad6491fe6c73568065e8f2d17429e692debb04bfd378ec669a0982ba34481e2cff139856606654491cc49686a2da23b789fa1e6f9619e29ac0a59224437e1669164066c027168010a6b2d58cd65fa767a5cb19bbaac716a62496ab3fb75620672c6043b53306c2d0f73b7f5c71f6271994c2c0a63549475ea4b4160066bf11d57e7e26b2cc61d751f6e36959196ddaba35dfc76ac59b1bd5e0665194a76fe5e6a2c7cd8603d455b5611946f2c0a5abd9a5de398055c066bffdf197bd26b2c33a12479ce38a8599200ac7150922eb69135695a0672f27013290d6c2bea7b5a170daceb718f91ac0a63764ab92f23e158066bf0a89f84b16b2ba159115ca40a7a018d232c714ed15a8b1ca321560672f582fa7d986c2b5848681f03d3a4018ab52cd8315cabf85454a554067a09e4a7b13a6d2b0f3b49daf14981b988472d3f1222809eb5ac4d5206812169a7c6816e2ac635464272986af985d82da5ef5aff7b2a7e395006883f3dad72466f2a7d39f68d8f2da8e9836a2e0cc7398c89fc25c54e068f669d6339c6702a3457d828d7e689a180fbae73927f7182bbfbf14c0696a4a7dae4e77129eb7cfb17cddc79417e8dae0ccada36609ac0ad4a068f6008fae3ff7029a2a5c129c039eac97c1f2e7390ade004884e71480696a7f68cd2a6712959d5d27b7bc4de6179b0aeda52dbe9c3df1b2d46069df68a92a544722911323524e611c4897740ae73a6d68bdbe95b2d4406967f0b243f797128c892546d500ad75174d22eda50fd9a4409185142069dfa083faf9872287ffdb41737fcab917263af40f58477ed2c74b94006a57f9213ac30732837709cd65fff9d916ff3afa79646caf647424d3e06ad0c34fa574a7427eeeee0953851c6c16d85af40fb31f7c55423d13c06a574d335b5257327a6840b21e4a985d16b162fa78ad3640c448ad93a06ad220f838ddd74275e1d0d38bd8a87d168a7b00e18890b3cf050613806b4d2fc7f13e4752715c1a10c9c314ae96639afa7909c428f277ed93606ad16e8126df67426cd7d8b063ca89f4163cbb00e0cddf85c081b313406b4e9ad8cc2bc7526854539cbe49d76e1615db074833d482529f5e53206bcc7fdc5509d76263d14cac2e7adf1315eeeb0daf5ab7f40bdff493006c4ae12d044ad7725f4f03da83c4772f15c803074892e3f4dee8d152e06bcbc399b2b437625accfaa76f88ec8395a11b0daf3ae8a8ce728f92c06c4b206ac6d27772564b7110b3c25b7d157a3b0748d2b2211966db12a06bcb4460a9aab76251cae832d2a9aff815544b00e2ead806bb4de752806b4a66e3fb5f27524d4b2133b435f30d152e6b074871c2bfc6f0bd12606bcc0822fe30476248cc9fe4ad504f3a95088b0dad55d56d0b870692406c4ef4dcc496e772444e601cc657095714e2ab141219248a59ee5892206cd224ae229787823fd169f36842789594bcbb0dadfaa4b17de2c692006c4da154f0ee97723b54b61ce2a1c8a49496cb0749fd4e44dbc79cd1e06bc8d940740f776236d8ca0e12d7d1c19470e300e663dbb32508fa11c06b43414bac528752325d63dd1fbc56c0144ad30749ba5f56848adc91a06bc965410ffa67622de30b0ec9577e161424f30dac8a31ab88bb91d1806c50a4af3f97a772296a0620b3c01c3c93fedb140eb013e02630e091606cd94d1ad028578224f29dc1f67c659e13d8fb1a7007ae6899d09011406d63b0c658d2e792207b7aa7c9a4322193b31320d13ca6a8d7aeaed1206dee5f6a042dd7a21c04e28797a70f63938d3327322c21eba8046e11006e79a4f2ab77e7b2178f1bfae756652413674b2d92b2d36da21dee50e06f05cf3e6ed4a7c2131a285b12d06d9493415b33f2d00e81b6de16d0c06f92e141ab9e87d20ea57b57b645c444131b6b3a52c9fb59cdf71fd0a07020412caf61a7e20a31a314a7852a7012f58b40b259880b00086a108070ae8cd6ab24a7f205bea0f5d49cb5ec92cfb347117e029e46070bd060713dc757002f6802014c2e61e06bc24f92a9d340b2a14d7a5bca0c104070adebddb9fa47f1fcdb6e3e5a1ccf6a1283f34710a4ca675507df1020713fb2d9c6a5d801f86af7131a797cbd125e134d6e83cb30f87595d00071d1cd0837b8681 else 0x44307116559ee3abfa59771ea6f2034d71a70009fe05b43f788fed9f4a43e42c296c613f17ca57079e3e75562635b882ddfc05af8139f997c4494397e99bfc7de8ef4a54991dd5f9d8bba6f13b89fa05aac19303125348434bb2f685b916bb42522a9e3e6f6229a6769c15f805af885075e8a04942ff91ec771c8d4bc24fbc9ea6da1de391d79a59f605b45c05de594f4a42b3734ca079fe4baa4d4e1e3e709745a373e739f405af86db39520149426759836ac08a58324ae01dd6097bf8299dba69f205aaaec3751d6748421b42269ed8bfde9a48719e3e6f6110ba9f3dbdf005af88531d83b54941cf3963cd12001cb246029ea6cdf92c3b1b653dee05b46ac4f2bc8d4a41833ce07349008c3a43949f0f26718bbcb773fdec05b954b6efa0824b413747bf6bd367685a41251ea6d1aa5564ceaef9ea05b46639c21b254a40eb5a078dca6f20123eb69f0f22bcf7066719a5e805b9594a8f332e4b409f73bfbcff5d82923c481ea6d5625c03c217d1e605b4619d9c06b04a40538ff4257670096239d99f0f217eda65551af1e405b95ad5da59b94b4007bb223203ebb342376b1ea6dcdf2e0ef6bccde205b458458a80de4a3fbbeb546123d5bfe234fc1f0f1efcc91c1dfd09e005b95dfb07ce4e4b3f701e09cffc667382328d9f775fd8c44cf1e9c1de05be654497696c4c3f2455c81d9fb5584a301f1fdf9e30501866bde5dc05c36fb947728f4d3ed89519af5088b2a22db02047d8be39dd195745da05c87ef62bd6684e3e8cde90268714250a2b40a0b00e39b0deefe4a1d805cd94a18513b94f3e412faac3cfaf5c4a28d221183fe314d7be8f89d605d2af2a7b2b36503df585e18b81921ac22663a1806efe639be976d5d405d7ccf7098c77513da9eb808561a44dea23f4a1e896659948fca3cdd205dcf4a79e1407523d5e53b3c1ef091fa221852250bc82ad9f668181d005e21e01ec970b533d12cb721d38787dea1f15a2b8dada3297cb18edce05e7516d4b1ea2543cc748659564b765a21ca6a320f697291ec7eb9dcc05ec883c6e7f86553c7bc7f4e1f99a6bfa1a3623891106357172af09ca05f1c0bf1d06a7563c30549c26837e508217c723f124e945c99d0351c805f701d44622e0573be4e3e46427a0a4b215592459377bd994a81fbdc605fc44a3b6721f583b997b14bfecca26fa12eaa4c1461a5e4f2fa521c406018ca8d43714593b4e178edfdbe43762107ba529521400f4bee379c20606d82ccf7fd35a3b02b6af32072085320e0ca4c1476d776d40d74dc006018ae7a8aae2593ab75b1e8be0ad49720b9da5294f6c7d1d96bbb9be0606dbb2a5f28b5a3a6c078b120f635a62092ea591536ceca357f9cdbc060c31cf34c7605b3a20c6baebd501d33a06c0252958ce26e90b0325ba0606cf1fe21fcc5a39d58b4f45cc33a8fa045124c160e1a14787baf1b8060168ce008a2659398a5ab794229993ea01e2a52953642cb9710c01b60606d673cc81135a393f2f8f6091b1df31ff732591432ef91f012cedb4060c47cb080e2f5b38f40c955d22fed9f9fd052529577b44ca8b773db20606d0e02f654c5a38a8f490ad539b53b9fa9624c171423a45bd8109b006015273fb763659385de20c4d803b35a9f827a52954bb1ccc89d699ae0606d4a89d891b5a3812da93f401348829f5b8259132adfc292973e9ac060c5e7dd28fc05b37c7d8a75b62cd3589f34925f90ddafb157963c5aa0611ec2b42373f5c377cea42651047fcc9f0d92660df4428dbd846b9a806178777ef0ed75d3732017ab3495e38e9ee6a26c8addeb45c696f35a6061d26b545630a5e36e723f96a7b0a0231ebfb273076d60b60afd11da40622cde4a336ec5f369c577fc32b3fa771e98c2798374991a5b14509a206288129822606603651a1f3ebd3d39ff9e71e27ffec462fee838f49a0062e44dc519fa4613606ef4a72ee71a9b1e4aea8679fd19efe50d0fd9e06340aa38a4a1d6235bc4268d76c060e31e23f28cf50791f5ca2e54d9c0639d498191cbb6335719e3ae49305e909dfd0a936fcc6cb663f3e699a063fa4dc0b36d9643526fcf59b0432b7a1dd60a99ea7a022cac51db1980645773d8372b46534dc6a4b929ca8b169daf22a064b2bd99ba6675596064b5449dbdbb3663491da909a085c91a9d8832a6ded400882e8bdc1940651337d13c17667344753a94b17a19411d614aad58aea6298628315920657192e6e96456833fced73bfb9eecc59d3a6ab3d183bdae4582d7590065d172b1bb41d6933b28a3dc276218151d1382ad58c6a29a55554dd8e065716ef195c066833682d0a4282732e59cec92b3d153a9c3c48c4e58c065d1baed8a8f969331dd2d9b377196c11cc5aaad58deba2197fb0ad8a065714aaadcf186832d37eb26f0169ab61c9ec2a6e09a14d418b9d4188065109188812de67328933a1ad4339db19c77d2a0689e239c557820986064af6a4734bb966323ef4bf14beaf2061c50eaa6e038a38a4b925ed840651125e4ce15b6731f4ce70ffff5d6439c2a0aad570e7f5a17e4a8582065740f9ac3e4e6831aab16e38519042f1c0322a6e082fdf2d7b86cd8006510b2b7ff28667)) else (if k < 38 then (if k < 37 then 0x577d8e73fbee2a9512f64199ba61f304c9f7a5d67e0582a8da118f113e572f823857051a7c8af3c29a23c24789db9bf9267c0586750caf21ae3f56e17bb10631afdae2f1441a8d1fc1e4e26d91027a058a43f57e15ea40569378f98681fd30a2eec51a23c42f726d7808ce780586733bbbc1c53f56457de7204b42715aec4619ba6c6f8cb4fe76167605829edadb3f163e55f78c6d6b720df81ae9c79a23bf6319beb4f9be74058677d6834afe3f55a9a2a963be1f390ae74919ba704a6347a167227205829b23d490233e555bbcc2fdad11465ae4ca9a23bd7448ed44a78270058679b4b89d9f3f550dd8cc1bfb477eaae24c1a8d09a66c6345d2626e058a593564f77d4054bff8b5ab45c2001adfcd9af653e8575b24d8b26c058e3a96fed5634154721a9027a1c37532dd4e9a8d0a9ee2ec09602a6a058a58443f16724054244df84c3a522e52dacf9af64b21833cde4aa668058e432615adab4153d6854c488689c72ad8511a8d0c94cec5dde3fe66058a5658348ea7405388c285a5508fdc52d5d21af6482ed2fdf7207664058e460bb15dde41533b01b719ddbffb0ad3539b5f82cccb547b582262059236b75593004252ed4ac850f89704c2d0d49bc8b87ae2642c1a526005962c42f0ecc743529fa1c0feebc78582ce551b5f89c086c0a8279e5e05922fcfc77dae425251fcb71e975803b2cbd69af65d04e3f95433a25c058e315f2b7aa04152045dad268b452662c9679b5f86c0929c79e8d65a059232cfafea394251b6c6aa15193034fac6f99af661085746533d0e58058e2d5841903741516935b17e1c7b2be2c48a9b5f83bb5561ca082656059235da33aae842511ba8c26daefb6e0ac21c1bc8a4699035a62d9a5405964065b7b7794350ce2e179bed8787babfad1c31bbf5abb37c674e52059a5435ffd5ed445080b576f4db9c9c5abd3d1c9ad27cb1d98e239250059e69108c7c914550334f495b0a9b1732bace9d03dfca315f2b2cae4e05a2875f9a4608464fe5ed3b20059b000ab85f9d6ceb08017ec77ece4c05a6a7ce81ea9a474f98915ff1a9b90832b5ef1d03e2e3b7b3ba4fce4a05a2842bb44838464f4b3796d948adbaaab3801d6ce9fef6815c3d1e4805a6a8e0e9ad44474efde8304081523b9ab1111dd5ebe8f5822643324605aad2fa8486b3484eb09adef9f2544f2aaea21d6ceb099f9d8b19e64405a6a7cb25cd6c474e6358007987b22db2ac331dd5e6af926ff8712e4205aad86fde18fa484e161d87a939b3e9caa9c41d6cef3c77abdd1c264005a6a362ef0237474dc8e960eadc8f3bc2a7551d03faf265e02e920e3e05a26b01bc83a5464d7bb973ab0d8cb962a4e59d6ced1fb864cc19ce3c05a6a59e0ad0dc474d2e8ba400fb84ce2aa2759d03fc0130beabf11e3a05a269e34bf3e7464ce16870b0127ff97aa0061d6ce7d18bd04aa2063805a6ab3f2b0a65474c9454300f1ca608529d979dd5cc288ee853e1223605aaf495f3de71484c474660072d4b0f7a9b281e3ead47457d1da41e3405af4161766e31494bfa3cddf30105651298ba1dd5ce4f88c9de9bd63205aaf245087ba0484bad3583b75e69657a964a9e3eac33593848e2323005af428adbe5ef494b60327aebb00c417a93da9ea787ee71ac93bac62e05b395255c542a4a4b133ea19d40c98bf2916c1e3eb3cb17d7d62cee2c05af3a4e82b055494ac64f2455889ee42a8efc1ea785c06e5107c7662a05b3978585b4c94a4a7966358f6fafde8a8c8d1f10546e83fa9b90c22805b7f851a6e2544b4a2c83daaf0e54e9828a1d9ea7890a612cd1e32a2605b393ea80fbf64a49dfa8192161b013e287af1e3ec0f2e7b96345462405af2be2612cfc494992ce8be57d56665285409dd5f9f5972a1a3b6a2205aac2a3433edf484945fb9f4645bfb5ca82d11d6d364894f132b0122005a655bb22bf174748f936046fd32f64ca80629dd5f34cb2c7971f1a1e05aaca079fd08b4848ac74df23c74caa027df39d6d38835a24898ea21c05a6533ed94e5b47485fba6ed3d8829dda7b851dd5eff234b90adb3e1a05aacdc745c5f4484813023c186a973aea79159d6d39a22464f8f6b21805a651fd90c4804747c65546b6d6ac5aba76a79dd5ea5387cc0aad4e1605aad4184c3f04484779af175aa3c4646a74391e3e97a1e8829aeefe1405af5a05d1068849472d0b2b4718a3041271c99dd5eb752c1fee0bbe1205aad2d097cdf34846e07299429e5151ca6f5b1d6d44f57745a8ff861005a64529ea99ad474693ea06fa55cb14aa6cec1dd5e3754e070864a20e05aadbf4dfa5c7484647660cce76057e026a7c9e3e7fa916940776860c05af75633d65234945fae45fae72fa72aa680e1dd5e49bd3f565bdc60a05aadaa207bde24845ae6e3dc1975a6a02659f1e3e79e37d005208a60805af7c0cf2d99d494561fa6ce006541f6a63311dd5e5c4599ab2b0460605aad94a9267764845158d93296f5794f260c29d6d5520cbb21837f60405a6327d23babd4744c925619aff1ccf025e539dd5e370458751e17a0205aadc008938f748447cc43161ecf2d24a5be59e3e6e3f14ad83265a0005af899ad2b86d49 else 0x6b2eccfb4f80f2672b95ff0e2ac2ee18a359ea4afe05207571206c50226adf592fdfe858b9d393808dc0aed1ae39f0e08afc051d45c957e1d1216a8fea2d5a034b898391010e2ac089a3c993bfc2fa052077598ac7bc226a407ff69c2889b4738e828dc0b137923f16a226f8051d43dea339e02169f118f3fd54d9330b8c030e2abeef94460b29eaf6052078a1f5a5422269a1b6c1f61da50c4389840e94ca3f4a7ec1845af40523af53d7173b2369525e39d864e6e22b87058efed0ba0bf83ce06ef20526e9e9db0d182469030a8b139b1842a384870f68d4c820fa40773af0052a26757b049a2568b3b87abe8d4aba5b82088fd2d806fe1e438266ee052d63a8d661e426686469a844e59237f37f89903cd9a6ed8f3c0aa6ec0530a22c7499ad2768152638ae6c6406cb7d0b10a6d5956b68ef6a42ea0533e5516c7b9b2867c5ec988845f571f37a8c1110cc9c311942fbbae805372c78fa0fdf296776b64035c7644d6b780c117ac1ff0cf5a7d512e6053a74f8eb49a02a672784d627e1514113758c91e4b4eac685cda24ee4053dbf7f85469e2b66d8551188a19563bb730c917ac2d1c448d3808ee2053a744b7a01482a66892f34a4cba2132b708e11e4aff6e8d0e96fdee0053dc3960fd9132b663a0ca7bb00d6fd836e0e917ac479c14e67b1f6de053a72ec5eeb032a65eaebc3520a28e56b6b8f91e4af22a866db050edc053dc4460a99932b659bd32e98ff1f9fcb6911117ac8a199443a2f2ada053a6f782df7f52a654cc14643735ed3f3669291e4abcc76a736dc1ed8053dc70e96bff72b64fdb2b6373a1c99336414124e8d4b2f60f44086d60541200b04dac62c64aea92d39bdaaadd3619491e4ae4ffe059f17c2d4053dc4f35b94f22b645fa9bbde3df93e5b5f16124e883f5e62941686d2054124497902e82c6410abfa5b517b232b5c9712b86156d275ef6b2ad005448455b52f432d63c1b6ad6d4f33d6db5a18124e8c79a8d7af91eece054120b659fb682c6372c6778c8758176b579912b85ecb4bd8b9b8b2cc0544867e6c90072d6323d7f4bdfbf0c1cb551a1322304365bb89aa8eca0547ecff58e4082e62d4ecd92992632a53529b92b8607ee8e9a6abbec80544850bccf6802d628608906462060633501d124e9423d3b45be69ac605411a2f4be6d12c62372e8ecc16a82fa34d9e92b85b5b52772718eac4054489729b64f22d61e857fd340fd484bb4b1f924e95dbd3d6a11062c2054118b52ba61a2c61998696630370511348a112b858c5eef9ef713ec005448bac2f1c842d614ac4c40b77d13d634622124e9da6109703b452be054111f70a94292c60fc04aebed5e4ead343a311e4e364b7a8f157f6bc053d97807a4ed02b60ad49d2d85b2518834124124e9b095d836d882aba0541143d47acaf2c605e92747179a530db3ea591e4e5237775916142b8053d95faa9da4a2b600fe055268f10771b3c26924e9869cf87f8052eb605411688804ab72c5fc138be7166cc762339a792b8466bdcb9364cb6b405449bb5dd82502d5f72983531e190b66b37289321f0e72f18f0739eb2054823ff0d2ea42e5f23fb35036b28923b34a9138b999df8f140ccc6b0054badd83614fa2f5ed5654baa74a2cbf3322a13f53ec958099ff6f6ae054f3ad57a9615305e86d4b7940fc052fb2fab138b9c489a3a128766ac054bab797614a52f5e384d0edac0ed030b2d2c93f53a53a97e987666aa054f3ecfca7809305de9c72fffc733f6932aad945ed779c9989143aea80552d2f2d9bf83315d9b44e61502a145fb282e13f53c1e21992bb84ea6054f3d35417576305d4cc7fe961b53253325af945ed4c893a9ef0fbaa40552d55d5af4d3315cfe4ce35ef604483b233094c86c8ce1d9b2c542a205566e5458f262325cafd72f6d0a675b5320b21532019d8d6c9d82bea0055a09ba341da0335c6166e6691cf86feb1e31959b93f8c200713f8a9e055da792393398345c12fa3c0eb9f3da431bb296052484a1cf0fd16a9c0561470d882f6c355bc49302c6ac96d0831934166eb257f872da9d529a0564e9008ff9bb365b763310b338ed0acb16b496d83c87b4c9cbc73e9805688e4322e87d375b27d89862ece2f15314361741c3fa8f8ced1b0296056c360556bd41385ad9839d97cc46414311b717ab48aea7ba57ba1694056fe04a9a9642395a8b3d59611ab06d530f389741cb55d9c4709d0a92056c2f418138d5385a3cf8ede580bde3e30cb817ab47c24a2e8628da90056fe124d733343959eebdc47b9203a01b0a391814bf8db1c2ff91ca8e057397514b03983a59a0882e45280810cb07ba187e348f7f9519a07e8c05775014cce1d73b59525474a7ef4f4e03053a9814c07bfe5ba10c068a05739673787fe23a59042a108de8a25b3b02bb97ab51133ebb2e5f8e88056fd876f320a63958b6018baa310a4713003c9814bf8c633416b0ae8605739753bb92c63a5867dea70ba01a7ecafdbe187e2b356519aadbda84057758d3c4f6873b5819bf84cf13744c12fb3f98e794fd35fd1a3c3e82057b1c180afc523c57cba2446d54de7ffaf8c09950fdd4197981695680057ee03f0f00803d) else (if k < 39 then 0x7f34f881b479f9b70435c3043020decfd8d9c2b77e04da93da34419e0a7ee44abbb3c6885f7c3344049ad1f882cfaeb5877c04dd4f92d6f8e60b7e93a110555692130430c485058104e4a4c622d37a04e00cb2cbacc30c7e42ffa091ca0392b42e4585702bf3790829aa077804e2cca5bbeace0d7df260f13a44f604642bc605dad581d767ccb83f7604e58d8af676180e7da1c6644be7378194294786457cff0133c840af7404e84fdcd9d0820f7d51315de9629b9cdc26c806b021b8e513327a1b7204eb1417401149107d009f1c3bd5b457fc244906457e615bafa2a4977004e84ee79a9ecf0f7cb00e3d44d195a9ec21ca05dadbbb2d90771a7b6e04e5893d15d6ea0e7c5f802473634d09341f4a86457cfe48e4b7b1e76c04e84fddd9315c0f7c0ef36f112cc33c2c1ccb06b01d8fac9d18df7b6a04eb16f9fbf559107bbe698146aa6d8d841a4b871abcbd447b5ffddf6804eddf0d5e3c6e117b6de52592fda1365417cc07855921d0eee270876604f0a91144bde3127b1d64f9fd997fc784154d071abed5539fb5860b6404eddd9733bb8b117acce79a5f5db52f8c12ce078557bbd55ab719136204f0aa0b9091af127a7c6e6e8a07c6cfb4104f07efee8872a2ca900b6004f377f8a82d2a137a2bf978b3d94ef3440dd0085a833a105722c54f5e04f64760078ebe1479db8e5ed844dec3e40b5108c512fdb0be77240b5c04f91a402425dc15798b2a574c26d8e33c08d2085a86c338125800a35a04f644dff2351d14793aca90f1c2ec1e04065308c510dd17e16aaa4b5804f91bc25231361578ea707a610dd744f403d3892f981f12d9115de35604fbf4aa1ba61e16789a1aaa50497b078c015388c5130057d9c70c1b5404f91a3c5ead7c157849c7b52fa278c933fed4892f96b19aca6472535204fbf5aefb71f71677f9762de8f55b7ffbfc55099a19abf0be0f5dff5004fed1a44e09d71777a927831a8737ef83f9d6092f981fd6e9e162af4e04fbf4a9037319167758da46ea8d01e7dbf75608c5174b0c4faa2bc74c04f9172a767e9e15770895a7d7b3f6d06bf4d7892f93d148594bfe874a04fbf7c07108421676b8583d799fd5f37bf258899a0cbd2a0078b40b4804fedaef0ec7db1776681c44d437f13ae3efd9892f948a24af6a24ab4604fbf73af38e77167617e788b5f2ec921bed5b08c51ff562efcb9d334404f910e88f2d5f1575c7bcf92d878c85ebeadc085ab076ec1cff64074204f626e3c1697414757796c9de785cf66be85c88c51dc54641b372d74004f912810e612f1575277386b54c59a6bbe5dd092f899d8d74d161bf3e04fbff2fa909991674d754a7c660ddd563e35e08c51ff76361f745ff3c04f910e5a25fdd1574873a2f7c2b6aa43be0df085ab8848baa217a573a04f620fe6a8ec41474372e74414f5aa34bde6008c51898dbb545c1db3804f91653df72541573e72a21c961188763dbe1092f74f8ca498316db3604fc0e6801badd1673972ebc86f2408e4bd9610999cce21e1e0b5a7b3404ff09ce1b319317734734d51b26770b73d6e28a04240c86a10c62ef32050205c296ce061872f73dea32767732ebd4638a6e79b8ad9628963f30050502d47647ea1972a74b7c269647bf3bd1e48ad8cd2666235c97232e05080193fc3aee1a72575f0dd900e4eb43cf660b431d943f8b2a48272c050b02935102151b72077a25924c86a29bcce68bad6a3f158275b38b2a050e06672cf8551c71b79b473a3681e6a3ca680c17b3e4f42a94588f2805110c82822b661d7167c5805cb800ada3c7e98c81f8ff1586f13c17260514160f8aa7131e7117f4491f6058ebb3c56b0cec3bd166cfe1641724051721585fa4a31f70c827a41d5eaf336bc2eb8d567c5a9a6dd2874b22051a2e5efce1fa2070785e0cb70d4050a3c06d0cec3d5834a7fee2d3200517202e13b7061f702895fc8e8ce409fbbdee0d567b96fb85494d331e051a2ef4785b54206fd8d0fbc22f5fbe1bbb6f8dc0b84e145127ba2b1c051d3ee67f9b13216f89109432f6240963b8f08d567de39a176dacbb1a051a2d31555e63206f3956526a2499356bb6720cec468c03118c0fab180517191f7d06f11f6ee9a3c683f88dfa33b3f28c82130f5d5e6a3efb1605140214a94a021e6e99f2c6496c9c662bb1738cec45c62d417f500b14051719b85fcc341f6e4a4984e6d4bd3cabaef50c8216eec958738837120513ff14c19fc11e6dfaa998dec72713c3ac768cec411b7ffc5ae3b31005171d5993aaa51f6dab0b3c200c693feba9f80d566a8091f6d614a70e051a3c3a171f57206d5b74b062e7daa173a7778dc08ffd232639aafb0c051d5e28a41c8a216d0be2d8ed6488acaba4f90e2ab31f9084feec670a052081ef4aa411226cbc529382a843248ba27a8e94d578f8803df77f080523a653caa27f236c6cc70612a6deb1d39ffc0efef576631e0c77e3060526cc934bdf03246c1d3e9f8103a8d0639d7d8e94d70c67af555417040523a515e6ff1c236bcdbfb504b12ce67b9afe0efef0b85875af901b020526d052ddd2f5246b7e458ccde2b906ab987e0e94d96d8a71596d1f000523a332c4cf9923 else 0x871b36ab1606962fec7431021a5daf8d1d6a260fb004cd1db78cdb120586ca1d15ba169ea5ac71b081af76ae2c88522ddbae04ca85e0a290230486790618a0bee5df7c6f31814490f8ed3f5997afac04c7ed3245126d038627fad328960c6eec6cb281af70d25bf0e29703aa04ca89b0f584d60485d6f37964415f85ec6a33814492eec7296fef6fa804c7ebea557ea0038585ed6e9ea1111cc467b401af702adc96b36b13a604ca8a1e8cec1a048534edf20a6463eb5c6535021a4a1fd952264ad3a404cd2a78d50b8a0584e3f3b7e4f019603c62b5828521739ea967d773a204cfcc8db64d1d068492fd71d8b9fd6d84603682eff6cd57619217dba004d26ff0098ca607844209cf9e4c9d5e245db6835acad527355e669f9e04d51431604cc40883f1177fa07754cb3c5b3783c59e33d8bd1ef71f9c04d7b8e27011210983a02d21a69373449458b904306d99884c2c017b9a04da6034e0292e0a834f4968bc770a3fc4563983c5a18660a0db4bff9804d7b6ad4767c10982fe6704b283b22d3453ba035ad61da90a130fa39604d50cb43599ba0882ad874b1347549aec513b02f00c0a26cec8136b9404d261d7c0312b07825ca8e6febec2fab44ebb028542a169ed63103b9204cfb6896014cf06820bd131f825470a544c3c02f008b29fd73d4f779004d2641391af5d0781bafad3d356ff805449bd0285434cdad2fd57638e04cfb61690100506816a2f34d7338b7ba4473d82f003530b81d3a0cb8c04d267af8192be07811964eec4927db4f444be828543f94f94308a5f8a04cfb5a262f6e40680c89d5b336adb04c4423e82f001f9cac51e298b8804d26898515b74078077db2f612ed10df43fbf028546ad2f09fcfb0f8604cfb3ceeadedd0680271d13c50b471fec3d4002effff1afb8de391f8404d269f88b59e7077fd661aec8472fc6bc3ac1035ab7dae0b8062cc38204d5210dc466ca087f85a7a573a0064c5c384203c56f163da8b730ff8004d7d89905bf2b09))) else (if k < 44 then (if k < 42 then (if k < 41 then 0xde84c38f2b060d1188bba43715af816eaf8d8bc7e07bcd6614d59a1a60da777a593b2dd8fe0896bc3d41f787906d6bee07c07d0a79f9e5296a70d66c103d6b137d830871e4436d5000a24c5e0387a07e4c39681a6b7a80d26479e06acfe33e884d0c4996be9a4c3fef7dc7807f97bcc3f721ca90ce602af50f4f25d088283c4fbe897b23d2128c876080ebda5388dc3aa0ca5c8689d7ac33b388036455e5ff1be9754ff307408241be1d1cd9eab0c65ae7027e7c5d0b87de945c0c724abfdeff9ec720839d1177edf57ac0c25b54a7d236ca1687b9b46231dee33fd38d71870084fe015afa47dad0be5d25272348cae70794e468569a0ec11c516106e08662c8ffb1333ae0ba5fa88709a62101877004623238538a79393d06c084fc0d665660ead0b665b93c4a8a6d3f074b2c6854d36413d8d77646a0866ce12ff325fae0b2702f89cc9d830607264c62346b1fab109f28868084ef29b0eda66ad0ae7b6541e73181bf07016c685473aec79864244660866f1db14da37ae0aa881d3267f2769186dc946e73bb21b109ae13064087f39f1162e29af0a69597f794a4941786b7b47492a12a448263a84620897a718dffbf9b00a2aa226491daba3f8692d47aadff5eefb914ec86008b176e6dd5cdfb109ec11e3b16a7e47d066df47493d9df084de6da05e089727c4d90be4b009ad9c1bde36698f70649247aad2b88cbc050f4c5c08b1ce8c8697ebb1096f4eb36b18faef586245480c53a378e7d8a4d45a08ccfd2975b5f8b2093138643f198c38785ff7c86db901c184ac45c45808e8e98743c119b308f3691bab1a93c9685daac8cefadcbe2144c2c8560905d2272a758eb408b5a85485b8668c805b5cc9303577036f77a6c0540922ef61820778b5087813b223904e26c8590f499159fee720a01f1c520940af00d341b1b6083b2995a6fbee1ce856d1c9f22943d807ec690c50096103df9c10d1b707fe4fb4053daffbb05494ca52f06b5b8427bea44e09819a98b42018b807c196ac33786f779052574ab3a725f703e445b44c09a2b83833cd4eb907850fed9295d1de7850194b1444bbfa124f57444a09c4a89369c270ba0748ce3624dd02ee884ddccb74bfce638bd314344809e7c2c3f3f990bb070ce62fb6a957b0384b9ecbd50e084d42c4f860460a0c6f3f276771bc06d135ec98dd9f413049624b74dbb00bbfcc8dc84409e6bf9fb96ffbbb069598979ed1ad89d047254bd504913b62e1ae74420a0cc8d5f4924ebc065a70ab9e41a7067044e84c34f2bdee48013520400a351095c2389fbd061f8613fe40fe3aa042aacc94c24070e571e0083e0a5e91cd0b5744be05e4dab5768a9e2dc0406dccf47226675dbe2b743c0a896023a8da87bf05aa5a996a25cf3c383e304d540c6b202d41e9383a0ab51869568994c0056ff07795205550003bf34db39bb2bd4d1b2450380ae1496fb99f81c10535b3029d9a5a129039b54e1314a3ebad35080c360b0e73f4c0db51c204fc4b9b76f3f2ca8037784e72228e319d84f110340b409863391eb2c304c2fd6e236193a8e8353aced123db8e03d0c6dc320b735be8479873c40489e2a81a74231b8032fe4f300b754517a55288300ba769bbf3d233c504516a51e8b89bde0030c04f8ea1d7109285364c2e0bdfc38b15f094c60419c15d87093aa1082e834fecd087f4075219c42c0c1e1ea42c97adc703e257bc4ed1e60ba82c55d04adf8f42c018a8f42a0c5e6f08aa34b2c803ab50ec47cdb824702a28d0a8bd2df8df4be10c280ca1ed51f5584ac90374d5c050caf3e9a027fbd10654faa6fdca42f0260cea2ecd4d1fd7ca033ec9efbd30e88eb825ced163b519a367ec34e0240d3679e73aa5a7cb03090bdf59e0928a7023a251c0ee5887ad337b7c220d85b8be0f000bcc02d375d1ca1e6f37182174521e1396022b6169ac200dd687d0aeb956cd029f3f8eda437c39481f46d27a88ee2cb5f72d141e0e367bd22e895cce026bd2cc653814cf801d1a52d6998619d8c726701c0ea05b9002b2b8cf0238d2bf61f54818301aedd33273c34e1749c6901a0f1000d9b6d060d002060b4b6381a286d018c0d38e31b3ffee38d3bc180f82c703db93dad101d3f7abf12b2e89701694d3e995ba6bb68f16e016100015d26b7c5cd201a2655aa4a83b6e901478d444b919c49524e8441410858f4dfcf3c2d30171a5b922b653d268125b549f7321382b34fa581211197f1fc20235d4014225a627592aefe8103ed4f98d616876e5af901011c66a2f4b209bd501135a3b5d0cbc09c00e2255534d4d803a39669c0e12834782a8d268d600e4ef7e531e9d0d400c06d5acdce2b7ce6528cc0c134945f6abea62d700b7c59e42f92794f009ead605cc09727e3c28e80a1430d9698e1061d8008b917d974fe3d34007ded65e40507aeffa4d34081535f2e90b83a2d9006417b01f21cdb1c805d2d6b4576de9a421a16406170d6e4e570666da003eb5bc09a33efdc003d5d709629ea700853e64041971eab79c687edb001e16f01614ec0ec801ead75c0c3b5364caf84c021dc8b24f79b242dc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1ee2ddccb48e45241922413624c98ee2499abf00fe05d36acb34135c841e9c6867540bede5c11fe335bf34a57f6b52ecc0fc05c99c5ca6e111831e55f7eaac169442491d84b559a23078d389e7f0fa05bfc7e7c4a33f821e0f963a5ad16df8c11b25b5bf2d3f54133952c0f805c9ae9c633624831dc94371f2d7ed210918c73624b0da3aad1604a4f605d3a7d4febc6f841d8309bfc4fa482ee91668368a27ea043904c3c0f405ddc0855e0570851d3ce4589f198c43691409b6ef94d449c67eff88f205e7f2f2beeeb2861cf6ce4bcf417ce2d111aab754fa11644fa2f5e0f005f23904a501e1871cb0d217c02841d0710f4d37ba52621e795cc510ee05fca07db717bf881c6adb191f5141e4390ceeb754fcac1b70c09be0ec05f2323c47693d871c24fe58ff3c0e62910a90b7ba4542de1876a2b8ea05fcc2ede8139b881bdf46e9ce0f0d57d90833381f7b31294c136e14e80607855b443f26891b999a444d04e48d9105d4b7ba4aa7b629e2d5dce605fcb461d0c62f881b53f3091d801840110376b81f787c00896542a0e406078cb01a3b52891b0e56ad9cbe54d1710118b884a0e07387633ff4e2061273c6091c728a1ac8cabd8b111c8f90feba381f80b1b813aaebf0e0060776387da081891a83600ad0b91bc7a0fc5bb8849041c7dcc795f0de0612a1cf98498b8a1a3dfaefd5f0d698a0f9fcb8e99d05f7de06737cdc061dd5388f0e2c8b19f8c321d097ebbc90f79db884a6e8429474d260da061261adc18ebc8a19b3a25be878105c40f54038e99181e9417ec888d8061df65ffe15e88b196ea4a064fc335a88f2e1b94e6a965d9c898f6cd60629be3b8bc6aa8c1929b2b57229c742e0f08339b33dc289a2dbe148d406359789e7e1e28d18e4d2a4508b71bbc8ee253a180801cd0f22ead8d206418b663c1c578e18a00a9ee6abb1b4f0ebc63a7cc63b349c1f3450d0064da365db5c5b8f185b4ebaa9cf897e78e968bae17e6405a74f958cce0659cdc98ec17090181698edeffb4c7148e70b3a7cc946f62014dbe0cc064d9a1ec79e378f17d1f583c64fb5e048e4adbae17532bd92fc6a60ca0659e9f4752fb390178d775f6b7dc6c370e24fbb460e7b9d99103ed0c8066673ad3ef8299117490c1fe3f8677c30dff23baa9e5213f8dc2870c606731b259be605921704ad91e177b3ae78dd94bc0f27cfc7d652554cc4067fd6c1ef42499316c062343a843b3f00db36bc73a7b54ded2ad30cc2068cb10d8b731694167c2a35657da57c78d8d93cd81deb6b0d91fa50c00699aa9dbcea8c95163805c4bbea220a28d67abd3c8a5a72746ff980be06a6c40c1c31859615f3e7e3795cba70c0d41b3da0f381c658400c44bc06b3e83cc635bb9715aff1d130c8384ee0d1bcbd3c9e41ef70e2c840ba06a68203ee909996156c0930664c458ba8cf5ebcd84fbad795cd3390b806990533edb8cc9515285051e883e07920cd00bc741914e6147e7738b6068b36ecd9b6db9414e4ac43d188bc3cf8caa33c0fecd727f9d02610b4067d448b8cbc089314a11d3cd70853ee88c844bc740e9157d7209350b2068b5bc5d6d22994145da374d148555ae8c5e6bcd825ac0d543c2324b00699989dd9ef7995141a4d9504ab8181e0c388bd3c2ad2a63fc255acae06a815ed99a3689613d6fef729b320f9f0c12a3da02c5846590edfacac06b6a068672484971393f2d9e89a334328becbbe040c9d9982a20118aa06c5a5bf4d083c981350f5d02a2bad9cb8bc6e3da033e207ae42facca806b683ff0527eb97130e0f997c96998860ba0fbe0401341115e94b00a606c5d12928a8f79812cb483842ccc684a8b7b1be67bf1b6097ef12e0a406d559bf27915d991288906ec74b26f930b553be0408fff03a031a10a206c5b2c4d73a4d981245e07c9f6ba2fd50b2f5bda056d029ad24e90ca006b5fc6b998b7197120340505321418cf8b097be04011d026f71e73c9e06c5d1ddf632719811c0b807ba476dfce0ae4abe679f78017977f4c49c06d5d6df86af9999117e5009f9f5739a48abfcbecb2dad943f916b949a06e61d0e2fe9639a113c11248728ad2690a9afbf2ea757004310eaec9806f6b7ae2162189b10f9da90b61771ffb0a761bf921cd79b68cac3e0960707639b1d47c99c10b7ce18c69a6a6e08a513bff57d4a45c46ad238940718683159c6189d1075db50c9dd4c94d0a2c5c058d0e4f6c0160458920729a3c44cc82f9e10340b4b08d3f4fe00a076c0bc131e89e1de154c90073b2ada6a39179f0ff255bb7c723af6989e28c11f481d02afd75e848e074cec4ad815ffa00fb0b20132086245509bdac1827430da81dffcac8c075ed57be3a14ca10f6f17408718d0be20998cc1e59bc7e296c505c88a0770d2d0491a3da20f2db331268577aa00973f4248a806457d8dd5588807834cc98050bba30eec6b092d71a9442094f142aba650f4a4914dcc86079607a5b96212a40eab35b220021d76e892a3430e9b332df97379ec8407a8eec37b35eba50e6a2683bfada82ae09055c2abb9654b321ca0d4820795aca36f2c97a40e292aaed2f9b812488e07c30e9186742930f2a48007a91d905f7448a5) else (if k < 43 then 0x30ef39d4be273f5059bc0daa21bc83c36b3a08bd7e04e7e8976487416630a5993bef784d6df1b99faa88e706dd5fcf40757c04ee81f83d799167305c028f56e0538bb9b731aaf00c93dc48e878157a04f5238d924170683012728714b2afbdf1b4c2ab572eceaffcd6a5857804fbcaa698d494692fc8ec7fb691786701b2532bbe4c0911aa8e978d7605027a1671f8da6a2f7f69d0c354903fe9afe52c2567973de61ef19d7405092c528de86d6b2f35f1337dc6758269ad75ac8c7e1c934a4896ed72050fe7019124206c2eec8cdfe91e82d259ab06acf38a7d103b5e3581700516b2d6fbfeef6d2ea3399c0e949246c9a8982c8c86a4705949bca56e050fd8738fa8866c2e59e9c621d25cd141a629acf388c6195780bdf16c0516b5c7adcc4c6d2e10ab2c0a12c51531a3bb2d5a8249d7d468e2816a051da1f56ecab46e2dc776fafa008a9a89a14d2dc17699127aa26659680524972b2a76ab6f2d7e464546a9ef18d19edf2e28692a9ec30c6db966052b8f68cdd7c8702d351c8adbf4f9d0e19c712e8f583e86baa358356405328dbe337e90712cebfd54d81a2575019a02aef642103b4529ccad620539954b501445722ca2e1a360af55d7a19793ae8f5a00ccf2a5cae96005328aa63881a3712c59d088e0161da4f995252e28773cda08ed7e815e052b76a8c3b0b9702c10c685806280159992b62e8f56753c7fd88cbd5c053290eef55a70712bc7c0100dcda75b699047ae287903d0984ffc915a052b7380343164702b7ec0bb35d283cca98dd92dc19f22b1fda2021d5805244fb7df2f5b6f2b35da8af4672d55a18b6b2e286c71855069842556052b8a1415bbcb702aed0a2760387e0bb188fcae8f2eda0204dd6fa5540532d83d5938df712aa444c0920cdb03f9868eaef5ebc41bb7cb3a0552053a30760a2e75722a5b91cb8467d2194184202e8f3812e2482a9195500532c73ad6908a712a12edb6b95721ef4181b22ef5e453fa6d9eed194e053a3e4ac9f7a07229ca511c7c09fedb497f442f5c8cd7cbb14cbd994c0541bc588b64e2732981b842266f0cdd297cd62fc3337ba91be2032d4a05493dea1f514c74293926ecea16188a917a673029d65cf9e5787305480550c68d465e927528f0a0eca546884cf177f8afc3392624e09421214605493336a8c33e7428a8359c61dcc53c01758ab029c904f93291f01d440550dffd209f8275285fd1fc95beb63601731cafc33cfe60866e3a094205492bd2a2e5257428177dd4080c4e132170ae3029c14959fcbe9201400550eef03302bd7527cf3d2af3b81726596e3fb0903bd496c3f64eed3e0558c50ff937937627870c3d8d508e57016bd1b029c92730f315b42d3c0550df77ae719975273ee73159039233a16963afc35c6a642f7b6f693a0548ee1cae3a007426f6ca1a73bd48bf4166f5b029c52c896fbc701d380550e7625b6fdb7526aeb90270d15ba3496497309027ef3d82cf4421360558eca5cfb428762666b3fb680b9668996238b0f684a97482ce2781340560fe0b52966077261ebf2786304aa7695fdab15cd94a180d904e1d3205691fd7cc70d47825d6d68fad3750d6895d7bb1c327ccb727297c993005714e1d86d72779258ef62a4ba07994895b1d315cdd6353bea1a8852e056917719e953078254719e14e33eed1e158bdb1c325be8512034fe92c0571525718c7aa7924ff52463193f80da1565f322963c2c5ff1af8112a0579a29e4829307a24b78ed44d6219ca115401328f9fb26ab5265fdd280581f7399147cf7b246fecfaff15c2310151a2b229748f10f1de60412605797f5887969b7a24284f5ec08c7034214f43b28f9d93e2d3a3a4bd240581fbb75509bb7b23e0ba43642766d8f14ce5b2f5c25843a344985922058a812003fcc97c239931fa65a87b6ba94a86b35be0b3757fd69509200593143bd984247d2351c3946fb1c143e94828b3c1f21d23184feeed1e059bc343d230767e230a623fabe6edcd6945c93427fcfe379ad5f03d1c05a480867e0a187f22c30e11956b1a1149436ab48e014bf575dc14551a05ad4c32cbf68380227bcb8e4b483b2701410cb42805d39dc7506c1d1805a46d04649ecd7f22349664e49afe2ea13eae33c2110837d395bcd916059b7efb4101737e21ed6a2e86a8608bf93c503428015a196a00d4311405a477074e51a57f21a64ffc7b59195a3139f1348de8a9d1aec0b3211205ad835d1f4f9080215f3edbe7a3d88f49379334f3cb70ce267d5e991005b699fa64a516812118570b0b102f63793534b48dfd51ad3f8c959d0e05ad53f4ab6d8e8020d17d2f5d1980cea132d6b4f3c47636d800260d0c05b6aa3689f23e81208aa8002d50c1c3c93078b48dffa7ec56846d8d0a05ad4e7ea076f1802043dc3232f6aea0512e1a34f3bfc59c20aa45510805b6b535e09ee6811ffd2347e27fb6a4212bbc3559767176f942896d0605c0323a10cdc0821fb682398d801f9901295e35bf212f54162a55010405c9cbb4f277bb831f6fef9e75e47d7cb926ffb624c4b3928117a92d0205d37696657547841f2961da4570de4d8924a1368a65cc5d580386cd0005dd2752c0c27685 else 0x43aab8ee524f2d352257bf22d2658f549dcd8f21fe04863298c63e8b54435eaafc95cf0d4a2a5550233ac6bee57af9cb29fc048b11e1752fd5554312ae2a9e688b3c2a52e023a31f5e93cb5718bdfa048ffba32939bd5642c6b8bab0a5312aba5070a40b744d3d4a206805f80494e9efb471f757427ac83a95109e82124e022473c6c3fdb18602e1f60499db482735b558422ee69c51f19bda024b93a4dc11c9d1de239d71f4049ed5db1118cf5941e3077bbb838ba8e2492525445b90cfb247fc89f204a3d1fb1436645a41972fd8d5d838cf3246b6a5aca198f5250dafe9f004a8d2c83510a75b414b5d384e75485872444825445e11fed6794175ee04a3ced81d8e325a40ff92213afab191fa41d9a4dc1e4fc27c11ab25ec049ec62c2d5d6e5940b3c98ee2e984fb8a3f6aa5445ccfa121c43ce9ea04a3d06e0d6e715a40680da0263a9450a23cfca5ac94fdb21658d8e1e804a8e2acb0c81f5b401c543aefd20f506a3a8da614cbe6ffe7b79f89e604adf68752ab205c3fd0a79178da3e709a381e25ac9b5b91ceb2fc8de404a8da914d47a35b3f8505267a2bb111d235ae2614c6c7c3c315f285e204adfd165dd3e25c3f397231f29f3339ba333f25aca316cd5fbad365e004a8d09aec829f5b3eede703ea5181e7c230d12614c2e48423afc2e5de04ae02201b6f0c5c3ea26109177a5e472a2e61a5aca5b0681b01bf85dc04a8cd39a1c4eb5b3e56e2e170c4592e9a2bf32614befaee13209255da04ae073a5379035c3e0b6c94a5074d80a22983a67cd458068ec2afe1d804b3465f4732445d3dc008ba0e773d8d1a2714a6e4e07c0473e6f031d604b891ab31efe85e3d74aa2c8509f16b3a24a6a74ce9f97bc7a947a5d404bde07a5356da5f3d295643ab374ed1e2223726e4e5ce5c413bc7e5d204b88a96b64bd45e3cde07b27d47f2be6a1fc8274ce74da5d606182dd004bde40bab1de15f3c92c12b87ac8bd40a1d59a7b4e4c7d340d5d3e5ce04c342e39edd85603c4785697e5818b3ca1aeaa74cecb01bf98010b1cc04bddccc0b028e5f3bfc4f0f5fc3e3ed6a187c27b4e213dde0b6ba69ca04c3468aca4929603bb11b6a95de4e84e2160da74cee0ac650cfd311c804bddaf69a18b85f3b65efeb4eb399f68a139da7b4de011c834660d1c604c34c1298fdbf603b1ac9defe3031c73a112ea81ccb3df76216bf05c404c8c0e4c06bf6613acfb7027cf8270a920ebfa7b4e7990428f52d9dc204c33eeccc4c35603a84a9a9d9ee2908da0c50281cc87c084b107509c004c8c4b213f092613a39a49e2bb9b7f81a09e227b4ebbf7e93bbb995be04c3392eed25886039eea7e8182286bdfa0773274d132dc22b06e971bc04bda7e1ea57515f39a3bec6747fe0127a0504a6e544663dbc97609dba04b808e3c821b35e3958e3beb25d3302e20295a74d0c20d16b0a2ef5b804bdb1d316e7ee5f390e19c3dcc63631da002627b4cb54eed3a4de09b604c366df6aff906038c352a40fc26000c9fdb6a81c891b87f2ac3d21b404c91df5a19ae761387899dacbe1705131fb4827b4d2803365183241b204c35c97fea27b60382de3f2bb70a61a19f8da274d1d55788f96e3a1b004bd9927a156d15f37e34539e468dddd39f66ba7b4c6e896b0974899ae04c36d64329c27603798a96bb3b40bfea9f3fca74d1ecacbb912263dac04bd970735dee55f374e1c42cb364db9a1f18e26e57dffa4dd16d0a5aa04b7b5f0ae53905e3703920af86164cb61ef20274d1d5240e4a78e49a804bd99310e00675f36b910ace9a644f091ecb1a7b4b837fadf53c239a604c382f88e503c60366e953ad2f438c3e9ea42a74d20483ce93178d1a404bd94cee797b45f362422b2f07ce19931e7d3a7b4b3c2e0c1f954b9a204c3899804ee776035d9b326009f23d189e565281c45c00b4df47f15a004c980999493e061358f4c9097b50b01b9e2f72883d34172601d2d819e04cf7e4e7555d6623544eefcce08e6edb9e08828eb5c4209d34b7e0d9c04d582c5c5e3a06334fa976fc02b357311de19a952e23f435f4081e99a04db8bc73608f86434b0521252b3b33d29dbaaa8eb6559da066333e19804d574fdf0d80b6334661f0e3bf4610bb1d93c2952d91298032893259604db99ce8ad2b864341bef1d24a50836c1d6cda9ba4b41d647f144259404e1c0fbfe37746533d1e46d56fd8ba619d45f2a21aad06fb8cbd3019204e80513fae348663387e00416cf4c38b1d1f12a89073bc26d07d0399004ee4e183a3b2767333de50def86259789cf82aa21af89fc2b584c918e04e7fda304bb766632f3ed40a27ce08fb9cd13a9ba596ca3099995958c04e1aaaee698236532a9fbc8cac8ecb269caa52a21ac5f4180afcac58a04e802a6c5e28d663260170afcf972e959c836aa88f8f4db0588f5d58804ee64be294c4067321642526968ec1811c5c8aa21b461dea0295a1d8604e7f5d1963c996631cc77460f58e2b211c359aa88f41ebe454a53a98404ee6c8a2846f4673182af75b8ddc49911c0eb2a21b5ffe06a9f14158204e7f3340c68a4663138ee215881e71381be7caa88f0e0c335aa1d658004ee71cb9a8d5467)) else (if k < 46 then (if k < 45 then 0x56e82051f72a485cbaf3ef99cfef2d240d379bd67e04267a58225b7a3e569a5d4c59b466c24af1711a392ae6a56544b0167c042a69eca2d3863f564c9e3748eb80838aeef19aa264a7e066d416867a042e5b71cdd98c4055fee11b38f643aabaec731b0b9d6c9afe8ec9f67804324df005f19a4155b127f2a0d5c08efae9f41aa266a19c5131090276042e597e42591c4055637cad9e6315e26ae7759a3936c8687abf7fa674042a5e28ca818d3f5515d564ef68a69602e4f71aa264a37295136ce272042e5b7a978bcb4054c8301b2909aa0942e2779b0b917f0861adfa5270043259cb4d7f0941547a90d11af6033acae0091b74bb5ac2089da8166e04365b1bbbe34242542cfd940d2b8dff72dd999bdddf2ffb8af48c526c043a627932c08f4353df746fc57ae0e3dadb2a1c46fdf8d2006760ae6a043e6eef8f14c3445391ed51fa94a8591ad8bb1bdde03339f02ee83a68043a6172ab6f204353446a42b3b4c7c4dad64c1c46fbf18ffd3b78e666043e70fe2d7cfe4452f6ed4d10e4e6f362d3dc9cb014a3140248283264044283a38a8b034552a97675bc7c3bdde2d16e1c46ff00b730d66a5e62043e6ddf9264d844525c0be920997b13a2cf001bddef83b6a259d22a60043a51cff7d99a43520ea36ad01dd47ceacc911b74e10ddbc76a53ba5e043634b1ded0654251c14b71fb9f8e2af2ca221bdde740f8a3a9c3425c043a5a57a3afa0435173f58c3eda7ac97ac7b29c46ec6a89a34fba8e5a043e8110db6b85445126a5e3058ee742eac5439cafee75d8e635c462580442ab07c7f34e4550d95a64d8f9ca6cc2c2d49c46ee800ffe8b263a56043e7ee4e6ffbe44508c17434f5c83b06ac0641cafea47876a4acafe540442af6683a99d45503ed8536091f49c9abdf59c46f098dd67e70e0252043e7cb2188bda444ff19fb1fc2a4a3a6abb871bddfa117896f5a9d650043a46ad20d1fe434fa473bcaab64a010ab9181c46ea42d3ee120d124e043e8362fea00b444f5749e5fc0e33c852b6a81cafd964dddf3970024c0442c13869df85454f0a266e9688f00c1ab43a1c46ed72787f7b5ed24a043e8000c0b25d444ebd0fc511b40a653ab1ca9cafd2fded870a78d2480442c80d321687454e6fff8a34d336eec2af5b9d18b5520e94907a9a460447138c4803f9464e22f39bfe95e3f1f2acec1d81957fdc50563f9244044b615ae30eda474dd5ee251a8482ce22aa7d9d18b88db7aa897a964204471010533234464d88ead726590fc13aa80e1cafdcb00af7b3c10e400442bd9b3077a5454d3bebdcd29faf4a12a59e1d18b663e7718043363e044712675de0b2464ceef36455f1d04282a32e9d818cd6d8658c0d8e3c044b6abadf6594474ca20e915d20b832c2a0bf1dea5977076b345bfe3a044fcdc731952f484c552bf03781a1674a9e501e5324fe4cd7dc08463804543207c39a92494c084db4877a1ddc5a9be11ebbee52d778ba144a36045898b2d2070d4a4bbb761592d3809e1a99721f24b459046924f9f634045d03029b1ccd4b4b6ea0ac141a5b8c4297029f8d79447662d3c9723204616e8aa4a4ab4c4b21d1e6a248226cb294939ff63adde1e90c9fc6300465ddbf7dff864d4ad50791a06312aad29225205efa3f1578b0c73e2e046a4f6af39bc74e4a883f75c346c6c05a8fb620c7b883b6a3f303062c046ec252be5c814f4a3b7bce0b17ed7e6a8d46a130748e45587bea8e2a047337b5444aa35049eeba6153be7175a28ad821992f7b53a256357a280477ae563168c95149a211a7096db099028869a13080e77bdcd9941626047329d87a6e625049556b2f4fa9cc417285faa0c7d374ec5dcb353a24046ea413df2e614f4908d00e064d5527a2838c21307b3c43a92308aa2204733045d323155048bc3bc1f20b387712811d20c7d6df86eaf87d4e20046ea02fddb9684f486fa9be3c1acaacfa7eaea1307a1814804ba8e21e047331934ec3345048231e978c2e4977927c4020c7da4e09eceedb1a1c046e9c42f084f04f47d69a53cabb16505279d1213076a69d43a4b5461a0473358700f95850478a1aaaa0386a683a7762a0c7dc9b5565328e2618046e999cae43654f473da1ee53adadc60274f4205f46067c82b809f6160469f9b339d57d4e46f1327736fa49ea027285a0c7d7f8bd79863e7e14046e9efbafdcb64f46a4d0fc25a1a831127017213062ecf8c2f3617e1204734c6a35dd4350465876884f81de4d426da82198ea5d966ff499f2100477fdf68594cf51460c20c766b44245926b38a2016f74bd73dee45a0e047cb245648f225245bfd21812bf6a794268c8a269f1031a0b6711160c04816abe35e35053457393ff8cf391bf926658a20177c024885e812a0a047ca8714933e75245275d0dabc48c656a63e9a269ed6fc7bcfd74ca0804816f011d539e5344db2ae3c7e33781d2617aa2d260bb6c4ac42d22060486386c764ff954448f025279bf0b35fa5f0ba33acf3ac5f9f6999a04048b079927944d554442e0fb3140bd596a5c9ca2d264586f1db3783e020486341256e16e5443f6cbbddc47db43da5a2da33ac92dcc3740c99200048b0eeba2130655 else 0x6a8aec3be5077fe4bb93ab92645ebedcd1903846fe03e497a20897412c6a3bb40b011af98feb912c92ce550e0164efa9bafc03e7df601f03af2d69ec7d7e2749ca5a538ead13384a8b20eaa38b96fa03eb27ca81bb3f2e699d4f2a900c7f22bb8c2e92ce592aa2aee1bcb6f803e7dbfe78b7fe2d694e227d0a4e93eb9b89ae933849b8182af39f5af603eb28787928272e68fefac3c3f08c3e33873013a237cb6df713bd16f403ee76fe0f50d82f68afd659b24c65015b84b093384b5fb287e3eb96f203eb271a01650e2e6860b6e9024ae2a3bb823213a2354ebd25c1616ef003ee790de465402f6811ad2a540808b1bb7fb3140c1464c6e44aa17aee03f1d40f0852a43067c2a875bd7afdb62b7d349475f0f5c4c7ec664aec03f5312df33bd2316773a71efb153aec737ab5940c1613b0f7eece5aea03f1d2a45cb54a306724aad7a06a98c42b78369475ee6e10ea5c298ae803f5335032db793166d5b040c953982e9b75b714dfc5f02f12f8bb62e603f894b2b817cf326686babda21362729373389475f0f7e8d5c1aa4ae403f5312a5549cf316637c89ebb2840363370b8940c1db1c2c3145906e203f1cc31d9ec293065e8d8327e97ea66eb6e3913a24b44f1ddcd3e4ee003ee6680dd0a832f6599eb2cabe17ee37b6bba140c1bfe8dd61f4712de03f1cda3c865d930654b03432f1b11722b693b1475ea29fed67246c6dc03f536f3e904e83164fc20794e2bd01bd366bc14dfb5c5a1eb2f38feda03f8a27409822a3264ad3f655c1c0d909b643d1475eb04f64631c04ed803f536389eaab831645e637569a2c896ab61be140c22d64a6c731042d603f1c7c972c4f030640f8cacc6825708535f3f9475e8714e99c81e76d403f5386f36f8cf3163c0be82648084423b5cc0940c27256afbc28856d203f1c412c07dfc306371f5883b88596a4b5a4113a26871a3e290e94ad003ee4d7803484b2f6323337e496bb00af357c2140c23ad4f8e01e002ce03f1c71500415c3062d474eeb5bb41417b554313a26a2ed318ae4832cc03ee4bf4ecacc82f6285bb99871d47658b52c41338b34d892c952726ca03eace8dbdf50c2e623707822a7787bf83504513a2678fea1c914136c803ee4e3f04e0512f61e85fb3233fb2281b4dc69338b971b3e38a426ec603eac92a6faaf52e6199bb69f711e8682b4b4793a265ccfc978b6972c403ee4fcc28d8c12f614b1c6c7dcce7c72348c8140c0f826bd7280106c203f1d8c42a0fd73060fc7f33b28c429e3b46491475b855841496dc86c003f562844905293160adead82f052fc6eb43ca94df5cb9f8753c8f36be03f8f03232019132605f5843b4fc08c503414c1549003ae816ec5732bc03fc7eaa4fae4c336010cb06b745e818d33ecd15b2a110198f18f456ba04000f8328313b345fc2488371756d6dab3c4e15490597c409bf6baeb803fc79df433e8c335f73c9969d5c5be87339cf95b29f44e0b3647552b60400111f0ab060345f25500e79ee0324bb37511549084a1c5f1be062b403fc7772b86381335ed6e32a28a80ebf7b34d294df77a1411f057aaeb203f8d811a925fe325e8879e60aa8d137a332541549067a02bbc085a2b003fc791766e414335e3a1272a43e15e6c32fd595b2946a688e3a751aae04001af00b2291345debb5ec3a4d83ee6b2d5695490bf080f8d545daac03fc741e1a489c335d9d6461cd39d4549b2ad815b28eec6a1fc959caaa04001ff709b849345d4f168410feb775b3285895490dc6d9651eb742a803fc726e05daf1335d00d3b692af44a5db25d994df922967a0491c42a603f8bfcb6817a4325cb292c29c68fb3cfb235a15490cda15608a17c2a403fc7348ffda75335c64575dd08f6a8f7b20db95b284c32dea6eb58aa204002959e71b73345c161faff23f70ef8b1e5c961bfad0cfaf87cc8ea00403e124575f12355bc7ed97b620973b531bde16856e13a05c10edb29e04079b8818c04f365b79c11904e71819fb195f161bfd9d95223529f29c0403de8761932c355b2b9a37ccc3f3e5db16df96856b44e3d0e38b129a04079e28bae91d365add75369d8b2c9fcb146116eed7fc2e0a63752298040b5eab1c9be1375a8f55d82d9caa4b8b11e2975841e2189ec0e64a96040f21d312614d385a413a3dc8666329bb0f6417c1a9e5fdd700be3a940412e6c0d446983959f329fa31de58cdc30ce4982b0c3e7bb8223346920416b10a0e81603a59a51f680f4b498b1b0a6597c1acbeb7d17e5ede900412e40d5e117e3959571c7384e8558cd307e69758510dc002e82ca68e040f1370b7f1193859091f39f264f4a5bb056816eef83a44241b86068c040b40178cb5b33758bb25d4a380c25dcb02e917584f239e3350f10a8a040f1545eab3a338586d39e4c2bfcb65eb006997c19f524130e8b40a880412f0ec6620bc39581f5f644115c40d6afdeb182ae6c934a308a752860416d5048906753a57d188c8ca1a07d51afb6c98942c4da2be030a8284041abb02117c053b5783b8087392856a62f8ed98fd6ee4809ee086ea82041ea3db2bd4043c5735e93cc6c5a9c5daf66e9966b08109a26aa03a8004228da91009a43d) else (if k < 47 then 0x7e83ef1fc879d9c5043376886ea792cff1e900f37e039b0ee87804c3147e3379fcfc53c4532c30f6880412cab741c214f37c03983f90e39614137de307aa06348b6d7c2e78086ea62ae4ee7aced37a039b0fe57a850e147d929af9b4e84b0adc2bf888d936b9c031b7473378039de2362ddd38157d42355a4b4e0021cc297a086ea9b358c7759f9776039b0d66637b58147cf1d12569ad4eefd426fb88d936047c34ea7f9b74039de2b6871317157ca16fc658be80d1f4247c0943c0eab7496dd59b7203a0b907e5a4be167c510fd290b590eeec21fd08d936ba20a7d9b10370039de235a51e98157c00b6fafe3f1f17941f7e0943bd5c9c802ee3bb6e03a0bb8effe60d167bb05f9038f1a4444c1cff08d93770873c5547036c039de1b3af1a07157b600f4946a48bda5c1a7f8943b9cab2fffdc30b6a03a0be1b87233d167b0fc34e172ed52104180089ae39fefd57f566c36803a39c0d14c00a177abf78c201649f699c15818943ba823fd5be57fb6603a0bd97ec7bd0167a6f3114e49473617c130189ae388f80daf0a31f6403a39d14d7d85e177a1ef37c541bd9ec4410820a18b1927bb459a4cb6203a68032c94bea1879ceba399d107ada640e028a83286a89d72574cb6003a964e1b1e9b119797e83dc1afe4801fc0b838aed9dcffd7d5b280b5e03ac4a9cdc01141a792e51d8604fcea40c09040b5811088d71b41e135c03af31ebd56a1e1b78de2430cc0625dce406850aed9ffe10afc3876b5a03ac49075411511a788df7fdcbdf09187404058a832fadddff18f21f5803a95f9b43019c19783dd02a1f7ba7dbac01860a18c18d55304c20a75603a674975a1f5f1877edab41ff5f50020bff0609ae54e292850400c35403a3888293bbad17779d87d00bd278e323fc868943e8f2e6217c3e3b5203a09be513c8d616774d6bb0fb33ccb9abfa0708d980acab3509f66b50039dac9903b0711576fd53fa132e9bada3f7880943e6bed1d4bec37b4e03a09d8361a4901676ad46950488eb77abf50889ae47a80bc4b325874c03a3923b6f38be17765d3da044f934317bf2898a18a6591e29ab0fab4a03a68897ccaca818760d37a26e5215779bf00a0a83038ebc1a56b3ab4803a9800d6326741975bd3795b731a33683ed8a0aed5dcbca47ac1b4b4603ac79b7df345b1a756d43788cf9bd484beb0b0a830986828e9cf11b4403a97b99b02fed19751d50da95b0b4528be88b8a18b600d44cfc43274203a67cec1acedd1874cd613bdba21af673e60b8a830806e3f16538474003a97cb91e31a419747d761e19672d2713e38b8aed57cc77abf8670b3e03ac7e36db92981a742d8c813a3349d3c3e10c8b57a6d199e30657bf3c03af8045436b961b73dda768b6d29a3b53de8d8bc1f3948e307a6b033a03b28406f1c3d61c738dc6d71da05528a3dc0f0b57a9150efa3bae973803af7e900fc1141b733dedd6c0bd9261d3d9908bc1efcbf008b959073603b286e3ee10911c72ee19642d367f6783d7120c2c343bec695f1d373403b590f23347921d729e4b080694ab0143d4938c9675a0b25765975f3203b89d5169b57b1e724e7fb8d3fc595d33d2148d00b57efe40aab0733003bbaada6c27521f71feb8ff3eed508aebcf948d6af3127b654b60ab2e03beba23cbbbda2071aefb78ce22c8c94bcd158dd52c0c6667ab88872c03c1ccf3f3e19a21715f4730222f0cd9abca970e3f60676efea5c75f2a03c4e3530f075122710f9472cbee88988bc8188ea993fcccbc042ef72803c7fa4aca92712370bfe4cd064ecd41b3c5998f13c6066228fe216f2603cb12747803ca24707036b37bd7c31eb3c31a8f7df749da019f79fb2403ce2b37773a8125702091e9a37a1a2c33c09b0fe823e578cd903a4b2203d147974510f9266fd0f1cbb7baf3e05bbe1c90524e2b214a3fa73f2003d465c8a532e2276f81565c748e7df52bbb9d0fe8263ccd16e87e931e03d145c3912aa2266f31be0dd2e0c98033b91d90524c9ad08adf001f1c03d46701a36ea3276ee230bb1156017c73b69e8fe82bbabd285ecb2b1a03d141748458ac266e92ab4a114d7f518bb420105248a9efc9bc27a71803d46a1cd2a037276e43276d8d5afdf71bb1a190bc64cee460191be71603d79364e6e0ad286df3ab7c2789d28273af2290524c9f7eda672e7f1403d466fa3e0fec276da43ddf6ffaca2453aca310bc5da48d3f07a49f1203d79919539244286d54d50f574aa70b13aa2390524f05ce49d9e4eb1003d4650edda01b276d056dd96ce644526ba7a490bc5cd7761927884b0e03d799bda1a792286cb609d8d5e0e4e103a5259126690e7438f3880b0c03dacfb5c7aec6296c66ac46c455e30efba2a69190720e2f9b90b81b0a03de0843cd65122a6c17538afde3b17faba02711266b7999c55bbd5f0803dacdc2a2c167296bc802e58f7306f2b39da811906e03039acd4ae70603de0b88f9d71e2a6b78b3df2e39cdb7039b2911266c4920611479fb0403dacd1a67ca38296b296cf9007ca9ef0398aa119069f2e9dcc2a5070203de0ed623f51e2a6ada27b3db107b731b962a11fa66cc2f2ff62a0f0003e1513bb7269c2b else 0x88ee4c6a758325ea7485e1822d8464c00545d5abc003728f8eb3f15e05889d3543d1b1706344836182986a2ec48b3ce057be0375282f96231f06884c249d6389d0466c80e283034cb8ae3c2935cfbc0377c2ed6821c30787fb15446f702272e47e63036e2e9bdae61c66a3ba037a5e17d3d1420887aa105ef5a77e72ec7be4030351f26b64ae3393b80377bf839a79de0787590f68518993bf647965036e2ca47010bfd463b6037a5f61d02ceb08870812627304baef8c76e583d9055e11f048835fb4037d008b479fd40986b716ad44e70fe95c74670443dd6f5b9c3a4d7fb2037fa22372f5170a86661eeb749a30953471e784aeb386f65fc63ea3b00382450894d3e90b86152b1ef687098cec6f678443df6a04b916876bae037fa0d5329c570a85c439f71b90a940e46ce803d90c9f64a0ca2e53ac037cfbc242a7bf0985734a21e6104daa1c6a688443dec0b1fe1440c7aa037fa14530f23e0a852260ed35d02a9de467e904aead91bcbb420df3a8038248fa4474800b84d18108e93e4ca3c46569851977ba95a14d5213a60384f3c87f323a0c8480a3cfdcd376cf4c62e984aeaee75ccec634c3a4038248165286580b842fc7ecc609e4ebbc60698443e6bf1ecce10fe7a2037f9bf1f3c75f0a83def2bad5ebf86bf45dea84aeab8ec978f396d7a003824a538afb850b838e22e775de3e151c5b6b05196daf2c1ced09539e0384fa826b2ceb0c833d55c4b86a62666458eb84aeace71ac5e2fee39c0382496bfdad0d0b82ec90b95459b16b94566c851969a37f6b57c3579a0384fd3cbdb7300c829bcfbcb0aa561ba453ed0584245883e021b25f980387b26cbad6ae0d824b142c4308a08d24516e85196c599a722ab80b960384fb664002370c81fa5b5351ebb7d49c4eef058422fcc59dbb5b5f940387b358e983a80d81a9a3d677b6c766cc4c6f85eed8f1e5554fd95792038a6bc1e697900e8158f06f45c17c8d8449f086598cdc30ed118d0790038d258ed0490d0f810849559ed899e56c477106c43a9fb6fe9f28238e038fe39013dda31080b7a919ecbf9d1e2c44f1072ee4f442a839d2d78c0392a3ecf01bad1180671285501b8bc57c427106c43f7341b914f36b8a038fe03c32eb1e1080168017500f15a2a43ff106599c058f15bdaeeb88038d1b1be665820f7fc5f06eeb3042167c3d7286c43e10742243bc0786038fe132118aaf107f7566549ff390e8ac3af3072edd544c5db899ff840392a935fad030117f24df02d48238b864387487997b33e4b380f92b8203957231c4fb8e127ed465aa20d8a4697435f588041216f1256767af800398400f223b5d13)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 0xe03b834495102a2608c1bc4ec5126bae8489ecc7e0df4effb4883e2aa0dc2ec512bb924fdb089ce448990fe797f3d99607c0de1092b679c87a90d82489fffed8d8160877f44ec3d0dc202259d147a0df554f671d6b9aa0d41c39b06ce48b0e08531c54ed9c6f12ee44ad4780e09ef28807c59ab0d01534af4ed35a4b882e4c4ec476835a13e91ac760df51f5dd4f3b1aa0cc12262f68e9c06a880964489d4bd83d4d58f90740ddfa80b92b57aa90c80fc3ddaf4a7c1787e4944ec4206c43eebf7a4720df53c515e4739aa0c410cc4963f4a3f107bfb454e93fa1936b6fe5c700e0b660bef8cbeab0c013ecfbe4453e46879ad45b0d52b37d14e71346e0e21ed65152080ac0bc192ee170cfb72c0775fc6130552be0a16ef886c0e38d581000287ad0b821561d2d94f26d07511c6751e4f92c1095b046a0e5043cb22f91aae0b42bb491709cb48f872c3c6d72592a345e78f74680e681ad18fedd6af0b038543c28aa3c4307075c675305946693799fc660e4fd755dfec52ae0ac48cd1c073571d706e2846d706c8fa11fa32dc640e68d868ebbdd5af0a85c700c96b5d15a06bdac738c3e82833137c44620e8279b2e8566ab00a4742492058c29988698c479a607aaf597cffd8600e9ceee610f456b10a090e854da8711fd8673e47fbd4934b4ec202345e0eb8753040e84cb209cb0476e81a784cc864efc85d33d130b2dab1445c0ed48c73849c5eb3098d335ffe509e6ea862a148be76935834e3e5dc5a0ef16e8d77bfafb4094f7f5fd126e7f8486054491faaca2166db6688580f0eba6cf793beb50911da130d4ef383185e06c980d7a735eff1e6a0560f2c3c53d6f524b608d461855f9e0a8f905bb9491fc129ac7a6139c8540f0e1390bf4723b508970759dec14f1c50596bc980c8761f85db38e8520f2cafb966ad22b6085a1b38558aa11cc8572f49e198bd96be4e7da4500f4cfc6f9760cdb7081d4fa56869081b7054f2ca4258bdbfec3743484e0f6dcda54dcbb7b807e0b5e637771c5fc052b44aa2ffd40b024966284c0f8f6dc2b9e576b907a42d08d8d1fb38585076cb039e796cf1f63edc4a0fb155209fac84ba0767c65b7d0f16c2004e39cb642c06cd7084bf04480fd3ce989c7121bb072bdc0a9b279773b04bfccbc47b65f10160ab28460ff87094e3fd82bc06f0296cdc1760362849bdcc24aeeb8326988ef844101e151f1c2909bd06b49ccd508c2414284780cc84cf71fb8952e4f44210446e19914cd7be067923716159ac83104541cce4e656a5bfaaf28c40106b23daf75e14bf063e0d384a4c47f2304304cd44cba9e3e3797ff83e1093c51aed35c5c006030b69ca5e6956e840c7cda4a6c7d6778512983c10bcce901b3760c105c8481b26282e8f383e8ace0462a5db2fbebb6c3a10e71d8f9c4a62c2058daf8cf25eba88c03c4dcda4bc280eade8851c3810bbea1749f045c105536f45d1e9f29e483a10ce043682518568bf543610e904b1fb2ed1c20519a2fa4e6e7180a037d34e6376dec5e0459328341118c0149d65a3c304e06b219287921b383596cec26d01d670d18ad432114c12129c31b8c404a781bfc069725ab83359cf213be9721cfdb010301181652f25abfec5046eb3344e54374188311c4f7ffd65ddc4b781a82e11b76c5c19a465c604361b69bfa70161b82edf4fdea381d7b86eb68c2c11eeea4ced348cc703fdf5b9e7fd7cbaa02ca1d03d1090762a4d4f182a1229963081f250c803c629fe4e91887ed02a64d09b50a4f57d63b1fc281266e47f88e42fc9038ebc5912409a0e58283850f961ae4642f72eb02612a714a3a3f87fca0357f5cef24fe02da0260b51571f2a08d87063882412ecb9c630e4a3cb0321bf85a6050b83b023ddd1b49485619af6fd00221337740252c107cc02ebfc82dd233c663021b0d211d03d78a8fad03c20138681e7c415f3cd02b68a1eed0d6022a81f84526ee3a623510536781e13d8bc5d53aa07ce0281c32a99a8f97a301d57d2cba156ffa054cf2c1c143224ca4aeed5cf024d57a1585c35a6381b2ad328315252e3d2fda41a148fa20d1f799bd002197d5c3c36424a3018fdd38478ab9393e8f0241814f3fe926a5aa3d101e6e8bf2693bf12b816d0d3e01d30d10246d05c161569a73f3a1875d201b48fd2f19e743fc014a4d43ba3dd9e1a087e4c1415e2cabc9fd544d30182b3c53cf59e1f001287d496ec1b2b0b8fd2a81216638bde526116d40151a2923eb5731cd0106c54f1ceeb5cc8c197b01016f1b4f6334819d50121c378429e413d280e50554c18af0d7176cb780e1796c8f39ef824d600f2ec484ff18e80700c3455a5de7db964ec6dc80c185291342bce55d700c4da0d38141f4b580a1755ff41d1f7f0c04c500a19214e2ce72997d8009818152de487e0c807fbd657fd04afa5a84588081a14ef0213e41fd9006ede243c5b92d6b805f0d6aef433db073f0dfc061b8fc122a1f2ecda00466af33c2782210803e5d70588030dbe63ac40041d312e6239979ddb0020e311d624d8174001ead75aa62a735cd4f410021f8a6dcbe9bd31dc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1eff0247fa02bd6649229cb6d683a60f259bc998fe0bf2b9533213ee861eb896196d863cd339203eb73c13f40800f85924fc0bfc9313b49925871e722ed9460d9baf091de137a1a1cace5a65313cfa0c0672e8815626881e2be06f17e86fcb191b83b73c205f04aab30c30f80bfc743c543425871de5a61b6563831941192536d6a8fe78cb208030f60bf25c57c5298a861d9f8a4940d0ebf29916c7373c111e3db1885988f40bfc9b032167cf871d59883d2093318b91146937a16c5b006d81d310f20c06fae54dbd90881d138b62a0ac6bc7f9120b3806c4fef2fe00fae0f00c116185f2dac7891ccd98f58a27c8f5510fad386c186c30dd6eaa38ee0c1bd5bdf9b70c8a1c87b6463a293be9790d4eb8d163fa8b79d1762cec0c265e9c30c6668b1c41e373e7643c72190af03936a79a67796d77e4ea0c30fc72cd73c08c1bfc15f2438dbafc39089238d166a2e2f11089e0e80c26578c1fbc848b1bb65877fdc7405a110633b86c2daf0d70b705b8e60c1b9d3c6b80578a1b70a5bf3f86c5963103d53806fa1bfbb35d70b4e40c10d476989382891b2b03441b013a1cf90177386c259040933f7354e20c1bb33749373e8a1ae57127cbfacd84d0ff1938d148d51ab392056ce00c26a84d286de78b1a9ff513e40b5d8068fcbab86c3094741ebdd024de0c1b94e01620ce8a1a5a89ae780da49010fa5cb8d1407ddcbab68e54dc0c26bf7db9be3a8b1a152f1a99fcace6a0f7feb93647fe7e604ea910da0c3201add697d68c19cff0de2d092b5490f5a1399b415367772bb818d80c3d6c07a5465f8d198ac3d3b45862baf0f342ba00320f566cac4af0d60c48ef052c21e88e1945bf7a8272ce3678f0e4ba650e72a1fc92d330d40c54ad26a84d658f1900d8b30690da1d40ee873ac9dc0d128aa925ccd20c6096ffd877d79018bc09e2ffb4074c48ec293b2e9dabc8962ed44cd00c6ca4bf871b0a9118776bdd948d41f3b0e9cabb9346e530c6adc6a0ce0c78fce4f24c77921832d4069eddbcb840e76cbb2ea0c30351cef5d4cc0c6c9b320aa06e9117ee489afae53b5bc0e50ebb9340af87eb2bea18ca0c79102c8afddc9217a9d64068723d4e00e2b0bbf7d41383c1c736fcc80c85ac6c94730d9317658a15271764a8d0e0523c5c545fd70c4fcf9cc60c92856def56329417214acd43319bb748ddf3bbf7da85327c4f23c4c40c8597a939ba4b9316dd1f01ae24b2bb20db95bc5c4aa1af9fdfe7dcc20c92a512005e5e94169906e252c0e85f70d9373cc0b0e80feee15bbcc00c9fd2bb35a5fa951654f55c8423719918d6d93d2513e1a9dab904ecbe0cad0b48184349961610f7c44649ee6780d47a3d896ce47b6496e3c4bc0cba64ed0adc4b9715cd0790dd79637188d21cbdedbf34e269f8a4c0ba0cc7d4feadf3729815891e18515b366ec0cfbe3e520e27db162b6c2cb80cd5506301290299154548f296a3892420cd60beb652f16b0f1e577cb60ce2ee33071e0e9a15019620a0d03b7138cb02bf1a86911895e176f4b40cf0c6ee63c54c9b14bdea3e0950e8df60c8a43eb656691a391bfaf4b20ce2e22cf710779a147a61639998395a48c6463f1a750d04b2900384b00cf1044b545db49b1436df9d59e5670ed8c3e83f7e9026d729156f40ae0cff32f0c073339c13f3975e9d870f0030c189bfe28e7ce7f55dbc9cac0d0dc904ebfb189d13b06c81bcbffb1c88bf2c3f7e9ed7c4f4b797b4aa0cfefcfb7145069c136d507ea5a5786fc0bccdbfe28710031f153420a80d0de4965eb26c9d132a4af66f0756dea0ba6fc046640ad10b4242b4a60d1cf64e33d80a9e12e7732504e92d64f0b81240aa2a2a38b773458ca40d2c5f19e51c9a9f12a4ba6129112ce6c8b5b4c0467391982e56d364a20d1cba095560129e12621151bdfde62028b35740aa22500055167cb4a00d2c7dee7bbdcd9f121f70282a37c57638b0f94046778483d4e9f4a89e0d1caa714bd48e9e11dce6df514d984fc0aeaac0aa165fa2e71ccd6c9c0d2cad71dbef949f119a86037260f1c868ac5dc10da10444fa8c56949a0d3d022953acbaa0115856be2e37008778aa10417112dd99aca13c8c980d4dbd5767269ea111162fdae3e046d2e0a7c2410da53541e4282f2c960d3cf0980af2e8a010d419d61579aa60b0a574c0aa3ffc2813bdc300940d2c0046866a9b9f10920c4deeb100edd8a326410da0f6ee152ec1f4920d3d0299d7cebca010500fda49f56fe168a0d84170f9677310138db0900d4e2964945725a1100e5054252e15ea109e89c1d433613810dccee48e0d5fd4c5d49968a20fcca28d01ecb2c7b09c3c4237647b7c4eaaa5948c0d71a784bbe22aa30f8b18bbb638a8b33099ee429a839ad4c5cbf5588a0d83cb167bb049a40f49a122abe62234e897a042fd999e0c8c2b7a00880d961826ff3a30a50f08452cc096d7c8409551c360a1cfb4d0ecf5dc860da8a4de7700cda60ec6f282958b746fa8930443c3a55b7cf3bae7a8840dbb47306cf54da70e85bbfd2c92a627c090b744269ad4e40d3e5118820dce2b83f696b2a80e44b5402d370b86088e6a4489786a165827e770800de18201cf75b0a9) else (if k < 51 then 0x3111a4a1800b5d1969bc972b9ee3d6654cc642617e0b19e94ec0c7986a30c7d92dbd0e97e5a1ba28ac0623c6f9684522cd7c0b205fb3c79eed6b307e177175dc9c8561b7baac6d5edbcf9e5f19717a0b26ddf6fea2b56c30345c3615e6560939b54c2cd496b032369e9e0d780b2d6183adcc296d2feab7e7dcf0335c71b2de2d3bc30e014ecc3af5760b33f7d611feb36e2fa11a32ae1e5eb621b0702cd499fcb748c5b4b9740b2d5c12aea2c76d2f577fcc0fde1bfc69ae022d3bc166b906035819720b33fa91f1fd9d6e2f0dec06af66584b99ab93acd49d4d562d054c9d700b2d56941fcce66d2ec45b93fe6c56a299a9252c6d7add4b12e845096e0b26afd3991c2c6c2e7af00b175698d2b1a6b5acd48ad8713ae3738d6c0b2d758c1e3a9f6d2e3187e5c42cae7051a4472d3b9921cd6cf4eb456a0b343e23b035456e2de8268bea7a7e2681a1d92da2a4056ce32956b1680b3b0c80aff8046f2d9ec899f8c7a320619f6a2e09ad351859b3204d660b41ddc416e567702d557bc571469d74c19cfbae70add60eb7523ca5640b48bdace333b6712d0c43ab67c08e29899a8caed7a419c6177628cd620b4faf7cdf4bb2722cc30f0b07591329b1981eaf3e98a0a8e84fef3d600b56a451cd715c732c79e16283e3d55c6995b02ed7a795b49094d5855e0b4fa96b13fad6722c30be393a7eef7b519341af3e93610be0240c995c0b56ad80746bf8732be7a59d034f387a3990d32fa579e5da151bd3ad5a0b5dbadcc44f52742b9e90884170f671918e64300c5ea6eda1591e8d580b64cb562f7634752b5590c1302003bfc18bf5307338c128e6eebe01560b6beeb8963daf762b0c9bb6632e3a7701898630da0d7d41fcefa8ed540b731bb5a4c9e5772ac3c737e599b02ec18717b073490750958e51b9520b6bd14b130827762a7afdb088433e2d5984a830da0801b1dde398fd500b7325babd5d4e772a323b80f844ea9b79823a30734cb337419d9cf94e0b6bca8da78dfc7629e97cffd787aec7817fcb30da062a7a3d57cd814c0b73291e1b29777729a0c5e0ae426aed517d5cb140bbf0c17d1601214a0b7a8e7eb001af7829583b9eaadb17ed817aeeb1a75b4875cddbc78d480b821dce730e3c79290fbcbbb025e3770978803140c1a045d625593d460b7a83b82da0fd7828c74947ff00ab6941761231a75590d105dda6a5440b8228b3d92e7179287ed9a7b5bc24518973a3b140c389f9c67de7b5420b7a800f6ca477782836758caaaba578397135b0da3745c1a12247f9400b72cc5b9a03077727ee1d078cef0757f16ec73140bdbf031c8d9ea53e0b7a8b3ef2e0067827a5cc4514e4f5b7216c5931a74056f1beb2b5913c0b8251a96e3e5479275d7f66c43574564169ea3140bfb116c9d5d20d3a0b7a8775e23d3c7827154a09736229c4b9677c31a7349671d0976155380b8268ae1e91937926cd2086bad05f5751650db20da38e80b698de91360b8a559c0225f67a2684fef4dfc07c9361629fb2740e8e20dba6870d340b924a6bbe05c47b263ce15e6a187e05616031b2da77900e4cc21491320b9a43324a16d57c25f4e3eb461ad3f0895dd2b340d08052e8b36509300ba25c3fcbe05d7d25acea85af83e026495b73b2da7996d5001d4cd52e0b9a3f1701484b7c256511d7462a89f8d959153340c024bc49e4a9952c0ba27db26d86427d251d3d493ac8f73a0156b733a704a27497ca4f052a0baac08f9bb4057e24d57102537c31f9615459b40d44fc9adb493555280bb30bfd8b701c7f248db13648024ec8e151fb34737f19533557139d260bbb64661f4e99802446022c8f52331af94f9c34d9b0d4e22a81309d240bc3ce5c9745668123fe5b913ceaf150194d3d353fde593dfb3e5c19220bcc4135d022638223b6b93075092f44814adf35a609c054893ba7e9200bd4b88776e8e183236f2c162a84939d894881b53fe8fc7ca9d1a1591e0bcc2a93f64a9f822327b02a2cbc575a31462334d9d0cfcb28974c991c0bc38a2d858a258122e041394afc5e95e943c5353fe27eeea5aff4c11a0bcc389eb81a23822298dafb93b9359aa9416735a5efd47ce460b865180bd4f085ed20a58322518f10b19d6afd193f09353fefa859395f3689160bcc1bbf5d001582220a506ffd2196d4913cab34d9f6214c5e58ef31140bc33840f16f0e8121c323aa2374f995693a4d353fe6baebd1c3d4c9120bcc2fac27d40082217c0462c5a7bbb67137ef34d9fce08a4e08b239100bc3291456ee69812134ee271af084ae713590353fe2351246c07c450e0bcc39e68cf8af8220eddc75229040e4a1333135a5c544c113fea7390c0bd54fdeabeb858320a6d3de4f0fa61bb930d1b53fe6c2a4b6950fb10a0bcc2f891cc96882205feb7917801fe8112e73b5a5b52bf31b746f89080bd574e2e359c283201936b68cf4411c392c15b5400093fb3868d689060bcbf2efbcfc64821fd2950ea608b03da929b6b5a5ab9ea14b4d8bdd040bd58bb25f27ce831f8c01d8e62cf1a6292758b60b4f7033d6491da1020bdf35d8f46dd6841f457d2f92be0698e924fab670ebfb902adaea45000be8f1a2f6c95185 else 0x43cd6a6fddd52f7ad2584521e304ba5a9c759e15fe0a935bff126a7952438168673be348bd1255d6217aa97f5706660c21fc0a8e756fff2d5a5143357031be0b48a0da536821e2ffd0c88f8260c1fa0a9362077e12365242e97f628e7664604250f9217aad327e27f40d61f80a8e70dfe601ff51429d93860de14f83d24e8a21e2fd57710f9ac225f60a936516ef1568524251aa240b0fd167fa4c1ba17aae6fbd09bf8125f40a8e6f56c13437514205dc3897085f26da49ad21e2ef9c29aa94e83df20a93763b346e345241ba1861427e606a32473ea24b2bbe868cb08d19f00a988378e92aef53416e5998c4a6daa76244cfa2b3655978158fb50dee0a9d93e945e7f9544122a26c8ce88894a24261231b9b264691d504f5ec0aa2a92d3d3fc25540d6edcb5e957abe623ff2a2b3669efccb31e6c1ea0a9d924b5baa8454408b40d029def32a3a3d82a31b975349c391f769e80aa2ae0d2dcf5b55403f98f25935ef613a3b1422b3692daed1f3dfd5e60a9d8f063282d7543ff3f3a475091bea9a38a5231b960b538579e1b1e40aa2afb154d271553fa862f3b5879b82ea36372383b89a65e3565c0de20aa7dda3f00114563f5cd4da5ab9c5999a33c8a3ebd9ddc5e75d973de00aad0d4451e408573f114e8c3b2cba873a315a2453f73b884aff66f5de0ab241f495e447583ec5d010f620a0fbc22eeba4bc10afdd6e287339dc0ab77bbea77cde593e7a6698583acd33722c7da5241fa2defe2e9de5da0abcc3543c9dd95a3e2f07b5e39e23cf922a0f24bc15faf212bdb8e1d80ab774bd719534593de3ae23c934731162279fa4540efb3240c926b5d60ab2229f0e9bab583d98573b2f537dd3d2253124bc14a631ce600c05d40ab7768300df64593d4d05a8405523cd6a22c2252417a65beaa955c5d20abccdf59e3daf5a3d01b6c17ce04b19422052a58c1950704231f669d00ac2273159cbc75b3cb677f699b1e6e5ba1de3a5f412ec94768056b9ce0ac78b3d0f15355c3c6b4145e10682968a1b74265c087ba3694ec4e1cc0accf4c13693265d3c201ae2453cee4562190625f41b1322e7686939ca0ac7802a97a49a5c3bd4f9f51d1ae404321698265c05c0699589d055c80accf87c2124045d3b89e140a7503e44da142926c3ec515717f8f68dc60ad2766fa4cc675e3b3edbdc42d544c20211bb272bc93a3bf291fe7dc40ad801b54ff2e35f3af3dc0510b0f2eeb20f4ca793a35c87a1d72eadc20add90d5363cf0603aa8def5ea397e16d20cde272bca9e41c9008fa9c00ad7ffc62fb1625f3a5de779c37b901ee20a6f26c3f4a97bcced609dbe0ad26ad4dc3fcf5e3a12fb2f50b07916520800a72bc50567cf952b6dbc0ad8079b22cc845f39c81cf929f3341b4a0592a7938e572dcb53ef75ba0addae4ab7c7e760397d4196dadc18cd420323a72bc66f53a2aa155db80ad8059b77d4a35f39326bdf3c5700bb4200b4a7938b81d5825264e9b60addb24e4e88da6038e7aa1ce047c7c439fe44a7fb4699b6270b2701b40ae36d3afd64f961389cf6bab6cf756669fbd6279392b1eecdc5c505b20adda7f903079c6038524c052276b65989f967272be32072044a0b81b00ad7dc71e47e1d5f3807aa05953184d9e1f6f827938e56eb43ff11e1ae0addae4bd642f76037bd10c5959c170159f488a7fb352d9dabd244b5ac0ae38686774f176137727a723c1c33f751f219a862da8dfd08e01045aa0ae960e46f1fb8623727eceb445ef8aca9efaba8ca7b882b8499fc1da80aef41b5d843fa6336dd654747f41b7971ed3ca9321990dc5724dc45a60af526dc23d7bf643692e67febad85dd51eacda999b32b3d178bf0e1a40afb128dc894bf653648709f0b7ccf5459e85ea9321e041a62147951a20af5204232c7fd6435fe03ae995c12ff31e5efa999aeb3060f8eea71a00afb19368291dd6535b399bb30355cd691e3802a013de36d400645519e0b011466620c0966356938c59a87f9f071e1122a68c894eab3d3fee59c0b071652ffd69467351eddd4340bcbcff1dea3aa0140e584d8a0bb919a0b010fe018db5c6634d485e6985dcbd4a9dc35aa68c713054cbcffb9980b071898b3ab1d67348a3d1d152c644399d9c72ad045ae79828d0ec9960b0d2cc7b7c6c168343ffd770ebffcaaa1d7582b37bfb82f55dd21d1940b1347ec60bddc6933f5ca10ad52e8a491d4e9aad04bce4c0236ebb5920b0d23674148d76833aba61468e574aa79d27aab37b80320d60d2f4d900b1353cdc2ea9b6933618530f11832b3b1d00c2ad04d5ab2525000d58e0b0d210174907d6833176a82ad920d3201cd9e2a68e5ccddf2210ce98c0b06e963f5b7cf6732cd5c4d58f6845529cb302ad0471e3add01c1d98a0b0d2aba6ef63e683283577f8afc4b2001c8c1ab37a3bbd4773aa2f5880b13736fb0224e69323958fceb6136f3b9c6532ad04a43d20c9459bd860b0d25c6e69fa36831ef63f463bc434ea9c3e3aa68f588db9cfe5421840b06d0a21e0efa6731a572170f0e2313a1c174aad048ae38912ab831820b0d284985a48c68315b8693e6ba5067b9bf05ab3798a67f583054b1800b1384fc286c4f69)) else (if k < 54 then (if k < 53 then 0x5709f28be27e2df042f4409811103cf0b2bf53667e0a286a24a26d6d3a56bc372a197f9db4faf1c197a7d85559965b02ae7c0a2476cc1a026439566e7dc23b3d1d241aef4298110f3ffb54b7922a7a0a286b1e966b003a5620ce434bf596bb62ecc3987a41362595970d92780a2c645a1d09ba3b55d320c139a3fe8a82ea4418e3722de15b7f6d12760a305e928315713c55857f36bf7845cbc2e7d4194c9d29d10e781306740a345ec285558d3d5537e1ad75bc50417ae56519b5c62528898f1eb6720a3860f3b83d643e54ea462584eac67b2ae2f71a1eee1fd38f704862700a3c642644852e3f549caea1c895b14642e0889a881418645717295e6e0a40695d078a1940544f1d28256ba3287ade191af1370be8893a7ed26c0a44719dec5e7c41540193c3175b702522dba91b5a55f5222e7047126a0a487df3811fb94253b40e6b656ce0ce12d93a1af13912969a0c6876680a446f9079e20b4153668b1b26dcaea2fad6cc1b5a54f1687f41c486660a487efb02604b4253190bdb5af27a6712d45d9af13b1acfed0b737e640a446d7fe55fad4152cb92b81cb8ef271ad1ee9b5a51e321a6ed5a06620a488217d428cd42527e1fb61afe8b9efacf801af13e2b6e2c9f62e2600a446a5e4cab62415230b4e7bf30555c4acd111a882e8d8da8680e765e0a404e70782b0a4051e35045a9330b52bacaa29af13b154b442959c65c0a446d8b35fb8c415195f1d4a01460e162c8349a8831a61417b7ee065a0a404b3ea2a51b4051489dc0092657f612c5c59af135e7122bd8aa3a580a4472e9543c8d4150fb562c32645fc0cac3569a8837e6742dc05c82560a4044bb2e73204050ae10afb8a892db4ac0e81af134db63a8c315ca540a44740139ba8b415060cf639d889ac932be789b5a2fb823d5db6566520a48a578c81e4c42501394643009617ea2bc0a1bc3276e8d32945136500a4cda3eee44fa434fc661d2be373b917ab99a1b5a33ef21ac65278e4e0a48a107d8037b424f7939d7540f41aba2b72a9af145bab9fb4c018e4c0a44623653d386414f2c1a5e119ff0e7b2b4bb9b5a2fae0dd010aa124a0a48a58e22ef2f424edf05944a68b62eb2b24d9af14b127797571a7e480a445c80d412dc414e91f2ef535b16411aafde9b5a2e9ba5bb4357d6460a48a6b445e7cc424e44e6bc415c6d9e1aad6f9af14e4b6a1ed2d342440a44590ab5d3a0414df7e55299aebe1b2aab009b5a2936f092c6db46420a48ac859d8261424daae612fa5ea7cec2a8919af14f606e4d9f81fe400a4457def3c475414d5deb292e37f84a92a6229b5a270c06fe138aa23e0a48aedf097776424d10f6c489ab06b2baa3b49bc2fb750be1a89d123c0a4d096a0c7a11434cc40f7a3b452470faa1451c2bc950e5b1b604823a0a516b1c60a6e9444c772a6112e2cdb03a9ed61bc2fc8d9ee36e710e380a4d08368a8fda434c2a4bdef96044968a9c679b5a3315df850db122360a48a1b237d8db424bdd7864c209c994ea99f89bc2f709adcd67787e340a4d0e4c076c30434b90a72125f50c9c8a97889c2bb9e22e74e23b42320a517c1f5bbabc444b43e0f7cae86d897a95199c94772d8e984e0b56300a55f01c816c90454af71d08bdcf3c790a92ab9c2bbaff556e99500a2e0a517ae1bbeabf444aaa5d9029ea2d8a02903c1c9474f251fe3d0e1e2c0a55f299d52fe9454a5da053c1f796e73a8dcd9cfd2dc73894a4a60a2a0a5a6b91a391ec464a10e79192595989a28b5e9d65e45f0300df9b62280a5ee70af590a14749c437cb5ef8f1e44288ee9dce9678cf4e2fb4a6260a63678fc4de8548497795922d8c38adaa867f1e3741cc1aa1a89682240a67efbb3f3fa449492af7e270b2d0a46a84109dce98bd8997d85ece220a6364fd167a364848de6105b966295bca81a21d65f3187b5468876a200a5ed65d691345474891d34b7685eb65427f339cfd5204a7472d59121e0a5a4286adef3546484553588eb1f078327cc51d65ec34cdce4716221c0a5ede46859c674747f8da5244e617b1227a561dce82eea5514fc0361a0a637e053536f74847ac65ed10682420d277e79d65ee85587539c4fa180a5edb98c4c1a847476001d0df8eac0d4a75781dce7aca237f12154e160a63877dfb0b45484713a261f19d01536a73091e3704b84d1503b8ca140a68361f1cc0784946c74c55c54384596270999e9f89f515dede7c5e120a6cea41ba6f394a467afaff1e100e5dba6e2a9f080cd71c15b5c0be100a71a129f40a1f4b462eb31bda2d98c8626bbb1e9f8eaec7875ec2fe0e0a6ce4aca9e7d24a45e272567baace77fa694c9f0809482965e031ba0c0a71a56275116d4b459636533cee8bd11266dd9f7081807b611dcbba0a0a7668ecc69c874c454a01788090ec4a1a646f9fd8f6248c2d09d5ba080a7b30bc3949a34d44fdcf0207689bc5b26200204169967b5e4e5e7e060a7ff9f9c0539a4e44b1a88ba3b3a8bc5a5f9120a9d7085fd5e429b6040a84ca6a95a8224f4465847dd530f5aeca5d2221124345f9b459f70a020a899c4eae95aa50441973cef7dfed0e5a5ab3a17aa5d41af9fa8dca000a8e79eca558f151 else 0x6aad83094470653d3394040e27357e454a9dc88efe09d54373120b33226a5e3f314c0142359b91850dbd395b9675f011aefc09d20078a9e69c216a0f01e1f2ae890c538f068e273239f5bc68ed5afa09d5461e181d8c2269bfc7d8ea45fd86db8c878e9129752c8dcaf722f809d88d1aad141d23697092bbe0055113638a088efb1e3a644b3d77eaf609dbd61c0c97b0246921677ff0fed2cfc387890f650e0f0e6b98e0caf409df232e8069d62568d23deab6cec89f7b85098efb1f0dbeb6779592f209dbd56d8e6a612468832197769e08a363828a8f65076e116bf3daaaf009df28aca4d25225683406ee0238d03c7b800b0efb1fe2a49c3b7422ee09dbd4bc80d6be2467e4ef992f5b2ddc5b7d8b8f6505c3c0a828eb42ec09df2a0f9d4a01256795def1cb5b33e9837b0d0fcee84e2545422bb6ea09e2822c24fd67266746d350256b382b0b788d8f6508469fb0281966e809df27f57c16322566f7ccb766b909f113760e8fcee5c9b1a65b7d6ee609e28448ec5dd22666a8c97bb05dd9f6c3738e9038c19e3f710fc1aae409e5e2065ccdf5276659cb4e2ec2d154fb710f90a29aebb2dbb0599ae209e941e50a170628660ad23215c95259436e90910c71b071f58c1e82e009eca3e7a7e50d2965bbdfdce00ed15f7b6c1211764511bf6fe8e26ede09f008c91893362a656cf0ed4449c9766b6992110c73633ef048bad2dc09eca2766a0c5e29651e08cd333b81fed36713117641a9fa1488bdaada09f00baf44e3062a64cf2417156659e20b649391e00e3bbb9c39131ed809f3765d1157ad2b64804b5f50e67f6c6b62141249d4ce50794294fed609f6e62e06db8d2c643176181a8e243c035f9492b399a89e428c7442d409fa57799699112d63e2a7b67383d744835d16131d5b102464cf370ad209fdcbbe2f9b602e6393e3b856316809eb5a9792b39eda631e7b66aad009fa52fa5bb5782d6345286cdb272d47d35818931d56b6d340b50ec2ce09fdcf8686e8b12e62f6725de8b87bed23559993870bf4ff152a0326cc0a014e5baab93b2f62a7c18eee9a118c73531a93f0be932ec17b7a8aca0a04cf7cc7e52230625917c54a7c82b79b509c145a6daeb36d5f2bfec80a0853b2924bf731620a788f427f5c7e734e1d94c417806a090e8f9ac60a0bdc919602ca3261bbdce2e1a75f15934b9e145a6f7386fff3a816c40a085222145f3631616d42fbeabd8079d3491e94c4169db511ff3d06c20a0bdd5a5a07c132611eaca0f545321f73469f952dbc01e26b42b142c00a0f6a2532fe973360d01b9af68abd67cb442015975ebb9465995426be0a12f94e88919e3460818c5cbf2eb412c341a01601009162b0ba45bebc0a168942bbb8b535603302783fc36674fb3f2115976168705df743c6ba0a12f6ebd06973345fe47df10ec35a22f33ca29600fde2bb7b19b3d2b80a168ba8a7ffec355f95fcff6805b2842b3a24166a9892417709ca3eb60a1a2200929690365f477dd920be73b5c337a516d4325c17b7c5787eb40a1db926910b9e375ef9097f924e71556b3526966a9df89de2a8153eb20a1a1d247ada6a365eaa9e3123b4efacab32a716d42dd687cc8530aeb00a1dbd3d6785c6375e5c34b2f62c88f2c33027173dbccc512dd4d4b6ae0a215e28cf2dab385e0dd0a8049729a9132da897a749087c95a0c096ac0a25018de62176395dbf70414c239154fb2b299810d3728b6c8931aeaa0a28a69b531deb3a5d71155406e80b1fbb28a997a74bc53631a9e3faa80a24ff0e8e2c8d395d22c1b933fdcdb1bb262a973dc7c11a1f6ef9e6a60a215427fc213c385cd471ca1f1f60a80323ab97a749ef572bc1c5cea40a2500bdc3ab17395c8623b18b2c6f5753212c973dc8ac5a952cea62a20a21534fccb7e4385c37d9473dd3f1273b1ead97a7481833de88497aa00a25026f4d2842395be994658938d9bd031c2f173dcb70a6f3e0614a9e0a2150c28fc7a7385b9b6034bb4d8aea0319b017a73fbfc086a411d69c0a250a2c65da4e395b4d2de0d9d0f78b0317319810b32063e20a085e9a0a28c4745bf37f3a5aff0126596b9a22a314b297a7428c71123f211a980a25078f97121e395ab0e54fa63c812d6312339810aaae7d46e7e2c6960a28cc60efaea53a5a62cf222d5bc739830fb4987a0ffbec546123c2940a2c93ddf629bd3b5a14bea1f325ed97c30d3598e37272bc0c6a3bae920a305e0a7620443c59c6b1eccb840ac38b0ab6987a11e1759e5c9e7e900a2c92118563243b5978b65fdcdbb7b573083818e369de9f8fa26c928e0a306637bf90d13c592ac27ee72d46b07b05b9994cbe05cd03f736168c0a343e0bac4a4f3d58dcd276b2062b897b033b19b610409a34a1109e8a0a3817b91a21123e588eeff3c2596e135300bb194cc4c86fc1262276880a3437844b51913d5841172739a2e04b92fe3c99b60b6566b9894d5e860a381c709080873e57f34434364f53546afbbd994cc7b53272a69eb6840a3434aa4a6b433d57a5791492246208c2f93f18e387eeadc011c5ce820a3049102864503c5757b3d87f841b3332f6bf987a4b19f1d2d227f2800a2c5a923154833b) else (if k < 55 then 0x7ea910ce57e5bc99c433d186ab8700892a6a00cb7e09a0adc2ea75fa107e588c1965adf00e0c31520640ea6f5d716787db7c099de3de2080750f7e080b9462fb888c342ed205d64ff6297b1793db7a099b18834cad360e7db79375d8420c02042c528640e63c2174f2200378099de6ced0e9ac0f7d6720f5dd5810105429d386ab79b2d1870c5fe77609a0b7139279e7107d16b581a7be4b34ac27540640e9c2041d0dbeff74099de453594e330f7cc64b76f226e021a424d406ab78fe1185df8f977209a0b793310be6107c75e87f7c2db8ac742255071604b07f1f8f913b7009a38d53c80236117c258b358ab52303641fd607808d8c2a78f6accf6e09a665182ba42d127bd530c3df0da9f14c1d5587eb14fbb2e9cf7cf36c09a93ddf88edeb137b84da98829aa4a6141ad688559a4813c06e699b6a09ac182cb70200147b348d00a4dc27dd9c185708c01b4ab53cc914e76809aef58a6ef6fe157ae440d796d118736415d7092a9b95eedf6d11176609b1d36b8c8fba167a93f78ced80423aec135788c01cb9e799e5c1c76409aef483163bbd157a43b6e3a3a1550ccc10d80855a22e900d52f7a36209ac128022ecb81479f377ab7c7e62377c0e5908c01c01563be8a9576009aef5082785c11579a33cc84d6b6e6a0c0bd9892a93a9a0627ed71f5e09b1d9208082cf16795304c9bc8b842fec095a099509df9b6f903b3f5c09b4be44ade1e2177902ce3ddf4cff2b2c06db89ff7f5c3cabef04a75a09b7a3ef0e30781878b29c0bb035d0eab4045b0a69f2ac06d4a26bfb5809ba8b2d2b84621978626cc1463a3a750c01dc0ad46487ee6f89eddb5609bd73796613021a781241d47f54916c33ff5d8a69f4dad85f99365b5409ba89968ec3311977c21faa2ae2cc818bfcdd8ad46026b53597f2c35209bd76abda19291a7771fef6835a768bd3fa5e0b3ecab73b96df34af5009c0644a3cdb391b7721e1310386e8d353f7de8ba933d0ae1dc257ff4e09c352fb6536091c76d1cdb58acab0842bf5600b3ecfdc3f2289fd574c09c060824efb121b7681bea700d317c233f2e08ba9319a36bb72a5634a09c3549d36a0291c7631b28d1d7876ada3f0618c1391dddb05df76b74809c649cfab57df1d75e1aae441348747e3ede28c7defe8fbc4f370a34609c940a6f819b51e7591a4b6f3c0cf6bd3eb638ce84d36551beba5b74409cc380af4e6fe1f7541a5f79255abf103e8e40d52a6ccb86e99aa2f4209cf32317344b42074f1a8b567a24286fbe6650dbcffa480656aa63f4009d22ce5dc9d782174a1afec8b903b9333e3e68d52a9095fbf4af9473e09cf30867484ee207451c31e2051ad07ebe1678dbcf9a747fbae85f73c09d23161b309c2217401dad2432418a1e3dee80e274803e92f95000b3a09d533eedcb2122273b1f407d0cd3a7e9bdc698e91959fd4f82058b73809d8370d16fc6923736214c8b795af44fbd9ea8e274bc995bf3e88d33609d53116533434227312370cbe54547a3bd76b8e9194de44fd08353f3409d8379f71666f2372c25c57e0cc3a716bd4ec8e274d4d239bdefdc33209d52ff0f814e02272728326ff3eb428ebd26d0e91941c46ffbe69133009d83832725ac9237222b18e5b1d66fcc3cfee0e2751194251fb9feb2e09d52d0eac6b502271d2e17b6df110039bcd6f0e9193596b8543638b2c09d838c6c3bd0a2371831da0b171c83433caef0e2757355aa88348c32a09d528642456a02271335e5fdb5c3b1d6bc8700e91910c7850661b332809d83a8a687f762370e3a3bb92ae11606bc5f08e275983a15c35099f2609d5269e764ccd227093eaa165e22fdc93c3710e9190476a5f42129b2409d83b2216f5d32370443aca1e40cf16abc0f18e275e2513f1757c932209d5230b8f91ca226ff48e0b867b12f4f3be730e918ebb12716fd4772009d83c54e70ca4236fa4e5f436ee7c9463bbf48efbbcfd6cd4d74bc71e09db576c355687246f554286e62140632bb9758e91911011d11d00171c09d83a84d4f8c1236f05a0a82fcbf998dbb6f70e2765ea04095d67db1a09d51d024b6ff0226eb603771b2de2d443b4778dbd3d1ac71d35d27b1809d1fdacdb0b0c216e666af6663bc3e90bb1f88d5316a3ba070a29cb1609cedc825fd766206e16e552dc4e0112dbaf7a0dbd33ac319b07dbeb1409d20516b9cf48216dc762d88682d2da73acfa0e274f200f1dbb3f331209d52eeacf1cf9226d77e1f342cecb666baa7b8dbd3476baa69b521b1009d204767d3f22216d286f59c8fafb067ba7fc8d5320f34b1f96ef0f0e09ced454d0db76206cd90189f01e007543a57d8dbd3211ea2b307eb70c09d2065f79cb06216c8996ecc57605ef83a2fe8e274197321c4a08a30a09d539b166771a226c3a32b8cf93366223a0800dbd3546848dc60edf0809d203cdde4eac216bead1bb624f8ef6839e018d532a911b4ed625fb0609cecc9ffbeced206b9b75922eb03d62e39b828dbd32dc67bb9b36d70409d205bf58c11a216b4c1fddd40f5fd28b99030e2737ed47a92646130209d54179adce3a226afccf0489e159f66396830dbd3549eff50724eb0009d203c8594ca421 else 0x8a060a9d8dbe900cb48db8800000000000000003c609753f2bef814a0089b4f2013188df1bcc8b39806ae684e0b7f4bf83c40977d753949f1e018963dbfd68c074dc9488b880d5cbbd77b946263bc2097a7052e1624f028912cdc86c04ab93948639806aea6c46be454ea7c00977d4c9522e840188c1c0e14f46096f6c83ba80d5cb1687bab2a7c7be097a70bfbd81b2028870ba82c4d566b85c813b0140a87c7f90204a5fbc097d0ed88bb8c503881fb5736236f485c47ebb80d5cbbe1ba3cafdffba097a70520b31e10287ceb302f3f54983b47c3c8140a72d0561bcc613b8097d0fb45c3a9903877db9c5a5f060b05479bd01ab7e025f014d76d3b6097fb21c7b19ce04872cc72113b841279c773e0140aa796348217f63b4097d0d875d0c530386dbd5cee802cbda0c74be81ab7d592bbff86d3bb2097fb28c4fd09604868ae722313ffd10e4723e82164ee639be7c18e3b0098258715b0efe058639f9c889123b04446fc002811fc9c07279663bae0984fec6aa358d0685e9131175cb7f081c6d40821652378431ff3513ac0982563dd7f3880585982daec33562928c6ac101ab854f7849d4c737aa097fad43e172d50485474c4a86a1ba18d468420140ba66a762e45747a8097d02f59c0c3b0384f67192d5a2f9ce7c65c281ab81f9327f60c383a6097faf7e05eb750484a59adef2fffe833463438140bc688e90c6eacba4097d019dbbe822038454c830e38c5e180460c401ab7ff648e7b36773a2097fb0d7403b7b048403fd9491187276345e4502163f7b24bec57f67a0098262c74fe5bf0583b3385df070983da45bc681ab82a921cdbc300b9e097faf052aaddb04836275db86dc65da0c59470140c7313a6686cb2b9c097cfa590e39fa038311bcd7170b22d58c56c801ab7dea24ec4494779a097fb23cf01cd20482c1068b0171039bf4544882163346e2567078539809826b0d975766058270519b71d09b684c51c88280e7f55cc3c0d93b9609852454ddb38506821f9f65a044da8ba44f4902eb9b46f826bd8e9f940987de89dba5240781cef1482a5b2722044cca03564c8c65b8b38a7b92098a9a249d7bdf08817e48a3c8c8e4401c4a4b03c0fb15491ef1427b90098d579ea05fb609812da41cace4f39fbc47cc042ba78f89ae05d9b78e09901681c3d2190a80dd0675bc6668b9ec454d04965099b48a6793ab8c0992d7c2053fd00b808c6a2f8a679d16dc42cd8500f8f38026e9ac438a0995997bc9c9170c803bd0ab8be15c2864404f056b9fec3207266a878809985c291252af0d7feb3caed07d10bebc3dd005d64421425668666786099b20bf5c62ed0e7f9aacda0ab6a3080c3b518640e64257d6bb88c784099de6c6249f830f7f4a212f646b1297ac38d106ab864e5d99a0080f8209a0ae3eeb130c107ef9984cb2979db3f43652071624f6692076c0f78009a376af3184a611))) else (if k < 60 then (if k < 58 then (if k < 57 then 0xdff9b8791df1243788c284369cf15dbf959dedc7e0a4914acfae381a60dbeb0c7a442f4176089d9c3cc9eac8564853a707c0a5caf495a26d1a70d7e34cb38c3196f08878b442f36e16dc18ed4247a0a7160cc0f616ca80d3dd815e6aff043f8853e4491bf72c9683faf28780a8663d57fbeaaa90cfd9b23ddaf5f887082f1442f46c3124adb1e50760a710cb8e8075ba80cbd7e75371ae7e6d880a34491af5118323334a0740a86ba942749aaa90c7da3de3bdd0419087e5544f3f6d3486e41610c720a9d1e75b7830aaa0c3dd4810e04aa3e507c07c491b4edfee4f8409c700a869b12f528d0a90bfe1bc72c61fd69b879bac4f3eb81a2536af0646e0a9d5e850aad92aa0bbeb450adb1e49610776d4555f9739448939fb86c0ab50dd7d8a011ab0b7f70b0fadb43bf08751fc5b7f57a20510050bc6a0acd2834ae29a0ac0b4045503db0c2eca872d14619e56131835cff74680ae58c0d6d78cdad0b01262ac1e1422a207083c67bcf2aa20839a638660afe154d29ff5eae0ac22c28d5a77e04286e35c619f7f2f94e3b6028640ae5191b958cfcad0a834b4a711a5b80e06be8467bc298de31e8e74c620afe644c18c308ae0a4490b7ed91113ae8699b46dd7a18d293aa4fc4600b1829b54b9975af0a060a591d062727c0674e467bdcb2b7b119131c5e0afdb9f909ebdeae09c79e961818d4fe08650046dd6ccaecc4de6d7c5c0b18823622b73faf09895b65a3d11707a862b2473ee899d985d9ae305a0b33d3a1cea0a0b0094b25e99bd09f2b98606547a05d8e902331e1b4580b4f54020ff185b1090d0c1da6cc507d905e184801c4ab3d42757e34560b6b3436545386b208cf2ad7f78c3749785bc9c8630f84c77f9e5dc8540b87dc1e26a7edb3089175034206c795f8597c48c444a5d4df727d08520ba5214aa0c483b40853dca9c8ee728788572f49256b094408b949bc500bc2d31c76504ab508168094c00d78dea854e24986734a7b165263a84e0be167f4ebdc6bb607d9434f99dca93678529549e76c23c0cbd67d3c4c0c00737a325191b7079c35255b311d2ed050484a484d6f92beb8c68c4a0c2037e9e0ea33b8075f67859df824d6a04e0acaa90e7623f85137a4480c4100b7ce37aeb90722cbacb1cdd552804bcd4b09b6994caa953eb4460c629802344d77ba06e68593319e47f640498ecb6a33dcbf5f7831dc440c859efc982f5ebb06aa74b3b3ffd972a84751cbca968330cbcbb8a4420ca992113cc439bc066ead053b8ffb58c84514cc2ad4911fa0d70a90400cced3fee65140bd06335846fe18d8dfd842d74c8ad926f0f9848c083e0cf63c85225a7dbe05f86880e51e70e488409a4ceaab40b013d4ceac3c0d1fa2e3411477bf05bd8d88f18c525f303e5c4d4a72f35c7a00565c3a0d49757892ed96c005831de2e3131127803c1f4daa04fd1653bd3730380d7588106afcbdc10548c464b24bec78f839e1ce098bf2e1546bd374360da21560a57637c2050e97f1b411a8775837a4ce68fc63130eaa1940340dcfa05186543dc304d48264d4dc56d57835674ec8616035466f2f30320dfdae59ccd9bac4049afbe3acbfa30728332a4f277ed77bf1e55b54300e2f11511e7441c50461c0d675693ba83030edcf867694ca3a354fc82e0e624ec3cefdf7c60428d420230984a3682eb04fe54726a6072d172c2c0e978bb28c3c90c703f07107b9314466382c735043d2e98d90697ac02a0ed07be7ed6e9cc803b8652c9c2e4f41702a3650a2330dceaf005220280f0be66fef49f1c90380773e76586a8e5027f9d100843b94370ef0a8260f4830dbcc6eebca0348e5ceadcdc7848825bcd15ea72a2b197cba88240f874452ce2874cb0311b53d6ee2ae9d382390d1bc99a97d2c2572a4220fc965e7dbd968cc02db310e5ddb5139082164521a35f7b84cf06934201011562b4d18a3cd02a51bba11ae81d8b01f3752779ad89100745ddc1e105d46be6f35b6ce027023168aef7ebe081d0a52d4716106fd122fac1c10b48a942a5a30cf023b83a0c4673904b81addd3311b529cde5150cc1a110fb0ad16c501d002083ef6063e9f82f018b1538d17deae8fba562818117ba83dbf77d4d101d6df517629f46de8169553e821e7a9372c24a016120479be8cb216d201a5c540d1e15b41b0147854430926adf894feb814129205a1cc47eed301753ddd2439623290125ad49da70f3769adca4812132a13e3226802d40145a849c5e96d4b78103dd4f7cc0f992ec481d01013d530a0f64a9ad501166a1b6ba5e729e80e21d551c55d78eda3d68c0e1487c31d2024f0d600e998f7bf860721b80c0655aa8826019ab01e940c157997a8ef05c4d700bdc92ba01bc5f1c809f9d602ca42c3ececfa040a168bcd3764d8c8d8009287485a0991894807ed565ac56b19932371bc0817b1af5e6ce1f8d9006882a06bb0b0188805e1d6b221f5c35cb06d8c061908ce3231e8acda0041c1bb42f053974803e5d707dc9f0a59faf120041b0cd64252292edb001ecd1a2f90f0b40801eb575bb12646a6c8a5a8021e4a6814f42faadc000000000000000000000057ad71ea110c5d42180023bcca1fd8f3c0dd else 0x1f00ffab6cdaa4c49922e8361a31a186c74d4364fe086dd35c1c6b93841eba9cbe5d814c5c992089b5b4a5f44c7d84dc50fc0863ee2f63a874831e743ec56ccf5418911e2c361a2f2777739d4454fa086dd97e8c8930841e2df9bf812bed4d511bcdb5b4b26dcf04cdaba0f80863cf0fb55d9d831de7d312279af054b9196fb54f44e06f9f32fc40f608599e41fc2492821da1c0e08c41cf11191711b5b4a82fefe8dfe414f40863e948dc422a831d5bbe2e749b0b981914b2354f4ca0317861f480f208598a3de1a58b821d15c5e226c647e8711254b5b4a2fd0affe01254f00863f6cc65d203831ccfd2cdd3956a58510ff6b619f6bde7356b2068ee086e6a29ec3ffe841c89fa04f196bd69e10d9835b4b022c398f8761cec0863d43a3702eb831c44312cce2c9b04090b38b619eec587eb25ef18ea086e7f56ad87dc841bfe7dc78ad357979908dab67f22aedc34e3eb54e808794733fa378e851bb8d5316ee94337f9067cb6e451309cc70a6128e608841dac1fcf7f861b73320865bad08a11041eb67f25656592b4d720e408793fd7acdcf4851b2dbace75ccb4e61901c0b6e43b391026deef20e2088459fe45c724861ae859e7dd0bf51ff8ff61b74945e30f245b183ce0088f934bd4c015871aa3044278d70ee418fd03b7ae4aec73dbea7c30de089adc6eca4d60881a5db443a484988ff0faa4b8134d2290a241ec50dc08a62d8d3fa05a891a1875509a18ae8b08f847387846d2c8755334c4da08b196e285be938a19d341cf10433ff9b0f5e8b8dd3aca3ffd26c378d808bd10963a9dcf8b198e2562192a447bf8f38ab94223376e26c0c858d608c8ab9546e6e38c194937e9e0133afda0f12cb9a6f42a3d4f61cd88d408d48b7c0b1c838d19045063cf7c9bd248eecf3a0bc223f837cda934d208e074397921a28e18bf74cf6267e4d038ec70ba708a24e15f457044d008ec6ecbeec4558f187ab15441f56bdc30ea133ad5461924359e3048ce08f88daa8dc14290183612895dfd7473b0e7b53a709c7cff9c8648f4cc08ec36b5c8e60a8f17f1801efce6b385a8e5573ad53fe8e2c50305fcca08f8a0d0a6842e9017ad0069924344ac78e2f8bb39d9fa4ab3d6b89cc8090528151dbb56911768939543b5375368e09abad5495970cfb3d900c608f8831cc59db49017242d15f22b4daf40de3bbb39d6cfcc31c4f120c40905321b230eea9116dfd9b3e1b8cead68dbde3b9e5ab7870820b80cc20911ff8bcf178592169b93298b643b10e8d9803c02d83364cf86cc50c0091ee19a672c0e9316576009c7d1ddcd38d722bc674bf9f935d1b428be092be31391e5e6941613336d66dda6cfb0d4c4bccbbc7edc4d0978f0bc0938ef27c0951f9515cf27b26e32fa4778d2673d301c930b3f7c030cba0946314aa8b50796158b44220bb2a1cab0d009bccbd0942762339194b80938abee4894eb95154767573442c3ee48cdabbd30193045b73ec5ccb609463cc1666a6c9615039828bd77f3e810cb4e3d945afe33b9c30ee8b40953e4bcb4ac0a9714bfcfd12ff4c9ea30c8f0bdf89960ad187453d8b209619869da310c98147c153918e96715d0c6933e5cd0e36b3b420408b0096f63b72ccb7b9914386f6ce65e6b9320c4353ec0fe00371ddc0b64ae097d530f15b7129a13f4d09b6a46d57ac0c1d73e5cd460c674f4cc20ac096f5789a674b69913b146dee52363d778bf793ec0f375bba3c9e3c8aa097d7818b01cf89a136dd26f794996b208bd1b3f2507e4242dccbc84a8098bbe7797f7f29b132a6c5337ee0e10f0babd3ec0fa9f50e2ec38e4a6097d5e7233f5ed9a12e731ccebc5e93120b85f3f24f21929941aeed0a4098c0da008b5f99b12a3fea1971cd62468b6013f88e5e58685c0bb30a2099aca545563d49c1260e1b01434d07bc0b3a2bf24fd361274a1b3c8a0098be4758135f99b121e013866366cb4f8b144bf88c7a89c10efdd309e099b3ca123f2109c11db37e655f59894b8aee73f2508c8e1536999fc9c098bb7cf64cf359b11988ddabc1751a010ac893f88b80560dfa95a549a099b79c3b2dbe49c1155f3a0afdf7cc5c8aa2bbfec5f591998b00d789809ab5aff4f5cab9d1113615b34bfd957a0a7ce405002b289c59e0a8c9609bb4c0d5239fc9e10d0df16bf068f92f8a58040b39e0b773f5f32649409cb5d1f757f769f108e95d75d8b1128d0a33241171ce1da9a3aacfc9209dbe25157af16a0104c658677fd4c0fc0a0e4417a8f40fffe397f089009ec9b4fd71039a1100a680078f71b0e509e9641dde83ab21e6e45448e09fdbfce88c893a20fc89e9014f2d583309c484241272996bdad50588c0a0f555727970da30f870a91436b72ab0099fb42a44b5fb21e7b01ec8a0a2161e3e17047a40f4588b379b847a4d097acc241303a1aa7c94bc0880a0f2c41ea66ada30f040ff5b34a624a98955fc2a446cfb07bd83e58860a2176b4f29e1fa40ec2a99768d8034a189311c2413969d8a58c8b04840a0f020fb646bfa30e8198012127ece51090c4c2a41c6baf1ab40304820a223e65f8d992a40e40900ed14ba868b08e774306fa9b89a5f286b4800a3591f85ad74fa5) else (if k < 59 then 0x310bf847df1920c9d1bccdabaffabe0b0c53ee197e07a3fe220515406a30c260c71ed40adf69ba5f2c1720b51dcbfb29d57c07aa9f0788201a6b3078cc9781409aedf9b7f0ac7e45039f32cf69157a07b142ad2cfdcb6c302f3f0e4c1f328611b5822ce565feec609fe3917807b7ebd9f44bd36d2fe5bb891c93be8dc9b3132d4c81f836c37626417607be9d62c759b66e2f9c42148c768700c1b0a4adb398e9316f2e334d7407c5575cbc43246f2f52cbfdae81d83ae1ae35ad4c83a70fd7ba9d497207be9a8da956db6e2f0960086ec1845e61abc7adb393d8625500d20d7007c55fea7898006f2ebffe41b224690061a9592e1a9ef27340aac7956e07cc2dead7dc06702e76ad9026a56a6da9a6eaae81a181eb9d4657796c07d30a828d0630712e2d6aa39d649d1881a47b2e1aa5d4f45fc379d16a07cc22113782ce702de4321a79e252f6f1a20cae819c5038be04d1216807d31380c48407712d9b04024b0ceceda19f9daee88d9302c5d41c556607da0e0611da4f722d51e068c36576f3519d2eaf4f79967936ab60096407e111b90538a6732d08c3d603bc2a77519abfafb662168ba86de4956207e81b97dcb8db742cbfb1d90ff9c6d2c99851af4f7ee15f2a1fdf3d6007e10862b770a4732c76ae0f18ed74f78995e32fb65afd0d4d6513655e07e82831bcc160742c2db1681ede3738f193752f4f8272dda8aa01055c07e10204e34404732be4b85507e94793e991072fb659331bc03e1a0d5a07e82b64ed1ce9742b9bca073de45b48098e98b01d2a90b35fd086855807ef5e6fcf465d752b52e2efbe00cdd3798c2aafb65cce40d0ed99295607e824e47a8658742b0a0a58713637882989bbb01d235099d355055d5407ef6b942f7d65752ac14406a96fcdf069874d2fb665f103530406695207e814332bca5e742a788c712d8c51b54984deb01d1bf273e1de6a815007ef7926601983752a2fdc4411cb66c02982703083ce3fb45f702b994e07f6e4f58eeaa47629e7374072a9c43de18001b0ea7af8368d5db3454c07fe5b26b3524a77299ea137328905ed017d93b1512033893ad922394a0805df5d4fef147829561e0eaf731e51e97b25b0ea84689512c921994807fe495513022277290d9eb216f60dd6e178b6b1511e4d93ee6da5a9460805e2f7cb5f007828c5326c4975ff6b49764831b7aea72d4b9121fd44080d8ed2c1a1d479287cc9fd5521ca334173d9b21e3d155a12c804894208153e5d11abeb7a28346d1e06cedbfa99716b31b7b46f004c34b52140080d83af57c7277927ec17fd24794d73416efc321e39362414183f593e081545dc03cc5e7a27a3c6be498e987e896c8db284bc0c44268f003d3c081d0bcd9f4b057b275b7d492977ad71896a1f321e3d1b017dfd46a93a08153e471d63587a271337bbc07a70127167b0b1b7c01d9a6242640938080d6cf099c4f27926cb09c4ffa12684416542b21e314fad6c0371a536081555764cd94e7a2682f3ab43f3ef95c162e4328496933ddfbb2eed34081d55b64ed95f7b263ae595cb35a841416085b21e3551cee37b51993208154d6dc40a3a7a25f2e395db1ade8a595e2632849088798dfc731d30081d61e18914fe7b25ab0a638c4a2633095bc832ead758539374e4c92e08259ff50c072e7c2563397392eda1d889596933511a0702ded358152c082de68f60a9357d251b817e3f6001ac615708b3b750385f42bfb4412a083647294fb5be7e24d3cdba51e455fef154a9b3511c1fb5e7cdaa7528082de22a325ca77d248c2697d65f65c161524ab3b749e7a647620f492608365474b271c57e244487ec1dfb645e614fec341d737435167f06d124083ecfb39cad797f23fcfa48f8d1698dc94d8eb3b7526befe4656b7122083642526e242c7e23b582240c09acb6894b2f341d68b518e5601d2120083ee6cca3f44d7f236e1b5adb132517b148d1b3b75b19cdcd001aa11e08362f7d69b3237e2326bd4dbc4ff226a14672b41d64570fcbb5d9351c083ef0560ea5167f22df6c6cb4b2110dd14412b3b761afd95fa919b91a08362107e79eca7e22985119331e64b0a941b4b41d49904cc69b8e5118083f2c166c5f1a7f22515115465bbaa6c93f57348323c8f5c50cd94116084856392606ae80220a5edc6aea7000d93cf934e8f71c161ace723d1408519036a02b5f8121c37f2cf39ddfb4593a9b354ec12a845e32de8112085adfade103d782217cad80ee12ea3a69383cb5b4843739c0c9e1811008643f8285cc5d832135e53a3f881e2c7935deb61a429143a34c2e7d0e086daa603352748420ef21aa632050c261337fb5b48692a2d249465d0c086439f43d7fa98320a8679088a2efcd893120b61a3dd642ae1606d50a086db59085a843842061bbbccceb8188812ec1b67fedf6d326e96f6508087742275e872d85201b14b0c9f12683012c61b61a403a1f0c9fb99106086dafda1fd3c9841fd485b699698fcc392a03b5b49e86542bb82b19040864009528b7ae831f8dfb9583209307b927a5354eff3f166a1d95c502085a4b6ff59021821f477b2f7a9f8e16b12546b5b499a8cd47bc54510008640c6b1ed38883 else 0x43c1ee7e64b31d750a587ba05826453beb1c2239fe0701f7f6c29c7b4e4375f3844c4856d56a560c20c07df8fabd9bb899fc0706e2da63692d4f432a075889cb51b4da539e20582dac66e1fcf53dfa0701eed46dd2024e42de20225672e7ddda512f9fefdfda9a98abd6a9f806fcf7bb7793854d42923b6812472c57f24ec120582c6e6f4ba5e025f60701f05f5ceef74e42465ba7fe0eb9adb24c52a0c076852c04fb7bcdf40706ec1c028d494f41fa83650500f90e5a49e3a128bcdd5b28f81205f2070bec850b2afe5041aeba316b0d34001247752190fbaddabff6dfb1f00710f661574bfb514162f8902fb84a720a4504a1f936b52b0787ed4dee07160504b62d9f5241173e88846d36f1ca4295a2616defb34a2df3f9ec071b18783fec785340cb9658c4f813b7a24027a2c99c3e45a1dbd791ea0720374ac9412354407ff5daf38c6cbd623db7226171c8aa4eec275de8071b1389063f795340345d167e264195423b4822c99861979f1e01f9e607203c438ed7d4543fe8c97c6ddc608c9238d8a331bc6552612acce1e407256853f69bde553f9d4d4ac4e9ac1a82366a2399d4b4d977a14c71e2072aa39cc6ba47563f51d3b72df1350d7a33fba401ebb55790f9197de0072fe09c0f6361573f065f624e09830a82318d246a00167a21ee6181de0735210ba8a6da583ebafd84330bebb33a2f1f2401f4f0ba060682c9dc072fd46f150480573e6fa39cf880f744da2cafa399edc66a23701885da072a82894ebf38563e24570d96db4cadfa2a412401ee44cd9361aa7dd8072fdd55ffb3dd573dd9128a732b3e2a0a27d32399f1cc891e3e3571d6072a7d2399db63563d8dd61bae2d4f6e3225642401ea3a9e3a51d9e9d4072fe2c6a100fa573d429c602f500ec3fa22f52399f3262c2e9551b9d2072a7b50f0ed0d563cf76ac3ff21fdf20a208623320021617a70b5add007250e5bdb1e18553cac414f65239df7a21e17a2ca113061de248565ce071f9bdc24a7d5543c612dc2ac820abf6a1ba92331f52d70cc0a6809cc07251d5acc8a6a553c161cf72c920f187a193aa399d7c9e361248209ca072aa0bf22c578563bcb14750c58a6ae4216cc2401b641a61af4fdadc8073029dc647119573b80117df48cd91b0a145da46991f3e49df80dd1c60735b6d0e111fb583b3519a880ac26df1a11efa4d16815512b6d724dc4073b4b83e710b8593aea2fd3052aee217a0f80a46998f3e0cdb4e069c20735ad041c7277583a9f56eae4e66aa8020d12a401d2491e0e56f099c007300293fda3b6573a5480d87d370fec020aa3a46997890483209525be0735af06703856583a09b0748bf8760af20834a4d159f1afbf89cc39bc073b5f81d3ac535939bee2e95a043ef42a05c525391aedfb56c19e2dba07411203d7474a5a39741b12b2638ca6a2035725a0d91001c4370b75b80746c8977250d25b39295bd2828469723a00e9260892e6cc50e4ec2db6074c855061aa165c38dea81407012a6211fe79a5a0ded0dbf2293105b40746c050fd71065b3893fa1ca07be0b4f9fc0aa5392d9e7612682765b20740f7256497845a38494f0a55ca7a4521f99ca5a0dd5e4e0837a5d5b00746c2695bfdcc5b37fea9c5693527a991f72da6088a3776effd3a29ae074c91e2a131d85c37b4160201d2070ef1f4bea5a0e61f10a150b9c5ac0746b5a4748e375b37698dffb52e695549f24ea6088456e9903bdd2daa074c9a85421c585c371f0be4764087a3d9efe0a6701f9b3ba448fc69a8075283c0f2380e5d36d48cbe611073ed91ed72a6d7b964f8d96f1e11a607586f2c7e52f95e368a167e5e5c1380d9eb03a670240e44e222b4a1a407527d279dcaf95d363fc135030bc56751e89526d7a8e9a5276607eda2075887de9e55f05e35f56ef19564a4c1f1e626a73f2c420e9812a125a0075e94de8c2ef15f35ab22bd729de72eb9e3b827a6ac92d2988db1499e0764a67587cc3b603560d992aecb67e531e149273f2dc6be1231d9719c075e929067c5655f3516a2b8814aaa91b1dedb27a6a36a876facc9b59a0764b46f7dfa0c6034cc7516704644dd79dc6ca80e1472428efbea5998076add63c611576134824d9fb3e25cf631d9fe28758264535e0c24859607710b19f806f76234382f72eb3bb31581d79028dcebb16a4e7d5b619407774000e0256b6333ee23faa464cc3959d521a9444ba440570d0ffd92077d837bdf3dab6433a425132cb8c28ae1d2b329aba54eaeca2e2dc1900783d0d535b91a65335a392a3bc24cf629d0442a12f579d9e2853ea98e078a2d36e8a5b366331053a03535644569cdd5aa7a42758fc615dd918c07908eab6194c76732c677ae1b9f1fd341cb66aae18aa54f2e545d318a0796f7cb42544c68327c9ef13687d7da49c8f82a7a44102a05942da18807908c18cf1ba4673232cfdbade4ef0179c688aae185d1a0f424e099860796ff8f6c198d6831e90a793614d75111c41a2b48c2b98f794cff5584079d7add1354e069319f4b94ad88641e01c1ab2baffc62865ca2df698207a3fb6f6030a26a3155a049cb00736f21bf3cab48cc86627b8e54e580079d6adb4222bc69)) else (if k < 62 then (if k < 61 then 0x56fdcd774b9e05ed1af478975858828ad60c2f4e7e069f5c1abb512d3856b011d64e10a02452f1f996ef207b59723d17d67c069b68e168b8543756625c24594c85d992ef7a9685eb6bac7313bf627a069772b8f53749365614b05ff02166882aecfb961cbb52c54067e39a78069377a2e473fb3555c70699516c510d9aea7d1685ea6cc7380ee7ea76069773b6c0e6fa36557968cfe59e408e42e80e161cc1515eb3ea752a74069371a5b01a5135552bcf098c3fc3a252e59e9685e86b3e004531b272069775b9d48f583654de3b4b96d50fa4dae32e961cc45590adceffe27006936e9d4623e3355490ad9a956deb7662e0be9685e564c3fe7d5db26e069778c6d6b38d3654432c1147fd74dddade4f96ef00601d53d4f0826c069b89185e173a3753f5ac90656a3ba3a2dbdf97581a57413a8dd4326a069f9a7262102c3853a8332bdebc24a152d97117c13140372eb59be26806a3aee90519e939535acc389fa258adf2d702182a3ef08958b7dc1e6606a7ccd2585acd3a530d696459658e6e0ad49398934a915f1439429a6406abecdb1c6d6e3b52c008a05ba7a4145ad224182a3ff8ad9827e2ae6206a7cbc1cd91523a5272abfe8867bb1782cfb597c13771115b17312e6006a3a885c240fa395225516e97b4323aa2cd46182a3eefbc51f7e62e5e06a7ccd40017033a51d7fb040816e0fdbacad79893445bb6bdbccb2a5c06abf3484db63b3b518aaceab26beb9322c86898fc459f143053c7025a06b01e0f7207093c513d6513f9df2d0d72c5f9996543c12313cf50665806b44c1aa5690d3d50f0216c64716f827ac38b19ce3fcba067ca5c6a5606b87c5611b41e3e50a2e629abaadebe62c11d1a3737a3af682f04fa5406bcb0f8d6dfd63f5055af1cb10b5a127abeae9aa02d60df550da1765206c0e7d2c348dd4050087e647dfc4aa47abc3f1a373ace133069b7625006bcada1b82be33f4fbb562527dc66c3b2b9d01aa0292470dd77ee524e06c0ec4f31a14d404f6e34465ff74b0bfab7621b09144a876d2210b24c06c52e604269b3414f2116aacba3666802b4f29b71fd4f043430a93e4a06c972b6bb521e424ed3fb31ab6cb28dd2b2839b09155bc17bba89124806c52d3ca587ae414e86e3ff299e96b502b0139aa02f8bcdf79069964606c0e57981e651404e39d33ae1775fdb4aada49b091224a4a8481cfe4406c530aed3d572414decc49c7dc560372aab369aa0309ec0322c17da4206c0e4523679e4404d9fbc733f81ce8e32a8c59b090eea11f11132f24006c53428710e8d414d52bac461510e62daa6569aa033dbf03b94ea323e06c0e0d2f63c53404d05ca75a9fe271042a3e79a37617de1f5050dd23c06bc840e2d7f843f4cb8dc55a13c88449aa17919ce90372af71974ea3a06b826189562b93e4c6bffc09cf51875229f0a1a3758b85fb7eda3323806bc8dac420adb3f4c1f255fb02c53d1429c9b99ce915136b66f1e2e3606b824e1d77eb03e4bd24f68c5541f08329a2d9a3756835ebfa5c93a3406bc901bc0bea43f4b85801571d0fdd94297be9aa01863bb1e52a73e3206c0ff01f7b59f404b38b2f9e014d20e2295509b08d928369984d3523006c56f22f9ab1e414aebec89467317ebb292e09aa01bb9372b8b8f062e06c0fb4d7b854f404a9f3142083790d7ea90719b08d39388e66b5f762c06c5755d9b2361414a527cb4b54193fe128e029b718810e4fe8612ee2a06c9f332e6bd69424a05cee6fa185de03a8b939bda392e75303d68662806ce74d3bd5af54349b9235a60a4630d5289249b71893175d923cbde2606c9f1eda07d6942496c7e94fea650e53286b61bda35cad9754926762406ce78a7e0514843491fde579f2f8357fa84471c42e0203bcdcc339e2206d301f32b13f44448d3405f37bd99568a81d79cab89532223dd7ae62006d78c88130a72454886adc95a963620c27f691c42e5d180f30facee1e06d2fb7812c16144483a221005de135d2a7cfa9cab85e4ddec3d55421c06d79074709d434547eda421830d7198ca7a8b1d141f12d1f1aa7e021a06dc2d5de5d46c4647a12d215e347e7a62781c9d7cb4c996fb4053be1806e0ce48382af5474754b87204472258c275ad1de54957f68f0aab1e1606e57089b54c80484708486643e9f94d22733e1d7cb71b63c359f23a1406e0cb978cea3f4746bbe8ac6d44ed3a6a70cf1de5412f01b2fc42221206e57a0cd7e8fc48466f8da26b1cc8ef026e601e4dc8eab5642aae621006ea2b410fff214946233c0056c94f96ea6bf21eb64bf2722b03a0f20e06eee1fcd75b794a45d6f88f0445f3d5e269831f1ec7e1ce09cdc8020c06f3a11c90c0824b458abc3f8e4faa644a67149f8740403ba20ec7560a06f86479809edf4c453e871856687ded4264a69fefb50a8a32c1495e0806fd2c1b4021674d44f256ba2e5e5d6c6a62382058277050d4edd052060701f699ccd4184e44a62d8f006c02286a5fc91fefb8a4073ea3fb3e0406fd27c998d7ed4d445a0e073eec9bd19a5d592058229e9a9b736d3a020701fc682cbdbd4e440dfa9c30803401c25aeb20c0868ad46ec39baa000706d85c8ee9834f else 0x6aa05190aed967d38394350e466e81e48336c6aefe064f0e4bf30238226a5108a1ae05ea4c5391b58eb06d30178a11d156fc06524f33c38701236a01c7d9161848d2738f358f1a67cb161dfed55afa0655936dcb9df92469b288b2c5e2af1a738cb68f846194f0d5e7f866f80658d852af47cd25696351bce176cff2ab8a368f1a6be34c02dc316ef6065590136643962469141c6b47ccd5f21387b80eb07703cc90c2fe0ef4065247279be6412368c4ea6346c14dbad385398f1a6a3e7fb3a360b6f20655916d3dcbf6246875c240326c36aa0b82ba8eb07bf642ebfba53ef006524313623da9236826a0bc8ed61ee03b803a8f1a66eec75423d13aee0655942b0757392467d7828ab319b3ac8b7dbb8f84503e67cf75b21eec0658e6a3465b922567886e567a8ea94eb37b3c8f1a6bed98ecd4501eea0655900253e82a2467395f25c54e27c7eb78bd8f844dbca62a315a8ee80658e8bb8a327f2566ea56a950d0c8af53763f0f1a6f47b94e659b2ee606558d3334798f24669b5337bf53dac25373bf8f844b3734a9f8d8bee40658ead9fbfa9b25664c54d440842c4d2b71400fee249fa6aeec5a62e2065c4aa1e39f302665fd59d13ff7c129036ec09057fc57d9923e3386e0065fabd6b5d9ba2765ae6fc639cc0902b36c4190c1cb940f45368dbade0663143e54686828655f89245543d63acb69c31057fe0c6a6400f6b2dc065faa627705e2276510a4378d4cabf3ab674410c1cab980fcb2614eda066314f8eb0bb42864c1c9911f04c1ee6364c5112b92436abdc3aafed8066683f578a02a296472f412d4b10611fb624690c1cd4d92f6c989b6d6066312c19c11cd28642422067c04ab8f9b5fc790580a10b403801572d4065fa011f358cc2763d55527d78c0e579b5d4890c1cab6b8dceaf87ed2066314fdb5b8512863868d7a439a8f7a7b5ac9912b88c43572c6ae1ad006668c28793904296337ccbe078b7b9293584a90c1ce2f64ce208712ce066311fa7b34b32862e919f6a8ee7fcd2b55cb112b81c9c6b9bab0d6cc0666923ec067f929629a68ef9d82bda923534c90c1cf0f8e66bd6bbeca0663113632621728624bbb6a5f5240dc6b50cc912b8008e01c18192ec8066693c8546a042961fd1a3799187871d34e4e10c1d538ca6217b0cec606630bc9fc293e2861ae7c8d98f4ff13fb4bcf90582c2d17b33ececec4065f823becef1d27615fe0a891ed7b560349500fee8403e19260bcbec2065bf7e57d8ce22661114a14d0913ccd3b46d10f84de834e47254546c006586b33d842462560c2be2e40cb53a84344520fee7ead48c7361ecebe065bfca55ebf3e2660743b3849b46fd7e341d310581a5ef6efc44e0abc065f9215e15472276025bf706b86c3cf833f5390c1b27998a3b6994aba06632abf3ebc79285fd7474205e4b55b3b3cd5112b48c77e11da1a76b80666c50736be2a295f88d47ce049787b733a569194dc60c37c94d162b6066a61bfd4a9d22a5f3a63864b36229bab37d811fe6f12c0a35c084eb4066dff496615652b5eebf7fddbe01d902335591194df17d65b3d4f76b2066a5f4ac214e32a5e9d90163dad1402a332da91fe6d425811de5d3eb0066e00eea3b9ae2b5e4f2da2f0e0e48b6b305c1194e1d1ff0eaa6e8eae066a5cd016a9572a5e00d6237ba2ce3d532ddd91fe67c86c4ad1dca2ac066e05ee3041d82b5db285f99e3fe2387b2b5e9267ea140d9964261aaa0671b268f8d9812c5d64397d13d91f908328df92d16a890569e1c122a8067560946ade5d2d5d15eed7d561bec1832660933aea125742ae6faea606790f98c704872e5cc7ad6d72d50dcee323e192d16f26735f39c34aa406755c51f7406e2d5c7979010f2a45d60b2163133ae39357d1ba06bea2067915a01097602e5c2b4a2c94c506673b1ee413a4553447a1760532a0067cd1899a2e812f5bdd1f14e34565533b1c65940dc4f6d2fe62d63a9e06808f32216fd7305b8ef99ba7453907d319e6947731ea239b9542fa9c06844f7c372704315b40e14e40527c292b176794e0984789b20ff95a9a068815f86b0116325af2ccc839e84b46b314e89549fcc13f8444b1a298068bde3d903126335aa4bdf09f2c6d4bf3126994e09b1ebf8939812e9606881347d49c5b325a56b0feb8e21fbc7b0fea94773a6f19c6f6865e940684476bb7b91d315a08a7d99595bad6a30d6b94e099385e0a4540569206881515dfcea13259baa46afb41487ea30aed1549f5265dd19ab35e90068be57852bbd833596ca2e4cc5f48e093086e15b3502027dfb6c9728e068fb6c3bc1e8534591eacdaba332af24b05ef1549fae46c2c8b9f3a8c068bdff96050023358d0c63aa162d8f1eb037095b3486b2b31d0e6728a068fbe3077249a345882e189e00050b3f300f1961c94fa3e80314c7a8806939d572ac87835583502a9f5543e530afe731685dea0e67356c3f68606977f4f6e9be13657e7299f1ecbfca582fbf416ef255d045493e1c684069b641d603860375799547a09195d3bdaf9759685e093c6de27f9de8206977d6957a01c36574b8b11a77544b9a2f6f716ef1f7eaa4d50820280069b69dad2021c37) else (if k < 63 then 0x7e99ef5ec07f64343c33f807a088cf195d3253037e061fa2df025b56127e497e19fbeac4e9c43179880b1ba82e449e3f477c06227392a82319137df90e3db0e08e07ec2efb07a089835622669b477a061fa2601cd744127da8a56f7fabb4eafc2c7a8735fae58aeaddd9bb78061cceb0755bb1117d583e0b464584893429fa87a088ce5a3b1251b376061fa2e0100cc9127d07dae674c3838f84277b8735fd053edcf5a1c774061ccd2f8bb428117cb77a97d47656f30c24fd07a0876341a0a8370b72061fa3e18f73a0127c671bb4ad6a332a8c227d880b110b87c3d6625b7006227b14977966137c16bfa93a9fdb3c7c1ffe08759947f3c61ea0736e0625534a31ab78147bc667e33bf06c29841d7f880b132e41d14ae3e36c0622798f62b7f4137b761464fa6362f69c1b00087597241534ebc4676a062554d1075576147b25c2547a4fcb45e41881080b13e5228e03b8f7680622790cbe65fa137ad5748ec7391b552c160187a092cb96658f8d8766061f9bbf6fd699127a852f659ce90621041383080b0f96de2ab66ea36406227c23c1813a137a34ed1d5b6e70389c110388758af1b1851da9e76206255d913aa2a31479e4af28694d15bffc0e83880b11c085d7543a836006227a949f85a613799476fb86b06e364c0c048875880da9c2c446675e06255fa809f0df147944478298786c7d14098588dffa00d37be16a0f5c062847e35ceb751578f41af26cedbed7640706094a6a7f9bde5483f75a062b312d856d771678a3f436f52c05737c048709b4d8140a5c4d7cf758062e1c97aa0958177853d4cb5d33fb749402088a1f420088f56ec3735606310aae2a7a27187803bb3e18bbae271bff888a89a8fdddceb1b143540633faebb0824e1977b3a4a19c11deaec3fd098af40e82cec0b5b47b520636ec3de95cb51a7763927052ebdd8c63fa8b0a89ab33779098f037500633f94b25c84d19771381b8a5f559312bf80c8a1f48a0ee783a8f874e063105cd22dab61876c3756f6fff64b053f58e0a89a8fc3c105116fb4c0633faee18b30a1976736d9726d33cfcabf30e0af4071f13438137e34a0636f1b3d31dad1a762368b63013b9a5ebf08f0b5e63c641405f2a4f480639e99314c6e11b75d365514c375dbbebee108bc8bfaf65cba9665746063ce1ff68756d1c758364e561fde1f163eb920c331a1c0d858392a344063fdb867d8c8a1d753371e797401fc1ebe9130bc8c66675898647d342063cdcfcc6cac71c74e38069353f2a3303e6940c33195c59271d565340063fdc160c30e81d749391ea7c510b7853e4158c9d6ad2683b48fab33e0642dc4f106c391e7443a4ec03eee4a11be1960c331a1c796d195c033c063fdb85dbc3711d73f3c0f4fda459f1a3df178c9d664eaf2f7afac73a0642dfb4a8a9951e73a3e48bfc6be77ca3dc970d07aeb9e268d07c5f380645e6be03677d1f735409a6a48f1b26fbda188c9d671083dd4e1e77360642df21e64a5d1e730431c97bd2b4a1ebd7998d07ad35cad89da80b340645e7e42f22a61f72b45b70d912cc7c9bd51b0c9d67d2c6db8d624f320642de8e7caf0d1e72648cb328dccc8d83d29b0d07a9685193a9a0ef300645eac88990bb1f7214bf7bbad9bd370bd01c8d71ea3abb324d93332e0648f79751e3f12071c4f9e7f660fc3b63cd9d8ddc273b500bca58132c064c0751192ea621717535dc344df16313cb1e0e466377e3b26c0b4b2a064f17a0f24fb1227125797ce6d5991213c89f8ddc2b118a5923afb728064c045f5eb0532170d5c3467afa796493c6208e46606372e3cfcd8326064f1a0004181a22708614c9da89326723c3a20ddc2eee700e101bb724064c01635ee2d42170366c80da220b858bc1230d7200933d3d6077d7220648e65f5af4a3206fe6cbff2aa4fabf6bbea40ddc2b0ac7990521f320064c0469da1bfc216f9731bbff5b74ee23bc258e4652630fdae4519f1e064f24e430ce7d226f479f4dda24325673b9a60eb075d0d513a1e4871c0652486fb5c104236ef81196696f2703dbb7270e4654be6a1c0008271a064f230a2ffbef226ea88ee97702be2f03b4a78eb0704b95ef50b9a31806524cca422c00236e590f66e4e7bc556bb2288e4656539a44b399c316064f21c98742d5226e0994a63dc1157e43afa98eb06deaa075234c631406524ead1c8a25236dba1b7c30bf3b38dbad2a8e46571ee75719f69b12064f212813efec226d6aa5804a84358d3baaab8ddc41ea419c7aedb710064bf25f63fda6216d1b344bfe8f90dd63a82d0e4654bb1a33e98cab0e064f230f72f1e0226ccbc97b9f6cac2fc3a5ad8eb06459fc62782a8b0c0652564ce3b67d236c7c63798db3b9b0d3a32f0f1a7191b7dc0db10b0a06558b770d89b5246c2d00ad4af120976ba0af8f847d2e8bda7684cf080658c1eafc8547256bdda2b42a3d465acb9e310f1a73fb48e36d336b06065589867402c2246b8e49911640c359939bb20eb06d330c480f7fbb0406524f2ef8dbe3236b3ef20b57b4d2307b99330f1a732c9e2b245b530206558a2d4b35c3246aef9f5f8eec5ee74b96b38eb06fa00729ce83a70006524d38de136623 else 0x89545f0b63a059462488de85f5480827be2dd013c206150604325b320e89034791ad61b29b44865f06602dfbb57a9d6c93c006179e8a1f98fb0f88b233fdb2e8777e2483e085f549fb05a0e3aaefbe061504c02652ac0e886121b6b87cfa326c816186602d553573be97d7bc06179ef669e2290f881017423293907df47ee306cb0cc62b058fb91bba061a3bb951bff51087bf14a7ce9adfb84c7c6406603142466c1b2333b806179c64c1f82d0f876e15fd615c9de7fc79e486cb0ace2fa858526bb6061a3d040bb10310871d1f38b6a1018bb477650735e06737a342c79fb4061ce03c9ea77c1186cc2c69db86c1df4c74e607a0b40557cd7ee4dfb2061f84c3c4b71312867b3c3ff768d40e447266880b8650fc79921473b006222a2aaff30f13862a4d68e2c58126346fe707a0b4aebf8acc6d57ae061f8453aa94d91285d96533264a909a6c6d68080b8300506560fa47ac06222c5d60f85c13858880fa76bdf063746ae808764f535ac8cd5cd7aa0624d5ba7610b3148537a21647851a05cc6869880b85aa908f45faefa806222a96d26bb91384e6c5ddadf8b821e465e988764dfd8ff29333f7a60624d69ea11289148495eafb34e5bee00c6369880b8655a0cbfa5ff7a406222a2483b9551384451ad1d0ca7068e460eb07a0c40a3c2136f14fa2061f7a128a41211283f4500a5fc9bf62ac5e6c0736046fd103c23b1fa0061cc8310124bd1183a387f5449e4619045bed06cb462e90d0e963379e061a1566c5ac60108352c3ed5f45819e2c596e07360269361a67e7af9c061cc98f3398ec118302013fab64a984cc56ed87a0bdf6c2a7f03b779a061f7e2cabf62e1282b14d8141ad9e591c546e873609e0db2f4e728b98061cc47d7936891182609dda6a8109c89451ef86cb57d6bcfbe7f73396061a09690bc4bb10820ff24d3ec99a82344f700660a7d974831420ef9406174cedf513ab0f81bf4c3ae946db7a544cf086cb551951e18febef92061a0b4980c64b10816eae67e53da62aa44a718660abf91d3fd911039006174a186ccae60f811e14b7bc5cc6e59447f286cb5307e44d64fa978e061a0cb678282d1080cd7dcaab8a17d1ac45730660ad5aa946f13d8f8c061749244b0c660f807ceb04095f15cb5442f386cb50f4acf98e87cb8a061a0e25e7b65710802c5dc95638f282a440750735f1c8b929bc732b88061cd513c1adf2117fdbd3560c6e1fbdc43df687a0913910ac421ca386061f9cf8baf49c127f8b55701cc89aef3c3b780735f80f663c63824b84061cd0b359ac34117f3ad8f06f27b2076438f786cb5f98dcced2db4b82061a03f0a13600107eea6373ba08533a1436788735f48de9fb9e88ff80061cd328a1d35511))))))
noncomputable def word (a j : Nat) : Nat := ((wordBlock ((if a < 4 then (if a < 2 then (if a < 1 then 0x0 else 0x8) else (if a < 3 then 0x10 else 0x18)) else (if a < 6 then (if a < 5 then 0x20 else 0x28) else (if a < 7 then 0x30 else 0x38))) + j / 64)) >>> (232 * (j % 64))) % (2^232)
structure State where
  m : Int
  h : Int
  dh : Int
  t : Int
  dt : Int
  s : Int
  deriving DecidableEq
noncomputable def state (a i : Nat) : State :=
  let u := word a i
  ⟨((u >>> 0) % 2^8 : Nat) + (-221 : Int), ((u >>> 8) % 2^57 : Nat) + (-10059200488600512 : Int), ((u >>> 65) % 2^9 : Nat) + (0 : Int), ((u >>> 74) % 2^69 : Nat) + (-404341190553150902406 : Int), ((u >>> 143) % 2^20 : Nat) + (0 : Int), ((u >>> 163) % 2^69 : Nat) + (0 : Int)⟩

noncomputable def beta (a : ℕ) : ℤ :=
  if a = 1 then 305704 else if a = 3 then 305702 else if a = 5 then 305708 else if a = 7 then 305699 else
    if a = 9 then 305712 else if a = 11 then 305710 else if a = 13 then 305703 else 305709

noncomputable def PP : ℤ := 2^56
noncomputable def C : ℤ := 86822723
noncomputable def DD : ℤ := C*PP*PP

structure Agg where
  m : ℤ
  h0 : ℤ
  h1 : ℤ
  t0 : ℤ
  t1 : ℤ
  num : ℤ
  absLog : ℤ

-- Class t of the divisors d (d % 16 = t, register index t/2); the cofactor class is a * inv % 16,
-- where inv is the inverse of t modulo 16.
noncomputable def part (a t inv d : ℕ) (l0 l1 : ℤ) (v : Agg) : Agg :=
  let k := rank (t/2) ((d+16-t)/16)
  let w := state (t/2) k
  let b := beta ((a*inv) % 16)
  ⟨v.m+w.m,v.h0+min ((l0-PP)*w.h) ((l1-PP)*w.h),
   v.h1+max ((l0-PP)*(w.h+w.dh)) ((l1-PP)*(w.h+w.dh)),
   v.t0+b*w.t,v.t1+b*(w.t+w.dt),v.num+(k : ℤ),v.absLog+w.s⟩

def inv16 (t : ℕ) : ℕ :=
  if t = 3 then 11 else if t = 5 then 13 else if t = 11 then 3 else if t = 13 then 5 else t

noncomputable def agg (a d : ℕ) (l0 l1 : ℤ) : Agg :=
  let v := part a 1 (inv16 1) d l0 l1 ⟨0,0,0,0,0,0,0⟩
  let v := part a 3 (inv16 3) d l0 l1 v
  let v := part a 5 (inv16 5) d l0 l1 v
  let v := part a 7 (inv16 7) d l0 l1 v
  let v := part a 9 (inv16 9) d l0 l1 v
  let v := part a 11 (inv16 11) d l0 l1 v
  let v := part a 13 (inv16 13) d l0 l1 v
  part a 15 (inv16 15) d l0 l1 v

noncomputable def long (x a : ℕ) (l0 l1 : ℤ) : ℤ × ℤ :=
  let v := agg a (x/16000000) l0 l1
  let err := 88*((2*l1-1195298523793788101)*v.num-v.absLog)*C*PP
  let base := 1658880*16000000*v.m*PP*PP
  (1658880*(x : ℤ)*v.h0+base-err-v.t1*C*PP, 1658880*(x : ℤ)*v.h1+base+err-v.t0*C*PP)

end ModSixteenGridLongData

namespace ModSixteenGridLongAdapter
open ModSixteenGridBridge

def raw : Bounds := fun i c => ModSixteenGridLongData.long (xAt i) (residue c)
  (logHi i-2^29) (logHi i)

abbrev State16 := ModSixteenGridLongData.State

-- Class sums of one register snapshot. The two weighted sums are reduced to the
-- largest and the smallest value over the eight residues.
structure Summary where
  m : ℤ
  h : ℤ
  pos : ℤ
  hd : ℤ
  neg : ℤ
  s : ℤ
  t1 : ℤ
  t0 : ℤ

def dot (b1 b2 b3 b4 b5 b6 b7 b8 v1 v2 v3 v4 v5 v6 v7 v8 : ℤ) : ℤ := b1*v1+b2*v2+b3*v3+b4*v4+b5*v5+b6*v6+b7*v7+b8*v8

def summary (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : Summary :=
  ⟨w1.m+w2.m+w3.m+w4.m+w5.m+w6.m+w7.m+w8.m,
   w1.h+w2.h+w3.h+w4.h+w5.h+w6.h+w7.h+w8.h,
   max w1.h 0+max w2.h 0+max w3.h 0+max w4.h 0+max w5.h 0+max w6.h 0+max w7.h 0+max w8.h 0,
   (w1.h+w1.dh)+(w2.h+w2.dh)+(w3.h+w3.dh)+(w4.h+w4.dh)+(w5.h+w5.dh)+(w6.h+w6.dh)+(w7.h+w7.dh)+(w8.h+w8.dh),
   min (w1.h+w1.dh) 0+min (w2.h+w2.dh) 0+min (w3.h+w3.dh) 0+min (w4.h+w4.dh) 0+min (w5.h+w5.dh) 0+min (w6.h+w6.dh) 0+min (w7.h+w7.dh) 0+min (w8.h+w8.dh) 0,
   w1.s+w2.s+w3.s+w4.s+w5.s+w6.s+w7.s+w8.s,
   (max (max (max (dot 305704 305710 305703 305699 305712 305702 305708 305709 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305702 305704 305699 305708 305710 305712 305709 305703 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt))) (max (dot 305708 305699 305704 305702 305703 305709 305712 305710 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305699 305703 305710 305704 305709 305708 305702 305712 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)))) (max (max (dot 305712 305702 305708 305709 305704 305710 305703 305699 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305710 305712 305709 305703 305702 305704 305699 305708 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt))) (max (dot 305703 305709 305712 305710 305708 305699 305704 305702 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305709 305708 305702 305712 305699 305703 305710 305704 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt))))),
   (min (min (min (dot 305704 305710 305703 305699 305712 305702 305708 305709 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305702 305704 305699 305708 305710 305712 305709 305703 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t)) (min (dot 305708 305699 305704 305702 305703 305709 305712 305710 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305699 305703 305710 305704 305709 305708 305702 305712 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t))) (min (min (dot 305712 305702 305708 305709 305704 305710 305703 305699 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305710 305712 305709 305703 305702 305704 305699 305708 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t)) (min (dot 305703 305709 305712 305710 305708 305699 305704 305702 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305709 305708 305702 305712 305699 305703 305710 305704 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t))))⟩

def J (d t : ℕ) : ℕ := (d+16-t)/16

def stOf (u : ℕ) : State16 :=
  ⟨((u >>> 0) % 2^8 : Nat) + (-221 : Int), ((u >>> 8) % 2^57 : Nat) + (-10059200488600512 : Int), ((u >>> 65) % 2^9 : Nat) + (0 : Int), ((u >>> 74) % 2^69 : Nat) + (-404341190553150902406 : Int), ((u >>> 143) % 2^20 : Nat) + (0 : Int), ((u >>> 163) % 2^69 : Nat) + (0 : Int)⟩

theorem state_eq (a i : ℕ) : ModSixteenGridLongData.state a i = stOf (ModSixteenGridLongData.word a i) := rfl

def partR (a inv k : ℕ) (w : State16) (l0 l1 : ℤ) (v : ModSixteenGridLongData.Agg) :
    ModSixteenGridLongData.Agg :=
  let b := ModSixteenGridLongData.beta ((a*inv) % 16)
  ⟨v.m+w.m,v.h0+min ((l0-ModSixteenGridLongData.PP)*w.h) ((l1-ModSixteenGridLongData.PP)*w.h),
   v.h1+max ((l0-ModSixteenGridLongData.PP)*(w.h+w.dh)) ((l1-ModSixteenGridLongData.PP)*(w.h+w.dh)),
   v.t0+b*w.t,v.t1+b*(w.t+w.dt),v.num+(k : ℤ),v.absLog+w.s⟩

theorem part_eq (a t inv d k : ℕ) (w : State16) (l0 l1 : ℤ) (v : ModSixteenGridLongData.Agg)
    (hk : ModSixteenGridLongData.rank (t/2) ((d+16-t)/16) = k) (hw : ModSixteenGridLongData.state (t/2) k = w) :
    ModSixteenGridLongData.part a t inv d l0 l1 v = partR a inv k w l0 l1 v := by
  unfold ModSixteenGridLongData.part partR
  simp only [hk,hw]

theorem agg_eq (a d k1 k2 k3 k4 k5 k6 k7 k8 : ℕ) (w1 w2 w3 w4 w5 w6 w7 w8 : State16) (l0 l1 : ℤ)
    (a1 : ModSixteenGridLongData.rank 0 (J d 1) = k1) (b1 : ModSixteenGridLongData.state 0 k1 = w1)
    (a2 : ModSixteenGridLongData.rank 1 (J d 3) = k2) (b2 : ModSixteenGridLongData.state 1 k2 = w2)
    (a3 : ModSixteenGridLongData.rank 2 (J d 5) = k3) (b3 : ModSixteenGridLongData.state 2 k3 = w3)
    (a4 : ModSixteenGridLongData.rank 3 (J d 7) = k4) (b4 : ModSixteenGridLongData.state 3 k4 = w4)
    (a5 : ModSixteenGridLongData.rank 4 (J d 9) = k5) (b5 : ModSixteenGridLongData.state 4 k5 = w5)
    (a6 : ModSixteenGridLongData.rank 5 (J d 11) = k6) (b6 : ModSixteenGridLongData.state 5 k6 = w6)
    (a7 : ModSixteenGridLongData.rank 6 (J d 13) = k7) (b7 : ModSixteenGridLongData.state 6 k7 = w7)
    (a8 : ModSixteenGridLongData.rank 7 (J d 15) = k8) (b8 : ModSixteenGridLongData.state 7 k8 = w8) :
    ModSixteenGridLongData.agg a d l0 l1 =
    (partR a 15 k8 w8 l0 l1 (partR a 5 k7 w7 l0 l1 (partR a 3 k6 w6 l0 l1 (partR a 9 k5 w5 l0 l1 (partR a 7 k4 w4 l0 l1 (partR a 13 k3 w3 l0 l1 (partR a 11 k2 w2 l0 l1 (partR a 1 k1 w1 l0 l1 ⟨0,0,0,0,0,0,0⟩)))))))) := by
  show (ModSixteenGridLongData.part a 15 15 d l0 l1 (ModSixteenGridLongData.part a 13 5 d l0 l1 (ModSixteenGridLongData.part a 11 3 d l0 l1 (ModSixteenGridLongData.part a 9 9 d l0 l1 (ModSixteenGridLongData.part a 7 7 d l0 l1 (ModSixteenGridLongData.part a 5 13 d l0 l1 (ModSixteenGridLongData.part a 3 11 d l0 l1 (ModSixteenGridLongData.part a 1 1 d l0 l1 ⟨0,0,0,0,0,0,0⟩)))))))) = _
  rw [part_eq a 1 1 d k1 w1 l0 l1 _ a1 b1,
      part_eq a 3 11 d k2 w2 l0 l1 _ a2 b2,
      part_eq a 5 13 d k3 w3 l0 l1 _ a3 b3,
      part_eq a 7 7 d k4 w4 l0 l1 _ a4 b4,
      part_eq a 9 9 d k5 w5 l0 l1 _ a5 b5,
      part_eq a 11 3 d k6 w6 l0 l1 _ a6 b6,
      part_eq a 13 5 d k7 w7 l0 l1 _ a7 b7,
      part_eq a 15 15 d k8 w8 l0 l1 _ a8 b8]

theorem low_factor (l h : ℤ) :
    min ((l-2^29-ModSixteenGridLongData.PP)*h) ((l-ModSixteenGridLongData.PP)*h) =
    (l-ModSixteenGridLongData.PP)*h-2^29*max h 0 := by
  rw [sub_right_comm l,sub_mul,mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤2^29),mul_zero]
  simpa only [sub_zero] using min_sub_sub_left ((l-ModSixteenGridLongData.PP)*h) (2^29*h) 0

theorem high_factor (l h : ℤ) :
    max ((l-2^29-ModSixteenGridLongData.PP)*h) ((l-ModSixteenGridLongData.PP)*h) =
    (l-ModSixteenGridLongData.PP)*h-2^29*min h 0 := by
  rw [sub_right_comm l,sub_mul,mul_min_of_nonneg _ _ (by decide : (0:ℤ)≤2^29),mul_zero]
  simpa only [sub_zero] using max_sub_sub_left ((l-ModSixteenGridLongData.PP)*h) (2^29*h) 0

theorem fields (a k1 k2 k3 k4 k5 k6 k7 k8 : ℕ) (w1 w2 w3 w4 w5 w6 w7 w8 : State16) (L : ℤ) :
    let v := (partR a 15 k8 w8 (L-2^29) L (partR a 5 k7 w7 (L-2^29) L (partR a 3 k6 w6 (L-2^29) L (partR a 9 k5 w5 (L-2^29) L (partR a 7 k4 w4 (L-2^29) L (partR a 13 k3 w3 (L-2^29) L (partR a 11 k2 w2 (L-2^29) L (partR a 1 k1 w1 (L-2^29) L ⟨0,0,0,0,0,0,0⟩))))))))

    let b := fun inv => ModSixteenGridLongData.beta ((a*inv) % 16)
    let sm := summary w1 w2 w3 w4 w5 w6 w7 w8
    v.m = sm.m ∧ v.h0 = (L-ModSixteenGridLongData.PP)*sm.h-2^29*sm.pos ∧
    v.h1 = (L-ModSixteenGridLongData.PP)*sm.hd-2^29*sm.neg ∧
    v.num = ((k1+k2+k3+k4+k5+k6+k7+k8 : ℕ) : ℤ) ∧ v.absLog = sm.s ∧
    v.t0 = dot (b 1) (b 11) (b 13) (b 7) (b 9) (b 3) (b 5) (b 15) w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t ∧
    v.t1 = dot (b 1) (b 11) (b 13) (b 7) (b 9) (b 3) (b 5) (b 15) (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt) := by
  simp only [partR,summary,low_factor,high_factor,dot]
  refine ⟨by ring,by ring,by ring,by push_cast; ring,by ring,by ring,by ring⟩

theorem t_bounds (c : Fin 8) (w1 w2 w3 w4 w5 w6 w7 w8 : State16) :
    let b := fun inv => ModSixteenGridLongData.beta ((residue c*inv) % 16)
    dot (b 1) (b 11) (b 13) (b 7) (b 9) (b 3) (b 5) (b 15) (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt) ≤
      (summary w1 w2 w3 w4 w5 w6 w7 w8).t1 ∧
    (summary w1 w2 w3 w4 w5 w6 w7 w8).t0 ≤ dot (b 1) (b 11) (b 13) (b 7) (b 9) (b 3) (b 5) (b 15) w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t := by
  fin_cases c
  · exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  · exact ⟨le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  · exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  · exact ⟨le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  · exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  · exact ⟨le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  · exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  · exact ⟨le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩

-- Natural-number form of the node test constants. Every field is computed once per
-- register change; the flag records that the two sums of h stay nonnegative.
structure Coef where
  e1 : ℕ
  e2 : ℕ
  e3p : ℕ
  e3n : ℕ
  f1 : ℕ
  f2 : ℕ
  f3p : ℕ
  f3n : ℕ
  g : ℕ
  ok : Bool

def fm (u : ℕ) : ℕ := (u >>> 0) % 2^8
def fh (u : ℕ) : ℕ := (u >>> 8) % 2^57
def fdh (u : ℕ) : ℕ := (u >>> 65) % 2^9
def ft (u : ℕ) : ℕ := (u >>> 74) % 2^69
def fdt (u : ℕ) : ℕ := (u >>> 143) % 2^20
def fs (u : ℕ) : ℕ := (u >>> 163) % 2^69

def dotN (b1 b2 b3 b4 b5 b6 b7 b8 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ) : ℕ := b1*v1+b2*v2+b3*v3+b4*v4+b5*v5+b6*v6+b7*v7+b8*v8

def mkCoef (n H HD POS NEG M S T1 T0 : ℕ) : Coef :=
  ⟨1658880*(H-80473603908804096),890604418498560*POS,
   (137814358602980077702666716009866125639680000000*M+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+6186641023777775493838503937623849057096794684522496)-
   (243655786010068777378314753905443310130954240000000+6256236527201468681289728*T1),
   (243655786010068777378314753905443310130954240000000+6256236527201468681289728*T1)-
   (137814358602980077702666716009866125639680000000*M+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+6186641023777775493838503937623849057096794684522496),
   1658880*(HD-80473603908804096),890604418498560*NEG,
   (137814358602980077702666716009866125639680000000*M+6186641023777775493838503937623849057096794684522496)-
   (243655786010068777378314753905443310130954240000000+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+6256236527201468681289728*T0),
   (243655786010068777378314753905443310130954240000000+658070185121244803644920328851524844953534464*n+
     550548814393729243953496064*S+6256236527201468681289728*T0)-
   (137814358602980077702666716009866125639680000000*M+6186641023777775493838503937623849057096794684522496),
   1101097628787458487906992128*n,
   Nat.ble 80473603908804096 H && Nat.ble 80473603908804096 HD⟩

def sumH (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  fh u1+fh u2+fh u3+fh u4+fh u5+fh u6+fh u7+fh u8
def sumHD (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  (fh u1+fdh u1)+(fh u2+fdh u2)+(fh u3+fdh u3)+(fh u4+fdh u4)+(fh u5+fdh u5)+(fh u6+fdh u6)+(fh u7+fdh u7)+(fh u8+fdh u8)
def sumPos (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  (fh u1-10059200488600512)+(fh u2-10059200488600512)+(fh u3-10059200488600512)+(fh u4-10059200488600512)+(fh u5-10059200488600512)+(fh u6-10059200488600512)+(fh u7-10059200488600512)+(fh u8-10059200488600512)
def sumNeg (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  (10059200488600512-(fh u1+fdh u1))+(10059200488600512-(fh u2+fdh u2))+(10059200488600512-(fh u3+fdh u3))+(10059200488600512-(fh u4+fdh u4))+(10059200488600512-(fh u5+fdh u5))+(10059200488600512-(fh u6+fdh u6))+(10059200488600512-(fh u7+fdh u7))+(10059200488600512-(fh u8+fdh u8))
def sumM (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  fm u1+fm u2+fm u3+fm u4+fm u5+fm u6+fm u7+fm u8
def sumS (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  fs u1+fs u2+fs u3+fs u4+fs u5+fs u6+fs u7+fs u8
def topT (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  (max (max (max (dotN 305704 305710 305703 305699 305712 305702 305708 305709 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8)) (dotN 305702 305704 305699 305708 305710 305712 305709 305703 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8))) (max (dotN 305708 305699 305704 305702 305703 305709 305712 305710 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8)) (dotN 305699 305703 305710 305704 305709 305708 305702 305712 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8)))) (max (max (dotN 305712 305702 305708 305709 305704 305710 305703 305699 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8)) (dotN 305710 305712 305709 305703 305702 305704 305699 305708 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8))) (max (dotN 305703 305709 305712 305710 305708 305699 305704 305702 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8)) (dotN 305709 305708 305702 305712 305699 305703 305710 305704 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8)))))
def botT (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ :=
  (min (min (min (dotN 305704 305710 305703 305699 305712 305702 305708 305709 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8)) (dotN 305702 305704 305699 305708 305710 305712 305709 305703 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8))) (min (dotN 305708 305699 305704 305702 305703 305709 305712 305710 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8)) (dotN 305699 305703 305710 305704 305709 305708 305702 305712 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8)))) (min (min (dotN 305712 305702 305708 305709 305704 305710 305703 305699 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8)) (dotN 305710 305712 305709 305703 305702 305704 305699 305708 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8))) (min (dotN 305703 305709 305712 305710 305708 305699 305704 305702 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8)) (dotN 305709 305708 305702 305712 305699 305703 305710 305704 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8)))))

def coefN (n u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : Coef :=
  mkCoef n (sumH u1 u2 u3 u4 u5 u6 u7 u8) (sumHD u1 u2 u3 u4 u5 u6 u7 u8) (sumPos u1 u2 u3 u4 u5 u6 u7 u8) (sumNeg u1 u2 u3 u4 u5 u6 u7 u8)
    (sumM u1 u2 u3 u4 u5 u6 u7 u8) (sumS u1 u2 u3 u4 u5 u6 u7 u8) (topT u1 u2 u3 u4 u5 u6 u7 u8) (botT u1 u2 u3 u4 u5 u6 u7 u8)

theorem stOf_m (u : ℕ) : (stOf u).m = (fm u : ℤ)+(-221) := rfl
theorem stOf_h (u : ℕ) : (stOf u).h = (fh u : ℤ)+(-10059200488600512) := rfl
theorem stOf_dh (u : ℕ) : (stOf u).dh = (fdh u : ℤ)+0 := rfl
theorem stOf_t (u : ℕ) : (stOf u).t = (ft u : ℤ)+(-404341190553150902406) := rfl
theorem stOf_dt (u : ℕ) : (stOf u).dt = (fdt u : ℤ)+0 := rfl
theorem stOf_s (u : ℕ) : (stOf u).s = (fs u : ℤ)+0 := rfl

theorem pos_term (a : ℕ) : max ((a:ℤ)+(-10059200488600512)) 0 = ((a-10059200488600512 : ℕ) : ℤ) := by
  omega

theorem neg_term (a b : ℕ) :
    min ((a:ℤ)+(-10059200488600512)+((b:ℤ)+0)) 0 = -((10059200488600512-(a+b) : ℕ) : ℤ) := by
  omega

theorem diff_nat (a b : ℕ) : ((a-b : ℕ) : ℤ)-((b-a : ℕ) : ℤ) = (a:ℤ)-b := by
  omega



theorem mkCoef_spec (n H HD POS NEG M S T1 T0 : ℕ) (ok : (mkCoef n H HD POS NEG M S T1 T0).ok = true) :
    let f := mkCoef n H HD POS NEG M S T1 T0
    (f.e1 : ℤ) = 1658880*((H:ℤ)-80473603908804096) ∧ (f.e2 : ℤ) = 890604418498560*(POS:ℤ) ∧
    (f.e3p : ℤ)-f.e3n = 137814358602980077702666716009866125639680000000*(M:ℤ)+
      658070185121244803644920328851524844953534464*(n:ℤ)+550548814393729243953496064*(S:ℤ)+
      6186641023777775493838503937623849057096794684522496-
      243655786010068777378314753905443310130954240000000-6256236527201468681289728*(T1:ℤ) ∧
    (f.f1 : ℤ) = 1658880*((HD:ℤ)-80473603908804096) ∧ (f.f2 : ℤ) = 890604418498560*(NEG:ℤ) ∧
    (f.f3p : ℤ)-f.f3n = 137814358602980077702666716009866125639680000000*(M:ℤ)+
      6186641023777775493838503937623849057096794684522496-
      243655786010068777378314753905443310130954240000000-
      658070185121244803644920328851524844953534464*(n:ℤ)-550548814393729243953496064*(S:ℤ)-
      6256236527201468681289728*(T0:ℤ) ∧
    (f.g : ℤ) = 1101097628787458487906992128*(n:ℤ) := by
  have hok : (mkCoef n H HD POS NEG M S T1 T0).ok =
      (Nat.ble 80473603908804096 H && Nat.ble 80473603908804096 HD) := rfl
  rw [hok,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at ok
  intro f
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · show ((1658880*(H-80473603908804096) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub ok.1]
    ring
  · show ((890604418498560*POS : ℕ) : ℤ) = _
    push_cast
    ring
  · show (((_:ℕ)-(_:ℕ) : ℕ) : ℤ)-(((_:ℕ)-(_:ℕ) : ℕ) : ℤ) = _
    rw [diff_nat]
    push_cast
    ring
  · show ((1658880*(HD-80473603908804096) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub ok.2]
    ring
  · show ((890604418498560*NEG : ℕ) : ℤ) = _
    push_cast
    ring
  · show (((_:ℕ)-(_:ℕ) : ℕ) : ℤ)-(((_:ℕ)-(_:ℕ) : ℕ) : ℤ) = _
    rw [diff_nat]
    push_cast
    ring
  · show ((1101097628787458487906992128*n : ℕ) : ℤ) = _
    push_cast
    ring

theorem summary_m (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).m =
  w1.m+w2.m+w3.m+w4.m+w5.m+w6.m+w7.m+w8.m := rfl
theorem summary_h (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).h =
  w1.h+w2.h+w3.h+w4.h+w5.h+w6.h+w7.h+w8.h := rfl
theorem summary_pos (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).pos =
  max w1.h 0+max w2.h 0+max w3.h 0+max w4.h 0+max w5.h 0+max w6.h 0+max w7.h 0+max w8.h 0 := rfl
theorem summary_hd (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).hd =
  (w1.h+w1.dh)+(w2.h+w2.dh)+(w3.h+w3.dh)+(w4.h+w4.dh)+(w5.h+w5.dh)+(w6.h+w6.dh)+(w7.h+w7.dh)+(w8.h+w8.dh) := rfl
theorem summary_neg (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).neg =
  min (w1.h+w1.dh) 0+min (w2.h+w2.dh) 0+min (w3.h+w3.dh) 0+min (w4.h+w4.dh) 0+min (w5.h+w5.dh) 0+min (w6.h+w6.dh) 0+min (w7.h+w7.dh) 0+min (w8.h+w8.dh) 0 := rfl
theorem summary_s (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).s =
  w1.s+w2.s+w3.s+w4.s+w5.s+w6.s+w7.s+w8.s := rfl
theorem summary_t1 (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).t1 =
  (max (max (max (dot 305704 305710 305703 305699 305712 305702 305708 305709 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305702 305704 305699 305708 305710 305712 305709 305703 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt))) (max (dot 305708 305699 305704 305702 305703 305709 305712 305710 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305699 305703 305710 305704 305709 305708 305702 305712 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)))) (max (max (dot 305712 305702 305708 305709 305704 305710 305703 305699 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305710 305712 305709 305703 305702 305704 305699 305708 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt))) (max (dot 305703 305709 305712 305710 305708 305699 305704 305702 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt)) (dot 305709 305708 305702 305712 305699 305703 305710 305704 (w1.t+w1.dt) (w2.t+w2.dt) (w3.t+w3.dt) (w4.t+w4.dt) (w5.t+w5.dt) (w6.t+w6.dt) (w7.t+w7.dt) (w8.t+w8.dt))))) := rfl
theorem summary_t0 (w1 w2 w3 w4 w5 w6 w7 w8 : State16) : (summary w1 w2 w3 w4 w5 w6 w7 w8).t0 =
  (min (min (min (dot 305704 305710 305703 305699 305712 305702 305708 305709 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305702 305704 305699 305708 305710 305712 305709 305703 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t)) (min (dot 305708 305699 305704 305702 305703 305709 305712 305710 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305699 305703 305710 305704 305709 305708 305702 305712 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t))) (min (min (dot 305712 305702 305708 305709 305704 305710 305703 305699 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305710 305712 305709 305703 305702 305704 305699 305708 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t)) (min (dot 305703 305709 305712 305710 305708 305699 305704 305702 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t) (dot 305709 305708 305702 305712 305699 305703 305710 305704 w1.t w2.t w3.t w4.t w5.t w6.t w7.t w8.t)))) := rfl

theorem tdt_eq (u : ℕ) : (stOf u).t+(stOf u).dt = ((ft u+fdt u : ℕ) : ℤ)+(-404341190553150902406) := by
  rw [stOf_t,stOf_dt]
  push_cast
  ring

theorem doff (b1 b2 b3 b4 b5 b6 b7 b8 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ) (c : ℤ) :
    dot (b1:ℤ) (b2:ℤ) (b3:ℤ) (b4:ℤ) (b5:ℤ) (b6:ℤ) (b7:ℤ) (b8:ℤ) ((v1:ℤ)+c) ((v2:ℤ)+c) ((v3:ℤ)+c) ((v4:ℤ)+c) ((v5:ℤ)+c) ((v6:ℤ)+c) ((v7:ℤ)+c) ((v8:ℤ)+c) =
    (dotN b1 b2 b3 b4 b5 b6 b7 b8 v1 v2 v3 v4 v5 v6 v7 v8 : ℤ)+((b1+b2+b3+b4+b5+b6+b7+b8 : ℕ) : ℤ)*c := by
  unfold dot dotN
  push_cast
  ring

theorem summary_spec (u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) :
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).m = (sumM u1 u2 u3 u4 u5 u6 u7 u8 : ℤ)-1768 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).h = (sumH u1 u2 u3 u4 u5 u6 u7 u8 : ℤ)-80473603908804096 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).pos = (sumPos u1 u2 u3 u4 u5 u6 u7 u8 : ℤ) ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).hd = (sumHD u1 u2 u3 u4 u5 u6 u7 u8 : ℤ)-80473603908804096 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).neg = -(sumNeg u1 u2 u3 u4 u5 u6 u7 u8 : ℤ) ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).s = (sumS u1 u2 u3 u4 u5 u6 u7 u8 : ℤ) ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).t1 = (topT u1 u2 u3 u4 u5 u6 u7 u8 : ℤ)-404341190553150902406*2445647 ∧
    (summary (stOf u1) (stOf u2) (stOf u3) (stOf u4) (stOf u5) (stOf u6) (stOf u7) (stOf u8)).t0 = (botT u1 u2 u3 u4 u5 u6 u7 u8 : ℤ)-404341190553150902406*2445647 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [summary_m,stOf_m,stOf_m,stOf_m,stOf_m,stOf_m,stOf_m,stOf_m,stOf_m]
    unfold sumM
    push_cast
    ring
  · rw [summary_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h]
    unfold sumH
    push_cast
    ring
  · rw [summary_pos,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,pos_term,pos_term,pos_term,pos_term,pos_term,pos_term,pos_term,pos_term]
    unfold sumPos
    push_cast
    ring
  · rw [summary_hd,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh]
    unfold sumHD
    push_cast
    ring
  · rw [summary_neg,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_h,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,stOf_dh,
      neg_term,neg_term,neg_term,neg_term,neg_term,neg_term,neg_term,neg_term]
    unfold sumNeg
    push_cast
    ring
  · rw [summary_s,stOf_s,stOf_s,stOf_s,stOf_s,stOf_s,stOf_s,stOf_s,stOf_s]
    unfold sumS
    push_cast
    ring
  · rw [summary_t1,tdt_eq,tdt_eq,tdt_eq,tdt_eq,tdt_eq,tdt_eq,tdt_eq,tdt_eq]
    have e0 : dot 305704 305710 305703 305699 305712 305702 305708 305709 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305704 305710 305703 305699 305712 305702 305708 305709 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305704 305710 305703 305699 305712 305702 305708 305709 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e1 : dot 305702 305704 305699 305708 305710 305712 305709 305703 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305702 305704 305699 305708 305710 305712 305709 305703 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305702 305704 305699 305708 305710 305712 305709 305703 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e2 : dot 305708 305699 305704 305702 305703 305709 305712 305710 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305708 305699 305704 305702 305703 305709 305712 305710 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305708 305699 305704 305702 305703 305709 305712 305710 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e3 : dot 305699 305703 305710 305704 305709 305708 305702 305712 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305699 305703 305710 305704 305709 305708 305702 305712 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305699 305703 305710 305704 305709 305708 305702 305712 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e4 : dot 305712 305702 305708 305709 305704 305710 305703 305699 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305712 305702 305708 305709 305704 305710 305703 305699 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305712 305702 305708 305709 305704 305710 305703 305699 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e5 : dot 305710 305712 305709 305703 305702 305704 305699 305708 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305710 305712 305709 305703 305702 305704 305699 305708 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305710 305712 305709 305703 305702 305704 305699 305708 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e6 : dot 305703 305709 305712 305710 305708 305699 305704 305702 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305703 305709 305712 305710 305708 305699 305704 305702 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305703 305709 305712 305710 305708 305699 305704 305702 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    have e7 : dot 305709 305708 305702 305712 305699 305703 305710 305704 (((ft u1+fdt u1 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u2+fdt u2 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u3+fdt u3 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u4+fdt u4 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u5+fdt u5 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u6+fdt u6 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u7+fdt u7 : ℕ) : ℤ)+(-404341190553150902406)) (((ft u8+fdt u8 : ℕ) : ℤ)+(-404341190553150902406)) = (dotN 305709 305708 305702 305712 305699 305703 305710 305704 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305709 305708 305702 305712 305699 305703 305710 305704 (ft u1+fdt u1) (ft u2+fdt u2) (ft u3+fdt u3) (ft u4+fdt u4) (ft u5+fdt u5) (ft u6+fdt u6) (ft u7+fdt u7) (ft u8+fdt u8) (-404341190553150902406)
    rw [e0,e1,e2,e3,e4,e5,e6,e7,max_add_add_right,max_add_add_right,max_add_add_right,max_add_add_right,max_add_add_right,max_add_add_right,max_add_add_right]
    simp only [topT]
    push_cast [Nat.cast_max]
    rfl
  · rw [summary_t0,stOf_t,stOf_t,stOf_t,stOf_t,stOf_t,stOf_t,stOf_t,stOf_t]
    have e0 : dot 305704 305710 305703 305699 305712 305702 305708 305709 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305704 305710 305703 305699 305712 305702 305708 305709 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305704 305710 305703 305699 305712 305702 305708 305709 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e1 : dot 305702 305704 305699 305708 305710 305712 305709 305703 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305702 305704 305699 305708 305710 305712 305709 305703 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305702 305704 305699 305708 305710 305712 305709 305703 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e2 : dot 305708 305699 305704 305702 305703 305709 305712 305710 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305708 305699 305704 305702 305703 305709 305712 305710 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305708 305699 305704 305702 305703 305709 305712 305710 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e3 : dot 305699 305703 305710 305704 305709 305708 305702 305712 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305699 305703 305710 305704 305709 305708 305702 305712 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305699 305703 305710 305704 305709 305708 305702 305712 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e4 : dot 305712 305702 305708 305709 305704 305710 305703 305699 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305712 305702 305708 305709 305704 305710 305703 305699 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305712 305702 305708 305709 305704 305710 305703 305699 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e5 : dot 305710 305712 305709 305703 305702 305704 305699 305708 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305710 305712 305709 305703 305702 305704 305699 305708 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305710 305712 305709 305703 305702 305704 305699 305708 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e6 : dot 305703 305709 305712 305710 305708 305699 305704 305702 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305703 305709 305712 305710 305708 305699 305704 305702 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305703 305709 305712 305710 305708 305699 305704 305702 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    have e7 : dot 305709 305708 305702 305712 305699 305703 305710 305704 ((ft u1 : ℤ)+(-404341190553150902406)) ((ft u2 : ℤ)+(-404341190553150902406)) ((ft u3 : ℤ)+(-404341190553150902406)) ((ft u4 : ℤ)+(-404341190553150902406)) ((ft u5 : ℤ)+(-404341190553150902406)) ((ft u6 : ℤ)+(-404341190553150902406)) ((ft u7 : ℤ)+(-404341190553150902406)) ((ft u8 : ℤ)+(-404341190553150902406)) = (dotN 305709 305708 305702 305712 305699 305703 305710 305704 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) : ℤ)+(-404341190553150902406*2445647) :=
      doff 305709 305708 305702 305712 305699 305703 305710 305704 (ft u1) (ft u2) (ft u3) (ft u4) (ft u5) (ft u6) (ft u7) (ft u8) (-404341190553150902406)
    rw [e0,e1,e2,e3,e4,e5,e6,e7,min_add_add_right,min_add_add_right,min_add_add_right,min_add_add_right,min_add_add_right,min_add_add_right,min_add_add_right]
    simp only [botT]
    push_cast [Nat.cast_min]
    rfl


structure Reg where
  d : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  k5 : ℕ
  k6 : ℕ
  k7 : ℕ
  k8 : ℕ
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  u4 : ℕ
  u5 : ℕ
  u6 : ℕ
  u7 : ℕ
  u8 : ℕ
  cf : Coef

def ksum (k1 k2 k3 k4 k5 k6 k7 k8 : ℕ) : ℕ := k1+k2+k3+k4+k5+k6+k7+k8

def RegInv (r : Reg) : Prop :=
  r.d ≤ 25288 ∧
  ModSixteenGridLongData.rank 0 (J r.d 1) = r.k1 ∧ ModSixteenGridLongData.word 0 r.k1 = r.u1 ∧
  ModSixteenGridLongData.rank 1 (J r.d 3) = r.k2 ∧ ModSixteenGridLongData.word 1 r.k2 = r.u2 ∧
  ModSixteenGridLongData.rank 2 (J r.d 5) = r.k3 ∧ ModSixteenGridLongData.word 2 r.k3 = r.u3 ∧
  ModSixteenGridLongData.rank 3 (J r.d 7) = r.k4 ∧ ModSixteenGridLongData.word 3 r.k4 = r.u4 ∧
  ModSixteenGridLongData.rank 4 (J r.d 9) = r.k5 ∧ ModSixteenGridLongData.word 4 r.k5 = r.u5 ∧
  ModSixteenGridLongData.rank 5 (J r.d 11) = r.k6 ∧ ModSixteenGridLongData.word 5 r.k6 = r.u6 ∧
  ModSixteenGridLongData.rank 6 (J r.d 13) = r.k7 ∧ ModSixteenGridLongData.word 6 r.k7 = r.u7 ∧
  ModSixteenGridLongData.rank 7 (J r.d 15) = r.k8 ∧ ModSixteenGridLongData.word 7 r.k8 = r.u8 ∧
  r.cf = coefN (ksum r.k1 r.k2 r.k3 r.k4 r.k5 r.k6 r.k7 r.k8) r.u1 r.u2 r.u3 r.u4 r.u5 r.u6 r.u7 r.u8

def regAt (D : ℕ) : Reg :=
  let k1 := ModSixteenGridLongData.rank 0 (J D 1)
  let k2 := ModSixteenGridLongData.rank 1 (J D 3)
  let k3 := ModSixteenGridLongData.rank 2 (J D 5)
  let k4 := ModSixteenGridLongData.rank 3 (J D 7)
  let k5 := ModSixteenGridLongData.rank 4 (J D 9)
  let k6 := ModSixteenGridLongData.rank 5 (J D 11)
  let k7 := ModSixteenGridLongData.rank 6 (J D 13)
  let k8 := ModSixteenGridLongData.rank 7 (J D 15)
  let u1 := ModSixteenGridLongData.word 0 k1
  let u2 := ModSixteenGridLongData.word 1 k2
  let u3 := ModSixteenGridLongData.word 2 k3
  let u4 := ModSixteenGridLongData.word 3 k4
  let u5 := ModSixteenGridLongData.word 4 k5
  let u6 := ModSixteenGridLongData.word 5 k6
  let u7 := ModSixteenGridLongData.word 6 k7
  let u8 := ModSixteenGridLongData.word 7 k8
  Reg.mk D k1 k2 k3 k4 k5 k6 k7 k8 u1 u2 u3 u4 u5 u6 u7 u8 (coefN (ksum k1 k2 k3 k4 k5 k6 k7 k8) u1 u2 u3 u4 u5 u6 u7 u8)

theorem regAt_inv {D : ℕ} (h : D ≤ 25288) : RegInv (regAt D) :=
  ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def adv (D : ℕ) (r : Reg) : Reg :=
  if D = r.d then r else
  let k1 := ModSixteenGridLongData.rank 0 (J D 1)
  let k2 := ModSixteenGridLongData.rank 1 (J D 3)
  let k3 := ModSixteenGridLongData.rank 2 (J D 5)
  let k4 := ModSixteenGridLongData.rank 3 (J D 7)
  let k5 := ModSixteenGridLongData.rank 4 (J D 9)
  let k6 := ModSixteenGridLongData.rank 5 (J D 11)
  let k7 := ModSixteenGridLongData.rank 6 (J D 13)
  let k8 := ModSixteenGridLongData.rank 7 (J D 15)
  if (k1 == r.k1 && k2 == r.k2 && k3 == r.k3 && k4 == r.k4 && k5 == r.k5 && k6 == r.k6 && k7 == r.k7 && k8 == r.k8) then {r with d := D} else regAt D

theorem adv_inv {r : Reg} (h : RegInv r) {D : ℕ} (cap : D ≤ 25288) : RegInv (adv D r) := by
  unfold adv
  split
  · exact h
  · dsimp only
    split
    · rename_i eq
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      obtain ⟨_,_,w1,_,w2,_,w3,_,w4,_,w5,_,w6,_,w7,_,w8,cf⟩ := h
      exact ⟨cap,eq.1.1.1.1.1.1.1,w1,eq.1.1.1.1.1.1.2,w2,eq.1.1.1.1.1.2,w3,eq.1.1.1.1.2,w4,eq.1.1.1.2,w5,eq.1.1.2,w6,eq.1.2,w7,eq.2,w8,cf⟩
    · exact regAt_inv cap

theorem dd_eq : DD = 450809351882339525044650179844393201041408 := by norm_num [DD]

-- The node test in natural numbers; f carries the signed constants split by sign.
def nodeOk (x l cen : ℕ) (f : Coef) : Bool :=
  let xl := x*(l-72057594037927936)
  let rad := x/43133+1
  let cD := cen*450809351882339525044650179844393201041408
  let rD := rad*450809351882339525044650179844393201041408
  let lg := l*f.g
  f.ok && Nat.ble (cD+x*f.e2+(lg+f.e3n)) (rD+xl*f.e1+f.e3p) &&
    Nat.ble (xl*f.f1+x*f.f2+(lg+f.f3p)) (cD+rD+f.f3n)

def nodeOkR (x l cen : ℕ) (f : Coef) : Bool :=
  let xl := Nat.mul x (Nat.sub l 72057594037927936)
  let rad := Nat.add (Nat.div x 43133) 1
  let cD := Nat.mul cen 450809351882339525044650179844393201041408
  let rD := Nat.mul rad 450809351882339525044650179844393201041408
  let lg := Nat.mul l f.g
  f.ok && Nat.ble (Nat.add (Nat.add cD (Nat.mul x f.e2)) (Nat.add lg f.e3n))
      (Nat.add (Nat.add rD (Nat.mul xl f.e1)) f.e3p) &&
    Nat.ble (Nat.add (Nat.add (Nat.mul xl f.f1) (Nat.mul x f.f2)) (Nat.add lg f.f3p))
      (Nat.add (Nat.add cD rD) f.f3n)

theorem nodeOkR_eq : nodeOkR = nodeOk := rfl

theorem low_nat2 {x l cen e1 e2 e3p e3n g : ℕ} {E1 E2 E3 : ℤ} (hl : 72057594037927936 ≤ l)
    (q1 : (e1:ℤ) = E1) (q2 : (e2:ℤ) = E2) (q3 : (e3p:ℤ)-e3n = E3)
    (o : cen*450809351882339525044650179844393201041408+x*e2+(l*g+e3n) ≤
      (x/43133+1)*450809351882339525044650179844393201041408+x*(l-72057594037927936)*e1+e3p) :
    ((cen:ℤ)-(((x/43133:ℕ):ℤ)+1))*DD ≤ (x:ℤ)*((l:ℤ)-72057594037927936)*E1-x*E2-l*g+E3 := by
  generalize x/43133 = q at o ⊢
  have z : ((cen*450809351882339525044650179844393201041408+x*e2+(l*g+e3n) : ℕ) : ℤ) ≤
      (((q+1)*450809351882339525044650179844393201041408+x*(l-72057594037927936)*e1+e3p : ℕ) : ℤ) := by
    exact_mod_cast o
  push_cast [Nat.cast_sub hl] at z
  rw [q1,q2] at z
  rw [dd_eq,← q3]
  linarith

theorem high_nat2 {x l cen f1 f2 f3p f3n g : ℕ} {F1 F2 F3 : ℤ} (hl : 72057594037927936 ≤ l)
    (q1 : (f1:ℤ) = F1) (q2 : (f2:ℤ) = F2) (q3 : (f3p:ℤ)-f3n = F3)
    (o : x*(l-72057594037927936)*f1+x*f2+(l*g+f3p) ≤
      cen*450809351882339525044650179844393201041408+(x/43133+1)*450809351882339525044650179844393201041408+f3n) :
    (x:ℤ)*((l:ℤ)-72057594037927936)*F1+x*F2+l*g+F3 ≤ ((cen:ℤ)+(((x/43133:ℕ):ℤ)+1))*DD := by
  generalize x/43133 = q at o ⊢
  have z : ((x*(l-72057594037927936)*f1+x*f2+(l*g+f3p) : ℕ) : ℤ) ≤
      ((cen*450809351882339525044650179844393201041408+(q+1)*450809351882339525044650179844393201041408+f3n : ℕ) : ℤ) := by
    exact_mod_cast o
  push_cast [Nat.cast_sub hl] at z
  rw [q1,q2] at z
  rw [dd_eq,← q3]
  linarith

theorem node_sound {x l cen : ℕ} {r : Reg} (inv : RegInv r) (hd : r.d = x/16000000)
    (hl : 72057594037927936 ≤ l) (ok : nodeOk x l cen r.cf = true) (c : Fin 8) :
    ((cen:ℤ)-(((x/43133:ℕ):ℤ)+1))*DD ≤
        (ModSixteenGridLongData.long x (residue c) ((l:ℤ)-2^29) l).1 ∧
      (ModSixteenGridLongData.long x (residue c) ((l:ℤ)-2^29) l).2 ≤
        ((cen:ℤ)+(((x/43133:ℕ):ℤ)+1))*DD := by
  obtain ⟨_,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,a6,b6,a7,b7,a8,b8,hcf⟩ := inv
  have s1 : ModSixteenGridLongData.state 0 r.k1 = stOf r.u1 := by rw [state_eq,b1]
  have s2 : ModSixteenGridLongData.state 1 r.k2 = stOf r.u2 := by rw [state_eq,b2]
  have s3 : ModSixteenGridLongData.state 2 r.k3 = stOf r.u3 := by rw [state_eq,b3]
  have s4 : ModSixteenGridLongData.state 3 r.k4 = stOf r.u4 := by rw [state_eq,b4]
  have s5 : ModSixteenGridLongData.state 4 r.k5 = stOf r.u5 := by rw [state_eq,b5]
  have s6 : ModSixteenGridLongData.state 5 r.k6 = stOf r.u6 := by rw [state_eq,b6]
  have s7 : ModSixteenGridLongData.state 6 r.k7 = stOf r.u7 := by rw [state_eq,b7]
  have s8 : ModSixteenGridLongData.state 7 r.k8 = stOf r.u8 := by rw [state_eq,b8]
  have ae := agg_eq (residue c) r.d r.k1 r.k2 r.k3 r.k4 r.k5 r.k6 r.k7 r.k8 _ _ _ _ _ _ _ _ ((l:ℤ)-2^29) l a1 s1 a2 s2 a3 s3 a4 s4 a5 s5 a6 s6 a7 s7 a8 s8

  rw [hd] at ae
  obtain ⟨fm,fh0,fh1,fnum,fs,ft0,ft1⟩ :=
    fields (residue c) r.k1 r.k2 r.k3 r.k4 r.k5 r.k6 r.k7 r.k8 (stOf r.u1) (stOf r.u2) (stOf r.u3) (stOf r.u4) (stOf r.u5) (stOf r.u6) (stOf r.u7) (stOf r.u8) l
  obtain ⟨tb1,tb0⟩ := t_bounds c (stOf r.u1) (stOf r.u2) (stOf r.u3) (stOf r.u4) (stOf r.u5) (stOf r.u6) (stOf r.u7) (stOf r.u8)
  obtain ⟨sm_m,sm_h,sm_pos,sm_hd,sm_neg,sm_s,sm_t1,sm_t0⟩ := summary_spec r.u1 r.u2 r.u3 r.u4 r.u5 r.u6 r.u7 r.u8
  have hok : nodeOk x l cen r.cf = (r.cf.ok && Nat.ble (cen*450809351882339525044650179844393201041408+
      x*r.cf.e2+(l*r.cf.g+r.cf.e3n)) ((x/43133+1)*450809351882339525044650179844393201041408+
      x*(l-72057594037927936)*r.cf.e1+r.cf.e3p) && Nat.ble (x*(l-72057594037927936)*r.cf.f1+
      x*r.cf.f2+(l*r.cf.g+r.cf.f3p)) (cen*450809351882339525044650179844393201041408+
      (x/43133+1)*450809351882339525044650179844393201041408+r.cf.f3n)) := rfl
  rw [hok,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at ok
  obtain ⟨⟨okf,o1⟩,o2⟩ := ok
  rw [hcf] at okf o1 o2
  unfold coefN at okf o1 o2
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := mkCoef_spec _ _ _ _ _ _ _ _ _ okf
  have L1 := low_nat2 hl q1 q2 q3 o1
  have H1 := high_nat2 hl q4 q5 q6 o2
  rw [q7] at L1 H1
  generalize summary (stOf r.u1) (stOf r.u2) (stOf r.u3) (stOf r.u4) (stOf r.u5) (stOf r.u6) (stOf r.u7) (stOf r.u8) = sm at *
  have hk : ((ksum r.k1 r.k2 r.k3 r.k4 r.k5 r.k6 r.k7 r.k8 : ℕ) : ℤ) = ((r.k1+r.k2+r.k3+r.k4+r.k5+r.k6+r.k7+r.k8 : ℕ) : ℤ) := by
    unfold ksum
    rfl
  rw [hk] at L1 H1
  unfold ModSixteenGridLongData.long
  rw [ae]
  dsimp only at fm fh0 fh1 fnum fs ft0 ft1 tb1 tb0 ⊢
  rw [fm,fh0,fh1,fnum,fs]
  rw [← ft1] at tb1
  rw [← ft0] at tb0
  have cp : (0:ℤ) < ModSixteenGridLongData.C*ModSixteenGridLongData.PP := by
    unfold ModSixteenGridLongData.C ModSixteenGridLongData.PP; norm_num
  have m1 := mul_le_mul_of_nonneg_right tb1 cp.le
  have m0 := mul_le_mul_of_nonneg_right tb0 cp.le
  rw [sm_t1] at m1
  rw [sm_t0] at m0
  rw [sm_m,sm_h,sm_pos,sm_hd,sm_neg,sm_s]
  generalize ((r.k1+r.k2+r.k3+r.k4+r.k5+r.k6+r.k7+r.k8 : ℕ) : ℤ) = n at *
  simp only [ModSixteenGridLongData.C,ModSixteenGridLongData.PP] at m1 m0 ⊢
  constructor
  · linarith
  · linarith

theorem logN_big (i : ℕ) : 72057594037927936 ≤ logN i := by
  unfold logN j
  have : 1 ≤ 512*(11955180+32*i)+257 := by omega
  calc 72057594037927936 = 1*2^28*2^28 := by norm_num
    _ ≤ (512*(11955180+32*i)+257)*2^28 := by
      apply Nat.mul_le_mul_right
      nlinarith

def logL (i : ℕ) : ℕ := Nat.add 1643107496757297152 (Nat.mul 4398046511104 i)

theorem logL_eq (i : ℕ) : logL i = logN i := by
  unfold logL logN j
  simp only [Nat.add_eq,Nat.mul_eq]
  ring

def longF (i : ℕ) (g : Geo) (r : Reg) : Reg × Bool :=
  let x := xOfR g.A (jmodR i)
  let D := Nat.div x 16000000
  let r := adv D r
  (r,Nat.beq r.d D && Nat.ble D 25288 && nodeOkR x (logL i) (cOf i g.c0 g.c1) r.cf)

theorem longF_sound (i : ℕ) (g : Geo) (r : Reg) (hg : GeoInv g) (go : geoOk i g = true)
    (hi : i ≤ 64283) (hr : RegInv r) (ok : (longF i g r).2 = true) :
    RegInv (longF i g r).1 ∧
      ∀ c, (longBounds i c).1 ≤ (raw i c).1 ∧ (raw i c).2 ≤ (longBounds i c).2 := by
  have hx := geoX_eq hg go hi
  have hc := geoC_eq hg go
  have dv (a : ℕ) : Nat.div a 16000000 = a/16000000 := rfl
  simp only [longF,jmodR_eq,xOfR_eq,nodeOkR_eq,dv,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok ⊢
  rw [hx] at ok ⊢
  obtain ⟨⟨hd,hD⟩,hn⟩ := ok
  have inv := adv_inv hr hD
  refine ⟨inv,fun c => ?_⟩
  rw [logL_eq] at hn
  have ns := node_sound inv hd (logN_big i) hn c
  rw [hc] at ns
  simp only [longBounds,raw,longRad,logHi_nat]
  exact ns

def longInit (i : ℕ) : Reg := regAt (xAt i / 16000000)

def longTile (T : ℕ) : Bool :=
  (wrun longF 10 (1024*T) (Walk.mk (geoInit (1024*T)) (longInit (1024*T)) true)).ok

theorem init_cap {i : ℕ} (h : i ≤ 64283) : xAt i / 16000000 ≤ 25288 := by
  have last := node_le_last h
  rw [kLast.down] at last
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t0 : PLift (longTile 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t1 : PLift (longTile 1=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t2 : PLift (longTile 2=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t3 : PLift (longTile 3=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t4 : PLift (longTile 4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t5 : PLift (longTile 5=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t6 : PLift (longTile 6=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t7 : PLift (longTile 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t8 : PLift (longTile 8=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t9 : PLift (longTile 9=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t10 : PLift (longTile 10=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t11 : PLift (longTile 11=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t12 : PLift (longTile 12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t13 : PLift (longTile 13=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t14 : PLift (longTile 14=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t15 : PLift (longTile 15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t16 : PLift (longTile 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t17 : PLift (longTile 17=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t18 : PLift (longTile 18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t19 : PLift (longTile 19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t20 : PLift (longTile 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t21 : PLift (longTile 21=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t22 : PLift (longTile 22=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t23 : PLift (longTile 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t24 : PLift (longTile 24=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t25 : PLift (longTile 25=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t26 : PLift (longTile 26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t27 : PLift (longTile 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t28 : PLift (longTile 28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t29 : PLift (longTile 29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t30 : PLift (longTile 30=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t31 : PLift (longTile 31=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t32 : PLift (longTile 32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t33 : PLift (longTile 33=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t34 : PLift (longTile 34=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t35 : PLift (longTile 35=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t36 : PLift (longTile 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t37 : PLift (longTile 37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t38 : PLift (longTile 38=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t39 : PLift (longTile 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t40 : PLift (longTile 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t41 : PLift (longTile 41=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t42 : PLift (longTile 42=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t43 : PLift (longTile 43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t44 : PLift (longTile 44=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t45 : PLift (longTile 45=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t46 : PLift (longTile 46=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t47 : PLift (longTile 47=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t48 : PLift (longTile 48=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t49 : PLift (longTile 49=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t50 : PLift (longTile 50=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t51 : PLift (longTile 51=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t52 : PLift (longTile 52=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t53 : PLift (longTile 53=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t54 : PLift (longTile 54=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t55 : PLift (longTile 55=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t56 : PLift (longTile 56=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t57 : PLift (longTile 57=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t58 : PLift (longTile 58=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t59 : PLift (longTile 59=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t60 : PLift (longTile 60=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t61 : PLift (longTile 61=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def t62 : PLift (longTile 62=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
theorem long_tiles (T : ℕ) (hT : T < 63) : longTile T = true := by
  interval_cases T
  exacts [t0.down,t1.down,t2.down,t3.down,t4.down,t5.down,t6.down,t7.down,t8.down,t9.down,t10.down,t11.down,t12.down,t13.down,t14.down,t15.down,t16.down,t17.down,t18.down,t19.down,t20.down,t21.down,t22.down,t23.down,t24.down,t25.down,t26.down,t27.down,t28.down,t29.down,t30.down,t31.down,t32.down,t33.down,t34.down,t35.down,t36.down,t37.down,t38.down,t39.down,t40.down,t41.down,t42.down,t43.down,t44.down,t45.down,t46.down,t47.down,t48.down,t49.down,t50.down,t51.down,t52.down,t53.down,t54.down,t55.down,t56.down,t57.down,t58.down,t59.down,t60.down,t61.down,t62.down]

theorem long_within (i : ℕ) (hi : i ≤ 64283) (c : Fin 8) :
    (longBounds i c).1 ≤ (raw i c).1 ∧ (raw i c).2 ≤ (longBounds i c).2 :=
  walk_all longF RegInv
    (fun i => ∀ c, (longBounds i c).1 ≤ (raw i c).1 ∧ (raw i c).2 ≤ (longBounds i c).2)
    longF_sound longInit (fun _ _ => regAt_inv (init_cap (by omega))) long_tiles i hi c

theorem long_input (raw_semantics : LongInput raw) : LongInput longBounds := by
  intro i hi c
  have h := long_within i hi c
  exact ⟨(Int.cast_le.mpr h.1).trans (raw_semantics i hi c).1,
    (raw_semantics i hi c).2.trans (Int.cast_le.mpr h.2)⟩

-- This is the long-term producer's contract before specialization to grid nodes.
theorem long_input_of_envelope
    (envelope : ∀ (c : Fin 8) (x : ℕ) (l0 l1 : ℤ), 3 ≤ x → x / 16000000 ≤ 25288 →
      (l0:ℝ) ≤ (2:ℝ)^56 * Real.log x ∧ (2:ℝ)^56 * Real.log x ≤ (l1:ℝ) →
      let b := ModSixteenGridLongData.long x (residue c) l0 l1
      let v := (DD:ℝ) * ∑ n ∈ Finset.range (x+1) with n % 16 = residue c,
        ModThreeLogLargeSum.contribution 16000000 n
      (b.1:ℝ) ≤ v ∧ v ≤ (b.2:ℝ)) : LongInput longBounds := by
  apply long_input
  intro i hi c
  have hn := (domain i hi).1
  have logPair := logs i hi
  rw [logHi_eq] at logPair
  have logInterval :
      ((logHi i-2^29:ℤ):ℝ) ≤ (2:ℝ)^56 * Real.log (xAt i) ∧
      (2:ℝ)^56 * Real.log (xAt i) ≤ (logHi i:ℝ) := by
    unfold logHi
    push_cast
    constructor <;> linarith only [logPair.1,logPair.2]
  have hc : residue c < 16 := by fin_cases c <;> decide
  simpa only [raw, prefixMass, Nat.mod_eq_of_lt hc, ModThreeLogMass.largeMass,
    ModThreeLogLargeSum.contribution] using
    envelope c (xAt i) _ _ (by omega) (init_cap hi) logInterval

end ModSixteenGridLongAdapter
end

-- Register checks for the modulus 16 (namespace ModSixteenLongRegister): Moebius bits, rounded
-- logarithms, the update rule and 198 scan certificates that tie the rank and state tables
-- of ModSixteenGridLongData to the Moebius function (written by py/layout16.py).
namespace ModSixteenLongRegister
noncomputable def positives : Nat := 0xa20000200020000a00000208020000000000000020008800000020808008000000220020000200008000008200000000000000220800000208008000000000020000008020800200000000200000000800000020000000008008000000800820020200000820000220000808020000000000000808000200000800000000200800208008008000800808200000000000008200000220200000820000020200000020028000200200000000000000208800800020020208000000000000200800000028020000200800000020800820000000800000000000000000800800000000820008800000000800200008800000000808008020008200000020000000000008800000020000800008820020000000020008008000000800800020020008000020200020208208000000800000000008000020000200000000200000208000200800000028800008020200200000000000200000020000200800000000000000800020808008000000008008020220000000000028000000220808000000800008000000020008028000000200000200008008000000800000200000000000000000800208000028020000800000020020000a00000020008a00000000008000800800200008000000808000820000000000000000200220000220020020200200820008000800808000800008220000020000000000008000000008200000820800028000000220000000220200000000000a00000808008000000000000800208000000000008000000000008028008800000000000000200008000000000020800000000000000200208820000000000a08020000000000000800000000000020020000200200800000220000008008800200a20008000800020800000000000008800200000000200000008000000008200200800000000820000000000000000000808800020000a00000800000800200820000020820200000000000000000020000200000008000020000820000000000000220000a00000000000008020808228000000800000008000808000800000220000808800200000000000020000020008020808000220008000000000000000000020000000000000008008000000008000020200000000008008820000000000020800200200000000200000020008000000800200800200000a00000000000800000000000200000200000008200020208000000020000200000020220000800008000220000800028008000000200000020008000000000800200800000800000200220000000000020000800000020000000000000000020000000228828000800000200000000020000008020008000000808000200820200208000028020000000000200020000020808200020000020000000200000008000000000008808000000020000800820000800800000000000000800000008208200000000000000020008000000008000800800000020020008800000008020208000000008a00200000000020000000020000208000800a08000000000000000000020000200808000200000000008000000000000000000008000800a00000008800800200000000200008000008000020000020800000000200820000000000208800800008000008008020000000008000020000220800200820208000000000008000200000200820020800000020008000800000808000000000000800000208000a00200000008800000200008028000800000000020000008000000000a00000000800000000208000000008820000000000200800800800000000000008a00028000000000000800200000000000000220200000000028200000000000800200200008008000000000800020000000220000020800000020008028000200000000020000008200000000008000000008000000000000000000808000a00208000008000200000a00000000200800028000000000808200000000000200800000020000000000000020020000020800000020000200028020200200000000008020000200000020000000200000200000a00808000000800800200000000800208800020000000208008000000000808000000020020000a08008000a00000000008000000800200800000020200000000000000008800028200000200000000028800800000000000000800220008200000800000020000000000000020008800000200000000000000008000000020008220008020020008000020000000000200000000820000000000008800000008000200000000008800020000200000008000800800020000000000200000000028000008000808000200000000020200200000820000200820000200000020800000000000000000000808020020200000800800000020000000008000000000000800008000800020000200000200000000200200008808000000020200800008000020000020808200000000008000000220200008020020000000000008000820000000800220000008800000000000000000020008820000200020000000800000800000000008000000008000000008020000800200808020000000200008000200800000800008000000000020000200000000020000000a00208000020000000800020828200000000200000000000000000020008200000008008000020000000000000000800020000000020800008008208000000200000200000800200000028000000000800000800200000008008000000000000200000000000000020000200000000000800000008820020000000a00000000800000000800000000000028000020000000a00800000000808800000000000800220000200000000000000020000800800000000020000000008000020000028000000200200000000000000008828008000800008008020208000000200020008000000000020000000000020000008000800a00000008000208000000020000000020800000000208000000008000000008000000000000008020020a00200000020000200800000028000000000220000000200008000800200800008000000000200000000008020000000000000000000000820020208220000800000000200800000020000000008200008000800200000000000000800200000020000200000800008000000000800000820000000000000020000020808000200808000000200800000200000000200200020800000000000a00000000200000008800000200000000000000000000200000220020008020000000800200000800000000000000000000000200800000200000000020820008000808800000000000800000008028000008000000000000200028000008000000200000020020000000000008020200000020000000808000000000000800200000000000000000000000000000008008200200800000000000020200000000028000000828000200000000020008000800000200000000200000800000000000a00000000200200000000008000020800000000000820000008000000800008008008000020000000000200020000000000020000800008800000800000000808020000000200000000a00000000000000020000008000000000000800000200000000000008000200000000808208800000800000200800200000020000000000000000000200a00000020000000000220020008000000008000020800000000000000800000000020208000000000800000000000000000008000800008000000020008000800020000008000000000000000200000208000000a20000000000000a08000008200000000000000000000820000000800000000000000000000008008000220000000000020000000200008000000800000000020020208800000000020000028000000000000000000020000000200800000000008000008000000800000000200020200000800000200000000000200000000000028000000200000000000000800020000000000800020000000000800000000008000008000000000a00008000000000000208000000020000000000000000000000000000000020800000008008200000800000000000000200800000020000800800000200000020000000200000000008000000000000000000000200020000020000000800800000000008008000008000000000000000000008000000028a0080000002000000000000080000000000002000000000000020000820000000000002000000020000000000800080000000000080000020000020000000000000002000000000000802000020000800000000000000000000000000000800000082000000000000002000000000020000000000000820000000000000000000020080080000000000000800020000000000000020000000000000000080080000002000800000000000000000000002000000800000000002000000000000000000880000000000000000000020000000020080080000000000000080000000000000000000000000000000000800002000000000000000000802000000000000000000000000000000000000020000000000000020000000080000000000000000000000000000000000000000800000800000000000000000000000000000000000080000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
noncomputable def negatives : Nat := 0x220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a2000000000
noncomputable def mu (d : Nat) : Int := if positives.testBit d then 1 else if negatives.testBit d then -1 else 0
def P : Nat := 2^56
abbrev Box := Nat × Nat
def ceilDiv (a d : Nat) : Nat := (a+d-1)/d
def bounds (a b d : Nat) : Box := (a/d,ceilDiv b d)
def mulBox (a b : Box) : Box := bounds (a.1*b.1) (a.2*b.2) P
def term (a : Box) (k : Nat) : Box := bounds (2*a.1) (2*a.2) (2*k+1)

structure LogState where
  power : Box
  acc : Box

def loop (init square : Box) : Nat → LogState
  | 0 => ⟨init,(0,1)⟩
  | k+1 =>
    let prev := loop init square k
    let t := term prev.power k
    ⟨mulBox prev.power square,(prev.acc.1 + t.1, prev.acc.2 + t.2)⟩

def logratio (n d : Nat) : Box :=
  let u := bounds (n*P) (n*P) d
  (loop u (mulBox u u) 25).acc

def logn (n : Nat) : Box :=
  let e := n.log2
  let r := logratio (n-2^e) (n+2^e)
  (e*49946518145322860 + r.1, e*49946518145322893 + r.2)

def lb : Nat × Nat := (1195298523793788101,1195298523793788889)
def step (v : ModSixteenGridLongData.State) (d : Nat) (m : Int) : ModSixteenGridLongData.State :=
  let u : Int := (P / d : Nat) * m
  let w : Int := (ceilDiv P d : Nat) * m
  let z := logn d
  let l : Int := ((z.1 + lb.1 : Nat) : Int) * m
  let h : Int := ((z.2 + lb.2 : Nat) : Int) * m
  ⟨v.m + m, v.h + min u w, v.dh + max u w - min u w, v.t + min l h, v.dt + max l h - min l h, v.s + (z.1 : Int)⟩
noncomputable def valid (d : Nat) : Bool :=
  if d % 2 = 0 then decide (mu d = 0) else
    let a := d % 16 / 2
    let j := d / 16
    let k := ModSixteenGridLongData.rank a j
    let z := ModSixteenGridLongData.rank a (j + 1)
    let m := mu d
    if m = 0 then decide (k = z) else
      decide (z = k + 1 ∧ ModSixteenGridLongData.state a z = step (ModSixteenGridLongData.state a k) d m)
noncomputable def scan : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, d => valid d && scan n (d+1)
noncomputable def initial (a : Nat) : Bool :=
  decide (ModSixteenGridLongData.rank a 0 = 0 ∧ ModSixteenGridLongData.state a 0 = ⟨0,0,0,0,0,0⟩)
def init0 : PLift (initial 0 = true) := ⟨by decide +kernel⟩
def init1 : PLift (initial 1 = true) := ⟨by decide +kernel⟩
def init2 : PLift (initial 2 = true) := ⟨by decide +kernel⟩
def init3 : PLift (initial 3 = true) := ⟨by decide +kernel⟩
def init4 : PLift (initial 4 = true) := ⟨by decide +kernel⟩
def init5 : PLift (initial 5 = true) := ⟨by decide +kernel⟩
def init6 : PLift (initial 6 = true) := ⟨by decide +kernel⟩
def init7 : PLift (initial 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1 : PLift (scan 128 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k129 : PLift (scan 128 129 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k257 : PLift (scan 128 257 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k385 : PLift (scan 128 385 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k513 : PLift (scan 128 513 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k641 : PLift (scan 128 641 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k769 : PLift (scan 128 769 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k897 : PLift (scan 128 897 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1025 : PLift (scan 128 1025 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1153 : PLift (scan 128 1153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1281 : PLift (scan 128 1281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1409 : PLift (scan 128 1409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1537 : PLift (scan 128 1537 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1665 : PLift (scan 128 1665 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1793 : PLift (scan 128 1793 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k1921 : PLift (scan 128 1921 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2049 : PLift (scan 128 2049 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2177 : PLift (scan 128 2177 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2305 : PLift (scan 128 2305 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2433 : PLift (scan 128 2433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2561 : PLift (scan 128 2561 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2689 : PLift (scan 128 2689 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2817 : PLift (scan 128 2817 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k2945 : PLift (scan 128 2945 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3073 : PLift (scan 128 3073 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3201 : PLift (scan 128 3201 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3329 : PLift (scan 128 3329 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3457 : PLift (scan 128 3457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3585 : PLift (scan 128 3585 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3713 : PLift (scan 128 3713 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3841 : PLift (scan 128 3841 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k3969 : PLift (scan 128 3969 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4097 : PLift (scan 128 4097 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4225 : PLift (scan 128 4225 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4353 : PLift (scan 128 4353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4481 : PLift (scan 128 4481 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4609 : PLift (scan 128 4609 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4737 : PLift (scan 128 4737 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4865 : PLift (scan 128 4865 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k4993 : PLift (scan 128 4993 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5121 : PLift (scan 128 5121 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5249 : PLift (scan 128 5249 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5377 : PLift (scan 128 5377 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5505 : PLift (scan 128 5505 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5633 : PLift (scan 128 5633 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5761 : PLift (scan 128 5761 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k5889 : PLift (scan 128 5889 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6017 : PLift (scan 128 6017 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6145 : PLift (scan 128 6145 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6273 : PLift (scan 128 6273 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6401 : PLift (scan 128 6401 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6529 : PLift (scan 128 6529 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6657 : PLift (scan 128 6657 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6785 : PLift (scan 128 6785 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k6913 : PLift (scan 128 6913 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7041 : PLift (scan 128 7041 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7169 : PLift (scan 128 7169 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7297 : PLift (scan 128 7297 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7425 : PLift (scan 128 7425 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7553 : PLift (scan 128 7553 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7681 : PLift (scan 128 7681 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7809 : PLift (scan 128 7809 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k7937 : PLift (scan 128 7937 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8065 : PLift (scan 128 8065 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8193 : PLift (scan 128 8193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8321 : PLift (scan 128 8321 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8449 : PLift (scan 128 8449 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8577 : PLift (scan 128 8577 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8705 : PLift (scan 128 8705 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8833 : PLift (scan 128 8833 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k8961 : PLift (scan 128 8961 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9089 : PLift (scan 128 9089 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9217 : PLift (scan 128 9217 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9345 : PLift (scan 128 9345 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9473 : PLift (scan 128 9473 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9601 : PLift (scan 128 9601 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9729 : PLift (scan 128 9729 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9857 : PLift (scan 128 9857 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k9985 : PLift (scan 128 9985 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10113 : PLift (scan 128 10113 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10241 : PLift (scan 128 10241 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10369 : PLift (scan 128 10369 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10497 : PLift (scan 128 10497 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10625 : PLift (scan 128 10625 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10753 : PLift (scan 128 10753 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k10881 : PLift (scan 128 10881 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11009 : PLift (scan 128 11009 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11137 : PLift (scan 128 11137 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11265 : PLift (scan 128 11265 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11393 : PLift (scan 128 11393 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11521 : PLift (scan 128 11521 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11649 : PLift (scan 128 11649 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11777 : PLift (scan 128 11777 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k11905 : PLift (scan 128 11905 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12033 : PLift (scan 128 12033 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12161 : PLift (scan 128 12161 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12289 : PLift (scan 128 12289 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12417 : PLift (scan 128 12417 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12545 : PLift (scan 128 12545 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12673 : PLift (scan 128 12673 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12801 : PLift (scan 128 12801 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k12929 : PLift (scan 128 12929 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13057 : PLift (scan 128 13057 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13185 : PLift (scan 128 13185 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13313 : PLift (scan 128 13313 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13441 : PLift (scan 128 13441 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13569 : PLift (scan 128 13569 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13697 : PLift (scan 128 13697 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13825 : PLift (scan 128 13825 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k13953 : PLift (scan 128 13953 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14081 : PLift (scan 128 14081 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14209 : PLift (scan 128 14209 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14337 : PLift (scan 128 14337 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14465 : PLift (scan 128 14465 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14593 : PLift (scan 128 14593 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14721 : PLift (scan 128 14721 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14849 : PLift (scan 128 14849 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k14977 : PLift (scan 128 14977 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15105 : PLift (scan 128 15105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15233 : PLift (scan 128 15233 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15361 : PLift (scan 128 15361 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15489 : PLift (scan 128 15489 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15617 : PLift (scan 128 15617 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15745 : PLift (scan 128 15745 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k15873 : PLift (scan 128 15873 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16001 : PLift (scan 128 16001 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16129 : PLift (scan 128 16129 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16257 : PLift (scan 128 16257 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16385 : PLift (scan 128 16385 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16513 : PLift (scan 128 16513 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16641 : PLift (scan 128 16641 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16769 : PLift (scan 128 16769 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k16897 : PLift (scan 128 16897 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17025 : PLift (scan 128 17025 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17153 : PLift (scan 128 17153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17281 : PLift (scan 128 17281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17409 : PLift (scan 128 17409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17537 : PLift (scan 128 17537 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17665 : PLift (scan 128 17665 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17793 : PLift (scan 128 17793 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k17921 : PLift (scan 128 17921 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18049 : PLift (scan 128 18049 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18177 : PLift (scan 128 18177 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18305 : PLift (scan 128 18305 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18433 : PLift (scan 128 18433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18561 : PLift (scan 128 18561 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18689 : PLift (scan 128 18689 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18817 : PLift (scan 128 18817 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k18945 : PLift (scan 128 18945 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19073 : PLift (scan 128 19073 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19201 : PLift (scan 128 19201 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19329 : PLift (scan 128 19329 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19457 : PLift (scan 128 19457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19585 : PLift (scan 128 19585 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19713 : PLift (scan 128 19713 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19841 : PLift (scan 128 19841 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k19969 : PLift (scan 128 19969 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20097 : PLift (scan 128 20097 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20225 : PLift (scan 128 20225 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20353 : PLift (scan 128 20353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20481 : PLift (scan 128 20481 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20609 : PLift (scan 128 20609 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20737 : PLift (scan 128 20737 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20865 : PLift (scan 128 20865 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k20993 : PLift (scan 128 20993 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21121 : PLift (scan 128 21121 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21249 : PLift (scan 128 21249 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21377 : PLift (scan 128 21377 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21505 : PLift (scan 128 21505 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21633 : PLift (scan 128 21633 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21761 : PLift (scan 128 21761 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k21889 : PLift (scan 128 21889 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22017 : PLift (scan 128 22017 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22145 : PLift (scan 128 22145 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22273 : PLift (scan 128 22273 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22401 : PLift (scan 128 22401 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22529 : PLift (scan 128 22529 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22657 : PLift (scan 128 22657 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22785 : PLift (scan 128 22785 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k22913 : PLift (scan 128 22913 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23041 : PLift (scan 128 23041 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23169 : PLift (scan 128 23169 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23297 : PLift (scan 128 23297 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23425 : PLift (scan 128 23425 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23553 : PLift (scan 128 23553 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23681 : PLift (scan 128 23681 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23809 : PLift (scan 128 23809 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k23937 : PLift (scan 128 23937 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24065 : PLift (scan 128 24065 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24193 : PLift (scan 128 24193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24321 : PLift (scan 128 24321 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24449 : PLift (scan 128 24449 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24577 : PLift (scan 128 24577 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24705 : PLift (scan 128 24705 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24833 : PLift (scan 128 24833 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k24961 : PLift (scan 128 24961 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k25089 : PLift (scan 128 25089 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def k25217 : PLift (scan 72 25217 = true) := ⟨by decide +kernel⟩
end ModSixteenLongRegister

-- Long-term part for the modulus 16: the semantic proof starts here.
noncomputable section
namespace ModSixteenLongResidue
open ModSixteenGridLongData (inv16)

noncomputable abbrev U (r : ℕ) : Prop :=
  r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15

-- The units modulo 16 are not all self-inverse: ModSixteenGridLongData.inv16 maps 1, 3, 5, 7, 9, 11, 13, 15
-- to 1, 11, 13, 7, 9, 3, 5, 15 (kTable, kUnit and kInverse below check it on all residues).

noncomputable def tableRow (r : ℕ) : Prop := ∀ s < 16, ∀ a < 16, ((r*s) % 16 = a ↔ s = (a * inv16 r) % 16)
noncomputable def tableProp : Prop := ∀ r < 16, U r → tableRow r
noncomputable def unitRow (r : ℕ) : Prop := ∀ a < 16, U a → U ((a * inv16 r) % 16)
noncomputable def unitProp : Prop := ∀ r < 16, U r → unitRow r
noncomputable def coprimeProp : Prop := ∀ a < 16, (a.Coprime 16 ↔ U a)
noncomputable def inverseProp : Prop := ∀ r < 16, U r → (r * inv16 r) % 16 = 1

noncomputable instance (r : ℕ) : Decidable (tableRow r) := by unfold tableRow; infer_instance
noncomputable instance : Decidable tableProp := by unfold tableProp; infer_instance
noncomputable instance (r : ℕ) : Decidable (unitRow r) := by unfold unitRow; infer_instance
noncomputable instance : Decidable unitProp := by unfold unitProp; infer_instance
noncomputable instance : Decidable coprimeProp := by unfold coprimeProp; infer_instance
noncomputable instance : Decidable inverseProp := by unfold inverseProp; infer_instance

def kTable : PLift tableProp := ⟨by decide +kernel⟩
def kUnit : PLift unitProp := ⟨by decide +kernel⟩
def kCoprime : PLift coprimeProp := ⟨by decide +kernel⟩
def kInverse : PLift inverseProp := ⟨by decide +kernel⟩

theorem unit_lt {a : ℕ} (h : U a) : a < 16 := by
  rcases h with h | h | h | h | h | h | h | h <;> omega

theorem unit_pos {a : ℕ} (h : U a) : 0 < a := by
  rcases h with h | h | h | h | h | h | h | h <;> omega

theorem mul_mod_iff {p m a : ℕ} (hp : U (p % 16)) (ha : a < 16) :
    (p*m) % 16 = a ↔ m % 16 = (a * inv16 (p % 16)) % 16 := by
  rw [Nat.mul_mod]
  exact kTable.down (p % 16) (Nat.mod_lt _ (by norm_num)) hp (m % 16) (Nat.mod_lt _ (by norm_num)) a ha

theorem unit_mul {r a : ℕ} (hr : U (r % 16)) (ha : U a) : U ((a * inv16 (r % 16)) % 16) :=
  kUnit.down (r % 16) (Nat.mod_lt _ (by norm_num)) hr a (unit_lt ha) ha

theorem unit_of_coprime {a : ℕ} (h : a.Coprime 16) (ha : a < 16) : U a :=
  (kCoprime.down a ha).mp h

theorem coprime_of_unit {a : ℕ} (h : U a) : a.Coprime 16 :=
  (kCoprime.down a (unit_lt h)).mpr h

theorem mul_inv16 {r : ℕ} (h : U r) : (r * inv16 r) % 16 = 1 :=
  kInverse.down r (unit_lt h) h

theorem coprime_two {n : ℕ} : n.Coprime 2 ↔ n % 2 ≠ 0 := by
  rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]

theorem unit_of_two {n : ℕ} (h : n.Coprime 2) : U (n % 16) := by
  have k := coprime_two.mp h
  simp only [U]
  omega

end ModSixteenLongResidue
end

noncomputable section
namespace ModSixteenLongWheel
open ModSixteenGridLongData (inv16)
open Finset ModSixteenLongResidue

noncomputable def points (w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % 16 = a)

noncomputable def wheelCount (w a : ℕ) (t : ℝ) : ℕ := (points w a t).card

theorem mem_points {w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % 16 = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  constructor
  · rintro ⟨⟨hl, hu⟩, hc, hr⟩
    exact ⟨hl, hu, hc, hr⟩
  · rintro ⟨hl, hu, hc, hr⟩
    exact ⟨⟨hl, hu⟩, hc, hr⟩

theorem split {w p a : ℕ} (hp : p.Prime) (hc : p.Coprime w) (hu : U (p % 16)) (ha : a < 16)
    {t : ℝ} (ht : 0 ≤ t) :
    wheelCount w a t = wheelCount (w*p) a t + wheelCount w ((a * inv16 (p % 16)) % 16) (t/p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points w a t).filter (fun n => ¬p ∣ n) = points (w*p) a t := by
    ext n
    simp only [mem_filter, mem_points ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p*m ∈ points w a t ↔ m ∈ points w ((a * inv16 (p % 16)) % 16) (t/p) := by
    rw [mem_points ht, mem_points ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m:ℝ) (p:ℝ), mul_mod_iff hu ha]
    simp [hp.pos]
    tauto
  have removed : (points w ((a * inv16 (p % 16)) % 16) (t/p)).card =
      ((points w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm
      exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hn, rfl⟩
  unfold wheelCount
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

noncomputable def ErrorBound (w : ℕ) (density err : ℝ) : Prop :=
  ∀ a : ℕ, U a → ∀ t : ℝ, 0 ≤ t → |(wheelCount w a t : ℝ) - density*t| ≤ err

theorem lift {w p : ℕ} {density err : ℝ} (hp : p.Prime) (hc : p.Coprime w) (hu : U (p % 16))
    (bound : ErrorBound w density err) :
    ErrorBound (w*p) (density*(1-1/(p:ℝ))) (2*err) := by
  intro a ha t ht
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have lhs := abs_le.mp (bound a ha t ht)
  have rhs := abs_le.mp (bound _ (unit_mul hu ha) (t/p) (div_nonneg ht pp.le))
  have eq : (wheelCount w a t : ℝ) = (wheelCount (w*p) a t : ℝ) +
      (wheelCount w ((a * inv16 (p % 16)) % 16) (t/p) : ℝ) := by
    exact_mod_cast split hp hc hu (unit_lt ha) ht
  have den : density*(1-1/(p:ℝ))*t = density*t - density*(t/p) := by ring
  rw [den]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩

theorem wheel_error (base : ErrorBound 510510 ((11520:ℝ)/510510) (92552/17017)) :
    ErrorBound 200560490130 ((1658880:ℝ)/86822723) 88 := by
  have h19 := lift (p:=19) (by norm_num) (by norm_num) (by decide) base
  have h23 := lift (p:=23) (by norm_num) (by norm_num) (by decide) h19
  have h29 := lift (p:=29) (by norm_num) (by norm_num) (by decide) h23
  have h31 := lift (p:=31) (by norm_num) (by norm_num) (by decide) h29
  intro a ha t ht
  have k := h31 a ha t ht
  have e1 : (510510*19*23*29*31 : ℕ) = 200560490130 := by norm_num
  have e2 : (11520:ℝ)/510510*(1-1/((19:ℕ):ℝ))*(1-1/((23:ℕ):ℝ))*(1-1/((29:ℕ):ℝ))*
      (1-1/((31:ℕ):ℝ)) = 1658880/86822723 := by norm_num
  rw [e1, e2] at k
  exact k.trans (by norm_num)

end ModSixteenLongWheel
end

noncomputable section
namespace ModSixteenLongPeriod
open Finset ModSixteenLongResidue

noncomputable def period : ℕ := 510510
noncomputable def slope16 : ℕ := 11520
noncomputable def E : ℕ := 2776560
noncomputable def hit (a n : ℕ) : ℕ := if n % 16 = a ∧ n.Coprime period then 1 else 0
noncomputable def before (a n : ℕ) : ℕ := ∑ i ∈ range n, hit a i
noncomputable def fits (n v : ℕ) : Prop := period*v ≤ slope16*n+E ∧ slope16*(n+1) ≤ period*v+E
noncomputable def swap (a : ℕ) : ℕ := (a + 2) % 16

theorem swap_unit {a : ℕ} (h : U a) : U (swap a) := by
  simp only [swap, U] at h ⊢
  omega

theorem shift (a n : ℕ) (ha : a < 16) :
    before a (period+n) = before a period + before (swap a) n := by
  have eq (j : ℕ) : hit a (period+j) = hit (swap a) j := by
    have mc : (period+j) % 16 = a ↔ j % 16 = swap a := by unfold period swap; omega
    have gc : (period+j).Coprime period ↔ j.Coprime period := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm period j, Nat.gcd_add_self_left]
    simp only [hit, mc, gc]
  unfold before
  rw [Finset.sum_range_add]
  simp only [eq]

theorem cycles (k r : ℕ) (top : ∀ a, U a → before a period = slope16) :
    ∀ a, U a → ∃ b, U b ∧ before a (k*period+r) = k*slope16+before b r := by
  induction k with
  | zero =>
    intro a ha
    exact ⟨a, ha, by simp⟩
  | succ k ih =>
    intro a ha
    obtain ⟨b, hb, e⟩ := ih (swap a) (swap_unit ha)
    refine ⟨b, hb, ?_⟩
    rw [show (k+1)*period+r = period+(k*period+r) by ring, shift a _ (unit_lt ha), top a ha, e]
    ring

theorem count_eq (a : ℕ) (t : ℝ) :
    ModSixteenLongWheel.wheelCount period a t = before a (⌊t⌋₊+1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime period ∧ n % 16 = a) =
      (range (⌊t⌋₊+1)).filter (fun n => n % 16 = a ∧ n.Coprime period) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    by_cases hn : n=0
    · subst n
      simp [period]
    · constructor
      · rintro ⟨⟨_, h⟩, c, r⟩
        exact ⟨by omega, r, c⟩
      · rintro ⟨h, r, c⟩
        exact ⟨⟨by omega, by omega⟩, c, r⟩
  simp only [ModSixteenLongWheel.wheelCount, ModSixteenLongWheel.points, eq, card_filter, before, hit]

theorem real_bound (top : ∀ a, U a → before a period = slope16)
    (fit : ∀ a, U a → ∀ i < period, fits i (before a (i+1)))
    (a : ℕ) (ha : U a) (t : ℝ) (ht : 0 ≤ t) :
    |(ModSixteenLongWheel.wheelCount period a t : ℝ) - (11520/510510:ℝ)*t| ≤ 92552/17017 := by
  let m := ⌊t⌋₊
  let k := m/period
  let r := m % period
  have hm : k*period+r=m := Nat.div_add_mod' m period
  have hr : r < period := Nat.mod_lt _ (by decide)
  obtain ⟨b, hb, he⟩ := cycles k (r+1) top a ha
  have ff := fit b hb r hr
  have he' : before a (m+1) = k*slope16+before b (r+1) := by
    rw [← hm, Nat.add_assoc]
    exact he
  have bounds : period*before a (m+1) ≤ slope16*m+E ∧ slope16*(m+1) ≤ period*before a (m+1)+E := by
    rw [he',← hm]
    constructor <;> nlinarith only [ff.1,ff.2]
  have b1 : (510510:ℝ)*(before a (m+1):ℝ) ≤ 11520*m+2776560 := by exact_mod_cast bounds.1
  have b2 : (11520:ℝ)*((m:ℝ)+1) ≤ 510510*(before a (m+1):ℝ)+2776560 := by exact_mod_cast bounds.2
  have tm : (m:ℝ) ≤ t := Nat.floor_le ht
  have mt : t < (m:ℝ)+1 := Nat.lt_floor_add_one _
  rw [count_eq]
  change |(before a (m+1):ℝ)-_*t| ≤ _
  exact abs_le.mpr ⟨by linarith only [b2,mt],by linarith only [b1,tm]⟩

end ModSixteenLongPeriod
end

noncomputable section
namespace ModSixteenLongPeriodMask
open ModSixteenLongPeriod ModThreePackedRank GoldbachModSix.Wheel

theorem mark_spec {p r k i j : ℕ} (hp : 0< p) (hr : r< p)
    (cover : period ≤ p*2^k) (hi : i< period) (hj : j<64) :
    (ModThreePeriodMask.mark p r k).testBit (64*i+j)=true ↔ i % p=r ∧ j=0 := by
  have rem := Nat.mod_lt i hp
  have hj' : 64*(i % p)+j < 64*p := by omega
  have ht := Nat.div_add_mod i p
  have eq : 64*i+j = (64*(i % p)+j)+(64*p)*(i/p) := by
    nlinarith only [congrArg (fun y:ℕ => 64*y) ht]
  have qlt : i/p<2^k := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hi.trans_le cover)
  have h := repK_seed_testBit (k:=k) (per:=64*p) (j1:=64*r) (j5:=64*r) (i:=64*i+j)
    (by omega) (by omega) (by omega)
  rw [Nat.or_self] at h
  unfold ModThreePeriodMask.mark
  rw [h]
  rw [eq,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj',Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj']
  omega

noncomputable def trim (v bits : ℕ) := v &&& ((1 <<< bits)-1)

theorem trim_bit (v bits t : ℕ) :
    (trim v bits).testBit t = (decide (t< bits) && v.testBit t) := by
  rw [trim,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_comm]

noncomputable def mask (a : ℕ) := trim ((ModThreePeriodMask.mark 16 a 15) ^^^
  ((ModThreePeriodMask.mark 16 a 15) &&& ModThreePeriodMask.bad)) (64*period)

theorem exclude (i : ℕ) : i.Coprime period ↔
    i % 2≠0 ∧ i % 3≠0 ∧ i % 5≠0 ∧ i % 7≠0 ∧ i % 11≠0 ∧ i % 13≠0 ∧ i % 17≠0 := by
  have atp (p : ℕ) (hp : p.Prime) : i.Coprime p ↔ i % p≠0 := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
  rw [show period = 2*(3*(5*(7*(11*(13*17))))) by decide]
  simp only [Nat.coprime_mul_iff_right,atp 2 (by decide),atp 3 (by decide),
    atp 5 (by decide),atp 7 (by decide),atp 11 (by decide),atp 13 (by decide),atp 17 (by decide)]

theorem mask_at {a i j : ℕ} (ha : a<16) (hi : i< period) (hj : j<64) :
    (mask a).testBit (64*i+j) = true ↔ i % 16=a ∧ i.Coprime period ∧ j=0 := by
  have width : 64*i+j<64*period := by omega
  have del (x y : Bool) : (x ^^ (x && y)) = true ↔ x=true ∧ ¬y=true := by
    cases x <;> cases y <;> decide
  have spec {p r k : ℕ} (hp : 0< p) (hr : r< p) (cov : period ≤ p*2^k) :=
    mark_spec hp hr cov hi hj
  simp only [mask,ModThreePeriodMask.bad,trim_bit,width,decide_true,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,del,Bool.or_eq_true,
    spec (p:=16) (k:=15) (by decide) ha (by decide),
    spec (p:=2) (k:=18) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=3) (k:=18) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=5) (k:=17) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=7) (k:=17) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=11) (k:=16) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=13) (k:=16) (by decide) (r:=0) (by decide) (by decide),
    spec (p:=17) (k:=15) (by decide) (r:=0) (by decide) (by decide), exclude]
  tauto

theorem high_word {w n t : ℕ} (f : ℕ→ℕ) (hf : ∀ i< n, f i<2^w)
    (high : w*n ≤ t) : (word (2^w) n f).testBit t = false := by
  have bound := ModThreePackedRank.word_bound (2^w) n f (Nat.two_pow_pos _) hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0<2) high))

theorem mask_word (a : ℕ) (ha : a<16) : mask a = word (2^64) period (hit a) := by
  have hv : ∀ i< period, hit a i<2^64 := by intro i _; unfold hit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t<64*period
  · let i := t/64
    let j := t % 64
    have hi : i< period := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [mul_comm] using small)
    have hj : j<64 := Nat.mod_lt _ (by decide)
    have eq : 64*i+j=t := Nat.div_add_mod t 64
    have h := congrArg (fun z:ℕ => z.testBit j) (lane_word 64 period _ hv hi)
    change (lane 64 i _).testBit j = _ at h
    simp only [lane,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,Nat.testBit_shiftRight] at h
    rw [← eq]
    apply Bool.eq_iff_iff.mpr
    rw [mask_at ha hi hj]
    rw [h]
    by_cases e : i % 16=a ∧ i.Coprime period
    · rw [hit,ite_eq_left e,Nat.testBit_one_eq_true_iff_self_eq_zero]
      tauto
    · rw [hit,ite_eq_right e,Nat.zero_testBit]
      tauto
  · simp only [mask,trim_bit,small,decide_false,Bool.false_and]
    exact (high_word (hit a) hv (Nat.le_of_not_gt small)).symm

end ModSixteenLongPeriodMask
end

noncomputable section
namespace ModSixteenLongPeriodCert
open ModSixteenLongPeriod ModSixteenLongPeriodMask ModThreePackedRank ModThreeLogPackedPrefix
open Finset ModSixteenLongResidue

noncomputable abbrev b : ℕ := 2^64
noncomputable def top (n : ℕ) := (1:ℕ) <<< (64*n)
theorem top_eq (n : ℕ) : top n=b^n := by rw [top,Nat.one_shiftLeft,pow_mul]
noncomputable def unitWord := (top period-1)/(b-1)
noncomputable def indexWord := (period*top period-unitWord)/(b-1)-unitWord
noncomputable def counts (a : ℕ) := (slope16*top period-mask a)/(b-1)
noncomputable def guard := unitWord*2^63
noncomputable def testWord (l r : ℕ) := (guard+r-l) &&& guard
noncomputable def certificate (a : ℕ) : Prop :=
  mask a % (b-1) = slope16 ∧
    testWord (period*counts a) (slope16*indexWord+E*unitWord)=guard ∧
    testWord (slope16*(indexWord+unitWord)) (period*counts a+E*unitWord)=guard
noncomputable instance (a : ℕ) : Decidable (certificate a) := by unfold certificate; infer_instance

set_option maxRecDepth 8192 in
def k1 : PLift (certificate 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k3 : PLift (certificate 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k5 : PLift (certificate 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k7 : PLift (certificate 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k9 : PLift (certificate 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k11 : PLift (certificate 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k13 : PLift (certificate 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
def k15 : PLift (certificate 15) := ⟨by decide +kernel⟩

theorem word_mod (f : ℕ → ℕ) (n : ℕ) : word b n f ≡ total f n [MOD b-1] := by
  have h : (1:ℕ) ≡ b [MOD b-1] := (Nat.modEq_iff_dvd' (by decide)).2 dvd_rfl
  induction n with
  | zero => simp [word,total,Nat.ModEq]
  | succ n ih =>
    change (∑ i ∈ range (n+1),f i*b^i) ≡ (∑ i ∈ range (n+1), f i) [MOD b-1]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add (by simpa using (Nat.ModEq.refl (f n)).mul (h.symm.pow n))

theorem total_le (a n : ℕ) : before a n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ range n, 1 := Finset.sum_le_sum (fun i _ => by unfold hit; split <;> decide)
    _ = _ := by simp

theorem wmul (s : ℕ) (f : ℕ → ℕ) :
    s*word b period f = word b period (fun i=> s*f i) := by
  simp [word,Finset.mul_sum,mul_assoc]

theorem wadd (f g : ℕ → ℕ) :
    word b period f+word b period g=word b period (fun i=> f i+g i) := by
  simp [word,Finset.sum_add_distrib,add_mul]

theorem all64 (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i< n, f i<2^63)
    (hg : ∀ i< n, g i<2^63) :
    ((word b n (fun _=>2^63)+word b n g-word b n f) &&& word b n (fun _=>2^63))=
      word b n (fun _=>2^63) → ∀ i< n, f i≤ g i := by
  simpa only [Nat.reduceAdd,b] using ModThreeLogCompare.all_le 63 n f g hf hg

set_option maxRecDepth 8192 in
theorem local_facts (a : ℕ) (ha : a<16) (cert : certificate a) :
    before a period = slope16 ∧ ∀ i< period, fits i (before a (i+1)) := by
  obtain ⟨s,l,r⟩ := cert
  have m := mask_word a ha
  have mmod := word_mod (hit a) period
  change word b period (hit a) % (b-1) = before a period % (b-1) at mmod
  rw [← m,s,Nat.mod_eq_of_lt (lt_of_le_of_lt (total_le a period) (by decide))] at mmod
  have u : unitWord=word b period (fun _=>1) := by
    rw [unitWord,top_eq,ones period b (by decide)]
  have iw : indexWord=word b period id := by
    rw [indexWord,unitWord,top_eq,indices period b (by decide)]
  have rank : counts a=word b period (fun i=> before a (i+1)) := by
    unfold counts
    rw [mmod,m,top_eq]
    exact prefixes (hit a) period b (by decide)
  have gw : guard=word b period (fun _=>2^63) := by
    unfold guard
    rw [mul_comm,u,wmul]
    simp
  have wf : period*counts a = word b period (fun j=>period*before a (j+1)) := by
    rw [rank,wmul]
  have wg : slope16*indexWord+E*unitWord =
      word b period (fun j=>slope16*id j+E*1) := by
    rw [iw,u,wmul,wmul,wadd]
  have wf' : slope16*(indexWord+unitWord) =
      word b period (fun j=>slope16*(id j+1)) := by
    rw [iw,u,wadd,wmul]
  have wg' : period*counts a+E*unitWord =
      word b period (fun j=>period*before a (j+1)+E*1) := by
    rw [wf,u,wmul,wadd]
  unfold testWord at l r
  rw [wf,wg,gw] at l
  rw [wf',wg',gw] at r
  refine ⟨mmod.symm,?_⟩
  intro i hi
  have ba (j : ℕ) (hj : j< period) : before a (j+1) ≤ 510510 := by
    exact (total_le _ _).trans (by change j<510510 at hj; omega)
  have vb1 (j : ℕ) (hj : j< period) : period*before a (j+1)<2^63 := by
    have := ba j hj; dsimp [period]; omega
  have vb2 (j : ℕ) (hj : j< period) : slope16*id j+E*1<2^63 := by
    change j<510510 at hj; dsimp [slope16,E]; omega
  have vb3 (j : ℕ) (hj : j< period) : slope16*(id j+1)<2^63 := by
    change j<510510 at hj; dsimp [slope16]; omega
  have vb4 (j : ℕ) (hj : j< period) : period*before a (j+1)+E*1<2^63 := by
    have := ba j hj; dsimp [period,E]; omega
  have low := all64 period (fun j=>period*before a (j+1))
    (fun j=>slope16*id j+E*1) vb1 vb2 l i hi
  have high := all64 period (fun j=>slope16*(id j+1))
    (fun j=>period*before a (j+1)+E*1) vb3 vb4 r i hi
  exact ⟨by simpa using low,by simpa using high⟩

theorem checked (a : ℕ) (ha : U a) : certificate a := by
  rcases ha with h|h|h|h|h|h|h|h <;> subst a
  exacts [k1.down,k3.down,k5.down,k7.down,k9.down,k11.down,k13.down,k15.down]

theorem base_bound : ModSixteenLongWheel.ErrorBound 510510 ((11520:ℝ)/510510) (92552/17017) := by
  intro a ha t ht
  exact real_bound (fun c hc => (local_facts c (unit_lt hc) (checked c hc)).1)
    (fun c hc => (local_facts c (unit_lt hc) (checked c hc)).2) a ha t ht

theorem count_bound : ModSixteenLongWheel.ErrorBound 200560490130 ((1658880:ℝ)/86822723) 88 :=
  ModSixteenLongWheel.wheel_error base_bound

end ModSixteenLongPeriodCert
end

noncomputable section
namespace ModSixteenLongRanks
open ModSixteenGridLongData (inv16)
open Finset ModSixteenLongWheel ModSixteenLongResidue

noncomputable def base (a n : ℕ) := (n+16-a)/16
noncomputable def extend (p : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((a * inv16 (p % 16)) % 16) (n/p)
noncomputable def Correct (w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a, U a → ∀ n : ℕ, wheelCount w a n = f a n

theorem base_ok : Correct 2 base := by
  intro a ha n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter (fun k => k.Coprime 2 ∧ k % 16=a)).card = (n+16-a)/16
  rw [Nat.floor_natCast]
  have hu : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := ha
  symm
  calc
    _ = (range ((n+16-a)/16)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => 16*j+a)
      · intro j hj
        have h := mem_range.mp hj
        have mod : (16*j+a) % 16=a := by omega
        have cop : (16*j+a).Coprime 2 := coprime_two.mpr (by omega)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,cop,mod⟩
      · intro j _ k _ eq
        omega
      · intro m hm
        obtain ⟨hm,_,hr⟩ := mem_filter.mp hm
        have h := mem_Icc.mp hm
        exact ⟨m/16,mem_range.mpr (by omega),by omega⟩

theorem nat_quot (w a n p : ℕ) :
    wheelCount w a ((n:ℝ)/p) = wheelCount w a ((n/p : ℕ):ℝ) := by
  change ((Icc 1 ⌊(n:ℝ)/p⌋₊).filter _).card = ((Icc 1 ⌊((n/p:ℕ):ℝ)⌋₊).filter _).card
  rw [Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]

theorem step {w p : ℕ} {f : ℕ → ℕ → ℕ} (hp : p.Prime) (hc : p.Coprime w)
    (hu : U (p % 16)) (old : Correct w f) : Correct (w*p) (extend p f) := by
  intro a ha n
  have eq := split hp hc hu (unit_lt ha) (Nat.cast_nonneg (α:=ℝ) n)
  rw [nat_quot,old a ha,old _ (unit_mul hu ha)] at eq
  unfold extend
  omega

noncomputable def f := extend 31 (extend 29 (extend 23 (extend 19 (extend 17 (extend 13
  (extend 11 (extend 7 (extend 5 (extend 3 base)))))))))

theorem exact_rank : Correct 200560490130 f := by
  have s3 := step (p:=3) (by decide) (by decide) (by decide) base_ok
  have s5 := step (p:=5) (by decide) (by decide) (by decide) s3
  have s7 := step (p:=7) (by decide) (by decide) (by decide) s5
  have s11 := step (p:=11) (by decide) (by decide) (by decide) s7
  have s13 := step (p:=13) (by decide) (by decide) (by decide) s11
  have s17 := step (p:=17) (by decide) (by decide) (by decide) s13
  have s19 := step (p:=19) (by decide) (by decide) (by decide) s17
  have s23 := step (p:=23) (by decide) (by decide) (by decide) s19
  have s29 := step (p:=29) (by decide) (by decide) (by decide) s23
  exact step (p:=31) (by decide) (by decide) (by decide) s29

noncomputable def betaProp : Prop := ∀ a < 16, U a → (f a 16000000 : ℤ) = ModSixteenGridLongData.beta a
noncomputable instance : Decidable betaProp := by unfold betaProp; infer_instance
def kBeta : PLift betaProp := ⟨by decide +kernel⟩

theorem beta_eq (a : ℕ) (ha : U a) :
    (wheelCount 200560490130 a (16000000:ℝ) : ℝ) = (ModSixteenGridLongData.beta a : ℝ) := by
  have h := exact_rank a ha 16000000
  have k := kBeta.down a (unit_lt ha) ha
  rw [← k]
  exact_mod_cast h

end ModSixteenLongRanks
end

noncomputable section
namespace ModSixteenLongAbel
open ModSixteenLongWheel ModSixteenLongResidue

noncomputable def hit (a n : ℕ) : ℝ := if n.Coprime 200560490130 ∧ n % 16 = a then 1 else 0

theorem count_hit (a : ℕ) (t : ℝ) :
    ModThreeLogAbel.count (hit a) t = (wheelCount 200560490130 a t : ℝ) := by
  classical
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime 200560490130 ∧ n % 16 = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime 200560490130 ∧ n % 16 = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n
      simp
    · omega
  unfold ModThreeLogAbel.count hit
  rw [Finset.sum_boole, sets]
  rfl

theorem weighted (a : ℕ) (ha : U a) {b u L : ℝ}
    (hb : 0 < b) (hu : b ≤ u) (hlog : 0 ≤ L + Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k)*hit a k) -
      ((L + Real.log u)*(1658880/86822723)*u -
        (L + Real.log b)*(wheelCount 200560490130 a b : ℝ) - (1658880/86822723)*(u-b))| ≤
      88*(L + Real.log u + Real.log (u/b)) := by
  have bound := ModThreeLogAbel.weighted (hit a) hb hu hlog (ρ := 1658880/86822723) (E := 88)
    (fun t ht => by
      rw [count_hit]
      exact ModSixteenLongPeriodCert.count_bound a ha t (hb.le.trans ht.1))
  simpa only [count_hit] using bound

end ModSixteenLongAbel
end

noncomputable section
namespace ModSixteenLongSum
open ModSixteenGridLongData (inv16)
open Finset ModThreeLogShort ModThreeLogSplit ModThreeLogLargeSum ModSixteenLongResidue
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable def factors (B n : ℕ) := n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime wheel ∧ dm.2.Coprime wheel)

theorem mass_eq (B n : ℕ) : contribution B n = ∑ dm ∈ factors B n,
    (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ) := by
  change ((rough wheel μ * largeFactors (rough wheel ζ) B) n) * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, factors, sum_filter]
  apply sum_congr rfl
  rintro ⟨d,m⟩ h
  obtain ⟨eq,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d*m=n at eq
  have hm : m ≠ 0 := by intro z; simp [z] at eq; omega
  change (if d.Coprime wheel then (μ d : ℝ) else 0) *
      ((if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) -
       (if m ≤ B then (if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) else 0)) * Real.log n =
    (if B < m ∧ d.Coprime wheel ∧ m.Coprime wheel then (μ d : ℝ) * Real.log (d*m : ℕ) else 0)
  have hz : (ζ m : ℕ) = 1 := by simp [ArithmeticFunction.zeta_apply, hm]
  by_cases hB : m ≤ B
  · simp [hB, Nat.not_lt.mpr hB]
  · by_cases hd : d.Coprime wheel <;> by_cases hc : m.Coprime wheel <;>
      simp [hB, Nat.lt_of_not_ge hB, hd, hc, hz, eq]
    rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left ⟨hd, hc⟩]

noncomputable def mults (B x d a : ℕ) := (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ (d*m) % 16=a)

theorem sum_eq (B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x+1)).filter (fun n => n % 16=a), contribution B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults B x d a, Real.log (d*m : ℕ) := by
  classical
  let rows := (range (x+1)).filter (fun n => n % 16=a)
  let pairs := rows.biUnion (factors B)
  let weight := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divs B x ∧ dm.2 ∈ mults B x dm.1 a := by
    obtain ⟨d,m⟩ := dm
    change (d,m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion,rows,mem_filter,mem_range,factors,Nat.mem_divisorsAntidiagonal,
      divs,mults,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx,hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d*B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m*d ≤ x := by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos,(Nat.le_div_iff_mul_le hB).mpr hdx⟩,hd⟩,
        ⟨⟨hm,(Nat.le_div_iff_mul_le hdpos).mpr hmx⟩,hc,hr⟩⟩
    · rintro ⟨⟨⟨hdp,hdx⟩,hd⟩,⟨⟨hm,hmx⟩,hc,hr⟩⟩
      have pos : 0 < d*m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0< d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d*m, ⟨by omega,hr⟩,⟨rfl,pos.ne'⟩,hm,hd,hc⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, weight dm := by simp_rw [mass_eq]; rfl
    _ = ∑ dm ∈ pairs, weight dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divs B x, ∑ m ∈ mults B x d a, weight (d,m) :=
      sum_finset_product pairs (divs B x) (fun d => mults B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl

theorem unit_of_wheel {d : ℕ} (hc : d.Coprime wheel) : U (d % 16) :=
  unit_of_two (Nat.Coprime.of_dvd_right (by decide : 2 ∣ wheel) hc)

theorem residue_of_mem {B x d a : ℕ} (hd : d ∈ divs B x) (ha : a < 16) :
    mults B x d a = (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ m % 16=(a * inv16 (d % 16)) % 16) := by
  have nz := unit_of_wheel (mem_filter.mp hd).2
  ext m
  simp only [mults,mem_filter,mul_mod_iff nz ha]

end ModSixteenLongSum
end

noncomputable section
namespace ModSixteenLongRows
open ModSixteenGridLongData (inv16)
open Finset ModThreeLogShort ModSixteenLongSum ModSixteenLongWheel ModSixteenLongAbel
open ModThreeLogLargeSum (contribution divs)
open ModSixteenLongResidue
open scoped ArithmeticFunction.Moebius

noncomputable def mainTerm (B a x d : ℕ) : ℝ :=
  let L := Real.log d
  let b : ℝ := B
  let u : ℝ := (x:ℝ)/d
  let density : ℝ := 1658880/86822723
  Real.log x*density*u - (L+Real.log b)*(wheelCount wheel ((a * inv16 (d % 16)) % 16) b : ℝ) -
    density*(u-b)

noncomputable def errorTerm (B x d : ℕ) : ℝ :=
  let u : ℝ := (x:ℝ)/d
  88*(Real.log x + Real.log (u/B))

theorem row_error {B a x d : ℕ} (hB : 0 < B) (ha : U a) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults B x d a, Real.log (d*m : ℕ)) - mainTerm B a x d| ≤ errorTerm B x d := by
  obtain ⟨hdI, hc⟩ := mem_filter.mp hd
  have hdp : 0 < d := (mem_Icc.mp hdI).1
  have cap : d*B ≤ x := (Nat.le_div_iff_mul_le hB).mp (mem_Icc.mp hdI).2
  have hdreal : 0 < (d:ℝ) := by exact_mod_cast hdp
  have hbu : (B:ℝ) ≤ (x:ℝ)/d :=
    (le_div_iff₀ hdreal).mpr (by exact_mod_cast (Nat.mul_comm d B ▸ cap))
  have hxpos : 0 < x := (Nat.mul_pos hdp hB).trans_le cap
  have nz := unit_of_wheel hc
  have hr0 : U ((a * inv16 (d % 16)) % 16) := unit_mul nz ha
  have dl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hdp)
  have ul : 0 ≤ Real.log ((x:ℝ)/d) :=
    Real.log_nonneg ((show (1:ℝ) ≤ B by exact_mod_cast hB).trans hbu)
  have logeq : Real.log d + Real.log ((x:ℝ)/d) = Real.log x := by
    rw [Real.log_div (by exact_mod_cast hxpos.ne') hdreal.ne']
    ring
  have wt := weighted ((a * inv16 (d % 16)) % 16) hr0 (b := (B:ℝ)) (u := (x:ℝ)/d)
    (L := Real.log d) (by exact_mod_cast hB) hbu (add_nonneg dl ul)
  have s : (∑ m ∈ mults B x d a, Real.log (d*m : ℕ)) =
      ∑ m ∈ Ioc B (x/d), (Real.log d + Real.log m)*hit ((a * inv16 (d % 16)) % 16) m := by
    rw [residue_of_mem hd (unit_lt ha), sum_filter]
    apply sum_congr rfl
    intro m hm
    have mp : 0 < m := hB.trans (mem_Ioc.mp hm).1
    by_cases h : m.Coprime wheel ∧ m % 16=(a * inv16 (d % 16)) % 16
    · simp only [ite_eq_left h]
      have eval : hit ((a * inv16 (d % 16)) % 16) m = 1 := ite_eq_left h
      rw [eval, mul_one, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast hdp.ne') (by exact_mod_cast mp.ne')]
    · have eval : hit ((a * inv16 (d % 16)) % 16) m = 0 := ite_eq_right h
      rw [ite_eq_right h, eval, mul_zero]
  rw [s]
  simpa only [Nat.floor_div_natCast,Nat.floor_natCast,mainTerm,errorTerm,wheel,logeq] using wt

theorem total_error {B a x : ℕ} (hB : 0 < B) (ha : U a) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % 16=a), contribution B n) -
      (∑ d ∈ divs B x, (μ d:ℝ) * mainTerm B a x d)| ≤
      ∑ d ∈ divs B x, |(μ d:ℝ)| * errorTerm B x d := by
  rw [sum_eq B a x hB, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (row_error hB ha hd) (abs_nonneg _)

end ModSixteenLongRows
end

noncomputable section
namespace ModSixteenLongGrouped
open ModSixteenGridLongData (inv16)
open Finset ModThreeLogShort ModSixteenLongSum ModSixteenLongWheel ModSixteenLongRows
open ModThreeLogLargeSum (contribution divs)
open ModSixteenLongResidue
open scoped ArithmeticFunction.Moebius

noncomputable def divClass (B x c : ℕ) := (divs B x).filter (fun d => d % 16=c)

noncomputable def mainBlock (B a x c : ℕ) : ℝ :=
  let F := divClass B x c
  let ρ : ℝ := 1658880/86822723
  ρ*x*(Real.log x-1)*(∑ d ∈ F, (μ d:ℝ)/d) + ρ*B*(∑ d ∈ F, (μ d:ℝ)) -
    (wheelCount wheel ((a * inv16 c) % 16) B : ℝ)*(∑ d ∈ F, (μ d:ℝ)*(Real.log B+Real.log d))

noncomputable def totalBudget (B x : ℕ) : ℝ :=
  88*((2*Real.log x - Real.log B)*(∑ d ∈ divs B x, |(μ d:ℝ)|) -
    ∑ d ∈ divs B x, |(μ d:ℝ)| * Real.log d)

theorem block_eq (B a x c : ℕ) :
    ∑ d ∈ divClass B x c, (μ d:ℝ)*mainTerm B a x d = mainBlock B a x c := by
  simp only [mainBlock, mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have eq := (mem_filter.mp hd).2
  simp only [mainTerm,eq]
  ring

theorem class_empty (B x c : ℕ) (hc : ¬ U c) : divClass B x c = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨h, z⟩ := mem_filter.mp hd
  have u := unit_of_wheel (mem_filter.mp h).2
  rw [z] at u
  exact hc u

theorem eight {M : Type*} [AddCommMonoid M] (B x : ℕ) (g : ℕ → M) :
    ∑ d ∈ divs B x, g d = ∑ d ∈ divClass B x 1, g d + ∑ d ∈ divClass B x 3, g d +
      ∑ d ∈ divClass B x 5, g d + ∑ d ∈ divClass B x 7, g d + ∑ d ∈ divClass B x 9, g d +
      ∑ d ∈ divClass B x 11, g d + ∑ d ∈ divClass B x 13, g d + ∑ d ∈ divClass B x 15, g d := by
  rw [← sum_fiberwise_of_maps_to (fun d _ => mem_range.mpr (Nat.mod_lt d (by norm_num : 0 < 16))) g]
  have z (c : ℕ) (hc : ¬ U c) : ∑ i ∈ (divs B x).filter (fun i => i % 16 = c), g i = 0 := by
    change ∑ i ∈ divClass B x c, g i = 0
    rw [class_empty B x c hc, sum_empty]
  simp only [sum_range_succ,sum_range_zero,zero_add,z 0 (by decide),z 2 (by decide),
    z 4 (by decide),z 6 (by decide),z 8 (by decide),z 10 (by decide),z 12 (by decide),
    z 14 (by decide),add_zero]
  rfl

theorem main_rearrange (B a x : ℕ) :
    (∑ d ∈ divs B x, (μ d:ℝ)*mainTerm B a x d) = mainBlock B a x 1 + mainBlock B a x 3 +
      mainBlock B a x 5 + mainBlock B a x 7 + mainBlock B a x 9 + mainBlock B a x 11 +
      mainBlock B a x 13 + mainBlock B a x 15 := by
  rw [eight]
  simp only [block_eq]

theorem error_rearrange {B x : ℕ} (hB : 0 < B) :
    (∑ d ∈ divs B x, |(μ d:ℝ)| * errorTerm B x d) = totalBudget B x := by
  simp only [totalBudget,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hi := (mem_Icc.mp (mem_filter.mp hd).1)
  have hdpos : 0 < d := hi.1
  have xpos : 0 < x := (Nat.mul_pos hdpos hB).trans_le ((Nat.le_div_iff_mul_le hB).mp hi.2)
  have hn : (x:ℝ) ≠ 0 := by exact_mod_cast xpos.ne'
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have bn : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [errorTerm,Real.log_div (div_ne_zero hn dn) bn,Real.log_div hn dn]
  ring

theorem grouped_error {B a x : ℕ} (hB : 0 < B) (ha : U a) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % 16=a), contribution B n) -
      (mainBlock B a x 1 + mainBlock B a x 3 + mainBlock B a x 5 + mainBlock B a x 7 +
        mainBlock B a x 9 + mainBlock B a x 11 + mainBlock B a x 13 + mainBlock B a x 15)| ≤
      totalBudget B x := by
  simpa only [main_rearrange,error_rearrange hB] using total_error (x:=x) hB ha

end ModSixteenLongGrouped
end

noncomputable section
namespace ModSixteenLongRegLog

theorem loop_eq (init square : ℕ × ℕ) (k : ℕ) :
    (ModSixteenLongRegister.loop init square k).power = (ModThreeRoundedLog.loop init square k).power ∧
      (ModSixteenLongRegister.loop init square k).acc = (ModThreeRoundedLog.loop init square k).acc := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [ModSixteenLongRegister.loop,ModThreeRoundedLog.loop,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem ratio_eq (n d : ℕ) :
    ModSixteenLongRegister.logratio n d = ModThreeRoundedLog.logratio n d :=
  (loop_eq _ _ 25).2

def kThird : PLift (ModThreeRoundedLog.logratio 1 3 = (49946518145322860,49946518145322893)) :=
  ⟨by decide +kernel⟩

theorem logn_eq (n : ℕ) : ModSixteenLongRegister.logn n = ModThreeRoundedLog.logn n := by
  simp only [ModSixteenLongRegister.logn,ModThreeRoundedLog.logn,ratio_eq,kThird.down]

theorem lb_eq : ModSixteenLongRegister.lb = ModThreeRoundedLog.logn 16000000 :=
  ModThreeRegisterInputs.inputs.2.2

theorem mu_eq (d : ℕ) (hd : d ≤ 28438) :
    ModSixteenLongRegister.mu d =
      if d.Coprime 200560490130 then ArithmeticFunction.moebius d else 0 := by
  have h : ModThreeRegisterPrimitives.mu d = ModThreeLogCertifiedEndpoint.table.value d :=
    ModThreeRegisterInputs.inputs.1 d hd
  exact h.trans (ModThreeLogCertifiedEndpoint.table.sound d (by omega))

end ModSixteenLongRegLog
end

noncomputable section
namespace ModSixteenLongRegScan
open ModSixteenLongRegister

theorem scan_valid {n d : ℕ} (h : scan n d = true) : ∀ i < n, valid (d+i) = true := by
  induction n generalizing d with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [scan,Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih h.2 i (by omega)
      rwa [show d+1+i = d+(i+1) by omega] at this

theorem scan_append {m n d : ℕ} (l : scan m d = true) (r : scan n (d+m) = true) :
    scan (m+n) d = true := by
  induction m generalizing d with
  | zero => simpa using r
  | succ m ih =>
    simp only [scan,Bool.and_eq_true] at l
    rw [show m+1+n = (m+n)+1 by omega]
    simp only [scan,Bool.and_eq_true]
    exact ⟨l.1,ih l.2 (by rwa [show d+1+m = d+(m+1) by omega])⟩

set_option maxRecDepth 8192 in
theorem all : scan 25288 1 = true := by
  have h := scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (k1.down) (scan_append (k129.down) (k257.down))) (scan_append (k385.down) (scan_append (k513.down) (k641.down)))) (scan_append (scan_append (k769.down) (scan_append (k897.down) (k1025.down))) (scan_append (k1153.down) (scan_append (k1281.down) (k1409.down))))) (scan_append (scan_append (scan_append (k1537.down) (scan_append (k1665.down) (k1793.down))) (scan_append (k1921.down) (scan_append (k2049.down) (k2177.down)))) (scan_append (scan_append (k2305.down) (scan_append (k2433.down) (k2561.down))) (scan_append (k2689.down) (scan_append (k2817.down) (k2945.down)))))) (scan_append (scan_append (scan_append (scan_append (k3073.down) (scan_append (k3201.down) (k3329.down))) (scan_append (k3457.down) (scan_append (k3585.down) (k3713.down)))) (scan_append (scan_append (k3841.down) (scan_append (k3969.down) (k4097.down))) (scan_append (k4225.down) (scan_append (k4353.down) (k4481.down))))) (scan_append (scan_append (scan_append (k4609.down) (scan_append (k4737.down) (k4865.down))) (scan_append (k4993.down) (scan_append (k5121.down) (k5249.down)))) (scan_append (scan_append (k5377.down) (scan_append (k5505.down) (k5633.down))) (scan_append (scan_append (k5761.down) (k5889.down)) (scan_append (k6017.down) (k6145.down))))))) (scan_append (scan_append (scan_append (scan_append (scan_append (k6273.down) (scan_append (k6401.down) (k6529.down))) (scan_append (k6657.down) (scan_append (k6785.down) (k6913.down)))) (scan_append (scan_append (k7041.down) (scan_append (k7169.down) (k7297.down))) (scan_append (k7425.down) (scan_append (k7553.down) (k7681.down))))) (scan_append (scan_append (scan_append (k7809.down) (scan_append (k7937.down) (k8065.down))) (scan_append (k8193.down) (scan_append (k8321.down) (k8449.down)))) (scan_append (scan_append (k8577.down) (scan_append (k8705.down) (k8833.down))) (scan_append (scan_append (k8961.down) (k9089.down)) (scan_append (k9217.down) (k9345.down)))))) (scan_append (scan_append (scan_append (scan_append (k9473.down) (scan_append (k9601.down) (k9729.down))) (scan_append (k9857.down) (scan_append (k9985.down) (k10113.down)))) (scan_append (scan_append (k10241.down) (scan_append (k10369.down) (k10497.down))) (scan_append (k10625.down) (scan_append (k10753.down) (k10881.down))))) (scan_append (scan_append (scan_append (k11009.down) (scan_append (k11137.down) (k11265.down))) (scan_append (k11393.down) (scan_append (k11521.down) (k11649.down)))) (scan_append (scan_append (k11777.down) (scan_append (k11905.down) (k12033.down))) (scan_append (scan_append (k12161.down) (k12289.down)) (scan_append (k12417.down) (k12545.down)))))))) (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (k12673.down) (scan_append (k12801.down) (k12929.down))) (scan_append (k13057.down) (scan_append (k13185.down) (k13313.down)))) (scan_append (scan_append (k13441.down) (scan_append (k13569.down) (k13697.down))) (scan_append (k13825.down) (scan_append (k13953.down) (k14081.down))))) (scan_append (scan_append (scan_append (k14209.down) (scan_append (k14337.down) (k14465.down))) (scan_append (k14593.down) (scan_append (k14721.down) (k14849.down)))) (scan_append (scan_append (k14977.down) (scan_append (k15105.down) (k15233.down))) (scan_append (k15361.down) (scan_append (k15489.down) (k15617.down)))))) (scan_append (scan_append (scan_append (scan_append (k15745.down) (scan_append (k15873.down) (k16001.down))) (scan_append (k16129.down) (scan_append (k16257.down) (k16385.down)))) (scan_append (scan_append (k16513.down) (scan_append (k16641.down) (k16769.down))) (scan_append (k16897.down) (scan_append (k17025.down) (k17153.down))))) (scan_append (scan_append (scan_append (k17281.down) (scan_append (k17409.down) (k17537.down))) (scan_append (k17665.down) (scan_append (k17793.down) (k17921.down)))) (scan_append (scan_append (k18049.down) (scan_append (k18177.down) (k18305.down))) (scan_append (scan_append (k18433.down) (k18561.down)) (scan_append (k18689.down) (k18817.down))))))) (scan_append (scan_append (scan_append (scan_append (scan_append (k18945.down) (scan_append (k19073.down) (k19201.down))) (scan_append (k19329.down) (scan_append (k19457.down) (k19585.down)))) (scan_append (scan_append (k19713.down) (scan_append (k19841.down) (k19969.down))) (scan_append (k20097.down) (scan_append (k20225.down) (k20353.down))))) (scan_append (scan_append (scan_append (k20481.down) (scan_append (k20609.down) (k20737.down))) (scan_append (k20865.down) (scan_append (k20993.down) (k21121.down)))) (scan_append (scan_append (k21249.down) (scan_append (k21377.down) (k21505.down))) (scan_append (scan_append (k21633.down) (k21761.down)) (scan_append (k21889.down) (k22017.down)))))) (scan_append (scan_append (scan_append (scan_append (k22145.down) (scan_append (k22273.down) (k22401.down))) (scan_append (k22529.down) (scan_append (k22657.down) (k22785.down)))) (scan_append (scan_append (k22913.down) (scan_append (k23041.down) (k23169.down))) (scan_append (k23297.down) (scan_append (k23425.down) (k23553.down))))) (scan_append (scan_append (scan_append (k23681.down) (scan_append (k23809.down) (k23937.down))) (scan_append (k24065.down) (scan_append (k24193.down) (k24321.down)))) (scan_append (scan_append (k24449.down) (scan_append (k24577.down) (k24705.down))) (scan_append (scan_append (k24833.down) (k24961.down)) (scan_append (k25089.down) (k25217.down))))))))
  exact h

theorem valid_all (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 25288) : valid d = true := by
  have := scan_valid all (d-1) (by omega)
  rwa [show 1+(d-1) = d by omega] at this

end ModSixteenLongRegScan
end

noncomputable section
namespace ModSixteenLongRegState
open ModSixteenLongRegister ModSixteenGridLongData Finset ModSixteenLongResidue

noncomputable def eu (d : ℕ) : ℤ := ((P / d : ℕ) : ℤ) * mu d
noncomputable def ew (d : ℕ) : ℤ := ((ceilDiv P d : ℕ) : ℤ) * mu d
noncomputable def el (d : ℕ) : ℤ := (((logn d).1 + lb.1 : ℕ) : ℤ) * mu d
noncomputable def eh (d : ℕ) : ℤ := (((logn d).2 + lb.2 : ℕ) : ℤ) * mu d
noncomputable def es (d : ℕ) : ℤ := if mu d = 0 then 0 else ((logn d).1 : ℤ)
noncomputable def ek (d : ℕ) : ℕ := if mu d = 0 then 0 else 1

noncomputable def tot (c j : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range j, f (16*i+c)

noncomputable def expected (c j : ℕ) : State :=
  ⟨tot c j mu, tot c j (fun d => min (eu d) (ew d)),
    tot c j (fun d => max (eu d) (ew d) - min (eu d) (ew d)),
    tot c j (fun d => min (el d) (eh d)),
    tot c j (fun d => max (el d) (eh d) - min (el d) (eh d)), tot c j es⟩

theorem initial_at (c : ℕ) (hc : U c) : initial (c/2) = true := by
  rcases hc with h|h|h|h|h|h|h|h <;> subst c
  exacts [init0.down,init1.down,init2.down,init3.down,init4.down,init5.down,init6.down,init7.down]

theorem invariant (c : ℕ) (hc : U c) (j : ℕ) (hj : 16*j+c ≤ 25304) :
    rank (c/2) j = ∑ i ∈ range j, ek (16*i+c) ∧
      state (c/2) (rank (c/2) j) = expected c j := by
  have hu : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 ∨ c = 11 ∨ c = 13 ∨ c = 15 := hc
  induction j with
  | zero =>
    have hi := initial_at c hc
    simp only [initial,decide_eq_true_eq] at hi
    refine ⟨by simp [hi.1],?_⟩
    rw [hi.1,hi.2]
    simp [expected,tot]
  | succ j ih =>
    obtain ⟨hr,hs⟩ := ih (by omega)
    have hv := ModSixteenLongRegScan.valid_all (16*j+c) (by omega) (by omega)
    have e0 : ¬((16*j+c) % 2 = 0) := by omega
    have e1 : (16*j+c) % 16 / 2 = c/2 := by omega
    have e2 : (16*j+c) / 16 = j := by omega
    simp only [valid,e0,e1,e2,ite_false] at hv
    by_cases hm : mu (16*j+c) = 0
    · simp only [hm,ite_true,decide_eq_true_eq] at hv
      have z : ek (16*j+c) = 0 := by simp [ek,hm]
      refine ⟨by rw [← hv,hr,sum_range_succ,z,Nat.add_zero],?_⟩
      rw [← hv,hs]
      simp only [expected,tot,sum_range_succ,eu,ew,el,eh,es,hm,mul_zero,min_self,max_self,
        sub_self,ite_true,add_zero]
    · simp only [hm,ite_false,decide_eq_true_eq] at hv
      have z : ek (16*j+c) = 1 := by simp [ek,hm]
      refine ⟨by rw [hv.1,hr,sum_range_succ,z],?_⟩
      rw [hv.2,hs]
      simp only [expected,tot,sum_range_succ,step,es,eu,ew,el,eh,hm,ite_false,add_sub_assoc]

noncomputable def J (N c : ℕ) : ℕ := (N+16-c)/16

theorem reindex {α : Type*} [AddCommMonoid α] (c N : ℕ) (hc : c < 16) (f : ℕ → α) :
    ∑ i ∈ range (J N c), f (16*i+c) = ∑ d ∈ (range (N+1)).filter (fun d => d % 16 = c), f d := by
  symm
  apply Finset.sum_nbij' (fun d => d/16) (fun i => 16*i+c)
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    simp only [mem_range,J]
    omega
  · intro i hi
    simp only [mem_range,J] at hi
    simp only [mem_filter,mem_range]
    omega
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    omega
  · intro i _
    omega
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    rw [show 16*(d/16)+c = d by omega]

end ModSixteenLongRegState
end

noncomputable section
namespace ModSixteenLongRegMoments
open ModSixteenLongRegister ModSixteenGridLongData Finset ModSixteenLongRegState ModSixteenLongGrouped
open ModSixteenLongResidue
open ModThreeLogLargeSum (divs)
open scoped ArithmeticFunction.Moebius

theorem to_class (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 25288) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (zero : ∀ d, mu d = 0 → f d = 0) :
    ∑ d ∈ (range (x/16000000+1)).filter (fun d => d % 16 = c), f d =
      ∑ d ∈ divClass 16000000 x c, f d := by
  have hc0 := unit_pos hc
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨h, r⟩ := mem_filter.mp hd
    have h1 := mem_Icc.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), r⟩
  · intro d hd no
    obtain ⟨h, r⟩ := mem_filter.mp hd
    have le : d ≤ x/16000000 := by have := mem_range.mp h; omega
    apply zero
    rw [ModSixteenLongRegLog.mu_eq d (by omega)]
    have pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with z | z
      · subst z
        omega
      · exact z
    have nc : ¬ d.Coprime 200560490130 := fun hcop =>
      no (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos, le⟩, hcop⟩, r⟩)
    simp [nc]

noncomputable def kc (x c : ℕ) : ℕ := rank (c/2) (J (x/16000000) c)
noncomputable def wc (x c : ℕ) : State := state (c/2) (kc x c)

theorem class_eq (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 25288) :
    kc x c = ∑ d ∈ divClass 16000000 x c, ek d ∧ wc x c = expected c (J (x/16000000) c) := by
  have hcl := unit_lt hc
  obtain ⟨h1, h2⟩ := invariant c hc (J (x/16000000) c) (by simp only [J]; omega)
  refine ⟨?_, h2⟩
  rw [kc, h1, reindex c _ hcl (fun d => ek d),
    to_class x c hc cap (fun d => ek d) (fun d h => by simp [ek, h])]

theorem tot_eq (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 25288) (f : ℕ → ℤ)
    (zero : ∀ d, mu d = 0 → f d = 0) :
    tot c (J (x/16000000) c) f = ∑ d ∈ divClass 16000000 x c, f d := by
  rw [tot, reindex c _ (unit_lt hc) f, to_class x c hc cap f zero]

theorem mem_facts {x c d : ℕ} (cap : x/16000000 ≤ 25288) (hd : d ∈ divClass 16000000 x c) :
    1 ≤ d ∧ (mu d : ℝ) = (μ d : ℝ) := by
  obtain ⟨h, _⟩ := mem_filter.mp hd
  obtain ⟨hI, hcop⟩ := mem_filter.mp h
  have hI := mem_Icc.mp hI
  have hc : d.Coprime 200560490130 := hcop
  refine ⟨hI.1, ?_⟩
  rw [ModSixteenLongRegLog.mu_eq d (by omega), ite_eq_left hc]

theorem sign_bounds (s : ℤ) {p1 p2 : ℕ} {v : ℝ} (lo : (p1:ℝ) ≤ v) (hi : v ≤ (p2:ℝ)) :
    ((min ((p1:ℤ)*s) ((p2:ℤ)*s) : ℤ) : ℝ) ≤ s*v ∧
      (s:ℝ)*v ≤ ((max ((p1:ℤ)*s) ((p2:ℤ)*s) : ℤ) : ℝ) := by
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_natCast]
  rcases le_total 0 (s:ℝ) with h | h
  · exact ⟨(min_le_left _ _).trans (by nlinarith),
      (by nlinarith : (s:ℝ)*v ≤ (p2:ℝ)*s).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith),
      (by nlinarith : (s:ℝ)*v ≤ (p1:ℝ)*s).trans (le_max_left _ _)⟩

theorem recip_bounds (d : ℕ) (hd : 0 < d) :
    ((P/d : ℕ):ℝ) ≤ (2:ℝ)^56/d ∧ (2:ℝ)^56/d ≤ ((ceilDiv P d : ℕ):ℝ) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^56 = ((P:ℕ):ℝ) := by norm_num [P]
  constructor
  · rw [le_div_iff₀ hdR, two]
    exact_mod_cast Nat.div_mul_le_self P d
  · rw [div_le_iff₀ hdR, two]
    have h := Nat.lt_mul_div_succ (P+d-1) hd
    have k : P ≤ ceilDiv P d * d := by
      unfold ceilDiv
      rw [Nat.mul_succ, Nat.mul_comm d] at h
      omega
    exact_mod_cast k

theorem log_bounds (d : ℕ) (hd : 0 < d) :
    ((((logn d).1 + lb.1 : ℕ)) : ℝ) ≤ (2:ℝ)^56*(Real.log 16000000 + Real.log d) ∧
    (2:ℝ)^56*(Real.log 16000000 + Real.log d) ≤ ((((logn d).2 + lb.2 : ℕ)) : ℝ) := by
  have a := ModThreeRoundedLog.logn_sound 16000000 (by norm_num)
  have b := ModThreeRoundedLog.logn_sound d hd
  rw [ModSixteenLongRegLog.logn_eq d, ModSixteenLongRegLog.lb_eq]
  simp only [ModThreeRoundedLog.Covers, ModThreeRoundedLog.P] at a b
  push_cast at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem point (d : ℕ) (h1 : 1 ≤ d) (hmu : (mu d : ℝ) = (μ d : ℝ)) :
    ((min (eu d) (ew d) : ℤ) : ℝ) ≤ (2:ℝ)^56*((μ d:ℝ)/d) ∧
    (2:ℝ)^56*((μ d:ℝ)/d) ≤
      ((min (eu d) (ew d) + (max (eu d) (ew d) - min (eu d) (ew d)) : ℤ) : ℝ) ∧
    ((min (el d) (eh d) : ℤ) : ℝ) ≤ (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) ∧
    (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) ≤
      ((min (el d) (eh d) + (max (el d) (eh d) - min (el d) (eh d)) : ℤ) : ℝ) ∧
    ((ek d : ℕ) : ℝ) = |(μ d:ℝ)| ∧
    ((es d : ℤ) : ℝ) ≤ (2:ℝ)^56*(|(μ d:ℝ)| * Real.log d) := by
  have hd : 0 < d := h1
  have r := recip_bounds d hd
  have g := log_bounds d hd
  have sr := sign_bounds (mu d) r.1 r.2
  have sg := sign_bounds (mu d) g.1 g.2
  have hmu' : mu d = μ d := by exact_mod_cast hmu
  have ld : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast h1)
  have lnd := (ModThreeRoundedLog.logn_sound d hd).1
  have two : ((ModThreeRoundedLog.P : ℕ) : ℝ) = (2:ℝ)^56 := by norm_num [ModThreeRoundedLog.P]
  rw [← ModSixteenLongRegLog.logn_eq d, two] at lnd
  simp only [add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (mu d : ℝ) * ((2:ℝ)^56/d) = (2:ℝ)^56*((μ d:ℝ)/d) := by rw [hmu]; ring
    rw [← e]
    exact sr.1
  · have e : (mu d : ℝ) * ((2:ℝ)^56/d) = (2:ℝ)^56*((μ d:ℝ)/d) := by rw [hmu]; ring
    rw [← e]
    exact sr.2
  · have e : (mu d : ℝ) * ((2:ℝ)^56*(Real.log 16000000+Real.log d)) =
        (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) := by rw [hmu]; ring
    rw [← e]
    exact sg.1
  · have e : (mu d : ℝ) * ((2:ℝ)^56*(Real.log 16000000+Real.log d)) =
        (2:ℝ)^56*((μ d:ℝ)*(Real.log 16000000+Real.log d)) := by rw [hmu]; ring
    rw [← e]
    exact sg.2
  · rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [ek, hmu', h]
  · by_cases z : mu d = 0
    · simp only [es, z, ite_true, Int.cast_zero]
      positivity
    · have one : |(μ d:ℝ)| = 1 := by
        rw [← hmu]
        rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp_all
      simp only [es, z, ite_false, one, one_mul, Int.cast_natCast]
      exact lnd

theorem class_moments (x c : ℕ) (hc : U c) (cap : x/16000000 ≤ 25288) :
    let F := divClass 16000000 x c
    let w := wc x c
    ((w.m:ℤ):ℝ) = ∑ d ∈ F, (μ d:ℝ) ∧
    ((w.h:ℤ):ℝ) ≤ (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)/d) ∧
    (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)/d) ≤ ((w.h+w.dh:ℤ):ℝ) ∧
    ((w.t:ℤ):ℝ) ≤ (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)*(Real.log 16000000+Real.log d)) ∧
    (2:ℝ)^56*(∑ d ∈ F, (μ d:ℝ)*(Real.log 16000000+Real.log d)) ≤ ((w.t+w.dt:ℤ):ℝ) ∧
    ((kc x c:ℕ):ℝ) = ∑ d ∈ F, |(μ d:ℝ)| ∧
    ((w.s:ℤ):ℝ) ≤ (2:ℝ)^56*(∑ d ∈ F, |(μ d:ℝ)| * Real.log d) := by
  intro F w
  obtain ⟨hk, hw⟩ := class_eq x c hc cap
  have z1 : ∀ d, mu d = 0 → (fun d => min (eu d) (ew d)) d = 0 := fun d h => by simp [eu, ew, h]
  have z2 : ∀ d, mu d = 0 → (fun d => max (eu d) (ew d) - min (eu d) (ew d)) d = 0 :=
    fun d h => by simp [eu, ew, h]
  have z3 : ∀ d, mu d = 0 → (fun d => min (el d) (eh d)) d = 0 := fun d h => by simp [el, eh, h]
  have z4 : ∀ d, mu d = 0 → (fun d => max (el d) (eh d) - min (el d) (eh d)) d = 0 :=
    fun d h => by simp [el, eh, h]
  have z5 : ∀ d, mu d = 0 → es d = 0 := fun d h => by simp [es, h]
  have em : w.m = ∑ d ∈ F, mu d := by
    change (wc x c).m = _
    rw [hw]
    exact tot_eq x c hc cap mu (fun _ h => h)
  have eh0 : w.h = ∑ d ∈ F, min (eu d) (ew d) := by
    change (wc x c).h = _
    rw [hw]
    exact tot_eq x c hc cap _ z1
  have eh1 : w.h + w.dh = ∑ d ∈ F, (min (eu d) (ew d) + (max (eu d) (ew d) - min (eu d) (ew d))) := by
    change (wc x c).h + (wc x c).dh = _
    rw [hw, sum_add_distrib]
    exact congrArg₂ (· + ·) (tot_eq x c hc cap _ z1) (tot_eq x c hc cap _ z2)
  have et0 : w.t = ∑ d ∈ F, min (el d) (eh d) := by
    change (wc x c).t = _
    rw [hw]
    exact tot_eq x c hc cap _ z3
  have et1 : w.t + w.dt = ∑ d ∈ F, (min (el d) (eh d) + (max (el d) (eh d) - min (el d) (eh d))) := by
    change (wc x c).t + (wc x c).dt = _
    rw [hw, sum_add_distrib]
    exact congrArg₂ (· + ·) (tot_eq x c hc cap _ z3) (tot_eq x c hc cap _ z4)
  have es0 : w.s = ∑ d ∈ F, es d := by
    change (wc x c).s = _
    rw [hw]
    exact tot_eq x c hc cap _ z5
  have P (d : ℕ) (hd : d ∈ F) := point d (mem_facts cap hd).1 (mem_facts cap hd).2
  rw [eh1, et1, em, eh0, et0, es0, hk]
  simp only [Int.cast_sum, Nat.cast_sum, mul_sum]
  exact ⟨sum_congr rfl (fun d hd => (mem_facts cap hd).2), sum_le_sum (fun d hd => (P d hd).1),
    sum_le_sum (fun d hd => (P d hd).2.1), sum_le_sum (fun d hd => (P d hd).2.2.1),
    sum_le_sum (fun d hd => (P d hd).2.2.2.1), sum_congr rfl (fun d hd => (P d hd).2.2.2.2.1),
    sum_le_sum (fun d hd => (P d hd).2.2.2.2.2)⟩

end ModSixteenLongRegMoments
end

noncomputable section
namespace ModSixteenLongEnvelope
open Finset ModSixteenLongGrouped ModSixteenLongRegMoments ModSixteenLongRanks ModSixteenLongResidue
open ModSixteenGridLongData
open ModThreeLogLargeSum (divs contribution)
open scoped ArithmeticFunction.Moebius

noncomputable def longSum (a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 16 = a), contribution 16000000 n

theorem signed_products {l h A B u t : ℝ} (lo : l ≤ u) (hi : u ≤ h)
    (pos : 0 ≤ u) (tl : A ≤ t) (th : t ≤ B) :
    min (l*A) (h*A) ≤ u*t ∧ u*t ≤ max (l*B) (h*B) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left tl pos)
    by_cases sign : 0 ≤ A
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right lo sign)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hi (le_of_not_ge sign))
  · refine (mul_le_mul_of_nonneg_left th pos).trans ?_
    by_cases sign : 0 ≤ B
    · exact (mul_le_mul_of_nonneg_right hi sign).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_right lo (le_of_not_ge sign)).trans (le_max_left ..)

theorem group_bounds {X Lx H Mt T β h dh tt dt l0 l1 : ℝ}
    (hX : 0 ≤ X) (hL : 1 ≤ Lx) (hβ : 0 ≤ β)
    (lo : l0 ≤ 2^56*Lx) (hi : 2^56*Lx ≤ l1)
    (hh : h ≤ 2^56*H) (hh' : 2^56*H ≤ h+dh) (ht : tt ≤ 2^56*T) (ht' : 2^56*T ≤ tt+dt) :
    1658880*X*min ((l0-2^56)*h) ((l1-2^56)*h) + 1658880*16000000*Mt*2^56*2^56 -
        β*(tt+dt)*86822723*2^56 ≤
      86822723*2^56*2^56*((1658880/86822723)*X*(Lx-1)*H + (1658880/86822723)*16000000*Mt -
        β*T) ∧
    86822723*2^56*2^56*((1658880/86822723)*X*(Lx-1)*H + (1658880/86822723)*16000000*Mt -
        β*T) ≤
      1658880*X*max ((l0-2^56)*(h+dh)) ((l1-2^56)*(h+dh)) + 1658880*16000000*Mt*2^56*2^56 -
        β*tt*86822723*2^56 := by
  have u0 : (0:ℝ) ≤ 2^56*Lx - 2^56 := by nlinarith
  have sp := signed_products (sub_le_sub_right lo (2^56)) (sub_le_sub_right hi (2^56)) u0 hh hh'
  have e : (86822723:ℝ)*2^56*2^56*((1658880/86822723)*X*(Lx-1)*H +
      (1658880/86822723)*16000000*Mt - β*T) =
      1658880*X*((2^56*Lx-2^56)*(2^56*H)) + 1658880*16000000*Mt*2^56*2^56 -
        β*(2^56*T)*86822723*2^56 := by ring
  rw [e]
  have xp : (0:ℝ) ≤ 1658880*X := mul_nonneg (by norm_num) hX
  have bp : (0:ℝ) ≤ β*86822723*2^56 := mul_nonneg (mul_nonneg hβ (by norm_num)) (by norm_num)
  have b1 := mul_le_mul_of_nonneg_left sp.1 xp
  have b2 := mul_le_mul_of_nonneg_left sp.2 xp
  have c1 := mul_le_mul_of_nonneg_left ht' bp
  have c2 := mul_le_mul_of_nonneg_left ht bp
  constructor <;> linarith

noncomputable def Good (x : ℕ) (v : Agg) (M N A : ℝ) : Prop :=
  ((1658880*(x:ℤ)*v.h0 + 1658880*16000000*v.m*PP*PP - v.t1*C*PP : ℤ) : ℝ) ≤ (DD:ℝ)*M ∧
  (DD:ℝ)*M ≤ ((1658880*(x:ℤ)*v.h1 + 1658880*16000000*v.m*PP*PP - v.t0*C*PP : ℤ) : ℝ) ∧
  ((v.num:ℤ):ℝ) = N ∧ ((v.absLog:ℤ):ℝ) ≤ (2:ℝ)^56*A

theorem good_part {x a t : ℕ} {l0 l1 : ℤ} {v : Agg} {M N A : ℝ}
    (ha : U a) (ht : U t)
    (hx : 1 ≤ Real.log x) (cap : x/16000000 ≤ 25288)
    (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1)
    (g : Good x v M N A) :
    Good x (part a t (inv16 t) (x/16000000) l0 l1 v) (M + mainBlock 16000000 a x t)
      (N + ∑ d ∈ divClass 16000000 x t, |(μ d:ℝ)|)
      (A + ∑ d ∈ divClass 16000000 x t, |(μ d:ℝ)| * Real.log d) := by
  obtain ⟨cm, ch0, ch1, ct0, ct1, ck, cs⟩ := class_moments x t ht cap
  simp only [wc, kc, ModSixteenLongRegState.J] at cm ch0 ch1 ct0 ct1 ck cs
  have htm : t % 16 = t := Nat.mod_eq_of_lt (unit_lt ht)
  have hr0 : U ((a * inv16 t) % 16) := by
    have h := unit_mul (r := t) (by rwa [htm]) ha
    rwa [htm] at h
  have hbeta : (ModSixteenLongWheel.wheelCount ModThreeLogShort.wheel ((a * inv16 t) % 16)
      ((16000000:ℕ):ℝ) : ℝ) = (beta ((a * inv16 t) % 16) : ℝ) :=
    beta_eq _ hr0
  have bnn : (0:ℝ) ≤ (beta ((a * inv16 t) % 16) : ℝ) := by
    rw [← hbeta]
    positivity
  have mbe : mainBlock 16000000 a x t = (1658880/86822723)*(x:ℝ)*(Real.log x-1)*
      (∑ d ∈ divClass 16000000 x t, (μ d:ℝ)/d) +
      (1658880/86822723)*16000000*(∑ d ∈ divClass 16000000 x t, (μ d:ℝ)) -
      (beta ((a * inv16 t) % 16) : ℝ)*
        (∑ d ∈ divClass 16000000 x t, (μ d:ℝ)*(Real.log 16000000+Real.log d)) := by
    simp only [mainBlock]
    rw [hbeta]
    push_cast
    ring
  have gb := group_bounds (X := (x:ℝ)) (Mt := ∑ d ∈ divClass 16000000 x t, (μ d:ℝ))
    (by positivity) hx bnn logs.1 logs.2 ch0 (by push_cast at ch1; exact ch1) ct0
    (by push_cast at ct1; exact ct1)
  rw [← mbe] at gb
  obtain ⟨g1, g2, g3, g4⟩ := g
  unfold Good
  simp only [part, DD, C, PP] at g1 g2 ⊢
  push_cast at g1 g2 g3 g4 cm ck cs gb ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← cm] at gb
    linarith [gb.1]
  · rw [← cm] at gb
    linarith [gb.2]
  · rw [g3, ck]
  · linarith

theorem good_agg {x a : ℕ} {l0 l1 : ℤ} (ha : U a) (hx : 1 ≤ Real.log x)
    (cap : x/16000000 ≤ 25288)
    (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1) :
    Good x (agg a (x/16000000) l0 l1)
      (mainBlock 16000000 a x 1 + mainBlock 16000000 a x 3 + mainBlock 16000000 a x 5 +
        mainBlock 16000000 a x 7 + mainBlock 16000000 a x 9 + mainBlock 16000000 a x 11 +
        mainBlock 16000000 a x 13 + mainBlock 16000000 a x 15)
      (∑ d ∈ divs 16000000 x, |(μ d:ℝ)|) (∑ d ∈ divs 16000000 x, |(μ d:ℝ)| * Real.log d) := by
  have g0 : Good x ⟨0,0,0,0,0,0,0⟩ 0 0 0 := by simp [Good]
  have g1 := good_part (t:=1) ha (by decide) hx cap logs g0
  have g3 := good_part (t:=3) ha (by decide) hx cap logs g1
  have g5 := good_part (t:=5) ha (by decide) hx cap logs g3
  have g7 := good_part (t:=7) ha (by decide) hx cap logs g5
  have g9 := good_part (t:=9) ha (by decide) hx cap logs g7
  have g11 := good_part (t:=11) ha (by decide) hx cap logs g9
  have g13 := good_part (t:=13) ha (by decide) hx cap logs g11
  have g15 := good_part (t:=15) ha (by decide) hx cap logs g13
  simp only [zero_add] at g15
  rw [eight (g := fun d => |(μ d:ℝ)|), eight (g := fun d => |(μ d:ℝ)| * Real.log d)]
  exact g15

theorem envelope_sum {a x : ℕ} (hac : a.Coprime 16) (ha : a < 16) (hx : 3 ≤ x)
    (hd : x / 16000000 ≤ 25288)
    {l0 l1 : ℤ} (logs : (l0:ℝ) ≤ (2:ℝ)^56 * Real.log x ∧ (2:ℝ)^56 * Real.log x ≤ (l1:ℝ)) :
    ((long x a l0 l1).1 : ℝ) ≤ (DD:ℝ) * longSum a x ∧
      (DD:ℝ) * longSum a x ≤ ((long x a l0 l1).2 : ℝ) := by
  have hu := unit_of_coprime hac ha
  have hlog : (1:ℝ) ≤ Real.log x :=
    (by linarith only [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hx))
  obtain ⟨g1, g2, g3, g4⟩ := good_agg hu hlog hd logs
  have e := abs_le.mp (grouped_error (B := 16000000) (by norm_num) hu (x := x))
  have two : ((ModThreeRoundedLog.P:ℕ):ℝ) = (2:ℝ)^56 := by norm_num [ModThreeRoundedLog.P]
  have lbB : (1195298523793788101:ℝ) ≤ (2:ℝ)^56*Real.log 16000000 := by
    have h := (ModThreeRoundedLog.logn_sound 16000000 (by norm_num)).1
    rw [← ModSixteenLongRegLog.lb_eq, two] at h
    exact_mod_cast h
  have Npos : (0:ℝ) ≤ ∑ d ∈ divs 16000000 x, |(μ d:ℝ)| := sum_nonneg (fun _ _ => abs_nonneg _)
  have slack : 0 ≤ ((2*(l1:ℝ)-1195298523793788101) - (2*((2:ℝ)^56*Real.log x) -
      (2:ℝ)^56*Real.log 16000000)) * ∑ d ∈ divs 16000000 x, |(μ d:ℝ)| :=
    mul_nonneg (by linarith [logs.2]) Npos
  unfold longSum
  unfold totalBudget at e
  simp only [long, DD, C, PP] at g1 g2 ⊢
  push_cast at g1 g2 g3 g4 e ⊢
  rw [g3]
  constructor <;> linarith [e.1, e.2, g1, g2, g4, slack]

end ModSixteenLongEnvelope
end

noncomputable section
namespace ModSixteenLongEnvelope
open ModSixteenGridLongData
open ModThreeLogLargeSum (divs)
open scoped ArithmeticFunction.Moebius

theorem mu_bits (d : ℕ) (hd : d ≤ 28438) :
    ModSixteenLongRegister.mu d = ModThreeLogMobiusBits.value d :=
  ModThreeRegisterInputs.inputs.1 d hd

theorem envelope {a x : ℕ} (hac : a.Coprime 16) (ha : a < 16) (hx : 3 ≤ x)
    (hd : x / 16000000 ≤ 25288) {l0 l1 : ℤ}
    (logs : (l0 : ℝ) ≤ (2 : ℝ)^56 * Real.log x ∧ (2 : ℝ)^56 * Real.log x ≤ (l1 : ℝ)) :
    let b := ModSixteenGridLongData.long x a l0 l1
    let v := ((ModSixteenGridLongData.DD : ℤ) : ℝ) * ∑ n ∈ Finset.range (x + 1) with n % 16 = a,
      ModThreeLogLargeSum.contribution 16000000 n
    (b.1 : ℝ) ≤ v ∧ v ≤ (b.2 : ℝ) :=
  envelope_sum hac ha hx hd logs

theorem envelope_double {a x : ℕ} (hac : a.Coprime 16) (ha : a < 16) (hx : 3 ≤ x)
    (cap : x/16000000 ≤ 25288) {l0 l1 : ℤ}
    (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1) :
    let S := ∑ d ∈ divs 16000000 x, (μ d : ℝ) *
      ∑ m ∈ ModSixteenLongSum.mults 16000000 x d a, Real.log (d*m : ℕ)
    ((long x a l0 l1).1 : ℝ) ≤ (DD:ℝ) * S ∧ (DD:ℝ) * S ≤ ((long x a l0 l1).2 : ℝ) := by
  intro S
  have h := envelope_sum hac ha hx cap logs
  rwa [longSum, ModSixteenLongSum.sum_eq 16000000 a x (by norm_num)] at h

noncomputable def finProp : Prop := ∀ c : Fin 8, (![1,3,5,7,9,11,13,15] c).Coprime 16 ∧ ![1,3,5,7,9,11,13,15] c < 16
noncomputable instance : Decidable finProp := by unfold finProp; infer_instance
def kFin : PLift finProp := ⟨by decide +kernel⟩

theorem envelope_fin (c : Fin 8) (x : ℕ) (l0 l1 : ℤ) (hx : 3 ≤ x) (hd : x / 16000000 ≤ 25288)
    (logs : (l0:ℝ) ≤ (2:ℝ)^56 * Real.log x ∧ (2:ℝ)^56 * Real.log x ≤ (l1:ℝ)) :
    let b := ModSixteenGridLongData.long x (![1,3,5,7,9,11,13,15] c) l0 l1
    let v := ((ModSixteenGridLongData.DD:ℤ):ℝ) * ∑ n ∈ Finset.range (x+1) with n % 16 = ![1,3,5,7,9,11,13,15] c,
      ModThreeLogLargeSum.contribution 16000000 n
    (b.1:ℝ) ≤ v ∧ v ≤ (b.2:ℝ) := by
  intro b v
  obtain ⟨r0, r16⟩ := kFin.down c
  exact envelope r0 r16 hx hd logs

end ModSixteenLongEnvelope
end

noncomputable section
namespace ModSixteenLongMass
open Finset ModThreeLogShort ModThreeLogSplit

noncomputable def cumulative (B a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 16 = a % 16),
    (ModThreeLogMass.shortMass B n + ModThreeLogMass.largeMass B n)

theorem cumulative_eq (B a x : ℕ) (hB : 1 ≤ B)
    (ht : x < (B+1)*(B+1)) (hx : x ≤ 700000000000) :
    cumulative B a x = ∑ n ∈ (range (x+1)).filter (fun n => n % 16 = a % 16),
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion B hB V hV n (hn'.trans hx)] at h
  exact h.symm

def kPrimes : PLift (wheel.primeFactors.card = 11) := ⟨by decide +kernel⟩

theorem full_mass_bounds (B a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B+1)*(B+1)) (hx : x ≤ 700000000000) :
    let ψ := ∑ n ∈ (range (x+1)).filter (fun n => n % 16 = a % 16), ArithmeticFunction.vonMangoldt n
    cumulative B a x ≤ ψ ∧ ψ ≤ cumulative B a x + 11*Real.log x := by
  intro ψ
  let F := (range (x+1)).filter (fun n => n % 16 = a % 16)
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  have split : ψ = cumulative B a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 :=
      Finset.sum_filter _ _
    rw [cumulative_eq B a x hB ht hx, hbad]
    change _ = (∑ n ∈ F, if n.Coprime wheel then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : n.Coprime wheel <;> simp [hc]
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x+1)).filter (fun n => ¬n.Coprime wheel) := by
    intro n hn
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,hc⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [kPrimes.down] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg], by linarith only [split,sup,h]⟩

end ModSixteenLongMass
end

noncomputable section
namespace ModSixteenLongInterface
open Finset ModSixteenLongEnvelope ModSixteenGridLongData

noncomputable def residue (c : Fin 8) : ℕ := ![1,3,5,7,9,11,13,15] c

noncomputable def residueProp : Prop := ∀ c : Fin 8, (residue c).Coprime 16 ∧ residue c < 16
noncomputable instance : Decidable residueProp := by unfold residueProp; infer_instance
def kResidue : PLift residueProp := ⟨by decide +kernel⟩

noncomputable def psi (a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 16 = a % 16), ArithmeticFunction.vonMangoldt n

noncomputable def shortSum (a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % 16 = a % 16), ModThreeLogMass.shortMass 16000000 n

noncomputable def L0 (j : ℕ) : ℤ := (((512*j+255) <<< 28 : ℕ) : ℤ)

theorem logs_of_node {x j : ℕ} (lo : ((j:ℝ)+1/2-1/512)/524288 ≤ Real.log x)
    (hi : Real.log x ≤ ((j:ℝ)+1/2+1/512)/524288) :
    ((L0 j : ℤ) : ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ ((L0 j + 2^29 : ℤ) : ℝ) := by
  unfold L0
  rw [Nat.shiftLeft_eq]
  push_cast
  constructor <;> linarith

theorem power_term {x : ℕ} {l1 : ℤ} (h : (2:ℝ)^56*Real.log x ≤ l1) :
    (DD:ℝ)*(11*Real.log x) ≤ ((11*l1*C*PP : ℤ) : ℝ) := by
  unfold DD C PP
  push_cast
  linarith

theorem cumulative_split (a x : ℕ) (ha : a < 16) :
    ModSixteenLongMass.cumulative 16000000 a x = shortSum a x + longSum a x := by
  unfold ModSixteenLongMass.cumulative shortSum longSum
  rw [sum_add_distrib, Nat.mod_eq_of_lt ha]
  rfl

theorem psi_envelope {a x : ℕ} (hac : a.Coprime 16) (ha : a < 16) (hx : 3 ≤ x)
    (cap : x < 404624000000)
    {l0 l1 : ℤ} (logs : (l0:ℝ) ≤ (2:ℝ)^56*Real.log x ∧ (2:ℝ)^56*Real.log x ≤ l1) :
    ((long x a l0 l1).1 : ℝ) + (DD:ℝ)*shortSum a x ≤ (DD:ℝ)*psi a x ∧
      (DD:ℝ)*psi a x ≤ (((long x a l0 l1).2 + 11*l1*C*PP : ℤ) : ℝ) + (DD:ℝ)*shortSum a x := by
  have env := envelope_sum hac ha hx (by omega) logs
  have mass := ModSixteenLongMass.full_mass_bounds 16000000 a x (by norm_num) (by omega) (by omega)
    (by omega)
  dsimp only at mass
  rw [cumulative_split a x ha] at mass
  have pw := power_term (x := x) logs.2
  have dd : (0:ℝ) ≤ (DD:ℝ) := by unfold DD C PP; positivity
  have m1 := mul_le_mul_of_nonneg_left mass.1 dd
  have m2 := mul_le_mul_of_nonneg_left mass.2 dd
  unfold psi
  push_cast at pw ⊢
  constructor
  · linarith [env.1, m1]
  · linarith [env.2, m2, pw]

theorem node_bounds (c : Fin 8) {x j : ℕ} (hx : 3 ≤ x) (cap : x < 404624000000)
    (lo : ((j:ℝ)+1/2-1/512)/524288 ≤ Real.log x)
    (hi : Real.log x ≤ ((j:ℝ)+1/2+1/512)/524288) :
    ((long x (residue c) (L0 j) (L0 j + 2^29)).1 : ℝ) + (DD:ℝ)*shortSum (residue c) x ≤
        (DD:ℝ)*psi (residue c) x ∧
      (DD:ℝ)*psi (residue c) x ≤
        (((long x (residue c) (L0 j) (L0 j + 2^29)).2 + 11*(L0 j + 2^29)*C*PP : ℤ) : ℝ) +
          (DD:ℝ)*shortSum (residue c) x := by
  obtain ⟨r0, r16⟩ := kResidue.down c
  exact psi_envelope r0 r16 hx cap (logs_of_node lo hi)

end ModSixteenLongInterface
end

-- The long-term input: the adapter applied to the envelope on the eight classes.
namespace ModSixteenLongMerge

theorem long16 : ModSixteenGridBridge.LongInput ModSixteenGridBridge.longBounds :=
  ModSixteenGridLongAdapter.long_input_of_envelope ModSixteenLongEnvelope.envelope_fin

end ModSixteenLongMerge

noncomputable section
namespace ModSixteenShortCount
open Finset ModThreeAtomTuples ModThreeBinTransfer

/-- Index the units modulo 16 by `n ↦ (n % 16) / 2`: class `c` is the residue `2 * c + 1`. -/
def dl (n : ℕ) : ℕ := n % 16 / 2

def res (c : ℕ) : ℕ := 2 * c + 1

def unit16 (n : ℕ) : Prop := ¬ 2 ∣ n

instance (n : ℕ) : Decidable (unit16 n) := inferInstanceAs (Decidable (¬ 2 ∣ n))

theorem unit_mod {n : ℕ} (h : unit16 n) : unit16 (n % 16) := by
  unfold unit16 at *
  omega

theorem dl_lt (n : ℕ) : dl n < 8 := by
  unfold dl; omega

theorem dl_mod (n : ℕ) : dl (n % 16) = dl n := by
  simp only [dl, Nat.mod_mod]

/-- Class of the product of the residues of the classes `a` and `b`. -/
def gop (a b : ℕ) : ℕ := (2 * a + 1) * (2 * b + 1) % 16 / 2

/-- Class of `res c * (res d)⁻¹`; the inverse of a unit modulo 16 is its cube. -/
def cdiv (c d : ℕ) : ℕ := (2 * c + 1) * (2 * d + 1) ^ 3 % 16 / 2

theorem dl_mul_small : ∀ a b : Fin 16, unit16 a.val → unit16 b.val →
    dl (a.val * b.val) = gop (dl a.val) (dl b.val) := by decide

theorem dl_mul {m n : ℕ} (hm : unit16 m) (hn : unit16 n) : dl (m * n) = gop (dl m) (dl n) := by
  have h := dl_mul_small ⟨m % 16, Nat.mod_lt _ (by decide)⟩ ⟨n % 16, Nat.mod_lt _ (by decide)⟩
    (unit_mod hm) (unit_mod hn)
  simp only [dl_mod] at h
  rw [← dl_mod, Nat.mul_mod, dl_mod, h]

theorem res_dl {n : ℕ} (hn : unit16 n) : res (dl n) = n % 16 := by
  unfold res dl unit16 at *
  omega

theorem dl_res {c : ℕ} (hc : c < 8) : dl (res c) = c := by
  unfold dl res
  omega

theorem mod_eq_res {n c : ℕ} (hn : unit16 n) (hc : c < 8) : n % 16 = res c ↔ dl n = c := by
  constructor
  · intro h; rw [← dl_mod, h, dl_res hc]
  · intro h; rw [← res_dl hn, h]

theorem gop_small : ∀ a b c : Fin 8, gop a.val b.val = c.val ↔ b.val = cdiv c.val a.val := by
  decide

theorem gop_eq_class {a b c : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8) :
    gop a b = c ↔ b = cdiv c a :=
  gop_small ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

theorem wheel_two : 2 ∣ ModThreeLogShort.wheel := by
  unfold ModThreeLogShort.wheel; decide

theorem wheel_three : 3 ∣ ModThreeLogShort.wheel := by
  unfold ModThreeLogShort.wheel; decide

theorem atom_coprime {B p : ℕ} (hp : p ∣ ModThreeLogShort.wheel) (hp1 : p ≠ 1) (a : Atom B) :
    ¬ p ∣ value a := by
  intro h
  have g := Nat.dvd_gcd h hp
  rw [show Nat.gcd (value a) ModThreeLogShort.wheel = 1 from a.prop.2] at g
  exact hp1 (Nat.dvd_one.mp g)

theorem product_coprime {B k p : ℕ} (pp : p.Prime) (hp : p ∣ ModThreeLogShort.wheel)
    (t : Tuple B k) : ¬ p ∣ product t := by
  unfold product
  intro h
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp h
  exact atom_coprime hp pp.one_lt.ne' (t i) hi

theorem product_unit {B k : ℕ} (t : Tuple B k) : unit16 (product t) :=
  product_coprime (by norm_num) wheel_two t

/-- Number of `k`-tuples of atoms with bin sum `i` and product in class `c`. -/
def count16 (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  ∑ t : Tuple B k, if index bin t = i ∧ dl (product t) = c then 1 else 0

/-- Packed generating value of the tuples of class `c`. -/
def ev (B : ℕ) (bin : ℕ → ℕ) (X k c : ℕ) : ℕ :=
  ∑ t : Tuple B k, if dl (product t) = c then X ^ index bin t else 0

theorem index_append {B a b : ℕ} (bin : ℕ → ℕ) (u : Tuple B a) (v : Tuple B b) :
    index bin (Fin.append u v) = index bin u + index bin v := by
  simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem product_append {B a b : ℕ} (u : Tuple B a) (v : Tuple B b) :
    product (Fin.append u v) = product u * product v := by
  simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem ev_add (B : ℕ) (bin : ℕ → ℕ) (X a b c : ℕ) (hc : c < 8) :
    ev B bin X (a + b) c =
      ∑ d ∈ range 8, ev B bin X a d * ev B bin X b (cdiv c d) := by
  unfold ev
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if dl (product t) = c then X ^ index bin t else 0 : ℕ)),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if dl (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  rw [product_append, index_append, dl_mul (product_unit u) (product_unit v), pow_add]
  have hu := dl_lt (product u)
  have hv := dl_lt (product v)
  rw [Finset.sum_eq_single (dl (product u))]
  · rw [ite_eq_left rfl]
    by_cases h : gop (dl (product u)) (dl (product v)) = c
    · rw [ite_eq_left h, ite_eq_left ((gop_eq_class hu hv hc).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ((gop_eq_class hu hv hc).mpr e)), mul_zero]
  · intro d _ hd
    rw [ite_eq_right (Ne.symm hd), zero_mul]
  · intro h; exact absurd (mem_range.mpr hu) h

theorem ev_word (B : ℕ) (bin : ℕ → ℕ) (X k c L : ℕ) (hL : ∀ t : Tuple B k, index bin t < L) :
    ev B bin X k c = ∑ s ∈ range L, count16 B bin k c s * X ^ s := by
  unfold ev count16
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : dl (product t) = c
  · simp only [h, and_true, ite_true]
    rw [Finset.sum_ite_eq (range L) (index bin t) (fun s => X ^ s), ite_eq_left (mem_range.mpr (hL t))]
  · simp [h]

theorem shift_count (B : ℕ) (bin : ℕ → ℕ) (s : ℕ) (hs : ∀ a : Atom B, s ≤ bin (value a))
    (k c j : ℕ) : count16 B (fun a => bin a - s) k c j = count16 B bin k c (k * s + j) := by
  unfold count16
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : index bin t = k * s + index (fun a => bin a - s) t := by
    unfold index
    have : ∑ i : Fin k, bin (value (t i)) = ∑ i : Fin k, (s + (bin (value (t i)) - s)) :=
      Finset.sum_congr rfl fun i _ => (Nat.add_sub_cancel' (hs (t i))).symm
    rw [this, Finset.sum_add_distrib]
    simp
  rw [e]
  by_cases h : dl (product t) = c <;> simp [h]

theorem count_split (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count16 B bin k c i ≤ count B bin k 1 i + count B bin k 2 i := by
  rw [count_tuples, count_tuples, count16, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h3 := product_coprime (p := 3) (by norm_num) wheel_three t
  have : product t % 3 = 1 ∨ product t % 3 = 2 := by omega
  split_ifs <;> simp_all

theorem count_small {k c i : ℕ} (hk : 1 ≤ k) (hK : k ≤ 7)
    (hi : i < ModThreePowerProfiles.keep k) :
    count16 ModThreeBasisBins.top ModThreeBasisBins.bin k c (k * ModThreeBasisBins.first + i) < 2 ^ 23 := by
  have a := ModThreePowersBound.coefficient_small (a := 1) (Or.inl rfl) hk hK hi
  have b := ModThreePowersBound.coefficient_small (a := 2) (Or.inr rfl) hk hK hi
  have s := count_split ModThreeBasisBins.top ModThreeBasisBins.bin k c (k * ModThreeBasisBins.first + i)
  omega

theorem count_zero_below (k c i : ℕ) (h : i < k * ModThreeBasisBins.first) :
    count16 ModThreeBasisBins.top ModThreeBasisBins.bin k c i = 0 := by
  unfold count16
  apply Finset.sum_eq_zero
  intro t _
  have lb : k * ModThreeBasisBins.first ≤ index ModThreeBasisBins.bin t := by
    have v := Finset.sum_le_sum (s := univ) (fun (r : Fin k) _ => ModThreeBasisBins.first_atom le_rfl (t r))
    simpa [index] using v
  rw [ite_eq_right (fun e => by omega)]

end ModSixteenShortCount
end

noncomputable section
namespace ModSixteenShortMass
open Finset ModThreeAtomTuples ModThreeBinTransfer ModSixteenShortCount

theorem cls_iff {B k c : ℕ} (hc : c < 8) (t : Tuple B k) :
    product t % 16 = res c ↔ dl (product t) = c :=
  mod_eq_res (product_unit t) hc

theorem weighted_power_as_tuples16 (B k x a : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (range (x+1)).filter (fun n ↦ n % 16 = a),
      Real.log n * (ModThreeLogShort.atoms B^k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ product t % 16 = a then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem weighted_counts16 (B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count16 B bin k c i : ℝ) =
      ∑ t : Tuple B k, if index bin t ∈ S ∧ dl (product t) = c then w (index bin t) else 0 := by
  classical
  simp_rw [count16, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hc : dl (product t) = c
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds16 {B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    (hc : c < 8) {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : ((j:ℝ)+1/4)/524288 ≤ Real.log x) (hi : Real.log x ≤ ((j:ℝ)+3/4)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 16 = res c),
      Real.log n * (ModThreeLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j), lowWeight k i * (count16 B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count16 B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples16 B k x _ hB, weighted_counts16, weighted_counts16]
  simp only [cls_iff hc]
  have transfer (t : Tuple B k) : (index bin t+k ≤ j → product t ≤ x) ∧
      (product t ≤ x → index bin t ≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k ≤ j ∧ dl (product t) = c
    · simp [H.1, H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1, h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

def lo16 (B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j), lowWeight k i * (count16 B bin k c i : ℝ)

def hi16 (B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count16 B bin k c i : ℝ)

def bound16 (upper : Bool) (B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, ModThreeBinShortMass.shortWeight m *
    (if upper = decide (0 ≤ ModThreeBinShortMass.shortWeight m) then hi16 B bin (m+1) c j
      else lo16 B bin (m+1) c j)

theorem short_mass_bounds16 {B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hc : c < 8) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : ((j:ℝ)+1/4)/524288 ≤ Real.log x) (jh : Real.log x ≤ ((j:ℝ)+3/4)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 16 = res c), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (ModThreeLogShort.atoms B^(m+1)) n
    bound16 false B bin c j ≤ mass ∧ mass ≤ bound16 true B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % 16 = res c)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (ModThreeLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (ModThreeLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, ModThreeBinShortMass.shortWeight m * v m := by
    simp only [sm, ModThreeBinShortMass.shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound16 false B bin c j ≤ (∑ n ∈ f, sm n) ∧ (∑ n ∈ f, sm n) ≤ bound16 true B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo16 B bin (m+1) c j ≤ v m ∧ v m ≤ hi16 B bin (m+1) c j :=
    weighted_power_bounds16 hB hx (by have := mem_range.mp hm; omega) hc good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ ModThreeBinShortMass.shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ ModThreeBinShortMass.shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

/-- The short-term part `D S * V` summed over `n ≤ x` in the class `res c` mod 16 lies
between the two bin bounds. -/
theorem short_term_bounds16 {c x j : ℕ} (hc : c < 8) (hx : 0 < x) (hxN : x ≤ 700000000000)
    (V : ModThreeLogSplit.AF)
    (hV : ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough ModThreeLogShort.wheel
      ↑ArithmeticFunction.zeta) ModThreeBasisBins.top * V = 1)
    (jl : ((j:ℝ)+1/4)/524288 ≤ Real.log x) (jh : Real.log x ≤ ((j:ℝ)+3/4)/524288) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 16 = res c),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n
    bound16 false ModThreeBasisBins.top ModThreeBasisBins.bin c j ≤ mass ∧
      mass ≤ bound16 true ModThreeBasisBins.top ModThreeBasisBins.bin c j := by
  dsimp only
  have e : (∑ n ∈ (range (x+1)).filter (fun n ↦ n % 16 = res c),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n) =
      ∑ n ∈ (range (x+1)).filter (fun n ↦ n % 16 = res c), ∑ m ∈ range 7,
        (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (ModThreeLogShort.atoms ModThreeBasisBins.top^(m+1)) n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ 700000000000 := by
      have := (Finset.mem_filter.mp hn).1; rw [Finset.mem_range] at this; omega
    exact ModThreeLogShort.short_expansion _ (by decide) V hV n hn'
  rw [e]
  exact short_mass_bounds16 (by decide) hx hc (ModThreeBasisBins.bin_good le_rfl) jl jh

end ModSixteenShortMass
end

noncomputable section
namespace ModSixteenShortFourier
open Finset

/-- Values of the eight characters of `(ℤ/16ℤ)ˣ ≅ C₂ × C₄`, generated by `-1` and `5`.
The fields `s, t, re, im` belong to the characters that are trivial on `-1`, the primed fields
to the odd ones: `s` is the sum, `t` the character of order two of the `C₄` factor, and `re`,
`im` are the real and imaginary parts of its character of order four. -/
structure F8 (R : Type) where
  s : R
  t : R
  re : R
  im : R
  s' : R
  t' : R
  re' : R
  im' : R

section Ring
variable {R : Type} [CommRing R]

/-- Class `c` is the residue `2 c + 1`. The classes `0, 2, 4, 6` are `5 ^ j` and the classes
`7, 5, 3, 1` are `-5 ^ j` for `j = 0, 1, 2, 3`. -/
def fwd (f : ℕ → R) : F8 R :=
  ⟨((f 0 + f 2) + (f 4 + f 6)) + ((f 1 + f 3) + (f 5 + f 7)),
   ((f 0 + f 3) + (f 4 + f 7)) - ((f 1 + f 2) + (f 5 + f 6)),
   (f 0 + f 7) - (f 3 + f 4), (f 2 + f 5) - (f 1 + f 6),
   ((f 0 + f 2) + (f 4 + f 6)) - ((f 1 + f 3) + (f 5 + f 7)),
   ((f 0 + f 1) + (f 4 + f 5)) - ((f 2 + f 3) + (f 6 + f 7)),
   (f 0 + f 3) - (f 4 + f 7), (f 1 + f 2) - (f 5 + f 6)⟩

def fmul (x y : F8 R) : F8 R :=
  ⟨x.s * y.s, x.t * y.t, x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re,
   x.s' * y.s', x.t' * y.t', x.re' * y.re' - x.im' * y.im', x.re' * y.im' + x.im' * y.re'⟩

def conv (f g : ℕ → R) (c : ℕ) : R := ∑ d ∈ range 8, f d * g (ModSixteenShortCount.cdiv c d)

theorem fwd_conv (f g : ℕ → R) : fwd (conv f g) = fmul (fwd f) (fwd g) := by
  simp only [fwd, fmul, conv, ModSixteenShortCount.cdiv, Finset.sum_range_succ,
    Finset.sum_range_zero, F8.mk.injEq, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod,
    Nat.reduceDiv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Four times the values of one half on the `C₄` factor, from its four coefficients. -/
def inv4 (s t re im : R) (j : ℕ) : R :=
  if j = 0 then s + t + 2 * re
  else if j = 1 then s + 2 * im - t
  else if j = 2 then s + t - 2 * re
  else s - t - 2 * im

/-- Eight times the class values, recovered from the transform. -/
def inv8 (x : F8 R) (c : ℕ) : R :=
  if c = 0 then inv4 x.s x.t x.re x.im 0 + inv4 x.s' x.t' x.re' x.im' 0
  else if c = 1 then inv4 x.s x.t x.re x.im 3 - inv4 x.s' x.t' x.re' x.im' 3
  else if c = 2 then inv4 x.s x.t x.re x.im 1 + inv4 x.s' x.t' x.re' x.im' 1
  else if c = 3 then inv4 x.s x.t x.re x.im 2 - inv4 x.s' x.t' x.re' x.im' 2
  else if c = 4 then inv4 x.s x.t x.re x.im 2 + inv4 x.s' x.t' x.re' x.im' 2
  else if c = 5 then inv4 x.s x.t x.re x.im 1 - inv4 x.s' x.t' x.re' x.im' 1
  else if c = 6 then inv4 x.s x.t x.re x.im 3 + inv4 x.s' x.t' x.re' x.im' 3
  else inv4 x.s x.t x.re x.im 0 - inv4 x.s' x.t' x.re' x.im' 0

theorem inv_fwd (f : ℕ → R) {c : ℕ} (hc : c < 8) : inv8 (fwd f) c = 8 * f c := by
  interval_cases c <;> simp only [inv8, inv4, fwd] <;> norm_num <;> ring

end Ring

/-- Reduction modulo `2 ^ N`. -/
def md (N x : ℕ) : ℕ := x &&& ((1 <<< N) - 1)

/-- A representative of `a - b` modulo `2 ^ N`. -/
def sb (N a b : ℕ) : ℕ := a + ((1 <<< N) - md N b)

theorem md_eq (N x : ℕ) : md N x = x % 2 ^ N := by
  rw [md, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem md_lt (N x : ℕ) : md N x < 2 ^ N := by
  rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem md_cast (N x : ℕ) : ((md N x : ℕ) : ZMod (2 ^ N)) = x := by
  rw [md_eq, ZMod.natCast_mod]

theorem sb_cast (N a b : ℕ) : ((sb N a b : ℕ) : ZMod (2 ^ N)) = a - b := by
  rw [sb, Nat.cast_add, Nat.cast_sub, md_cast, Nat.one_shiftLeft, Nat.cast_pow, Nat.cast_ofNat]
  · rw [show ((2 : ZMod (2 ^ N))) ^ N = ((2 ^ N : ℕ) : ZMod (2 ^ N)) by push_cast; rfl,
      ZMod.natCast_self]
    ring
  · rw [Nat.one_shiftLeft]; exact (md_lt N b).le

def castF (M : ℕ) (x : F8 ℕ) : F8 (ZMod M) := ⟨x.s, x.t, x.re, x.im, x.s', x.t', x.re', x.im'⟩

/-- Forward transform of the eight class words modulo `2 ^ N`. -/
def fwdN (N : ℕ) (P : ℕ → ℕ) : F8 ℕ :=
  let e := (P 0 + P 2) + (P 4 + P 6)
  let o := (P 1 + P 3) + (P 5 + P 7)
  ⟨md N (e + o), md N (sb N ((P 0 + P 3) + (P 4 + P 7)) ((P 1 + P 2) + (P 5 + P 6))),
   md N (sb N (P 0 + P 7) (P 3 + P 4)), md N (sb N (P 2 + P 5) (P 1 + P 6)),
   md N (sb N e o), md N (sb N ((P 0 + P 1) + (P 4 + P 5)) ((P 2 + P 3) + (P 6 + P 7))),
   md N (sb N (P 0 + P 3) (P 4 + P 7)), md N (sb N (P 1 + P 2) (P 5 + P 6))⟩

/-- Square in the transform domain (eight products). -/
def sqN (N : ℕ) (x : F8 ℕ) : F8 ℕ :=
  ⟨md N (x.s * x.s), md N (x.t * x.t), md N ((x.re + x.im) * sb N x.re x.im),
   md N (2 * (x.re * x.im)),
   md N (x.s' * x.s'), md N (x.t' * x.t'), md N ((x.re' + x.im') * sb N x.re' x.im'),
   md N (2 * (x.re' * x.im'))⟩

/-- Product in the transform domain (ten products). -/
def mulN (N : ℕ) (x y : F8 ℕ) : F8 ℕ :=
  let k1 := y.re * (x.re + x.im)
  let k2 := x.re * sb N y.im y.re
  let k3 := x.im * (y.re + y.im)
  let l1 := y.re' * (x.re' + x.im')
  let l2 := x.re' * sb N y.im' y.re'
  let l3 := x.im' * (y.re' + y.im')
  ⟨md N (x.s * y.s), md N (x.t * y.t), md N (sb N k1 k3), md N (k1 + k2),
   md N (x.s' * y.s'), md N (x.t' * y.t'), md N (sb N l1 l3), md N (l1 + l2)⟩

/-- Four times the values of one half on the `C₄` factor, modulo `2 ^ N`. -/
def inv4N (N s t re im j : ℕ) : ℕ :=
  if j = 0 then s + t + 2 * re
  else if j = 1 then sb N (s + 2 * im) t
  else if j = 2 then sb N (s + t) (2 * re)
  else sb N (sb N s t) (2 * im)

/-- Eight times the class word `c`, modulo `2 ^ N`. -/
def invN (N : ℕ) (x : F8 ℕ) (c : ℕ) : ℕ :=
  md N (if c = 0 then inv4N N x.s x.t x.re x.im 0 + inv4N N x.s' x.t' x.re' x.im' 0
    else if c = 1 then sb N (inv4N N x.s x.t x.re x.im 3) (inv4N N x.s' x.t' x.re' x.im' 3)
    else if c = 2 then inv4N N x.s x.t x.re x.im 1 + inv4N N x.s' x.t' x.re' x.im' 1
    else if c = 3 then sb N (inv4N N x.s x.t x.re x.im 2) (inv4N N x.s' x.t' x.re' x.im' 2)
    else if c = 4 then inv4N N x.s x.t x.re x.im 2 + inv4N N x.s' x.t' x.re' x.im' 2
    else if c = 5 then sb N (inv4N N x.s x.t x.re x.im 1) (inv4N N x.s' x.t' x.re' x.im' 1)
    else if c = 6 then inv4N N x.s x.t x.re x.im 3 + inv4N N x.s' x.t' x.re' x.im' 3
    else sb N (inv4N N x.s x.t x.re x.im 0) (inv4N N x.s' x.t' x.re' x.im' 0))

theorem fwdN_cast (N : ℕ) (P : ℕ → ℕ) :
    castF (2 ^ N) (fwdN N P) = fwd (fun c => (P c : ZMod (2 ^ N))) := by
  simp only [castF, fwdN, fwd, md_cast, sb_cast, Nat.cast_add]

theorem sqN_cast (N : ℕ) (x : F8 ℕ) :
    castF (2 ^ N) (sqN N x) = fmul (castF (2 ^ N) x) (castF (2 ^ N) x) := by
  simp only [castF, sqN, fmul, md_cast, sb_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  congr 1 <;> ring

theorem mulN_cast (N : ℕ) (x y : F8 ℕ) :
    castF (2 ^ N) (mulN N x y) = fmul (castF (2 ^ N) x) (castF (2 ^ N) y) := by
  simp only [castF, mulN, fmul, md_cast, sb_cast, Nat.cast_mul, Nat.cast_add]
  congr 1 <;> ring

theorem inv4N_cast (N s t re im j : ℕ) :
    ((inv4N N s t re im j : ℕ) : ZMod (2 ^ N)) =
      inv4 (s : ZMod (2 ^ N)) (t : ZMod (2 ^ N)) (re : ZMod (2 ^ N)) (im : ZMod (2 ^ N)) j := by
  simp only [inv4N, inv4]
  split_ifs <;> simp only [sb_cast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem invN_cast (N : ℕ) (x : F8 ℕ) (c : ℕ) :
    ((invN N x c : ℕ) : ZMod (2 ^ N)) = inv8 (castF (2 ^ N) x) c := by
  simp only [invN, inv8, castF]
  rw [md_cast]
  split_ifs <;> simp only [sb_cast, Nat.cast_add, inv4N_cast]

end ModSixteenShortFourier
end

noncomputable section
namespace ModSixteenShortFourier

/-- The power schedule used for level `k`. -/
def pw (N : ℕ) (b : F8 ℕ) : ℕ → F8 ℕ
  | 2 => sqN N b
  | 3 => mulN N (sqN N b) b
  | 4 => sqN N (sqN N b)
  | 5 => mulN N (sqN N (sqN N b)) b
  | 6 => sqN N (mulN N (sqN N b) b)
  | 7 => mulN N (sqN N (mulN N (sqN N b) b)) b
  | _ => b

end ModSixteenShortFourier

namespace ModSixteenShortChain
open Finset ModThreeAtomTuples ModSixteenShortCount ModSixteenShortFourier ModThreePackedRank

/-- Bins measured from the first atom bin. -/
def binS (m : ℕ) : ℕ := ModThreeBasisBins.bin m - ModThreeBasisBins.first

/-- Packed generating value of level `k`, class `c`. -/
def E (k c : ℕ) : ℕ := ev ModThreeBasisBins.top binS (2 ^ 24) k c

def EZ (M k : ℕ) (c : ℕ) : ZMod M := (E k c : ZMod M)

theorem conv_E (M a b : ℕ) {c : ℕ} (hc : c < 8) : conv (EZ M a) (EZ M b) c = EZ M (a + b) c := by
  simp only [conv, EZ, E, ev_add _ _ _ a b c hc]
  push_cast
  rfl

theorem fwd_congr {R : Type} [CommRing R] {f g : ℕ → R} (h : ∀ c < 8, f c = g c) :
    fwd f = fwd g := by
  simp only [fwd, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num)]

theorem fmul_E (M a b : ℕ) : fmul (fwd (EZ M a)) (fwd (EZ M b)) = fwd (EZ M (a + b)) := by
  rw [← fwd_conv]
  exact fwd_congr (fun c hc => conv_E M a b hc)

theorem chain_cast (N k : ℕ) (h2 : 2 ≤ k) (h7 : k ≤ 7) (P : ℕ → ℕ)
    (hP : ∀ c < 8, (P c : ZMod (2 ^ N)) = EZ (2 ^ N) 1 c) :
    castF (2 ^ N) (pw N (fwdN N P) k) = fwd (EZ (2 ^ N) k) := by
  have base : castF (2 ^ N) (fwdN N P) = fwd (EZ (2 ^ N) 1) :=
    (fwdN_cast N P).trans (fwd_congr hP)
  interval_cases k <;> simp only [pw, sqN_cast, mulN_cast, base, fmul_E]

theorem eight_cast (N k c : ℕ) (h2 : 2 ≤ k) (h7 : k ≤ 7) (hc : c < 8) (P : ℕ → ℕ)
    (hP : ∀ c < 8, (P c : ZMod (2 ^ N)) = EZ (2 ^ N) 1 c) :
    ((invN N (pw N (fwdN N P) k) c : ℕ) : ZMod (2 ^ N)) = 8 * EZ (2 ^ N) k c := by
  rw [invN_cast, chain_cast N k h2 h7 P hP, inv_fwd _ hc]

theorem read_exact {M y T : ℕ} (hy : (y : ZMod (2 ^ M)) = 8 * (T : ZMod (2 ^ M)))
    (hyM : y < 2 ^ M) (hT : 8 * T < 2 ^ M) : y = 8 * T := by
  have e : y % 2 ^ M = (8 * T) % 2 ^ M :=
    (ZMod.natCast_eq_natCast_iff' y (8 * T) (2 ^ M)).mp (by push_cast; exact hy)
  rwa [Nat.mod_eq_of_lt hyM, Nat.mod_eq_of_lt hT] at e

/-- True level-`k` class word on `K` lanes. -/
def Wt (K k c : ℕ) : ℕ := word (2 ^ 24) K (fun s => count16 ModThreeBasisBins.top binS k c s)

theorem binS_le (a : Atom ModThreeBasisBins.top) :
    binS (value a) ≤ ModThreeBasisBins.last - ModThreeBasisBins.first := by
  unfold binS
  have := ModThreeBasisBins.le_last (show value a ≤ ModThreeBasisBins.top from
    Nat.lt_succ_iff.mp a.val.isLt)
  omega

theorem index_lt (k : ℕ) (t : Tuple ModThreeBasisBins.top k) :
    index binS t < k * (ModThreeBasisBins.last - ModThreeBasisBins.first) + 1 := by
  unfold index
  have v := Finset.sum_le_sum (s := univ) (fun (r : Fin k) _ => binS_le (t r))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at v
  omega

theorem E_eq_word (k c L : ℕ) (hL : k * (ModThreeBasisBins.last - ModThreeBasisBins.first) + 1 ≤ L) :
    E k c = word (2 ^ 24) L (fun s => count16 ModThreeBasisBins.top binS k c s) := by
  unfold E word
  exact ev_word _ _ _ k c L (fun t => (index_lt k t).trans_le hL)

/-- The class word `E k c` agrees with its first `K` lanes modulo `2 ^ M`, `M ≤ 24 K`. -/
theorem E_split (K k c : ℕ) : ∃ Q, E k c = Wt K k c + 2 ^ (24 * K) * Q := by
  let L := K + k * (ModThreeBasisBins.last - ModThreeBasisBins.first) + 1
  have h := E_eq_word k c L (by omega)
  refine ⟨word (2 ^ 24) (L - K) (fun i => count16 ModThreeBasisBins.top binS k c (K + i)), ?_⟩
  rw [h, show L = K + (L - K) by omega, split, ← pow_mul, Nat.add_sub_cancel_left]
  rfl

theorem E_modle (M K k c : ℕ) (hM : M ≤ 24 * K) :
    EZ (2 ^ M) k c = (Wt K k c : ZMod (2 ^ M)) := by
  obtain ⟨Q, hQ⟩ := E_split K k c
  unfold EZ
  rw [hQ, show 24 * K = M + (24 * K - M) by omega, pow_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul, add_zero]

theorem E_mod8 (K k c : ℕ) :
    8 * EZ (2 ^ (24 * K + 3)) k c = 8 * (Wt K k c : ZMod (2 ^ (24 * K + 3))) := by
  obtain ⟨Q, hQ⟩ := E_split K k c
  unfold EZ
  have z : ((8 * (2 ^ (24 * K) * Q) : ℕ) : ZMod (2 ^ (24 * K + 3))) = 0 := by
    rw [show 8 * (2 ^ (24 * K) * Q) = 2 ^ (24 * K + 3) * Q by ring, Nat.cast_mul, ZMod.natCast_self,
      zero_mul]
  rw [hQ, Nat.cast_add, mul_add, show (8 : ZMod (2 ^ (24 * K + 3))) * ((2 ^ (24 * K) * Q : ℕ) :
    ZMod (2 ^ (24 * K + 3))) = ((8 * (2 ^ (24 * K) * Q) : ℕ) : ZMod (2 ^ (24 * K + 3))) by push_cast; ring,
    z, add_zero]

end ModSixteenShortChain
end

noncomputable section
namespace ModSixteenShortWords
open Finset ModThreePackedRank

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp only [word, ← Finset.sum_add_distrib, add_mul]

theorem word_smul (b n a : ℕ) (f : ℕ → ℕ) : a * word b n f = word b n (fun i => a * f i) := by
  simp only [word, Finset.mul_sum, mul_assoc]

theorem word_congr (b n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : word b n f = word b n g :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  exact word_congr b n (fun i hi => (Nat.sub_add_cancel (h i hi)).symm)

theorem word_zero (b n : ℕ) {f : ℕ → ℕ} (h : ∀ i < n, f i = 0) : word b n f = 0 := by
  unfold word
  exact Finset.sum_eq_zero (fun i hi => by rw [h i (mem_range.mp hi), zero_mul])

theorem word_extend (b n e : ℕ) (f : ℕ → ℕ) (h : ∀ i, n ≤ i → i < n + e → f i = 0) :
    word b (n + e) f = word b n f := by
  rw [split, word_zero b e (fun j hj => h (n + j) (by omega) (by omega)), mul_zero, add_zero]

theorem word_lt (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) : word (2 ^ w) n f < 2 ^ (w * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) hf

theorem word_shl (w n s : ℕ) (f : ℕ → ℕ) :
    word (2 ^ w) n f <<< (w * s) = word (2 ^ w) (s + n) (fun i => if i < s then 0 else f (i - s)) := by
  rw [Nat.shiftLeft_eq, split, word_zero _ s (fun i hi => by rw [ite_eq_left hi]), zero_add,
    ← pow_mul, mul_comm]
  congr 1
  exact word_congr _ _ (fun j _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left])

theorem word_shr (w n s : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (hs : s ≤ n) :
    word (2 ^ w) n f >>> (w * s) = word (2 ^ w) (n - s) (fun j => f (s + j)) := by
  have low := word_lt w s f (fun i hi => hf i (by omega))
  rw [Nat.shiftRight_eq_div_pow, show n = s + (n - s) by omega, split, ← pow_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, zero_add,
    show s + (n - s) - s = n - s by omega]

theorem word_mod (w n t : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : t ≤ n) :
    word (2 ^ w) n f % 2 ^ (w * t) = word (2 ^ w) t f := by
  rw [show n = t + (n - t) by omega, split, ← pow_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (word_lt w t f (fun i hi => hf i (by omega)))]

theorem lane_and (w i x y : ℕ) : lane w i (x &&& y) = lane w i x &&& lane w i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (j < w) <;> simp

theorem word_and (w n : ℕ) (hw : 0 < w) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i) := by
  apply eq_word_from_lanes hw (Nat.and_le_left.trans_lt (word_lt w n f hf)) _
    (fun i hi => Nat.and_le_left.trans_lt (hf i hi))
  intro i hi
  rw [lane_and, lane_word w n f hf hi, lane_word w n g hg hi]

theorem and_ones (w x : ℕ) (hx : x < 2 ^ w) : x &&& (2 ^ w - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- Regroup `t` lanes of width `w` into one lane of width `w * t`. -/
theorem regroup (w t B : ℕ) (e : ℕ → ℕ → ℕ) :
    word (2 ^ w) (t * B) (fun L => e (L % t) (L / t)) =
      word (2 ^ (w * t)) B (fun b => word (2 ^ w) t (fun r => e r b)) := by
  induction B with
  | zero => simp [word]
  | succ B ih =>
    have e1 : word (2 ^ (w * t)) (B + 1) (fun b => word (2 ^ w) t (fun r => e r b)) =
        word (2 ^ (w * t)) B (fun b => word (2 ^ w) t (fun r => e r b)) +
          (2 ^ (w * t)) ^ B * word (2 ^ w) t (fun r => e r B) := by
      rw [split]; simp [word]
    rw [Nat.mul_succ, split, ih, e1]
    congr 1
    congr 1
    · rw [← pow_mul, ← pow_mul]; ring_nf
    · apply word_congr
      intro r hr
      have h1 : (t * B + r) % t = r := by
        rw [show t * B + r = r + t * B by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have h2 : (t * B + r) / t = B := by
        rw [show t * B + r = r + t * B by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, zero_add]
      simp only [h1, h2]


open Polynomial in
/-- Polynomial with coefficients `f i` for `i < n`. -/
def wpoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range n, C (f i) * X ^ i

open Polynomial in
theorem eval_wpoly (b n : ℕ) (f : ℕ → ℕ) : (wpoly n f).eval b = word b n f := by
  simp only [wpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, word]

open Polynomial in
theorem coeff_wpoly (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (wpoly n f).coeff i = if i < n then f i else 0 := by
  simp only [wpoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range n) i f]
  simp only [mem_range]

open Polynomial in
theorem natDegree_wpoly (n : ℕ) (f : ℕ → ℕ) : (wpoly n f).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

/-- Coefficient `L` of the product of two truncated sequences. -/
def conv (f g : ℕ → ℕ) (n m L : ℕ) : ℕ :=
  ∑ x ∈ antidiagonal L, (if x.1 < n then f x.1 else 0) * (if x.2 < m then g x.2 else 0)

theorem conv_high (f g : ℕ → ℕ) (n m L : ℕ) (h : n + m ≤ L + 1) : conv f g n m L = 0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro x hx
  have := mem_antidiagonal.mp hx
  by_cases a : x.1 < n
  · rw [ite_eq_left a, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right a, zero_mul]

open Polynomial in
theorem word_mul (b n m : ℕ) (f g : ℕ → ℕ) :
    word b n f * word b m g = word b (n + m) (conv f g n m) := by
  rw [← eval_wpoly, ← eval_wpoly, ← eval_mul]
  have deg : (wpoly n f * wpoly m g).natDegree < n + m + 1 :=
    (natDegree_mul_le).trans_lt (by have := natDegree_wpoly n f; have := natDegree_wpoly m g; omega)
  rw [eval_eq_sum_range' deg, ← word_extend b (n + m) 1 (conv f g n m)
    (fun i h1 h2 => conv_high f g n m i (by omega))]
  unfold word
  refine Finset.sum_congr rfl (fun L _ => ?_)
  rw [coeff_mul]
  simp only [coeff_wpoly, conv]

theorem single_word (w t : ℕ) (v : ℕ) (ht : 0 < t) :
    word (2 ^ w) t (fun r => if r = 0 then v else 0) = v := by
  rw [word, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr; rw [ite_eq_right hr, zero_mul]
  · intro h; exact absurd (mem_range.mpr ht) h

theorem sparse_word (B : ℕ) (c : ℕ → ℕ) :
    word (2 ^ 24) (32 * B) (fun L => if L % 32 = 0 then c L else 0) =
      word (2 ^ 768) B (fun b => c (32 * b)) := by
  have h := regroup 24 32 B (fun r b => if r = 0 then c (32 * b + r) else 0)
  rw [show (24 : ℕ) * 32 = 768 by norm_num] at h
  calc word (2 ^ 24) (32 * B) (fun L => if L % 32 = 0 then c L else 0)
      = word (2 ^ 24) (32 * B) (fun L => if L % 32 = 0 then c (32 * (L / 32) + L % 32) else 0) :=
        word_congr _ _ (fun L _ => by rw [Nat.div_add_mod])
    _ = word (2 ^ 768) B (fun b => word (2 ^ 24) 32 (fun r => if r = 0 then c (32 * b + r) else 0)) := h
    _ = word (2 ^ 768) B (fun b => c (32 * b)) := by
        apply word_congr
        intro b _
        rw [← single_word 24 32 (c (32 * b)) (by norm_num)]
        apply word_congr
        intro r _
        split_ifs with hr
        · rw [hr, add_zero]
        · rfl

/-- Mask selecting the first lane of every block of 32 lanes. -/
theorem mask_word (B : ℕ) :
    word (2 ^ 768) B (fun _ => 2 ^ 24 - 1) =
      word (2 ^ 24) (32 * B) (fun L => if L % 32 = 0 then 2 ^ 24 - 1 else 0) :=
  (sparse_word B (fun _ => 2 ^ 24 - 1)).symm

theorem block_stat (n d B : ℕ) (g p : ℕ → ℕ) (hc : ∀ L, conv g p n d L < 2 ^ 24) :
    (word (2 ^ 24) n g * word (2 ^ 24) d p) &&& word (2 ^ 768) B (fun _ => 2 ^ 24 - 1) =
      word (2 ^ 768) B (fun b => conv g p n d (32 * b)) := by
  let T := 32 * B + (n + d)
  let ind : ℕ → ℕ := fun L => if L % 32 = 0 ∧ L < 32 * B then 2 ^ 24 - 1 else 0
  have e1 : word (2 ^ 24) T (conv g p n d) = word (2 ^ 24) (n + d) (conv g p n d) := by
    rw [show T = (n + d) + 32 * B by ring]
    exact word_extend _ _ _ _ (fun i h1 _ => conv_high g p n d i (by omega))
  have e2 : word (2 ^ 24) T ind =
      word (2 ^ 24) (32 * B) (fun L => if L % 32 = 0 then 2 ^ 24 - 1 else 0) := by
    rw [word_extend _ _ _ _ (fun i h1 _ => ite_eq_right (fun h => by omega))]
    exact word_congr _ _ (fun L hL => by simp only [hL, and_true])
  have e3 : word (2 ^ 24) T (fun L => conv g p n d L &&& ind L) =
      word (2 ^ 24) (32 * B) (fun L => if L % 32 = 0 then conv g p n d L else 0) := by
    rw [word_extend _ _ _ _ (fun i h1 _ => by
      simp only [ind]; rw [ite_eq_right (fun h => by omega), Nat.and_zero])]
    apply word_congr
    intro L hL
    simp only [ind, hL, and_true]
    split_ifs
    · exact and_ones 24 _ (hc L)
    · exact Nat.and_zero _
  rw [word_mul, mask_word, ← e1, ← e2, word_and 24 T (by norm_num) _ ind (fun L _ => hc L)
    (fun L _ => by simp only [ind]; split_ifs <;> norm_num), e3, sparse_word]

end ModSixteenShortWords



end

noncomputable section
namespace ModSixteenShortCompact
open Finset ModThreePackedRank

/-- `G` copies of `v` at spacing `L`. -/
def rep (L G v : ℕ) : ℕ := ((1 <<< (L * G)) - 1) / ((1 <<< L) - 1) * v

theorem rep_eq (L G v : ℕ) (hL : 0 < L) : rep L G v = word (2 ^ L) G (fun _ => v) := by
  have h := ModThreeBitCompact.repeat_eq L G v hL
  simpa only [ModThreeBitCompact.repeatWord, rep, Nat.one_shiftLeft] using h

theorem rep_bit (L G v bl j : ℕ) (hL : 0 < L) (hv : v < 2 ^ L) (hb : bl < G) (hj : j < L) :
    (rep L G v).testBit (L * bl + j) = v.testBit j := by
  rw [rep_eq L G v hL]
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word L G (fun _ => v) (fun _ _ => hv) hb)
  simpa [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj] using e

/-- Merge pairs of blocks: each block of `S * h` bits holds `h` values of `w` bits. -/
def cstep (S w h G x : ℕ) : ℕ :=
  let m := rep (2 * S * h) G ((1 <<< (w * h)) - 1)
  (x &&& m) ||| ((x >>> ((S - w) * h)) &&& (m <<< (w * h)))

def Layout (S w G h x : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ bl < G, ∀ i < h, ∀ j < w, x.testBit (S * h * bl + w * i + j) = (f (bl * h + i)).testBit j

theorem cstep_sound {S w G h x : ℕ} (f : ℕ → ℕ) (hw : 0 < w) (hS : w ≤ S) (hh : 0 < h)
    (old : Layout S w (2 * G) h x f) : Layout S w G (2 * h) (cstep S w h G x) f := by
  let L := 2 * S * h
  let k := w * h
  let low := 2 ^ k - 1
  have hL : 0 < L := by dsimp [L]; have := Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh; exact this
  have hk : 2 * k ≤ L := by dsimp [k, L]; nlinarith
  have hpos := Nat.two_pow_pos k
  have lv : low < 2 ^ L := by
    dsimp [low]
    exact (Nat.sub_lt hpos one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv : (low <<< k) < 2 ^ L := by
    rw [Nat.shiftLeft_eq]
    have : low * 2 ^ k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by dsimp [low]; omega) hpos
    rw [← pow_add] at this
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have spread : rep L G low <<< k = rep L G (low <<< k) := by
    simp only [rep, Nat.shiftLeft_eq, Nat.mul_assoc]
  intro bl hb i hi j hj
  have pos : S * (2 * h) * bl + w * i + j = L * bl + (w * i + j) := by dsimp [L]; ring
  have ij : w * i + j < L := by
    have : w * i + j < w * (2 * h) := by nlinarith
    dsimp [L]; nlinarith
  change ((x &&& rep L G ((1 <<< k) - 1)) ||| ((x >>> ((S - w) * h)) &&&
    (rep L G ((1 <<< k) - 1) <<< k))).testBit _ = _
  rw [Nat.one_shiftLeft]
  change ((x &&& rep L G low) ||| ((x >>> ((S - w) * h)) &&& (rep L G low <<< k))).testBit _ = _
  rw [pos, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, spread,
    rep_bit _ _ _ _ _ hL hv hb ij, rep_bit _ _ _ _ _ hL lv hb ij, Nat.testBit_shiftLeft]
  by_cases ci : i < h
  · have ji : w * i + j < k := by dsimp [k]; nlinarith
    simp only [low, Nat.testBit_two_pow_sub_one, ji, decide_true, Bool.and_true,
      Nat.not_le.mpr ji, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
    have o := old (2 * bl) (by omega) i ci j hj
    rw [show bl * (2 * h) + i = 2 * bl * h + i by ring]
    rw [← o]; congr 1; dsimp [L]; ring
  · obtain ⟨l, rfl⟩ : ∃ l, i = h + l := ⟨i - h, by omega⟩
    have hl : l < h := by omega
    have jlo : k ≤ w * (h + l) + j := by dsimp [k]; nlinarith
    have jhi : w * (h + l) + j - k < k := by
      have : w * l + j < w * h := by nlinarith
      dsimp [k]; rw [show w * (h + l) + j - w * h = w * l + j by rw [mul_add]; omega]; exact this
    have nlt : ¬ (w * (h + l) + j < k) := by omega
    simp only [low, Nat.testBit_two_pow_sub_one, nlt, jhi, jlo, decide_true, decide_false,
      Bool.and_false, Bool.false_or, Bool.and_true]
    have o := old (2 * bl + 1) (by omega) l hl j hj
    rw [show bl * (2 * h) + (h + l) = (2 * bl + 1) * h + l by ring, ← o]
    congr 1
    have e1 : (S - w) * h + w * h = S * h := by
      rw [← add_mul, Nat.sub_add_cancel hS]
    dsimp [L]
    nlinarith [e1]

def compactN (S w n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | d + 1, x => cstep S w (2 ^ d) (n / 2 ^ (d + 1)) (compactN S w n d x)

theorem layout_all {S w n G : ℕ} (hw : 0 < w) (hS : w ≤ S) (d x : ℕ) (f : ℕ → ℕ)
    (size : n = G * 2 ^ d) (initial : Layout S w n 1 x f) :
    Layout S w G (2 ^ d) (compactN S w n d x) f := by
  induction d generalizing G with
  | zero => simpa [compactN, size] using initial
  | succ d ih =>
    have sd : n = (2 * G) * 2 ^ d := by rw [size, pow_succ]; ring
    have old := ih (G := 2 * G) sd
    have nd : n / 2 ^ (d + 1) = G := by rw [size, Nat.mul_div_left _ (Nat.two_pow_pos _)]
    rw [compactN, nd, pow_succ']
    exact cstep_sound f hw hS (Nat.two_pow_pos _) old

theorem final_size (S w x h : ℕ) (hS : w ≤ S) (hh : 0 < h) (hw : 0 < w) :
    cstep S w h 1 x < 2 ^ (w * (2 * h)) := by
  have rr : rep (2 * S * h) 1 ((1 <<< (w * h)) - 1) = 2 ^ (w * h) - 1 := by
    rw [rep_eq _ _ _ (Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh), Nat.one_shiftLeft]
    simp [word]
  simp only [cstep, rr]
  have cap : 2 ^ (w * h) - 1 < 2 ^ (w * h) := by have := Nat.two_pow_pos (w * h); omega
  have cap2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith : w * h ≤ w * (2 * h))
  apply Nat.or_lt_two_pow ((Nat.and_le_right.trans_lt cap).trans_le cap2) (Nat.and_lt_two_pow _ ?_)
  rw [Nat.shiftLeft_eq, show w * (2 * h) = w * h + w * h by ring, pow_add]
  exact Nat.mul_lt_mul_of_pos_right cap (Nat.two_pow_pos _)

/-- Compaction of `2 ^ (d+1)` values of `w` bits stored at spacing `S`. -/
theorem compress (S w d : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (d + 1), f i < 2 ^ w) :
    compactN S w (2 ^ (d + 1)) (d + 1) (word (2 ^ S) (2 ^ (d + 1)) f) =
      word (2 ^ w) (2 ^ (d + 1)) f := by
  let n := 2 ^ (d + 1)
  let x := word (2 ^ S) n f
  have fS : ∀ i < n, f i < 2 ^ S := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by norm_num) hS)
  have init : Layout S w n 1 x f := by
    intro bl hb i hi j hj
    have zero : i = 0 := by omega
    have bit := congrArg (fun v : ℕ => v.testBit j) (lane_word S n f fS hb)
    have hj' : j < S := by omega
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj', decide_true,
      Bool.true_and] at bit
    subst zero
    simpa [x, mul_comm] using bit
  have all := layout_all (n := n) (G := 1) hw hS (d + 1) x f (by simp [n]) init
  have bound : compactN S w n (d + 1) x < 2 ^ (w * n) := by
    rw [compactN, show n / 2 ^ (d + 1) = 1 from Nat.div_self (Nat.two_pow_pos _)]
    simpa only [n, pow_succ'] using final_size S w (compactN S w n d x) (2 ^ d) hS
      (Nat.two_pow_pos _) hw
  apply eq_word_from_lanes hw bound _ hf
  intro i hi
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have bit := all 0 (by decide) i hi j hj
    simp only [Nat.mul_zero, zero_add, Nat.zero_mul] at bit
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true,
      Bool.true_and] using bit
  · have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ j)
    have small : lane w i (compactN S w n (d + 1) x) < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_lt_two_pow (small.trans_le cap), Nat.testBit_lt_two_pow ((hf i hi).trans_le cap)]

end ModSixteenShortCompact
end

noncomputable section
namespace ModSixteenShortEngine
open ModSixteenShortFourier

def lanes (k : ℕ) : ℕ := 14012237 - k * 1893160
def width (k : ℕ) : ℕ := 24 * lanes k + 3
def ones (n : ℕ) : ℕ := ((1 <<< (24 * n)) - 1) / ((1 <<< 24) - 1)

/-- Level-one class word on `n` lanes, read from the histogram `h`. -/
def base (h n c : ℕ) : ℕ := (h >>> (609216 + 3 * c)) &&& (ones n * 7)

def power (h k : ℕ) : F8 ℕ := pw (width k) (fwdN (width k) (base h (lanes k + 1))) k

def eightw (h k c : ℕ) : ℕ := invN (width k) (power h k) c

def word (h k c : ℕ) : ℕ := if k = 1 then base h (lanes 1) c else eightw h k c / 8

def high17 (k : ℕ) : ℕ := ones (lanes k) * ((1 <<< 24) - (1 <<< 17))

def bad (h k c : ℕ) : ℕ := word h k c &&& high17 k

def mu (k : ℕ) : ℕ :=
  if k = 1 then 314439 else if k = 2 then 255277 else if k = 3 then 196116 else
  if k = 4 then 136955 else if k = 5 then 77794 else if k = 6 then 18632 else 1

def sigma (k : ℕ) : ℕ :=
  if k = 1 then 28 else if k = 2 then 4 else if k = 3 then 12 else
  if k = 4 then 20 else if k = 5 then 28 else if k = 6 then 4 else 1296972

def polyR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => polyR f n + f n * (1 <<< (24 * n))

def coef (i l : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then l / 8 else if i = 2 then l % 8 else if i = 3 then 1 else l

def plen (k i : ℕ) : ℕ := if i < 3 then 32 else k

def spoly (k i : ℕ) : ℕ := polyR (coef i) (plen k i)

def dmask (n : ℕ) : ℕ := ((1 <<< (768 * n)) - 1) / ((1 <<< 768) - 1) * ((1 <<< 24) - 1)

def shifted (h k c : ℕ) : ℕ := word h k c <<< (24 * sigma k)

def full (h k c i : ℕ) : ℕ := (shifted h k c * spoly k i) &&& dmask (mu k + 64284)

structure Low where
  l0 : ℕ
  lw : ℕ
  lh : ℕ
  ll : ℕ

def low (h k c : ℕ) : Low :=
  let R := (1 <<< 768) - 1
  let cut := (1 <<< (768 * mu k)) - 1
  let a := full h k c 0 &&& cut
  ⟨a % R, a / R % R, (full h k c 1 &&& cut) % R, (full h k c 2 &&& cut) % R⟩

def win (h k c i : ℕ) : ℕ :=
  if i < 3 then full h k c i >>> (768 * mu k)
  else ((shifted h k c >>> (768 * (mu k - 1))) * spoly k i &&& dmask 64285) >>> 768

/-- The five statistics of class `c` in slot `s` of a 768-bit node digit. -/
def window (h k c s : ℕ) : ℕ :=
  (win h k c 0 <<< (24 * (5 * s))) + (win h k c 1 <<< (24 * (5 * s + 1))) +
    (win h k c 2 <<< (24 * (5 * s + 2))) + (win h k c 3 <<< (24 * (5 * s + 3))) +
    (win h k c 4 <<< (24 * (5 * s + 4)))

structure Column where
  lows : List Low
  packed : ℕ
  ok : ℕ

/-- Classes `4 g, ..., 4 g + 3` of level `k`: seeds below the first node, the twenty node
statistics packed in 512-bit digits (one digit per node), and the sum of the checks. -/
def column (h k g : ℕ) : Column :=
  ⟨[low h k (4 * g), low h k (4 * g + 1), low h k (4 * g + 2), low h k (4 * g + 3)],
   ModSixteenShortCompact.compactN 768 512 65536 16
     (window h k (4 * g) 0 + window h k (4 * g + 1) 1 + window h k (4 * g + 2) 2 +
       window h k (4 * g + 3) 3),
   bad h k (4 * g) + bad h k (4 * g + 1) + bad h k (4 * g + 2) + bad h k (4 * g + 3)⟩

end ModSixteenShortEngine
end

noncomputable section
namespace ModSixteenShortRows
open Finset ModThreeSmallBinSieve ModThreeOffsetWord ModThreePackedRank ModThreeOffsetScalar
open ModSixteenShortWords (word_congr)

/-- Eight packed counts (classes `1, 3, ..., 15` mod 16, three bits each) for every bin of one row. -/
def eight16 (key keep prev : ℕ) : ℕ :=
  let v := endpoints key keep
  let l := live v prev
  let l := l ^^^ (l &&& badP v 3 1431655766 1227133513 2)
  let mask := badP v 16 268435456 4295032833 4
  let cnt := fun a => population (l &&& (mask >>> a))
  ModSixteenShortCompact.compactN 96 24 32768 15
    (cnt 1 + (cnt 3 <<< 3) + (cnt 5 <<< 6) + (cnt 7 <<< 9) + (cnt 9 <<< 12) + (cnt 11 <<< 15) +
      (cnt 13 <<< 18) + (cnt 15 <<< 21))

def cnt16 (l e a : ℕ) : ℕ :=
  ((Ioc l e).filter (fun m => m.Coprime 200560490130 ∧ m % 16 = a)).card

def kPat3 : PLift (∀ (r : Fin 3) (j : Fin 32),
    ((1227133513 <<< r.val).testBit j.val) = decide (j.val % 3 = r.val)) := ⟨by decide +kernel⟩

def kPat16 : PLift (∀ (r : Fin 16) (a : Fin 16) (j : Fin 32), 1 ≤ a.val →
    (((4295032833 <<< r.val) >>> a.val).testBit j.val) = decide ((j.val + a.val) % 16 = r.val)) :=
  ⟨by decide +kernel⟩

def kWheel : PLift (200560490130 = 3 * ∏ i : Fin 10, prime i) := ⟨by decide +kernel⟩

def kPrimes : PLift (∀ i : Fin 10, (prime i).Prime) := ⟨by decide +kernel⟩

theorem coprime_iff (m : ℕ) :
    m.Coprime 200560490130 ↔ ¬ 3 ∣ m ∧ ∀ i : Fin 10, ¬ prime i ∣ m := by
  rw [kWheel.down, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
  simp only [Finset.mem_univ, true_implies]
  apply and_congr
  · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  · apply forall_congr'
    intro i
    rw [Nat.coprime_comm, (kPrimes.down i).coprime_iff_not_dvd]

theorem pat3_bit (e j : ℕ) (hj : j < 32) (je : j ≤ e) :
    (1227133513 <<< (e % 3)).testBit j = decide (3 ∣ e - j) := by
  have h := kPat3.down ⟨e % 3, Nat.mod_lt _ (by decide)⟩ ⟨j, hj⟩
  simp only at h
  rw [h]
  congr 1
  apply propext
  omega

theorem pat16_bit (e j a : ℕ) (hj : j < 32) (je : j ≤ e) (ha : 1 ≤ a) (ha' : a < 16) :
    ((4295032833 <<< (e % 16)) >>> a).testBit j = decide ((e - j) % 16 = a) := by
  have h := kPat16.down ⟨e % 16, Nat.mod_lt _ (by decide)⟩ ⟨a, ha'⟩ ⟨j, hj⟩ ha
  simp only at h
  rw [h]
  congr 1
  apply propext
  omega

theorem bitW {n : ℕ} {h : ℕ → ℕ} (hv : Valid n h) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j < 96) :
    (W n h).testBit (96 * i + j) = (h i).testBit j := by
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word 96 n h hv hi)
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at e
  rw [← e, W, add_comm]

theorem limitW {n : ℕ} {h : ℕ → ℕ} (hv : Valid n h) : W n h < 2 ^ (96 * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (by norm_num) hv

theorem and_shr {n : ℕ} (g f : ℕ → ℕ) (a : ℕ) (hg : ∀ i < n, g i < 2 ^ 32) (hf : Valid n f)
    (ha : a ≤ 64) :
    W n g &&& (W n f >>> a) = W n (fun i => g i &&& (f i >>> a)) := by
  have gv : Valid n g := fun i hi => (hg i hi).trans_le (by norm_num)
  have rv : Valid n (fun i => g i &&& (f i >>> a)) := fun i hi =>
    (Nat.and_le_left.trans_lt (hg i hi)).trans_le (by norm_num)
  apply Nat.eq_of_testBit_eq
  intro p
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < 96 ∧ p = 96 * q + j :=
    ⟨p / 96, p % 96, Nat.mod_lt _ (by norm_num), by omega⟩
  by_cases hq : q < n
  · rw [Nat.testBit_and, bitW gv hq hj, bitW rv hq hj, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]
    by_cases hj32 : j < 32
    · rw [show a + (96 * q + j) = 96 * q + (a + j) by ring, bitW hf hq (by omega)]
    · have z : (g q).testBit j = false := Nat.testBit_lt_two_pow ((hg q hq).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [z, Bool.false_and, Bool.false_and]
  · have big : 2 ^ (96 * n) ≤ 2 ^ (96 * q + j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((limitW gv).trans_le big),
      Nat.testBit_lt_two_pow ((limitW rv).trans_le big), Bool.false_and]

theorem bad_eq (e : ℕ → ℕ) (he : ∀ i < n, e i ≤ 16000000) (p m pat b : ℕ) (hp : 0 < p)
    (hp31 : p ≤ 31) (low : 2 ^ 32 ≤ p * m) (high : p * m < 2 ^ 32 + p) (hm : m ≤ 2 ^ 32)
    (hb : b ≤ 6) (hpb : p ≤ 2 ^ b) (hpat : pat <<< (2 ^ b - 1) < 2 ^ 64) :
    badP (W n e) p m pat b = W n (fun i => pat <<< (e i % p)) := by
  unfold badP
  rw [ModThreeOffsetActual.ones_word, ModThreeOffsetActual.rem_eq, ModThreeOffsetActual.move_eq,
    word_scale, ModThreeOffsetPrime.rem_word e hp hp31 low high hm he,
    ModThreeOffsetMove.move_word _ _ hb (fun i _ => (Nat.mod_lt _ hp).trans_le (by omega))
      (fun i _ => by simpa only [one_mul] using hpat)]
  apply W_congr
  intro i _
  have r : e i % p < 2 ^ b := (Nat.mod_lt _ hp).trans_le hpb
  have r64 : e i % p < 64 := r.trans_le (by
    calc 2 ^ b ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hb
      _ = 64 := by norm_num)
  rw [one_mul, ModThreeOffsetMove.small_count ⟨b, by omega⟩ ⟨e i % p, r64⟩ r]

/-- Bits of the class mask of one bin. -/
def hit (d e a : ℕ) : ℕ :=
  (ModThreeOffsetLive.liveScalar d e ^^^ (ModThreeOffsetLive.liveScalar d e &&&
    (1227133513 <<< (e % 3)))) &&& ((4295032833 <<< (e % 16)) >>> a)

theorem hit_small (d e a : ℕ) (hd : d ≤ 32) : hit d e a < 2 ^ 32 := by
  have l := ModThreeOffsetLive.live_small d e hd
  unfold hit
  apply Nat.and_le_left.trans_lt
  apply Nat.xor_lt_two_pow l (Nat.and_le_left.trans_lt l)

theorem hit_bit (d e a j : ℕ) (hj : j < 32) (hd : d ≤ e) (ha : 1 ≤ a) (ha' : a < 16) :
    (hit d e a).testBit j = true ↔ j < d ∧ (e - j).Coprime 200560490130 ∧ (e - j) % 16 = a := by
  unfold hit
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
  by_cases h : j < d
  · have je : j ≤ e := (h.le.trans hd)
    rw [pat3_bit e j hj je, pat16_bit e j a hj je ha ha', coprime_iff]
    have lm := ModThreeOffsetLive.live_mark d e j hj hd
    cases hx : (ModThreeOffsetLive.liveScalar d e).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      intro ⟨_, ⟨_, hp⟩, _⟩
      exact absurd (lm.mpr ⟨h, hp⟩) (by simp [hx])
    · have lt := lm.mp hx
      by_cases h3 : 3 ∣ e - j <;> simp [h, h3, lt.2]
  · have lm := ModThreeOffsetLive.live_mark d e j hj hd
    have hx : (ModThreeOffsetLive.liveScalar d e).testBit j = false := by
      cases hx : (ModThreeOffsetLive.liveScalar d e).testBit j
      · rfl
      · exact absurd (lm.mp hx).1 h
    simp [hx, h]

theorem window_count (u d : ℕ) (hd : d ≤ u) (P : ℕ → Prop) [DecidablePred P] :
    ((range d).filter (fun j => P (u - j))).card = ((Ioc (u - d) u).filter P).card := by
  apply card_bij (fun j _ => u - j)
  · intro j hj
    obtain ⟨h, a⟩ := mem_filter.mp hj
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, a⟩
  · intro i hi j hj eq
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    omega
  · intro m hm
    obtain ⟨h, a⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    have eq : u - (u - m) = m := by omega
    exact ⟨u - m, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [eq] using a⟩, eq⟩

theorem hit_count (l e a : ℕ) (hl : l ≤ e) (width : e - l ≤ 32) (ha : 1 ≤ a) (ha' : a < 16) :
    ModThreePopulation.population32 (hit (e - l) e a) = cnt16 l e a := by
  rw [ModThreePopulation.population32_eq_card _ (hit_small _ _ _ width), cnt16]
  have e1 : ((range 32).filter (fun j => (hit (e - l) e a).testBit j)) =
      (range (e - l)).filter (fun j => (e - j).Coprime 200560490130 ∧ (e - j) % 16 = a) := by
    ext j
    simp only [mem_filter, mem_range]
    by_cases hj : j < 32
    · rw [hit_bit _ _ _ _ hj (Nat.sub_le _ _) ha ha']
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hj, h1, h2⟩
    · constructor
      · rintro ⟨h, _⟩; omega
      · rintro ⟨h, _⟩; omega
  rw [e1, window_count e (e - l) (Nat.sub_le _ _) (fun m => m.Coprime 200560490130 ∧ m % 16 = a),
    Nat.sub_sub_self hl]

theorem cnt16_le (l e a : ℕ) (width : e - l ≤ 32) : cnt16 l e a ≤ 2 := by
  unfold cnt16
  rw [← Finset.card_range 2]
  apply Finset.card_le_card_of_injOn (fun m => (m - (l + 1)) / 16)
  · intro m hm
    obtain ⟨hy, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hy
    apply Finset.mem_range.mpr
    change (m - (l + 1)) / 16 < 2
    omega
  · intro x hx y hy eq
    obtain ⟨hxl, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyl, hy'⟩ := Finset.mem_filter.mp hy
    have ex := hx'.2
    have ey := hy'.2
    have hx0 := (Finset.mem_Ioc.mp hxl).1
    have hy0 := (Finset.mem_Ioc.mp hyl).1
    change (x - (l + 1)) / 16 = (y - (l + 1)) / 16 at eq
    omega

/-- The packed value of one bin: three bits per class. -/
def nib (l e : ℕ) : ℕ := ∑ a ∈ range 8, cnt16 l e (ModSixteenShortCount.res a) * 8 ^ a

theorem nib_lt (l e : ℕ) (width : e - l ≤ 32) : nib l e < 2 ^ 24 := by
  unfold nib
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have := cnt16_le l e 1 width
  have := cnt16_le l e 3 width
  have := cnt16_le l e 5 width
  have := cnt16_le l e 7 width
  have := cnt16_le l e 9 width
  have := cnt16_le l e 11 width
  have := cnt16_le l e 13 width
  have := cnt16_le l e 15 width
  norm_num [ModSixteenShortCount.res]
  omega

theorem eight16_counts (key keep prev : ℕ) (l e : ℕ → ℕ) (h : ∀ i < n, l i ≤ e i)
    (width : ∀ i < n, e i - l i ≤ 32) (capE : ∀ i < n, e i ≤ 16000000)
    (input : endpoints key keep = W n e)
    (diff : W n e - (((W n e <<< 96) % cap) + prev) = W n (fun i => e i - l i)) :
    eight16 key keep prev = word (2 ^ 24) n (fun i => nib (l i) (e i)) := by
  let d := fun i => e i - l i
  have hd : ∀ i < n, d i ≤ 32 := width
  have liveW : live (W n e) prev = W n (fun i => ModThreeOffsetLive.liveScalar (d i) (e i)) := by
    rw [ModThreeOffsetActual.live_eq, diff]
    exact ModThreeOffsetLive.live_word d e hd capE
  have lv : Valid n (fun i => ModThreeOffsetLive.liveScalar (d i) (e i)) := fun i hi =>
    (ModThreeOffsetLive.live_small _ _ (hd i hi)).trans_le (by norm_num)
  have b3 := bad_eq e capE 3 1431655766 1227133513 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := bad_eq e capE 16 268435456 4295032833 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 : Valid n (fun i => 1227133513 <<< (e i % 3)) := fun i _ => by
    have := Nat.mod_lt (e i) (show 0 < 3 by norm_num)
    show 1227133513 <<< (e i % 3) < 2 ^ 96
    rw [Nat.shiftLeft_eq]
    calc 1227133513 * 2 ^ (e i % 3) ≤ 1227133513 * 2 ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ 96 := by norm_num
  have v16 : Valid n (fun i => 4295032833 <<< (e i % 16)) := fun i _ => by
    have := Nat.mod_lt (e i) (show 0 < 16 by norm_num)
    show 4295032833 <<< (e i % 16) < 2 ^ 96
    rw [Nat.shiftLeft_eq]
    calc 4295032833 * 2 ^ (e i % 16) ≤ 4295032833 * 2 ^ 15 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ 96 := by norm_num
  have l3 : live (W n e) prev ^^^ (live (W n e) prev &&& badP (W n e) 3 1431655766 1227133513 2) =
      W n (fun i => ModThreeOffsetLive.liveScalar (d i) (e i) ^^^
        (ModThreeOffsetLive.liveScalar (d i) (e i) &&& (1227133513 <<< (e i % 3)))) := by
    rw [liveW, b3, word_and _ _ lv v3, word_xor _ _ lv]
    intro i hi
    exact (Nat.and_le_left.trans_lt (lv i hi))
  have small3 : ∀ i < n, ModThreeOffsetLive.liveScalar (d i) (e i) ^^^
      (ModThreeOffsetLive.liveScalar (d i) (e i) &&& (1227133513 <<< (e i % 3))) < 2 ^ 32 := by
    intro i hi
    have l := ModThreeOffsetLive.live_small (d i) (e i) (hd i hi)
    exact Nat.xor_lt_two_pow l (Nat.and_le_left.trans_lt l)
  have cntW (a : ℕ) (ha : 1 ≤ a) (ha' : a < 16) :
      population ((live (W n e) prev ^^^ (live (W n e) prev &&&
        badP (W n e) 3 1431655766 1227133513 2)) &&& (badP (W n e) 16 268435456 4295032833 4 >>> a)) =
      W n (fun i => cnt16 (l i) (e i) a) := by
    rw [l3, b16, and_shr _ _ a small3 v16 (by omega), ModThreeOffsetActual.population_eq]
    change ModThreePackedPopulation.packedPopulation _ (W n (fun i => hit (d i) (e i) a)) = _
    rw [ModThreePackedPopulation.word_population (fun i => hit (d i) (e i) a)
      (fun i hi => hit_small (d i) (e i) a (hd i hi))]
    apply W_congr
    intro i hi
    exact hit_count (l i) (e i) a (h i hi) (width i hi) ha ha'
  unfold eight16
  dsimp only
  rw [input, cntW 1 le_rfl (by norm_num), cntW 3 (by norm_num) (by norm_num),
    cntW 5 (by norm_num) (by norm_num), cntW 7 (by norm_num) (by norm_num),
    cntW 9 (by norm_num) (by norm_num), cntW 11 (by norm_num) (by norm_num),
    cntW 13 (by norm_num) (by norm_num), cntW 15 (by norm_num) (by norm_num)]
  simp only [word_left, word_add]
  have hn : n = 2 ^ (14 + 1) := by unfold n; norm_num
  have c := ModSixteenShortCompact.compress 96 24 14 (by norm_num) (by norm_num) (fun i => nib (l i) (e i))
    (fun i hi => nib_lt _ _ (width i (by rw [hn]; exact hi)))
  rw [← hn] at c
  have inner : W n (fun i => cnt16 (l i) (e i) 1 + (cnt16 (l i) (e i) 3 <<< 3) +
      (cnt16 (l i) (e i) 5 <<< 6) + (cnt16 (l i) (e i) 7 <<< 9) + (cnt16 (l i) (e i) 9 <<< 12) +
      (cnt16 (l i) (e i) 11 <<< 15) + (cnt16 (l i) (e i) 13 <<< 18) + (cnt16 (l i) (e i) 15 <<< 21)) =
      word (2 ^ 96) n (fun i => nib (l i) (e i)) := by
    unfold W
    apply word_congr
    intro i _
    simp only [nib, Finset.sum_range_succ, Finset.sum_range_zero, Nat.shiftLeft_eq,
      ModSixteenShortCount.res]
    norm_num
  rw [inner, show (32768 : ℕ) = n from rfl, show (15 : ℕ) = 14 + 1 from rfl, c]

open ModThreeBasisBins ModThreeBasisRows ModThreeMicroAnchor in
theorem row_counts (r : ℕ) (hr : r < 209) :
    eight16 (ModThreeRowData.data r).1 (retain r) (ModThreeRowData.data r).2 =
      word (2 ^ 24) n (fun i => nib (left (origin r + i)) (endpoint (origin r + i))) := by
  let e (i : ℕ) := endpoint (origin r + i)
  let l (i : ℕ) := left (origin r + i)
  have lower (i : ℕ) (hi : i < n) : l i ≤ e i ∧ e i - l i ≤ 32 := by
    have ii : i < 32768 := hi
    apply ModThreeBasisWidth.interval_bounds <;> unfold origin <;> omega
  have valid (i : ℕ) (_ : i < n) : e i ≤ 16000000 := min_le_left ..
  have v : Valid n e := fun i hi => (valid i hi).trans_lt (by decide)
  have row : endpoints (bound (anchorIndex r)) (retain r) = W n e := row_endpoints r hr
  have prev : W n (ModThreeEdgeBinding.preceding e (left (origin r))) = W n l := by
    apply W_congr
    intro i _
    by_cases h : i = 0
    · simp [ModThreeEdgeBinding.preceding, e, l, h]
    · simp only [ModThreeEdgeBinding.preceding, h, ite_false, l, e, left]
      rw [ite_eq_right (by unfold origin; omega), show origin r + (i - 1) = origin r + i - 1 by omega]
  have diff : W n e - (((W n e <<< 96) % cap) + left (origin r)) = W n (fun i => e i - l i) := by
    rw [ModThreeEdgeBinding.preceding_word _ _ v, prev,
      ModThreeOffsetWord.word_sub _ _ (fun i hi => (lower i hi).1)]
  rw [ModThreeRowData.metadata r hr]
  exact eight16_counts _ _ _ l e (fun i hi => (lower i hi).1) (fun i hi => (lower i hi).2) valid row diff

end ModSixteenShortRows


end

noncomputable section
namespace ModSixteenShortHist
open Finset ModThreePackedRank ModThreeAtomTuples ModSixteenShortCount ModThreeBasisBins ModSixteenShortWords

theorem bit_word {w n : ℕ} {h : ℕ → ℕ} (hv : ∀ i < n, h i < 2 ^ w) {i : ℕ} (hi : i < n) {j : ℕ}
    (hj : j < w) : (word (2 ^ w) n h).testBit (w * i + j) = (h i).testBit j := by
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word w n h hv hi)
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at e
  rw [← e, add_comm]

theorem and_shr (w K N s : ℕ) (g f : ℕ → ℕ) (hg : ∀ i < K, g i < 2 ^ (w - s))
    (hf : ∀ i < N, f i < 2 ^ w) (hs : s ≤ w) (hK : K ≤ N) (hw : 0 < w) :
    word (2 ^ w) K g &&& (word (2 ^ w) N f >>> s) = word (2 ^ w) K (fun i => g i &&& (f i >>> s)) := by
  have gv : ∀ i < K, g i < 2 ^ w := fun i hi =>
    (hg i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rv : ∀ i < K, (g i &&& (f i >>> s)) < 2 ^ w := fun i hi => Nat.and_le_left.trans_lt (gv i hi)
  apply Nat.eq_of_testBit_eq
  intro p
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < w ∧ p = w * q + j :=
    ⟨p / w, p % w, Nat.mod_lt _ hw, by rw [Nat.div_add_mod]⟩
  by_cases hq : q < K
  · rw [Nat.testBit_and, bit_word gv hq hj, bit_word rv hq hj, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hjs : j + s < w
    · rw [show s + (w * q + j) = w * q + (j + s) by ring, bit_word hf (by omega) hjs, add_comm s j]
    · have z : (g q).testBit j = false := Nat.testBit_lt_two_pow ((hg q hq).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [z, Bool.false_and, Bool.false_and]
  · have big : 2 ^ (w * K) ≤ 2 ^ (w * q + j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((word_lt w K g gv).trans_le big),
      Nat.testBit_lt_two_pow ((word_lt w K _ rv).trans_le big), Bool.false_and]

def join (R : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => R i
  | d + 1, i => join R d i + (join R d (i + 2 ^ d) <<< (786432 * 2 ^ d))

theorem join_eq (R F : ℕ → ℕ) (d i : ℕ)
    (hR : ∀ r, i ≤ r → r < i + 2 ^ d → R r = word (2 ^ 24) 32768 (fun t => F (32768 * r + t))) :
    join R d i = word (2 ^ 24) (32768 * 2 ^ d) (fun L => F (32768 * i + L)) := by
  induction d generalizing i with
  | zero => simpa [join] using hR i le_rfl (by simp)
  | succ d ih =>
    have e2 : 32768 * 2 ^ (d + 1) = 32768 * 2 ^ d + 32768 * 2 ^ d := by ring
    have e3 : (2 : ℕ) ^ (786432 * 2 ^ d) = (2 ^ 24) ^ (32768 * 2 ^ d) := by
      rw [← pow_mul]; ring_nf
    rw [join, ih i (fun r h1 h2 => hR r h1 (by rw [pow_succ]; omega)),
      ih (i + 2 ^ d) (fun r h1 h2 => hR r (by omega) (by rw [pow_succ]; omega)), e2, split,
      Nat.shiftLeft_eq, e3, mul_comm (word _ _ _) ((2 ^ 24) ^ _)]
    congr 2
    apply word_congr
    intro L _
    congr 1
    ring

theorem atom_min {B : ℕ} (a : Atom B) : 37 ≤ value a := by
  have small : ∀ r : Fin 37, r.val.Coprime ModThreeLogShort.wheel → r.val = 1 := by decide
  by_contra! h
  exact (Nat.ne_of_gt a.prop.1) (small ⟨value a, h⟩ a.prop.2)

def hcount (a b : ℕ) : ℕ := (univ.filter (fun x : Atom top => bin (value x) = b ∧ value x % 16 = a)).card

theorem cnt16_eq (a b : ℕ) (hb : 0 < b) (hb' : b / 256 ≤ 59000) :
    ModSixteenShortRows.cnt16 (left b) (endpoint b) a = hcount a b := by
  classical
  unfold hcount ModSixteenShortRows.cnt16
  symm
  apply Finset.card_bij (fun x _ => value x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have cell := (bin_interval (atom_min x) (Nat.lt_succ_iff.mp x.val.isLt) hb').mp hx.1
    exact ⟨cell, x.prop.2, hx.2⟩
  · intro x _ y _ h
    exact Subtype.ext (Fin.ext h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    have hl := left_pos hb
    have hu : endpoint b ≤ top := min_le_left ..
    let x : Atom top := ⟨⟨m, by omega⟩, by exact ⟨by dsimp; omega, hm.2.1⟩⟩
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(bin_interval (atom_min x) (Nat.lt_succ_iff.mp x.val.isLt) hb').mpr hm.1, hm.2.2⟩

theorem count1 (c s : ℕ) (hc : c < 8) :
    count16 top ModSixteenShortChain.binS 1 c s = hcount (res c) (first + s) := by
  classical
  let e := Equiv.funUnique (Fin 1) (Atom top)
  rw [count16, hcount, Finset.card_filter]
  refine Fintype.sum_equiv e _ _ ?_
  intro t
  have f := first_atom le_rfl (t 0)
  have hu : unit16 (value (t 0)) := atom_coprime wheel_two (by norm_num) (t 0)
  have i1 : index ModSixteenShortChain.binS t = ModSixteenShortChain.binS (value (t 0)) := by
    simp [index]
  have p1 : product t = value (t 0) := by simp [product]
  have et : e t = t 0 := rfl
  have key : (ModSixteenShortChain.binS (value (t 0)) = s ∧ dl (value (t 0)) = c) ↔
      (bin (value (t 0)) = first + s ∧ value (t 0) % 16 = res c) := by
    rw [mod_eq_res hu hc]
    unfold ModSixteenShortChain.binS
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [i1, p1, et]
  by_cases h : ModSixteenShortChain.binS (value (t 0)) = s ∧ dl (value (t 0)) = c
  · rw [ite_eq_left h, ite_eq_left (key.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mpr h'))]

theorem nibble (l e t : ℕ) (ht : t < 8) (width : e - l ≤ 32) :
    (ModSixteenShortRows.nib l e >>> (3 * t)) &&& 7 = ModSixteenShortRows.cnt16 l e (res t) := by
  have h1 := ModSixteenShortRows.cnt16_le l e 1 width
  have h2 := ModSixteenShortRows.cnt16_le l e 3 width
  have h3 := ModSixteenShortRows.cnt16_le l e 5 width
  have h4 := ModSixteenShortRows.cnt16_le l e 7 width
  have h5 := ModSixteenShortRows.cnt16_le l e 9 width
  have h6 := ModSixteenShortRows.cnt16_le l e 11 width
  have h7 := ModSixteenShortRows.cnt16_le l e 13 width
  have h8 := ModSixteenShortRows.cnt16_le l e 15 width
  rw [show (7 : ℕ) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [ModSixteenShortRows.nib, Finset.sum_range_succ, Finset.sum_range_zero]
  interval_cases t <;> norm_num [res] <;> omega

/-- Lane `L` of the joined histogram: the packed counts of bin `1867776 + L`. -/
def F (L : ℕ) : ℕ := ModSixteenShortRows.nib (left (1867776 + L)) (endpoint (1867776 + L))

theorem F_lt (L : ℕ) (hL : L < 12166509) : F L < 2 ^ 24 := by
  apply ModSixteenShortRows.nib_lt
  have := ModThreeBasisWidth.interval_bounds (j := 1867776 + L) (by omega) (by omega)
  exact this.2

theorem F_zero (L : ℕ) (h1 : 6829166 ≤ L) (h2 : L < 12166509) : F L = 0 := by
  have hb : last < 1867776 + L := by unfold last; omega
  unfold F ModSixteenShortRows.nib
  apply Finset.sum_eq_zero
  intro a _
  rw [cnt16_eq _ _ (by omega) (by omega), hcount]
  have : (univ.filter (fun x : Atom top => bin (value x) = 1867776 + L ∧ value x % 16 = res a)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ ⟨hx, _⟩
    have := le_last (m := value x) (Nat.lt_succ_iff.mp x.val.isLt)
    rw [hx] at this
    omega
  rw [this, Finset.card_empty, zero_mul]

theorem ones_eq (n : ℕ) : ModSixteenShortEngine.ones n = word (2 ^ 24) n (fun _ => 1) := by
  have h := ModThreeBitCompact.repeat_eq 24 n 1 (by norm_num)
  simpa only [ModThreeBitCompact.repeatWord, mul_one, ModSixteenShortEngine.ones, Nat.one_shiftLeft] using h

theorem lanes_le (k : ℕ) (hk : 1 ≤ k) : ModSixteenShortEngine.lanes k + 1 ≤ 12141125 := by
  unfold ModSixteenShortEngine.lanes; omega

theorem base_eq (R : ℕ → ℕ) (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => F (32768 * r + t)))
    (n c : ℕ) (hK : n ≤ 12141125) (hc : c < 8) :
    ModSixteenShortEngine.base (join R 8 0) n c = ModSixteenShortChain.Wt n 1 c := by
  have hj := join_eq R F 8 0 (fun r _ h2 => hR r (by simpa using h2))
  simp only [Nat.mul_zero, zero_add] at hj
  have ext : join R 8 0 = word (2 ^ 24) 12166509 F := by
    rw [hj, show (12166509 : ℕ) = 32768 * 2 ^ 8 + 3777901 by norm_num,
      word_extend _ _ _ _ (fun i h1 h2 => F_zero i (by omega) (by omega))]
  have shr : join R 8 0 >>> 609216 = word (2 ^ 24) 12141125 (fun s => F (25384 + s)) := by
    rw [ext, show (609216 : ℕ) = 24 * 25384 by norm_num,
      word_shr 24 12166509 25384 F (fun i hi => F_lt i hi) (by norm_num)]
  unfold ModSixteenShortEngine.base
  rw [Nat.shiftRight_add, shr, ones_eq,
    mul_comm (word _ _ _) 7, word_smul, Nat.land_comm,
    and_shr 24 _ 12141125 (3 * c) _ _ (fun i _ => by
      simp only [mul_one]
      calc (7 : ℕ) < 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (24 - 3 * c) := Nat.pow_le_pow_right (by norm_num) (by omega))
      (fun i hi => F_lt _ (by omega)) (by omega) hK (by norm_num)]
  unfold ModSixteenShortChain.Wt
  apply word_congr
  intro s hs
  have width := (ModThreeBasisWidth.interval_bounds (j := 1867776 + (25384 + s)) (by omega)
    (by have := hK; omega)).2
  have fs : 1867776 + (25384 + s) = first + s := by unfold first; omega
  rw [mul_one, Nat.land_comm, F, nibble _ _ c hc width,
    cnt16_eq _ _ (by omega) (by omega), count1 c s hc, fs]

end ModSixteenShortHist

end

noncomputable section
namespace ModSixteenShortLevel
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortCount ModSixteenShortChain

theorem dmask_eq (n : ℕ) : ModSixteenShortEngine.dmask n = word (2 ^ 768) n (fun _ => 2 ^ 24 - 1) := by
  have h := ModSixteenShortCompact.rep_eq 768 n ((1 <<< 24) - 1) (by norm_num)
  rw [Nat.one_shiftLeft] at h
  exact h

theorem polyR_eq (f : ℕ → ℕ) (n : ℕ) : ModSixteenShortEngine.polyR f n = word (2 ^ 24) n f := by
  induction n with
  | zero => simp [ModSixteenShortEngine.polyR, word]
  | succ n ih => rw [ModSixteenShortEngine.polyR, ih, word, word, sum_range_succ, Nat.one_shiftLeft, pow_mul]

theorem spoly_eq (k i : ℕ) :
    ModSixteenShortEngine.spoly k i = word (2 ^ 24) (ModSixteenShortEngine.plen k i) (ModSixteenShortEngine.coef i) :=
  polyR_eq _ _

theorem conv_eq (g p : ℕ → ℕ) (n d L : ℕ) :
    conv g p n d L = ∑ l ∈ range d, (if l ≤ L ∧ L - l < n then g (L - l) * p l else 0) := by
  unfold conv
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (if b < n then g b else 0) * (if a < d then p a else 0)) L]
  have e1 : ∀ l ∈ range (L + 1), (if L - l < n then g (L - l) else 0) * (if l < d then p l else 0) =
      if l < d then (if l ≤ L ∧ L - l < n then g (L - l) * p l else 0) else 0 := by
    intro l hl
    have := mem_range.mp hl
    by_cases a : l < d <;> by_cases b : L - l < n <;> simp [a, b, show l ≤ L by omega]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_subset_zero_on_sdiff
  · intro l hl; simp only [mem_filter, mem_range] at hl ⊢; omega
  · intro l hl
    simp only [mem_sdiff, mem_filter, mem_range] at hl
    rw [ite_eq_right (fun h => by omega)]
  · intro l hl
    simp only [mem_filter, mem_range] at hl
    rw [ite_eq_left ⟨by omega, hl.2.2⟩]

theorem conv_le (g p : ℕ → ℕ) (n d L B : ℕ) (hg : ∀ x, g x ≤ B) :
    conv g p n d L ≤ (∑ l ∈ range d, p l) * B := by
  rw [conv_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  split_ifs
  · rw [mul_comm (p l)]; exact Nat.mul_le_mul_right _ (hg _)
  · exact Nat.zero_le _

theorem eight_word (K : ℕ) (f : ℕ → ℕ) (hf : ∀ i < K, f i < 2 ^ 24) :
    8 * word (2 ^ 24) K f < 2 ^ (24 * K + 3) := by
  have := word_lt 24 K f hf
  rw [pow_add]
  omega

theorem count_high (k c s : ℕ)
    (hs : k * (ModThreeBasisBins.last - ModThreeBasisBins.first) < s) :
    count16 ModThreeBasisBins.top binS k c s = 0 := by
  unfold count16
  apply Finset.sum_eq_zero
  intro t _
  have := index_lt k t
  rw [ite_eq_right (fun e => by omega)]

theorem small_of_and (x : ℕ) (hx : x < 2 ^ 24) (h : x &&& (2 ^ 24 - 2 ^ 17) = 0) : x < 2 ^ 17 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj24 : j < 24
  · have b := congrArg (fun z => z.testBit j) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at b
    have m : (2 ^ 24 - 2 ^ 17 : ℕ).testBit j = true := by
      have e : (2 ^ 24 - 2 ^ 17 : ℕ) = (2 ^ 7 - 1) <<< 17 := by norm_num
      rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      omega
    rw [m, Bool.and_true] at b
    exact b
  · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem word_zero_iff (K : ℕ) (f : ℕ → ℕ) (hf : ∀ i < K, f i < 2 ^ 24) (h : word (2 ^ 24) K f = 0) :
    ∀ i < K, f i = 0 := by
  intro i hi
  have := lane_word 24 K f hf hi
  rw [h] at this
  simpa [lane] using this.symm

theorem lanes_keep (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) :
    ModSixteenShortEngine.lanes k ≤ ModThreePowerProfiles.keep k := by
  unfold ModSixteenShortEngine.lanes ModThreePowerProfiles.keep ModThreeFourierWindow.slots
    ModThreeFourierRound.keepThrough ModThreePowerProfiles.lastNodeIndex ModThreeBasisBins.first
  rw [max_eq_right hk]
  omega

/-- True level word lanes are below `2 ^ 23`. -/
theorem lane23 (k c s : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hs : s < ModSixteenShortEngine.lanes k) :
    count16 ModThreeBasisBins.top binS k c s < 2 ^ 23 := by
  have shift := shift_count ModThreeBasisBins.top ModThreeBasisBins.bin ModThreeBasisBins.first
    (fun a => ModThreeBasisBins.first_atom le_rfl a) k c s
  change count16 ModThreeBasisBins.top binS k c s = _ at shift
  rw [shift]
  exact count_small hk hk7 (hs.trans_le (lanes_keep k hk hk7))

/-- Semantics of the level word, from the kernel checks. -/
theorem word_true (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 8)
    (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    ModSixteenShortEngine.word (ModSixteenShortHist.join R 8 0) k c = Wt (ModSixteenShortEngine.lanes k) k c ∧
      ∀ s < ModSixteenShortEngine.lanes k, count16 ModThreeBasisBins.top binS k c s < 2 ^ 17 := by
  set h := ModSixteenShortHist.join R 8 0 with hdef
  let K := ModSixteenShortEngine.lanes k
  have hw : ModSixteenShortEngine.word h k c = Wt K k c := by
    unfold ModSixteenShortEngine.word
    by_cases k1 : k = 1
    · subst k1
      rw [ite_eq_left rfl]
      exact ModSixteenShortHist.base_eq R hR _ c (by unfold ModSixteenShortEngine.lanes; norm_num) hc
    · rw [ite_eq_right k1]
      have h2 : 2 ≤ k := by omega
      have hK1 := ModSixteenShortHist.lanes_le k hk
      have hN : ModSixteenShortEngine.width k = 24 * K + 3 := rfl
      have hP : ∀ c < 8, (ModSixteenShortEngine.base h (K + 1) c : ZMod (2 ^ ModSixteenShortEngine.width k)) =
          EZ (2 ^ ModSixteenShortEngine.width k) 1 c := by
        intro c' hc'
        rw [ModSixteenShortHist.base_eq R hR (K + 1) c' hK1 hc', hN, E_modle _ (K + 1) 1 c' (by omega)]
      have eight := eight_cast (ModSixteenShortEngine.width k) k c h2 hk7 hc
        (ModSixteenShortEngine.base h (K + 1)) hP
      rw [hN, E_mod8] at eight
      have eq := read_exact (M := 24 * K + 3) (T := Wt K k c) eight
        (by rw [← hN]; exact ModSixteenShortFourier.md_lt _ _)
        (eight_word K _ (fun s hs => (lane23 k c s hk hk7 hs).trans (by norm_num)))
      change ModSixteenShortFourier.invN (24 * K + 3) (ModSixteenShortFourier.pw (24 * K + 3)
        (ModSixteenShortFourier.fwdN (24 * K + 3) (ModSixteenShortEngine.base h (K + 1))) k) c / 8 = _
      rw [eq, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨hw, ?_⟩
  have zero : (ModSixteenShortEngine.word h k c &&& ModSixteenShortEngine.high17 k) = 0 := by
    unfold ModSixteenShortEngine.bad at chk
    omega
  have hf : ∀ s < K, count16 ModThreeBasisBins.top binS k c s < 2 ^ 24 := fun s hs =>
    (lane23 k c s hk hk7 hs).trans (by norm_num)
  rw [hw, ModSixteenShortEngine.high17, ModSixteenShortHist.ones_eq, Nat.one_shiftLeft, Nat.one_shiftLeft,
    mul_comm, word_smul, Wt, word_and 24 K (by norm_num) _ _ hf
      (fun _ _ => by simp only [mul_one]; norm_num)] at zero
  intro s hs
  apply small_of_and _ (hf s hs)
  have := word_zero_iff K _ (fun i hi => Nat.and_le_left.trans_lt (hf i hi)) zero s hs
  simpa only [mul_one] using this

end ModSixteenShortLevel

end

noncomputable section
namespace ModSixteenShortStats
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortCount ModSixteenShortChain ModSixteenShortLevel
open ModSixteenShortEngine (mu sigma lanes coef plen)

def jn (m : ℕ) : ℕ := 11955180 + 32 * m

def cnt (k c i : ℕ) : ℕ := count16 ModThreeBasisBins.top ModThreeBasisBins.bin k c i

def off (k : ℕ) : ℕ := k * ModThreeBasisBins.first - sigma k

def ua (k c L : ℕ) : ℕ := if L < sigma k then 0 else count16 ModThreeBasisBins.top binS k c (L - sigma k)

/-- Node statistic `i` of level `k`, class `c`, node `m`. -/
def st (k c i m : ℕ) : ℕ := ∑ l ∈ range (plen k i), coef i l * cnt k c (jn m - l)

theorem facts (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) :
    32 * mu k + off k = 11955180 ∧ sigma k ≤ k * ModThreeBasisBins.first ∧ 1 ≤ sigma k ∧
      1 ≤ mu k ∧ 32 * (mu k + 64283) + 1 = sigma k + lanes k := by
  unfold off ModSixteenShortEngine.mu ModSixteenShortEngine.sigma ModSixteenShortEngine.lanes ModThreeBasisBins.first
  interval_cases k <;> norm_num

theorem binS_count (k c s : ℕ) :
    count16 ModThreeBasisBins.top binS k c s = cnt k c (k * ModThreeBasisBins.first + s) :=
  shift_count ModThreeBasisBins.top ModThreeBasisBins.bin ModThreeBasisBins.first
    (fun a => ModThreeBasisBins.first_atom le_rfl a) k c s

theorem ua_eq (k c L : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) : ua k c L = cnt k c (L + off k) := by
  obtain ⟨_, hs, _, _, _⟩ := facts k hk hk7
  unfold ua
  split_ifs with h
  · rw [cnt, count_zero_below]
    unfold off; omega
  · have e : k * ModThreeBasisBins.first + (L - sigma k) = L + off k := by unfold off; omega
    rw [binS_count, e]

theorem coef_sum (k i : ℕ) (hk7 : k ≤ 7) (hi : i < 5) : ∑ l ∈ range (plen k i), coef i l ≤ 112 := by
  unfold ModSixteenShortEngine.plen ModSixteenShortEngine.coef
  interval_cases i <;> interval_cases k <;> decide

theorem shifted_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 8)
    (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    ModSixteenShortEngine.shifted (ModSixteenShortHist.join R 8 0) k c = word (2 ^ 24) (sigma k + lanes k) (ua k c) := by
  obtain ⟨hw, _⟩ := word_true R hR k c hk hk7 hc chk
  rw [ModSixteenShortEngine.shifted, hw, Wt, word_shl]
  apply word_congr
  intro L _
  unfold ua
  rfl

theorem ua_small (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 8)
    (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    ∀ L < sigma k + lanes k, ua k c L ≤ 2 ^ 17 - 1 := by
  obtain ⟨_, hb⟩ := word_true R hR k c hk hk7 hc chk
  intro L hL
  unfold ua
  split_ifs with h
  · exact Nat.zero_le _
  · have := hb (L - sigma k) (by omega)
    omega

theorem conv_bound (g : ℕ → ℕ) (n k i L : ℕ) (hk7 : k ≤ 7) (hi : i < 5)
    (hg : ∀ x < n, g x ≤ 2 ^ 17 - 1) : conv g (coef i) n (plen k i) L < 2 ^ 24 := by
  rw [conv_eq]
  calc ∑ l ∈ range (plen k i), (if l ≤ L ∧ L - l < n then g (L - l) * coef i l else 0)
      ≤ ∑ l ∈ range (plen k i), coef i l * (2 ^ 17 - 1) := by
        apply Finset.sum_le_sum
        intro l _
        split_ifs with h
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ (hg _ h.2)
        · exact Nat.zero_le _
    _ = (∑ l ∈ range (plen k i), coef i l) * (2 ^ 17 - 1) := by rw [Finset.sum_mul]
    _ ≤ 112 * (2 ^ 17 - 1) := Nat.mul_le_mul_right _ (coef_sum k i hk7 hi)
    _ < 2 ^ 24 := by norm_num

theorem lt_pow (w : ℕ) (hw : 24 < w) : (2 : ℕ) ^ 24 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw

theorem conv_node (k c i m : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hm : m ≤ 64283) :
    conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (32 * (mu k + m)) = st k c i m := by
  obtain ⟨e1, _, _, hmu, e5⟩ := facts k hk hk7
  have hp : plen k i ≤ 32 := by unfold ModSixteenShortEngine.plen; split_ifs <;> omega
  rw [conv_eq, st]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := mem_range.mp hl
  rw [ite_eq_left ⟨by nlinarith, by omega⟩, ua_eq k c _ hk hk7, mul_comm]
  congr 2
  unfold jn; omega

theorem full_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k c i : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 8) (hi : i < 5)
    (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    ModSixteenShortEngine.full (ModSixteenShortHist.join R 8 0) k c i = word (2 ^ 768) (mu k + 64284)
      (fun b => conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (32 * b)) := by
  rw [ModSixteenShortEngine.full, shifted_eq R hR k c hk hk7 hc chk, spoly_eq, dmask_eq]
  exact block_stat _ _ _ _ _ (fun L => conv_bound _ _ k i L hk7 hi (ua_small R hR k c hk hk7 hc chk))

theorem win_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k c i : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 8) (hi : i < 5)
    (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    ModSixteenShortEngine.win (ModSixteenShortHist.join R 8 0) k c i = word (2 ^ 768) 64284 (st k c i) := by
  obtain ⟨e1, _, _, hmu, e5⟩ := facts k hk hk7
  unfold ModSixteenShortEngine.win
  split_ifs with h3
  · rw [full_eq R hR k c i hk hk7 hc hi chk, word_shr 768 _ (mu k) _
      (fun b _ => (conv_bound _ _ k i _ hk7 hi (ua_small R hR k c hk hk7 hc chk)).trans
        (lt_pow 768 (by norm_num))) (by omega), show mu k + 64284 - mu k = 64284 by omega]
    exact word_congr _ _ (fun m hm => conv_node k c i m hk hk7 (by omega))
  · let n' := sigma k + lanes k - 32 * (mu k - 1)
    have sh : ModSixteenShortEngine.shifted (ModSixteenShortHist.join R 8 0) k c >>> (768 * (mu k - 1)) =
        word (2 ^ 24) n' (fun L => ua k c (32 * (mu k - 1) + L)) := by
      rw [shifted_eq R hR k c hk hk7 hc chk, show 768 * (mu k - 1) = 24 * (32 * (mu k - 1)) by ring,
        word_shr 24 _ _ _ (fun L hL => by
          have := ua_small R hR k c hk hk7 hc chk L hL; omega) (by omega)]
    have small' : ∀ x < n', ua k c (32 * (mu k - 1) + x) ≤ 2 ^ 17 - 1 := fun x hx =>
      ua_small R hR k c hk hk7 hc chk _ (by omega)
    have s1 := word_shr 768 64285 1 (fun b => conv (fun L => ua k c (32 * (mu k - 1) + L)) (coef i) n'
      (plen k i) (32 * b)) (fun b _ => (conv_bound _ _ k i _ hk7 hi small').trans
        (lt_pow 768 (by norm_num))) (by norm_num)
    rw [mul_one] at s1
    rw [sh, spoly_eq, dmask_eq, block_stat _ _ _ _ _ (fun L => conv_bound _ _ k i L hk7 hi small'), s1]
    apply word_congr
    intro m hm
    rw [← conv_node k c i m hk hk7 (by omega), conv_eq, conv_eq]
    have hp : plen k i ≤ 32 := by unfold ModSixteenShortEngine.plen; rw [ite_eq_right h3]; omega
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := mem_range.mp hl
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by nlinarith, by omega⟩]
    congr 2
    omega

theorem blockN (f : ℕ → ℕ) (J d : ℕ) :
    ∑ i ∈ range (J + d + 1), f i = ∑ i ∈ range (J + 1), f i + ∑ l ∈ range d, f (J + d - l) := by
  rw [show J + d + 1 = (J + 1) + d by ring, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  congr 1
  omega

theorem block_sum (g : ℕ → ℕ) (B : ℕ) (hB : 1 ≤ B) :
    ∑ b ∈ range B, ∑ l ∈ range 32, (if l ≤ 32 * b then g (32 * b - l) else 0) =
      ∑ L ∈ range (32 * (B - 1) + 1), g L := by
  induction B, hB using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_one, Nat.mul_zero, Nat.sub_self, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro l _ hl; rw [ite_eq_right (by omega)]
    · simp
  | succ B hB ih =>
    have e : ∑ l ∈ range 32, (if l ≤ 32 * B then g (32 * B - l) else 0) =
        ∑ l ∈ range 32, g (32 * (B - 1) + 32 - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have := mem_range.mp hl
      rw [ite_eq_left (by omega), show 32 * B - l = 32 * (B - 1) + 32 - l by omega]
    rw [Finset.sum_range_succ, ih, show 32 * (B + 1 - 1) + 1 = 32 * (B - 1) + 32 + 1 by omega,
      blockN, e]

theorem shift_sum (f : ℕ → ℕ) (X o : ℕ) (hz : ∀ i < o, f i = 0) :
    ∑ i ∈ range (X + 1 + o), f i = ∑ L ∈ range (X + 1), f (L + o) := by
  rw [add_comm (X + 1) o, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => hz i (mem_range.mp hi)),
    zero_add]
  exact Finset.sum_congr rfl (fun L _ => by rw [add_comm])

def seedC (k c : ℕ) : ℕ := ∑ i ∈ range (jn 0 - 31), cnt k c i
def seedW (k c : ℕ) : ℕ := ∑ i ∈ range (jn 0 - 31), i * cnt k c i

theorem cnt_low (k c i : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hi : i < off k) : cnt k c i = 0 := by
  obtain ⟨_, hs, _, _, _⟩ := facts k hk hk7
  unfold cnt
  apply count_zero_below
  unfold off at hi; omega

theorem big (w : ℕ) (hw : 100 < w) (x : ℕ) (hx : x < 2 ^ 100) : x < 2 ^ w - 1 := by
  have : (2 : ℕ) ^ 100 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw
  omega

theorem total_le (f : ℕ → ℕ) (n B : ℕ) (h : ∀ i < n, f i ≤ B) :
    ModThreeLogPackedPrefix.total f n ≤ n * B := by
  unfold ModThreeLogPackedPrefix.total
  calc ∑ i ∈ range n, f i ≤ ∑ _i ∈ range n, B := Finset.sum_le_sum (fun i hi => h i (mem_range.mp hi))
    _ = n * B := by simp

theorem moment_le (f : ℕ → ℕ) (n B : ℕ) (h : ∀ i < n, f i ≤ B) :
    ModThreeLogWordMoments.moment f n ≤ n * (n * B) := by
  unfold ModThreeLogWordMoments.moment
  calc ∑ i ∈ range n, i * f i ≤ ∑ _i ∈ range n, n * B := Finset.sum_le_sum (fun i hi =>
        Nat.mul_le_mul (mem_range.mp hi).le (h i (mem_range.mp hi)))
    _ = n * (n * B) := by simp

/-- Block statistic below the first node. -/
def blk (k c : ℕ) (φ : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ l ∈ range 32, if l ≤ 32 * b then ua k c (32 * b - l) * φ l else 0

theorem blk0 (k c b : ℕ) :
    blk k c (coef 0) b = ∑ l ∈ range 32, if l ≤ 32 * b then ua k c (32 * b - l) else 0 := by
  unfold blk
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp [ModSixteenShortEngine.coef]

theorem conv_low (k c i b : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hi : i < 3) (hb : b < mu k) :
    conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (32 * b) = blk k c (coef i) b := by
  obtain ⟨_, _, _, _, e5⟩ := facts k hk hk7
  rw [conv_eq, show plen k i = 32 by unfold ModSixteenShortEngine.plen; rw [ite_eq_left hi], blk]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l ≤ 32 * b
  · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

theorem recover_shift (w n : ℕ) (f : ℕ → ℕ) (c : ModThreeLogPackedPrefix.total f n < 2 ^ w - 1)
    (m : ModThreeLogWordMoments.moment f n < 2 ^ w - 1) :
    word (2 ^ w) n f % ((1 <<< w) - 1) = ModThreeLogPackedPrefix.total f n ∧
      word (2 ^ w) n f / ((1 <<< w) - 1) % ((1 <<< w) - 1) = ModThreeLogWordMoments.moment f n := by
  rw [Nat.one_shiftLeft]
  exact ModThreeLogWordMoments.recover (2 ^ w) n f c m

theorem low_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k c : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 8)
    (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    (ModSixteenShortEngine.low (ModSixteenShortHist.join R 8 0) k c).l0 = seedC k c ∧
      32 * (ModSixteenShortEngine.low (ModSixteenShortHist.join R 8 0) k c).lw +
        off k * (ModSixteenShortEngine.low (ModSixteenShortHist.join R 8 0) k c).l0 =
      seedW k c + (8 * (ModSixteenShortEngine.low (ModSixteenShortHist.join R 8 0) k c).lh +
        (ModSixteenShortEngine.low (ModSixteenShortHist.join R 8 0) k c).ll) := by
  obtain ⟨e1, hs, hs1, hmu, e5⟩ := facts k hk hk7
  have hmu' : mu k ≤ 314439 := by
    unfold ModSixteenShortEngine.mu; split_ifs <;> omega
  let f := fun i b => conv (ua k c) (coef i) (sigma k + lanes k) (plen k i) (32 * b)
  have fb : ∀ i < 5, ∀ b, f i b ≤ 2 ^ 24 := fun i hi b =>
    (conv_bound _ _ k i _ hk7 hi (ua_small R hR k c hk hk7 hc chk)).le
  have cut : ∀ i < 5, ModSixteenShortEngine.full (ModSixteenShortHist.join R 8 0) k c i &&& ((1 <<< (768 * mu k)) - 1) =
      word (2 ^ 768) (mu k) (f i) := by
    intro i hi
    rw [full_eq R hR k c i hk hk7 hc hi chk, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
      word_mod 768 _ _ _ (fun b _ => (conv_bound _ _ k i _ hk7 hi
        (ua_small R hR k c hk hk7 hc chk)).trans (lt_pow 768 (by norm_num))) (by omega)]
  have tb : ∀ i < 5, ModThreeLogPackedPrefix.total (f i) (mu k) < 2 ^ 768 - 1 := fun i hi =>
    big 768 (by norm_num) _ ((total_le _ _ _ (fun b _ => fb i hi b)).trans_lt
      ((Nat.mul_le_mul_right _ hmu').trans_lt (by norm_num)))
  have mb : ModThreeLogWordMoments.moment (f 0) (mu k) < 2 ^ 768 - 1 :=
    big 768 (by norm_num) _ ((moment_le _ _ _ (fun b _ => fb 0 (by norm_num) b)).trans_lt
      ((Nat.mul_le_mul hmu' (Nat.mul_le_mul_right _ hmu')).trans_lt (by norm_num)))
  have mbi : ∀ i < 5, ModThreeLogWordMoments.moment (f i) (mu k) < 2 ^ 768 - 1 := fun i hi =>
    big 768 (by norm_num) _ ((moment_le _ _ _ (fun b _ => fb i hi b)).trans_lt
      ((Nat.mul_le_mul hmu' (Nat.mul_le_mul_right _ hmu')).trans_lt (by norm_num)))
  have r0 := recover_shift 768 (mu k) (f 0) (tb 0 (by norm_num)) (mbi 0 (by norm_num))
  have r1 := recover_shift 768 (mu k) (f 1) (tb 1 (by norm_num)) (mbi 1 (by norm_num))
  have r2 := recover_shift 768 (mu k) (f 2) (tb 2 (by norm_num)) (mbi 2 (by norm_num))
  have fl : ∀ i < 3, ∀ b ∈ range (mu k), f i b = blk k c (coef i) b := fun i hi b hb =>
    conv_low k c i b hk hk7 hi (mem_range.mp hb)
  let X := 32 * (mu k - 1)
  have hX : X + 1 + off k = jn 0 - 31 := by unfold jn; omega
  have E0 : ModThreeLogPackedPrefix.total (f 0) (mu k) = seedC k c := by
    unfold ModThreeLogPackedPrefix.total seedC
    rw [Finset.sum_congr rfl (fl 0 (by norm_num)), ← hX,
      shift_sum _ _ _ (fun i hi => cnt_low k c i hk hk7 hi),
      Finset.sum_congr rfl (fun b _ => blk0 k c b), block_sum (ua k c) (mu k) hmu]
    exact Finset.sum_congr rfl (fun L _ => ua_eq k c L hk hk7)
  have E1 : 32 * ModThreeLogWordMoments.moment (f 0) (mu k) =
      ∑ L ∈ range (X + 1), L * ua k c L +
        (8 * ModThreeLogPackedPrefix.total (f 1) (mu k) + ModThreeLogPackedPrefix.total (f 2) (mu k)) := by
    unfold ModThreeLogWordMoments.moment ModThreeLogPackedPrefix.total
    rw [Finset.sum_congr rfl (fun b hb => by rw [fl 0 (by norm_num) b hb]),
      Finset.sum_congr rfl (fl 1 (by norm_num)), Finset.sum_congr rfl (fl 2 (by norm_num)),
      ← block_sum (fun L => L * ua k c L) (mu k) hmu, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [blk, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have := mem_range.mp hl
    split_ifs with h
    · simp only [ModSixteenShortEngine.coef, ite_true, mul_one, show (1 : ℕ) ≠ 0 by norm_num,
        show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
      have e : (32 * b - l) + 8 * (l / 8) + l % 8 = 32 * b := by omega
      calc 32 * (b * ua k c (32 * b - l)) = ((32 * b - l) + 8 * (l / 8) + l % 8) * ua k c (32 * b - l) := by
            rw [e]; ring
        _ = _ := by ring
    · simp
  have W0 : seedW k c = ∑ L ∈ range (X + 1), L * ua k c L + off k * ∑ L ∈ range (X + 1), ua k c L := by
    unfold seedW
    rw [← hX, shift_sum (fun i => i * cnt k c i) _ _ (fun i hi => by
      rw [cnt_low k c i hk hk7 hi, mul_zero]), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    rw [ua_eq k c L hk hk7]
    ring
  have S0 : ∑ L ∈ range (X + 1), ua k c L = seedC k c := by
    rw [← E0]
    unfold ModThreeLogPackedPrefix.total
    rw [Finset.sum_congr rfl (fl 0 (by norm_num)), Finset.sum_congr rfl (fun b _ => blk0 k c b),
      block_sum (ua k c) (mu k) hmu]
  unfold ModSixteenShortEngine.low
  dsimp only
  rw [cut 0 (by norm_num), cut 1 (by norm_num), cut 2 (by norm_num), r0.1, r0.2, r1.1, r2.1]
  refine ⟨E0, ?_⟩
  rw [E1, W0, E0, ← S0]
  ring

end ModSixteenShortStats



end

noncomputable section
namespace ModSixteenShortTile

/-- Words of one tile: 1024 digits of 512 bits. -/
def unitT : ℕ := ModSixteenShortCompact.rep 512 1024 1
def m24 : ℕ := ModSixteenShortCompact.rep 512 1024 ((1 <<< 24) - 1)

def chunk (P t : ℕ) : ℕ := (P >>> (512 * (1024 * t))) &&& ((1 <<< (512 * 1024)) - 1)

def ext (x s : ℕ) : ℕ := (x >>> s) &&& m24

def sel (d : ℕ) : ℕ :=
  ModSixteenShortCompact.rep (1024 * (1 <<< d)) (512 / (1 <<< d))
    (((1 <<< (512 * (1 <<< d))) - 1) <<< (512 * (1 <<< d)))

def istep (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => istep x d + ((x &&& sel d) <<< d)

def idx (x : ℕ) : ℕ := istep x 10

def pre (x : ℕ) : ℕ := ((x % ((1 <<< 512) - 1)) * (1 <<< (512 * 1024)) - x) / ((1 <<< 512) - 1)

def tot (x : ℕ) : ℕ := x % ((1 <<< 512) - 1)

structure LevelOut where
  lo : ℕ
  hi : ℕ
  sc : ℕ
  sw : ℕ

def levelTile (P c t k sC sW : ℕ) : LevelOut :=
  let ch := chunk P t
  let U := ext ch (24 * (5 * c))
  let V := 8 * ext ch (24 * (5 * c + 1)) + ext ch (24 * (5 * c + 2))
  let T0 := ext ch (24 * (5 * c + 3))
  let T1 := ext ch (24 * (5 * c + 4))
  let j0 := 11955180 + 32768 * t
  let Wd := j0 * U + 32 * idx U - V
  let C := pre U + sC * unitT
  let W := pre Wd + sW * unitT
  let jT := j0 * T0 + 32 * idx T0
  ⟨4096 * (W + T1 - jT) - k * (C - T0), 4096 * (W + k * C), sC + tot U, sW + tot Wd⟩

structure TileOut where
  lo : ℕ
  hi : ℕ
  seeds : List ℕ

def tile (P : ℕ → ℕ) (c t : ℕ) (s : List ℕ) : TileOut :=
  let L1 := levelTile (P 1) c t 1 (s.getD 0 0) (s.getD 1 0)
  let L2 := levelTile (P 2) c t 2 (s.getD 2 0) (s.getD 3 0)
  let L3 := levelTile (P 3) c t 3 (s.getD 4 0) (s.getD 5 0)
  let L4 := levelTile (P 4) c t 4 (s.getD 6 0) (s.getD 7 0)
  let L5 := levelTile (P 5) c t 5 (s.getD 8 0) (s.getD 9 0)
  let L6 := levelTile (P 6) c t 6 (s.getD 10 0) (s.getD 11 0)
  let L7 := levelTile (P 7) c t 7 (s.getD 12 0) (s.getD 13 0)
  let B := (1 <<< 94) * unitT + (420 * L1.lo + 140 * L3.lo + 84 * L5.lo + 60 * L7.lo)
  let N := 210 * L2.hi + 105 * L4.hi + 70 * L6.hi
  let B' := (1 <<< 94) * unitT + (420 * L1.hi + 140 * L3.hi + 84 * L5.hi + 60 * L7.hi)
  let N' := 210 * L2.lo + 105 * L4.lo + 70 * L6.lo
  ⟨ModSixteenShortCompact.compactN 512 96 1024 10 (B - N), ModSixteenShortCompact.compactN 512 96 1024 10 (B' - N'),
    [L1.sc, L1.sw, L2.sc, L2.sw, L3.sc, L3.sw, L4.sc, L4.sw, L5.sc, L5.sw, L6.sc, L6.sw, L7.sc, L7.sw]⟩

/-- Chain of `n` tiles starting at tile `t`. -/
def chain (P : ℕ → ℕ) (c : ℕ) : ℕ → List ℕ → ℕ → List TileOut
  | _, _, 0 => []
  | t, s, n + 1 => let o := tile P c t s; o :: chain P c (t + 1) o.seeds n

end ModSixteenShortTile
end

noncomputable section
namespace ModSixteenShortTileWords
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortTile

abbrev Wd (f : ℕ → ℕ) : ℕ := word (2 ^ 512) 1024 f

theorem one_shl (n : ℕ) : 1 <<< n = 2 ^ n := Nat.one_shiftLeft n

theorem and_pow (x n : ℕ) : x &&& (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n

theorem shift_mask (w n s q : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (hsq : s + q ≤ w)
    (hw : 0 < w) :
    (word (2 ^ w) n f >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ q - 1) =
      word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ q) := by
  have mq : ∀ i < n, (2 ^ q - 1 : ℕ) < 2 ^ w := fun _ _ =>
    (Nat.sub_lt (Nat.two_pow_pos q) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rv : ∀ i < n, (f i >>> s) % 2 ^ q < 2 ^ w := fun i _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos q)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  apply Nat.eq_of_testBit_eq
  intro p
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < w ∧ p = w * i + j :=
    ⟨p / w, p % w, Nat.mod_lt _ hw, by rw [Nat.div_add_mod]⟩
  by_cases hi : i < n
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, ModSixteenShortHist.bit_word mq hi hj,
      ModSixteenShortHist.bit_word rv hi hj, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    by_cases hjq : j < q
    · rw [show s + (w * i + j) = w * i + (s + j) by ring, ModSixteenShortHist.bit_word hf hi (by omega)]
      simp [hjq]
    · simp [hjq]
  · have big : 2 ^ (w * n) ≤ 2 ^ (w * i + j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((word_lt w n _ mq).trans_le big), Bool.and_false,
      Nat.testBit_lt_two_pow ((word_lt w n _ rv).trans_le big)]

theorem rep_word (G v : ℕ) : ModSixteenShortCompact.rep 512 G v = word (2 ^ 512) G (fun _ => v) :=
  ModSixteenShortCompact.rep_eq 512 G v (by norm_num)

theorem unit_eq : unitT = Wd (fun _ => 1) := rep_word 1024 1

theorem m24_eq : m24 = Wd (fun _ => 2 ^ 24 - 1) := by
  rw [m24, rep_word, one_shl]

theorem const_eq (v : ℕ) : v * unitT = Wd (fun _ => v) := by
  rw [unit_eq, word_smul]; simp only [mul_one]

theorem ext_eq (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 512) (s : ℕ) (hs : s + 24 ≤ 512) :
    ModSixteenShortTile.ext (Wd f) s = Wd (fun r => (f r >>> s) % 2 ^ 24) := by
  rw [ModSixteenShortTile.ext, m24_eq]
  exact shift_mask 512 1024 s 24 f hf hs (by norm_num)

theorem chunk_eq (g : ℕ → ℕ) (hg : ∀ m, g m < 2 ^ 512) (t : ℕ) (ht : t < 64) :
    chunk (word (2 ^ 512) 65536 g) t = Wd (fun r => g (1024 * t + r)) := by
  rw [chunk, word_shr 512 65536 (1024 * t) g (fun i _ => hg i) (by omega), one_shl,
    and_pow, word_mod 512 _ 1024 _ (fun i _ => hg _) (by omega)]

theorem sel_eq (d : ℕ) :
    sel d = ModThreeLogIndexWeight.selectMask 512 (2 ^ d) (1024 / (2 * 2 ^ d)) := by
  rw [sel, ModThreeLogIndexWeight.selectMask, ModThreeBitCompact.repeat_eq _ _ _ (by positivity),
    ModSixteenShortCompact.rep_eq _ _ _ (by rw [one_shl]; positivity)]
  simp only [one_shl]
  congr 1
  · ring
  · rw [show (1024 : ℕ) = 2 * 512 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]

theorem istep_eq (x d : ℕ) : istep x d = ModThreeLogIndexWeight.indexStep 512 1024 x d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [istep, ModThreeLogIndexWeight.indexStep, ih, sel_eq, Nat.shiftLeft_eq]

theorem idx_eq (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 512) :
    idx (Wd f) = Wd (fun r => r * f r) := by
  rw [idx, istep_eq]
  exact ModThreeLogIndexWeight.index_word 512 10 (by norm_num) f hf

theorem pre_eq (f : ℕ → ℕ) (hf : ModThreeLogPackedPrefix.total f 1024 < 2 ^ 512 - 1) :
    pre (Wd f) = Wd (fun r => ModThreeLogPackedPrefix.total f (r + 1)) := by
  have h := ModThreeLogWordMoments.sampled_prefix (2 ^ 512) 1024 f hf
  rw [← pow_mul] at h
  rw [pre, one_shl, one_shl]
  exact h

theorem tot_eq (f : ℕ → ℕ) (hf : ModThreeLogPackedPrefix.total f 1024 < 2 ^ 512 - 1)
    (hm : ModThreeLogWordMoments.moment f 1024 < 2 ^ 512 - 1) :
    tot (Wd f) = ModThreeLogPackedPrefix.total f 1024 := by
  rw [tot, one_shl]
  exact (ModThreeLogWordMoments.recover (2 ^ 512) 1024 f hf hm).1

theorem compact_eq (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 96) :
    ModSixteenShortCompact.compactN 512 96 1024 10 (Wd f) = word (2 ^ 96) 1024 f :=
  ModSixteenShortCompact.compress 512 96 9 (by norm_num) (by norm_num) f hf

end ModSixteenShortTileWords
end

noncomputable section
namespace ModSixteenShortTileLevel
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortTile ModSixteenShortTileWords

def jn (m : ℕ) : ℕ := 11955180 + 32 * m

section seq
variable (a : ℕ → ℕ)

def Ua (m : ℕ) : ℕ := ∑ l ∈ range 32, a (jn m - l)
def Va (m : ℕ) : ℕ := ∑ l ∈ range 32, l * a (jn m - l)
def Vh (m : ℕ) : ℕ := ∑ l ∈ range 32, l / 8 * a (jn m - l)
def Vl (m : ℕ) : ℕ := ∑ l ∈ range 32, l % 8 * a (jn m - l)
def Da (m : ℕ) : ℕ := ∑ l ∈ range 32, (jn m - l) * a (jn m - l)
def T0a (k m : ℕ) : ℕ := ∑ l ∈ range k, a (jn m - l)
def T1a (k m : ℕ) : ℕ := ∑ l ∈ range k, l * a (jn m - l)
def Ca (m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1), a i
def Wa (m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1), i * a i
def Cm (k m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1 - k), a i
def Wm (k m : ℕ) : ℕ := ∑ i ∈ range (jn m + 1 - k), i * a i
def S0 (t : ℕ) : ℕ := ∑ i ∈ range (jn (1024 * t) - 31), a i
def S1 (t : ℕ) : ℕ := ∑ i ∈ range (jn (1024 * t) - 31), i * a i

theorem blockN (f : ℕ → ℕ) (J d : ℕ) :
    ∑ i ∈ range (J + d + 1), f i = ∑ i ∈ range (J + 1), f i + ∑ l ∈ range d, f (J + d - l) := by
  rw [show J + d + 1 = (J + 1) + d by ring, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  congr 1
  omega

theorem V_split (m : ℕ) : Va a m = 8 * Vh a m + Vl a m := by
  unfold Va Vh Vl
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have := Nat.div_add_mod l 8
  calc l * a (jn m - l) = (8 * (l / 8) + l % 8) * a (jn m - l) := by rw [this]
    _ = _ := by ring

theorem D_eq (m : ℕ) : Da a m + Va a m = jn m * Ua a m := by
  unfold Da Va Ua
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have : l ≤ jn m := by have := mem_range.mp hl; unfold jn; omega
  rw [← add_mul, Nat.sub_add_cancel this]

theorem V_le (m : ℕ) : Va a m ≤ jn m * Ua a m := by
  have := D_eq a m; omega

theorem C_start (t : ℕ) : Ca a (1024 * t) = S0 a t + Ua a (1024 * t) := by
  have e := blockN a (jn (1024 * t) - 32) 32
  have e1 : jn (1024 * t) - 32 + 32 + 1 = jn (1024 * t) + 1 := by unfold jn; omega
  have e2 : jn (1024 * t) - 32 + 1 = jn (1024 * t) - 31 := by unfold jn; omega
  rw [e1, e2] at e
  have e3 : ∑ l ∈ range 32, a (jn (1024 * t) - 32 + 32 - l) = Ua a (1024 * t) :=
    Finset.sum_congr rfl (fun l _ => by
      rw [show jn (1024 * t) - 32 + 32 - l = jn (1024 * t) - l by unfold jn; omega])
  rw [e3] at e
  exact e

theorem C_step (m : ℕ) : Ca a (m + 1) = Ca a m + Ua a (m + 1) := by
  unfold Ca Ua
  have e := blockN a (jn m) 32
  rw [show jn m + 32 = jn (m + 1) by unfold jn; ring] at e
  exact e

theorem W_start (t : ℕ) : Wa a (1024 * t) = S1 a t + Da a (1024 * t) := by
  have e := blockN (fun i => i * a i) (jn (1024 * t) - 32) 32
  have e1 : jn (1024 * t) - 32 + 32 + 1 = jn (1024 * t) + 1 := by unfold jn; omega
  have e2 : jn (1024 * t) - 32 + 1 = jn (1024 * t) - 31 := by unfold jn; omega
  rw [e1, e2] at e
  have e3 : ∑ l ∈ range 32, (jn (1024 * t) - 32 + 32 - l) * a (jn (1024 * t) - 32 + 32 - l) =
      Da a (1024 * t) :=
    Finset.sum_congr rfl (fun l _ => by
      rw [show jn (1024 * t) - 32 + 32 - l = jn (1024 * t) - l by unfold jn; omega])
  rw [e3] at e
  exact e

theorem W_step (m : ℕ) : Wa a (m + 1) = Wa a m + Da a (m + 1) := by
  unfold Wa Da
  have e := blockN (fun i => i * a i) (jn m) 32
  rw [show jn m + 32 = jn (m + 1) by unfold jn; ring] at e
  exact e

theorem C_tile (t r : ℕ) :
    Ca a (1024 * t + r) = S0 a t + ∑ r' ∈ range (r + 1), Ua a (1024 * t + r') := by
  induction r with
  | zero => simp [C_start]
  | succ r ih =>
    rw [← add_assoc, C_step, ih, add_assoc,
      Finset.sum_range_succ (fun r' => Ua a (1024 * t + r')) (r + 1), add_assoc]

theorem W_tile (t r : ℕ) :
    Wa a (1024 * t + r) = S1 a t + ∑ r' ∈ range (r + 1), Da a (1024 * t + r') := by
  induction r with
  | zero => simp [W_start]
  | succ r ih =>
    rw [← add_assoc, W_step, ih, add_assoc,
      Finset.sum_range_succ (fun r' => Da a (1024 * t + r')) (r + 1), add_assoc]

theorem S0_next (t : ℕ) : S0 a (t + 1) = S0 a t + ∑ r ∈ range 1024, Ua a (1024 * t + r) := by
  have h := C_tile a t 1023
  have e : jn (1024 * (t + 1)) - 31 = jn (1024 * t + 1023) + 1 := by unfold jn; omega
  show ∑ i ∈ range (jn (1024 * (t + 1)) - 31), a i = _
  rw [e]
  exact h

theorem S1_next (t : ℕ) : S1 a (t + 1) = S1 a t + ∑ r ∈ range 1024, Da a (1024 * t + r) := by
  have h := W_tile a t 1023
  have e : jn (1024 * (t + 1)) - 31 = jn (1024 * t + 1023) + 1 := by unfold jn; omega
  show ∑ i ∈ range (jn (1024 * (t + 1)) - 31), i * a i = _
  rw [e]
  exact h

theorem C_tail (k m : ℕ) (hk : k ≤ 32) : Ca a m = Cm a k m + T0a a k m := by
  unfold Ca Cm T0a
  have e := blockN a (jn m - k) k
  rw [show jn m - k + k + 1 = jn m + 1 by unfold jn; omega,
    show jn m - k + 1 = jn m + 1 - k by unfold jn; omega] at e
  rw [e]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  unfold jn; omega

theorem W_tail (k m : ℕ) (hk : k ≤ 32) : Wa a m + T1a a k m = Wm a k m + jn m * T0a a k m := by
  unfold Wa Wm T0a T1a
  have e := blockN (fun i => i * a i) (jn m - k) k
  rw [show jn m - k + k + 1 = jn m + 1 by unfold jn; omega,
    show jn m - k + 1 = jn m + 1 - k by unfold jn; omega] at e
  rw [e, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have : l < k := mem_range.mp hl
  rw [show jn m - k + k - l = jn m - l by unfold jn; omega, ← add_mul,
    Nat.sub_add_cancel (show l ≤ jn m by unfold jn; omega)]

theorem low_le (k m : ℕ) (hk : k ≤ 4096) (h0 : a 0 = 0) : k * Cm a k m ≤ 4096 * Wm a k m := by
  unfold Cm Wm
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [h0]
  · calc k * a i ≤ (4096 * i) * a i := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4096 * (i * a i) := by ring

theorem T0_le (k m : ℕ) (hk : k ≤ 32) : T0a a k m ≤ Ua a m := by
  unfold T0a Ua
  exact Finset.sum_le_sum_of_subset (range_subset_range.mpr hk)

end seq

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : ModThreeLogPackedPrefix.total f n = ∑ i ∈ range n, f i := rfl

theorem total_lt (f : ℕ → ℕ) (B : ℕ) (hf : ∀ i < 1024, f i < B) (hB : 1024 * B < 2 ^ 512 - 1) :
    ModThreeLogPackedPrefix.total f 1024 < 2 ^ 512 - 1 := by
  rw [total_eq]
  calc ∑ i ∈ range 1024, f i ≤ ∑ _i ∈ range 1024, B := Finset.sum_le_sum (fun i hi => (hf i (mem_range.mp hi)).le)
    _ = 1024 * B := by simp
    _ < _ := hB

theorem moment_lt (f : ℕ → ℕ) (B : ℕ) (hf : ∀ i < 1024, f i < B) (hB : 1024 * (1024 * B) < 2 ^ 512 - 1) :
    ModThreeLogWordMoments.moment f 1024 < 2 ^ 512 - 1 := by
  unfold ModThreeLogWordMoments.moment
  calc ∑ i ∈ range 1024, i * f i ≤ ∑ _i ∈ range 1024, 1024 * B := Finset.sum_le_sum (fun i hi =>
        Nat.mul_le_mul (mem_range.mp hi).le (hf i (mem_range.mp hi)).le)
    _ = 1024 * (1024 * B) := by simp
    _ < _ := hB

theorem lt512 (w : ℕ) (hw : 100 < w) (x : ℕ) (hx : x < 2 ^ 100) : x < 2 ^ w - 1 := by
  have : (2 : ℕ) ^ 100 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw
  omega

theorem pow_le (x y : ℕ) (h : x ≤ y) : (2 : ℕ) ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) h

theorem jn_tile (t r : ℕ) : jn (1024 * t + r) = (11955180 + 32768 * t) + 32 * r := by unfold jn; ring

theorem jn_lt (t r : ℕ) (ht : t < 64) (hr : r < 1024) : jn (1024 * t + r) < 2 ^ 24 := by
  unfold jn; omega

theorem level_sound (a : ℕ → ℕ) (h0 : a 0 = 0) (k c t : ℕ) (hk7 : k ≤ 7) (ht : t < 64)
    (hc : c < 4) (g : ℕ → ℕ) (hg : ∀ m, g m < 2 ^ 512)
    (hU : ∀ m, (g m >>> (24 * (5 * c))) % 2 ^ 24 = Ua a m)
    (hVh : ∀ m, (g m >>> (24 * (5 * c + 1))) % 2 ^ 24 = Vh a m)
    (hVl : ∀ m, (g m >>> (24 * (5 * c + 2))) % 2 ^ 24 = Vl a m)
    (hT0 : ∀ m, (g m >>> (24 * (5 * c + 3))) % 2 ^ 24 = T0a a k m)
    (hT1 : ∀ m, (g m >>> (24 * (5 * c + 4))) % 2 ^ 24 = T1a a k m)
    (sC sW : ℕ) (hsC : sC = S0 a t) (hsW : sW = S1 a t) :
    (levelTile (word (2 ^ 512) 65536 g) c t k sC sW).lo =
        Wd (fun r => 4096 * Wm a k (1024 * t + r) - k * Cm a k (1024 * t + r)) ∧
      (levelTile (word (2 ^ 512) 65536 g) c t k sC sW).hi =
        Wd (fun r => 4096 * (Wa a (1024 * t + r) + k * Ca a (1024 * t + r))) ∧
      (levelTile (word (2 ^ 512) 65536 g) c t k sC sW).sc = S0 a (t + 1) ∧
      (levelTile (word (2 ^ 512) 65536 g) c t k sC sW).sw = S1 a (t + 1) := by
  have hch := chunk_eq g hg t ht
  have g512 : ∀ i < 1024, g (1024 * t + i) < 2 ^ 512 := fun i _ => hg _
  have ex : ∀ (i : ℕ) (f : ℕ → ℕ), i < 5 → (∀ m, (g m >>> (24 * (5 * c + i))) % 2 ^ 24 = f m) →
      ModSixteenShortTile.ext (chunk (word (2 ^ 512) 65536 g) t) (24 * (5 * c + i)) =
        Wd (fun r => f (1024 * t + r)) := by
    intro i f hi hf
    rw [hch, ext_eq _ g512 _ (by omega)]
    exact word_congr _ _ (fun r _ => hf _)
  have eU : ModSixteenShortTile.ext (chunk (word (2 ^ 512) 65536 g) t) (24 * (5 * c)) =
      Wd (fun r => Ua a (1024 * t + r)) := by
    have h := ex 0 (Ua a) (by norm_num) (fun m => by rw [Nat.add_zero]; exact hU m)
    rwa [Nat.add_zero] at h
  have eVh := ex 1 (Vh a) (by norm_num) hVh
  have eVl := ex 2 (Vl a) (by norm_num) hVl
  have eT0 := ex 3 (T0a a k) (by norm_num) hT0
  have eT1 := ex 4 (T1a a k) (by norm_num) hT1
  have bU : ∀ m, Ua a m < 2 ^ 24 := fun m => (hU m) ▸ Nat.mod_lt _ (by norm_num)
  have bT : ∀ m, T0a a k m < 2 ^ 24 := fun m => (hT0 m) ▸ Nat.mod_lt _ (by norm_num)
  have big : (2 : ℕ) ^ 24 ≤ 2 ^ 512 := pow_le 24 512 (by norm_num)
  have eV : 8 * ModSixteenShortTile.ext (chunk (word (2 ^ 512) 65536 g) t) (24 * (5 * c + 1)) +
      ModSixteenShortTile.ext (chunk (word (2 ^ 512) 65536 g) t) (24 * (5 * c + 2)) =
      Wd (fun r => Va a (1024 * t + r)) := by
    rw [eVh, eVl, word_smul, word_add]
    exact word_congr _ _ (fun r _ => (V_split a _).symm)
  have eUi := idx_eq (fun r => Ua a (1024 * t + r)) (fun i _ => (bU _).trans_le big)
  have eTi := idx_eq (fun r => T0a a k (1024 * t + r)) (fun i _ => (bT _).trans_le big)
  have eD : (11955180 + 32768 * t) * Wd (fun r => Ua a (1024 * t + r)) +
      32 * Wd (fun r => r * Ua a (1024 * t + r)) - Wd (fun r => Va a (1024 * t + r)) =
      Wd (fun r => Da a (1024 * t + r)) := by
    rw [word_smul, word_smul, word_add, word_sub]
    · apply word_congr
      intro r _
      have := D_eq a (1024 * t + r)
      rw [jn_tile] at this
      have e : (11955180 + 32768 * t + 32 * r) * Ua a (1024 * t + r) =
          (11955180 + 32768 * t) * Ua a (1024 * t + r) + 32 * (r * Ua a (1024 * t + r)) := by ring
      omega
    · intro r _
      have := V_le a (1024 * t + r)
      rw [jn_tile] at this
      have e : (11955180 + 32768 * t + 32 * r) * Ua a (1024 * t + r) =
          (11955180 + 32768 * t) * Ua a (1024 * t + r) + 32 * (r * Ua a (1024 * t + r)) := by ring
      omega
  have bD : ∀ r < 1024, Da a (1024 * t + r) < 2 ^ 48 := by
    intro r hr
    have h1 := D_eq a (1024 * t + r)
    have h2 := bU (1024 * t + r)
    have h3 := jn_lt t r ht hr
    have h4 : jn (1024 * t + r) * Ua a (1024 * t + r) < 2 ^ 24 * 2 ^ 24 :=
      Nat.mul_lt_mul'' h3 h2
    have h5 : (2 : ℕ) ^ 24 * 2 ^ 24 = 2 ^ 48 := by norm_num
    omega
  have eC : pre (Wd (fun r => Ua a (1024 * t + r))) + sC * unitT = Wd (fun r => Ca a (1024 * t + r)) := by
    rw [pre_eq _ (total_lt _ (2 ^ 24) (fun i _ => bU _) (lt512 512 (by norm_num) _ (by norm_num))), const_eq, word_add]
    apply word_congr
    intro r _
    rw [C_tile, hsC, total_eq, add_comm]
  have eW : pre (Wd (fun r => Da a (1024 * t + r))) + sW * unitT = Wd (fun r => Wa a (1024 * t + r)) := by
    rw [pre_eq _ (total_lt _ (2 ^ 48) bD (lt512 512 (by norm_num) _ (by norm_num))), const_eq, word_add]
    apply word_congr
    intro r _
    rw [W_tile, hsW, total_eq, add_comm]
  have ejT : (11955180 + 32768 * t) * Wd (fun r => T0a a k (1024 * t + r)) +
      32 * Wd (fun r => r * T0a a k (1024 * t + r)) =
      Wd (fun r => jn (1024 * t + r) * T0a a k (1024 * t + r)) := by
    rw [word_smul, word_smul, word_add]
    apply word_congr
    intro r _
    rw [jn_tile]
    ring
  have eWm : Wd (fun r => Wa a (1024 * t + r)) + Wd (fun r => T1a a k (1024 * t + r)) -
      Wd (fun r => jn (1024 * t + r) * T0a a k (1024 * t + r)) = Wd (fun r => Wm a k (1024 * t + r)) := by
    rw [word_add, word_sub]
    · apply word_congr
      intro r _
      have := W_tail a k (1024 * t + r) (by omega)
      omega
    · intro r _
      have := W_tail a k (1024 * t + r) (by omega)
      omega
  have eCm : Wd (fun r => Ca a (1024 * t + r)) - Wd (fun r => T0a a k (1024 * t + r)) =
      Wd (fun r => Cm a k (1024 * t + r)) := by
    rw [word_sub]
    · apply word_congr
      intro r _
      have := C_tail a k (1024 * t + r) (by omega)
      omega
    · intro r _
      have := C_tail a k (1024 * t + r) (by omega)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold levelTile
    dsimp only
    rw [eU, eV, eT0, eT1, eUi, eTi, eD, eC, eW, ejT, eWm, eCm, word_smul, word_smul, word_sub]
    intro r _
    exact low_le a k _ (by omega) h0
  · unfold levelTile
    dsimp only
    rw [eU, eV, eUi, eD, eC, eW, word_smul, word_add, word_smul]
  · unfold levelTile
    dsimp only
    rw [eU, tot_eq _ (total_lt _ (2 ^ 24) (fun i _ => bU _) (lt512 512 (by norm_num) _ (by norm_num)))
      (moment_lt _ (2 ^ 24) (fun i _ => bU _) (lt512 512 (by norm_num) _ (by norm_num))), S0_next, hsC, total_eq]
  · unfold levelTile
    dsimp only
    rw [eU, eV, eUi, eD, tot_eq _ (total_lt _ (2 ^ 48) bD (lt512 512 (by norm_num) _ (by norm_num)))
      (moment_lt _ (2 ^ 48) bD (lt512 512 (by norm_num) _ (by norm_num))), S1_next, hsW, total_eq]

end ModSixteenShortTileLevel

end

noncomputable section
namespace ModSixteenShortTileSound
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortTile ModSixteenShortTileWords ModSixteenShortTileLevel

section bounds
variable (a : ℕ → ℕ) (ha : ∀ i, a i < 2 ^ 17)
include ha

theorem C_le (m : ℕ) : Ca a m ≤ (jn m + 1) * 2 ^ 17 := by
  unfold Ca
  calc ∑ i ∈ range (jn m + 1), a i ≤ ∑ _i ∈ range (jn m + 1), 2 ^ 17 :=
        Finset.sum_le_sum (fun i _ => (ha i).le)
    _ = (jn m + 1) * 2 ^ 17 := by simp

omit ha in
theorem W_le (m : ℕ) : Wa a m ≤ jn m * Ca a m := by
  unfold Wa Ca
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (mem_range.mp hi))

omit ha in
theorem Wm_le (k m : ℕ) : Wm a k m ≤ Wa a m := by
  unfold Wm Wa
  exact Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))

theorem HI_lt (k m : ℕ) (hk : k ≤ 7) (hm : jn m < 2 ^ 24) :
    4096 * (Wa a m + k * Ca a m) < 2 ^ 78 := by
  have h1 := C_le a ha m
  have h2 := W_le a m
  have h3 : Ca a m ≤ 2 ^ 41 := by
    calc Ca a m ≤ (jn m + 1) * 2 ^ 17 := h1
      _ ≤ 2 ^ 24 * 2 ^ 17 := Nat.mul_le_mul_right _ hm
      _ = 2 ^ 41 := by norm_num
  have h4 : Wa a m ≤ 2 ^ 65 := by
    calc Wa a m ≤ jn m * Ca a m := h2
      _ ≤ 2 ^ 24 * 2 ^ 41 := Nat.mul_le_mul hm.le h3
      _ = 2 ^ 65 := by norm_num
  have h5 : k * Ca a m ≤ 7 * 2 ^ 41 := Nat.mul_le_mul hk h3
  have : Wa a m + k * Ca a m < 2 ^ 66 := by
    have : (2 : ℕ) ^ 65 + 7 * 2 ^ 41 < 2 ^ 66 := by norm_num
    omega
  calc 4096 * (Wa a m + k * Ca a m) < 4096 * 2 ^ 66 := by omega
    _ = 2 ^ 78 := by norm_num

theorem LO_lt (k m : ℕ) (hm : jn m < 2 ^ 24) :
    4096 * Wm a k m - k * Cm a k m < 2 ^ 78 := by
  have := HI_lt a ha 0 m (by norm_num) hm
  have h := Wm_le a k m
  omega

end bounds

/-- Seeds of all seven levels at tile `t`. -/
def seedsOf (A : ℕ → ℕ → ℕ) (t : ℕ) : List ℕ :=
  [S0 (A 1) t, S1 (A 1) t, S0 (A 2) t, S1 (A 2) t, S0 (A 3) t, S1 (A 3) t, S0 (A 4) t,
    S1 (A 4) t, S0 (A 5) t, S1 (A 5) t, S0 (A 6) t, S1 (A 6) t, S0 (A 7) t, S1 (A 7) t]

def LO (A : ℕ → ℕ → ℕ) (k m : ℕ) : ℕ := 4096 * Wm (A k) k m - k * Cm (A k) k m
def HI (A : ℕ → ℕ → ℕ) (k m : ℕ) : ℕ := 4096 * (Wa (A k) m + k * Ca (A k) m)

def posLo (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 420 * LO A 1 m + 140 * LO A 3 m + 84 * LO A 5 m + 60 * LO A 7 m
def negLo (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 210 * HI A 2 m + 105 * HI A 4 m + 70 * HI A 6 m
def posHi (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 420 * HI A 1 m + 140 * HI A 3 m + 84 * HI A 5 m + 60 * HI A 7 m
def negHi (A : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 210 * LO A 2 m + 105 * LO A 4 m + 70 * LO A 6 m

/-- Hypotheses on one level table. -/
structure Table (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c k : ℕ) : Prop where
  g_eq : ∃ g : ℕ → ℕ, P k = word (2 ^ 512) 65536 g ∧ (∀ m, g m < 2 ^ 512) ∧
    (∀ m, (g m >>> (24 * (5 * c))) % 2 ^ 24 = Ua (A k) m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 1))) % 2 ^ 24 = Vh (A k) m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 2))) % 2 ^ 24 = Vl (A k) m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 3))) % 2 ^ 24 = T0a (A k) k m) ∧
    (∀ m, (g m >>> (24 * (5 * c + 4))) % 2 ^ 24 = T1a (A k) k m)

theorem level_of (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c k t : ℕ) (hT : Table A P c k) (h0 : A k 0 = 0)
    (hk7 : k ≤ 7) (ht : t < 64) (hc : c < 4) :
    (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).lo = Wd (fun r => LO A k (1024 * t + r)) ∧
      (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).hi = Wd (fun r => HI A k (1024 * t + r)) ∧
      (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).sc = S0 (A k) (t + 1) ∧
      (levelTile (P k) c t k (S0 (A k) t) (S1 (A k) t)).sw = S1 (A k) (t + 1) := by
  obtain ⟨g, hP, hg, h1, h2, h3, h4, h5⟩ := hT.g_eq
  rw [hP]
  exact level_sound (A k) h0 k c t hk7 ht hc g hg h1 h2 h3 h4 h5 _ _ rfl rfl

theorem tile_sound (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c t : ℕ) (ht : t < 64) (hc : c < 4)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → Table A P c k) (h0 : ∀ k, 1 ≤ k → k ≤ 7 → A k 0 = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) :
    (tile P c t (seedsOf A t)).lo =
        word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posLo A (1024 * t + r) - negLo A (1024 * t + r)) ∧
      (tile P c t (seedsOf A t)).hi =
        word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posHi A (1024 * t + r) - negHi A (1024 * t + r)) ∧
      (tile P c t (seedsOf A t)).seeds = seedsOf A (t + 1) := by
  obtain ⟨l1, h1, c1, w1⟩ := level_of A P c 1 t (hT 1 le_rfl (by norm_num)) (h0 1 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l2, h2, c2, w2⟩ := level_of A P c 2 t (hT 2 (by norm_num) (by norm_num)) (h0 2 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l3, h3, c3, w3⟩ := level_of A P c 3 t (hT 3 (by norm_num) (by norm_num)) (h0 3 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l4, h4, c4, w4⟩ := level_of A P c 4 t (hT 4 (by norm_num) (by norm_num)) (h0 4 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l5, h5, c5, w5⟩ := level_of A P c 5 t (hT 5 (by norm_num) (by norm_num)) (h0 5 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l6, h6, c6, w6⟩ := level_of A P c 6 t (hT 6 (by norm_num) (by norm_num)) (h0 6 (by norm_num) (by norm_num)) (by norm_num) ht hc
  obtain ⟨l7, h7, c7, w7⟩ := level_of A P c 7 t (hT 7 (by norm_num) (by norm_num)) (h0 7 (by norm_num) (by norm_num)) (by norm_num) ht hc
  have jm : ∀ r < 1024, jn (1024 * t + r) < 2 ^ 24 := fun r hr => jn_lt t r ht hr
  have hiB : ∀ k, 1 ≤ k → k ≤ 7 → ∀ r < 1024, HI A k (1024 * t + r) < 2 ^ 78 := fun k hk1 hk r hr =>
    HI_lt (A k) (hb k hk1 hk) k _ hk (jm r hr)
  have loB : ∀ k, 1 ≤ k → k ≤ 7 → ∀ r < 1024, LO A k (1024 * t + r) < 2 ^ 78 := fun k hk1 hk r hr =>
    LO_lt (A k) (hb k hk1 hk) k _ (jm r hr)
  have fin : ∀ (p n : ℕ → ℕ), (∀ r < 1024, p r < 2 ^ 88) → (∀ r < 1024, n r < 2 ^ 88) →
      ModSixteenShortCompact.compactN 512 96 1024 10 (Wd (fun r => 2 ^ 94 + p r) - Wd n) =
        word (2 ^ 96) 1024 (fun r => 2 ^ 94 + p r - n r) := by
    intro p n hp hn
    rw [word_sub _ _ _ _ (fun r hr => by have := hn r hr; have : (2 : ℕ) ^ 88 ≤ 2 ^ 94 := pow_le 88 94 (by norm_num); omega)]
    apply compact_eq
    intro r hr
    have := hp r hr
    have : (2 : ℕ) ^ 94 + 2 ^ 88 ≤ 2 ^ 96 := by norm_num
    omega
  have pl : ∀ r < 1024, posLo A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold posLo
    have := loB 1 (by norm_num) (by norm_num) r hr; have := loB 3 (by norm_num) (by norm_num) r hr; have := loB 5 (by norm_num) (by norm_num) r hr; have := loB 7 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 704 ≤ 2 ^ 88 := by norm_num
    omega
  have nl : ∀ r < 1024, negLo A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold negLo
    have := hiB 2 (by norm_num) (by norm_num) r hr; have := hiB 4 (by norm_num) (by norm_num) r hr
    have := hiB 6 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 385 ≤ 2 ^ 88 := by norm_num
    omega
  have ph : ∀ r < 1024, posHi A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold posHi
    have := hiB 1 (by norm_num) (by norm_num) r hr; have := hiB 3 (by norm_num) (by norm_num) r hr
    have := hiB 5 (by norm_num) (by norm_num) r hr; have := hiB 7 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 704 ≤ 2 ^ 88 := by norm_num
    omega
  have nh : ∀ r < 1024, negHi A (1024 * t + r) < 2 ^ 88 := fun r hr => by
    unfold negHi
    have := loB 2 (by norm_num) (by norm_num) r hr; have := loB 4 (by norm_num) (by norm_num) r hr; have := loB 6 (by norm_num) (by norm_num) r hr
    have : (2 : ℕ) ^ 78 * 385 ≤ 2 ^ 88 := by norm_num
    omega
  unfold tile seedsOf
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [one_shl]
  refine ⟨?_, ?_, ?_⟩
  · rw [l1, l3, l5, l7, h2, h4, h6, const_eq, word_smul, word_smul, word_smul, word_smul, word_add,
      word_add, word_add, word_add, word_smul, word_smul, word_smul, word_add, word_add]
    exact fin (fun r => posLo A (1024 * t + r)) (fun r => negLo A (1024 * t + r)) pl nl
  · rw [h1, h3, h5, h7, l2, l4, l6, const_eq, word_smul, word_smul, word_smul, word_smul, word_add,
      word_add, word_add, word_add, word_smul, word_smul, word_smul, word_add, word_add]
    exact fin (fun r => posHi A (1024 * t + r)) (fun r => negHi A (1024 * t + r)) ph nh
  · rw [c1, w1, c2, w2, c3, w3, c4, w4, c5, w5, c6, w6, c7, w7]

/-- The exact output of tile `t`. -/
def tileTrue (A : ℕ → ℕ → ℕ) (t : ℕ) : TileOut :=
  ⟨word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posLo A (1024 * t + r) - negLo A (1024 * t + r)),
    word (2 ^ 96) 1024 (fun r => 2 ^ 94 + posHi A (1024 * t + r) - negHi A (1024 * t + r)),
    seedsOf A (t + 1)⟩

theorem tile_eq (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c t : ℕ) (ht : t < 64) (hc : c < 4)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → Table A P c k) (h0 : ∀ k, 1 ≤ k → k ≤ 7 → A k 0 = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) :
    tile P c t (seedsOf A t) = tileTrue A t := by
  obtain ⟨e1, e2, e3⟩ := tile_sound A P c t ht hc hT h0 hb
  have eta : ∀ o : TileOut, o = ⟨o.lo, o.hi, o.seeds⟩ := fun o => rfl
  rw [eta (tile P c t (seedsOf A t)), e1, e2, e3]
  rfl

theorem chain_eq (A : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (c : ℕ) (hc : c < 4)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → Table A P c k) (h0 : ∀ k, 1 ≤ k → k ≤ 7 → A k 0 = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17)
    (n t : ℕ) (hn : t + n ≤ 64) :
    chain P c t (seedsOf A t) n = (List.range' t n).map (tileTrue A) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have e := tile_eq A P c t (by omega) hc hT h0 hb
    simp only [chain]
    rw [e, List.range'_succ, List.map_cons,
      show (tileTrue A t).seeds = seedsOf A (t + 1) from rfl, ih (t + 1) (by omega)]

end ModSixteenShortTileSound
end

noncomputable section
namespace ModSixteenShortFinal
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortTile ModSixteenShortTileWords ModSixteenShortTileLevel
open ModSixteenShortTileSound ModSixteenShortCount ModSixteenShortMass

/-- Level-`k` counts of class `c`, truncated after the last grid bin. -/
def Acl (c k i : ℕ) : ℕ := if i ≤ 14012236 then ModSixteenShortStats.cnt k c i else 0

def SD : ℕ := 420 * 4096 * 524288

theorem filter_range (j k : ℕ) (hk : k ≤ j) :
    (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
  ext i; simp only [mem_filter, mem_range]; omega

theorem Acl_zero (c k : ℕ) (hk : 1 ≤ k) : Acl c k 0 = 0 := by
  unfold Acl ModSixteenShortStats.cnt
  rw [ite_eq_left (by norm_num)]
  apply count_zero_below
  have : 1 ≤ ModThreeBasisBins.first := by unfold ModThreeBasisBins.first; norm_num
  nlinarith

theorem Acl_eq (c k i : ℕ) (hi : i ≤ 14012236) : Acl c k i = ModSixteenShortStats.cnt k c i := by
  unfold Acl; rw [ite_eq_left hi]

theorem lo16_eq (c k m : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hm : m ≤ 64283) :
    (4096 * 524288 : ℝ) * lo16 ModThreeBasisBins.top ModThreeBasisBins.bin k c (jn m) =
      (LO (Acl c) k m : ℝ) := by
  have jle : jn m ≤ 14012236 := by unfold jn; omega
  have hkj : k ≤ jn m := by unfold jn; omega
  have hle := low_le (Acl c k) k m (by omega) (Acl_zero c k hk)
  unfold lo16 LO
  rw [filter_range _ _ hkj, Nat.cast_sub hle]
  unfold Wm Cm
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 14012236 := by have := mem_range.mp hi; omega
  rw [Acl_eq c k i hi', ModSixteenShortStats.cnt, ModThreeBinTransfer.lowWeight]
  ring

theorem hi16_eq (c k m : ℕ) (hm : m ≤ 64283) :
    (4096 * 524288 : ℝ) * hi16 ModThreeBasisBins.top ModThreeBasisBins.bin k c (jn m) =
      (HI (Acl c) k m : ℝ) := by
  have jle : jn m ≤ 14012236 := by unfold jn; omega
  unfold hi16 HI
  unfold Wa Ca
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 14012236 := by have := mem_range.mp hi; omega
  rw [Acl_eq c k i hi', ModSixteenShortStats.cnt, ModThreeBinTransfer.highWeight]
  ring

theorem sw_pos (m : ℕ) (hm : m % 2 = 0) :
    decide (0 ≤ ModThreeBinShortMass.shortWeight m) = true := by
  apply decide_eq_true
  unfold ModThreeBinShortMass.shortWeight
  rw [Even.neg_one_pow (Nat.even_iff.mpr hm)]
  positivity

theorem sw_neg (m : ℕ) (hm : m % 2 = 1) :
    decide (0 ≤ ModThreeBinShortMass.shortWeight m) = false := by
  apply decide_eq_false
  unfold ModThreeBinShortMass.shortWeight
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr hm)]
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [not_le, neg_div]
  exact neg_neg_of_pos (by positivity)

theorem bound_lo (c m : ℕ) (hm : m ≤ 64283) :
    (SD : ℝ) * bound16 false ModThreeBasisBins.top ModThreeBasisBins.bin c (jn m) =
      (posLo (Acl c) m : ℝ) - (negLo (Acl c) m : ℝ) := by
  unfold bound16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [sw_pos 0 rfl, sw_neg 1 rfl, sw_pos 2 rfl, sw_neg 3 rfl, sw_pos 4 rfl, sw_neg 5 rfl, sw_pos 6 rfl]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have e1 := lo16_eq c 1 m le_rfl (by norm_num) hm
  have e2 := hi16_eq c 2 m hm
  have e3 := lo16_eq c 3 m (by norm_num) (by norm_num) hm
  have e4 := hi16_eq c 4 m hm
  have e5 := lo16_eq c 5 m (by norm_num) (by norm_num) hm
  have e6 := hi16_eq c 6 m hm
  have e7 := lo16_eq c 7 m (by norm_num) (by norm_num) hm
  unfold posLo negLo SD ModThreeBinShortMass.shortWeight
  push_cast
  norm_num
  linear_combination (420 : ℝ) * e1 - 210 * e2 + 140 * e3 - 105 * e4 + 84 * e5 - 70 * e6 + 60 * e7

theorem bound_hi (c m : ℕ) (hm : m ≤ 64283) :
    (SD : ℝ) * bound16 true ModThreeBasisBins.top ModThreeBasisBins.bin c (jn m) =
      (posHi (Acl c) m : ℝ) - (negHi (Acl c) m : ℝ) := by
  unfold bound16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [sw_pos 0 rfl, sw_neg 1 rfl, sw_pos 2 rfl, sw_neg 3 rfl, sw_pos 4 rfl, sw_neg 5 rfl, sw_pos 6 rfl]
  simp only [Bool.true_eq_false, ite_false, ite_true]
  have e1 := hi16_eq c 1 m hm
  have e2 := lo16_eq c 2 m (by norm_num) (by norm_num) hm
  have e3 := hi16_eq c 3 m hm
  have e4 := lo16_eq c 4 m (by norm_num) (by norm_num) hm
  have e5 := hi16_eq c 5 m hm
  have e6 := lo16_eq c 6 m (by norm_num) (by norm_num) hm
  have e7 := hi16_eq c 7 m hm
  unfold posHi negHi SD ModThreeBinShortMass.shortWeight
  push_cast
  norm_num
  linear_combination (420 : ℝ) * e1 - 210 * e2 + 140 * e3 - 105 * e4 + 84 * e5 - 70 * e6 + 60 * e7

/-- The real short-term mass of class `c` up to grid node `m`. -/
def mass (c m : ℕ) : ℝ :=
  ∑ n ∈ (range (ModThreeMicroNodes.node (jn m) + 1)).filter (fun n => n % 16 = res c),
    ModThreeLogMass.shortMass ModThreeBasisBins.top n

theorem node_range (m : ℕ) (hm : m ≤ 64283) :
    7000000000 ≤ ModThreeMicroNodes.node (jn m) ∧ ModThreeMicroNodes.node (jn m) ≤ 700000000000 := by
  have h := ModThreeAffineGrid.domain (8 * m) (by omega)
  have e : ModThreeAffineGrid.xAt (8 * m) = ModThreeMicroNodes.node (jn m) := by
    unfold ModThreeAffineGrid.xAt ModThreeAffineGrid.j jn
    congr 1
    ring
  rw [e] at h
  exact h

theorem bracket (c m : ℕ) (hc : c < 8) (hm : m ≤ 64283) :
    (posLo (Acl c) m : ℝ) - (negLo (Acl c) m : ℝ) ≤ (SD : ℝ) * mass c m ∧
      (SD : ℝ) * mass c m ≤ (posHi (Acl c) m : ℝ) - (negHi (Acl c) m : ℝ) := by
  obtain ⟨n1, _⟩ := node_range m hm
  have hj : jn m ≤ 15000000 := by unfold jn; omega
  obtain ⟨l1, l2⟩ := ModThreeMicroNodes.log_bounds (jn m) hj n1
  have jl : ((jn m : ℝ) + 1 / 4) / 524288 ≤ Real.log (ModThreeMicroNodes.node (jn m)) := by
    refine le_trans ?_ l1
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have jh : Real.log (ModThreeMicroNodes.node (jn m)) ≤ ((jn m : ℝ) + 3 / 4) / 524288 := by
    refine le_trans l2 ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have hb := short_mass_bounds16 (B := ModThreeBasisBins.top) (by unfold ModThreeBasisBins.top; norm_num)
    (by omega) hc (ModThreeBasisBins.bin_good le_rfl) jl jh
  have sd : (0 : ℝ) ≤ SD := by positivity
  have em : mass c m = ∑ n ∈ (range (ModThreeMicroNodes.node (jn m) + 1)).filter
      (fun n => n % 16 = res c), ∑ k ∈ range 7, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n *
        (ModThreeLogShort.atoms ModThreeBasisBins.top ^ (k + 1)) n := rfl
  rw [← bound_lo c m hm, ← bound_hi c m hm, em]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 sd, mul_le_mul_of_nonneg_left hb.2 sd⟩

end ModSixteenShortFinal
end

noncomputable section
namespace ModSixteenShortLink
open Finset ModThreePackedRank ModSixteenShortWords ModSixteenShortTileLevel ModSixteenShortTileSound ModSixteenShortFinal
open ModSixteenShortEngine (mu sigma lanes coef plen)

theorem packed_sum (h k g : ℕ) :
    (ModSixteenShortEngine.column h k g).packed = ModSixteenShortCompact.compactN 768 512 65536 16
      (∑ j ∈ range 20, ModSixteenShortEngine.win h k (4 * g + j / 5) (j % 5) <<< (24 * j)) := by
  simp only [ModSixteenShortEngine.column, ModSixteenShortEngine.window, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  ring_nf

theorem shl_word (n s : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 768) n f <<< s = word (2 ^ 768) n (fun m => f m * 2 ^ s) := by
  rw [Nat.shiftLeft_eq, mul_comm, word_smul]
  exact word_congr _ _ (fun m _ => mul_comm _ _)

theorem word_fsum (b n : ℕ) (s : Finset ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ j ∈ s, word b n (F j) = word b n (fun m => ∑ j ∈ s, F j m) := by
  unfold word
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]

/-- Digit `m` of the packed word of the classes `4 g, ..., 4 g + 3`. -/
def gk (g k m : ℕ) : ℕ :=
  if m < 64284 then word (2 ^ 24) 20 (fun j => ModSixteenShortStats.st k (4 * g + j / 5) (j % 5) m) else 0

theorem st_lt (k c i m : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hi : i < 5) (hm : m ≤ 64283)
    (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (hc : c < 8) (chk : ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) :
    ModSixteenShortStats.st k c i m < 2 ^ 24 := by
  rw [← ModSixteenShortStats.conv_node k c i m hk hk7 hm]
  exact ModSixteenShortStats.conv_bound _ _ k i _ hk7 hi (ModSixteenShortStats.ua_small R hR k c hk hk7 hc chk)

theorem inner_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 8, ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) (g : ℕ) (hg : g < 2) :
    ∑ j ∈ range 20, ModSixteenShortEngine.win (ModSixteenShortHist.join R 8 0) k (4 * g + j / 5) (j % 5) <<< (24 * j) =
      word (2 ^ 768) 65536 (gk g k) := by
  have e : ∀ j ∈ range 20, ModSixteenShortEngine.win (ModSixteenShortHist.join R 8 0) k (4 * g + j / 5) (j % 5) <<< (24 * j) =
      word (2 ^ 768) 64284 (fun m => ModSixteenShortStats.st k (4 * g + j / 5) (j % 5) m * 2 ^ (24 * j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [ModSixteenShortStats.win_eq R hR k (4 * g + j / 5) (j % 5) hk hk7 (by omega) (by omega) (chk _ (by omega)),
      shl_word]
  rw [Finset.sum_congr rfl e, word_fsum,
    show (65536 : ℕ) = 64284 + 1252 by norm_num, word_extend (2 ^ 768) 64284 1252 (gk g k)
      (fun i h1 _ => by unfold gk; rw [ite_eq_right (by omega)])]
  apply word_congr
  intro m hm
  unfold gk
  rw [ite_eq_left hm, word]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul]

theorem gk_lt (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 8, ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) (g : ℕ) (hg : g < 2)
    (m : ℕ) : gk g k m < 2 ^ 512 := by
  unfold gk
  split_ifs with hm
  · exact (word_lt 24 20 _ (fun j hj => st_lt k _ _ m hk hk7 (by omega) (by omega) R hR (by omega)
      (chk _ (by omega)))).trans_le (pow_le _ _ (by norm_num))
  · exact pow_pos (by norm_num) _

theorem packed_eq (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 8, ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0) (g : ℕ) (hg : g < 2) :
    (ModSixteenShortEngine.column (ModSixteenShortHist.join R 8 0) k g).packed = word (2 ^ 512) 65536 (gk g k) := by
  have c := ModSixteenShortCompact.compress 768 512 15 (by norm_num) (by norm_num) (gk g k)
    (fun m _ => gk_lt R hR k hk hk7 chk g hg m)
  rw [show (2 : ℕ) ^ (15 + 1) = 65536 by norm_num, show (15 + 1 : ℕ) = 16 by norm_num] at c
  rw [packed_sum, inner_eq R hR k hk hk7 chk g hg, c]

theorem field (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 8, ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0)
    (g c i m : ℕ) (hg : g < 2) (hc : c < 4) (hi : i < 5) :
    (gk g k m >>> (24 * (5 * c + i))) % 2 ^ 24 =
      if m < 64284 then ModSixteenShortStats.st k (4 * g + c) i m else 0 := by
  unfold gk
  split_ifs with hm
  · have := lane_word 24 20 (fun j => ModSixteenShortStats.st k (4 * g + j / 5) (j % 5) m)
      (fun j hj => st_lt k _ _ m hk hk7 (by omega) (by omega) R hR (by omega) (chk _ (by omega)))
      (i := 5 * c + i) (by omega)
    rw [lane] at this
    rw [this, show (5 * c + i) / 5 = c by omega, show (5 * c + i) % 5 = i by omega]
  · simp

theorem stat_zero (a : ℕ → ℕ) (ha : ∀ i, 14012236 < i → a i = 0) (m l : ℕ) (hm : 64284 ≤ m)
    (hl : l < 32) : a (jn m - l) = 0 := ha _ (by unfold jn; omega)

theorem table (R : ℕ → ℕ)
    (hR : ∀ r < 256, R r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)))
    (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (chk : ∀ c < 8, ModSixteenShortEngine.bad (ModSixteenShortHist.join R 8 0) k c = 0)
    (g : ℕ) (hg : g < 2) (c : ℕ) (hc : c < 4)
    (P : ℕ → ℕ) (hP : P k = (ModSixteenShortEngine.column (ModSixteenShortHist.join R 8 0) k g).packed) :
    Table (Acl (4 * g + c)) P c k := by
  have az : ∀ i, 14012236 < i → Acl (4 * g + c) k i = 0 := fun i hi => by
    unfold Acl; rw [ite_eq_right (by omega)]
  have stat : ∀ (n : ℕ) (φ : ℕ → ℕ) (i : ℕ), i < 5 → n ≤ 32 →
      (∀ l, coef i l = φ l) → plen k i = n → ∀ m,
      (gk g k m >>> (24 * (5 * c + i))) % 2 ^ 24 = ∑ l ∈ range n, φ l * Acl (4 * g + c) k (jn m - l) := by
    intro n φ i hi hn hφ hpl m
    rw [field R hR k hk hk7 chk g c i m hg hc hi]
    split_ifs with hm
    · unfold ModSixteenShortStats.st
      rw [hpl]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := mem_range.mp hl
      rw [hφ, Acl_eq (4 * g + c) k _ (by unfold jn; omega)]
      rfl
    · symm
      apply Finset.sum_eq_zero
      intro l hl
      rw [stat_zero (Acl (4 * g + c) k) az m l (by omega) (by have := mem_range.mp hl; omega), mul_zero]
  refine ⟨⟨gk g k, ?_, gk_lt R hR k hk hk7 chk g hg, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hP]; exact packed_eq R hR k hk hk7 chk g hg
  · intro m
    rw [show 5 * c = 5 * c + 0 by rfl, stat 32 (fun _ => 1) 0 (by norm_num) le_rfl (fun _ => rfl) rfl m]
    unfold Ua
    simp
  · intro m
    rw [stat 32 (fun l => l / 8) 1 (by norm_num) le_rfl (fun _ => rfl) rfl m]
    rfl
  · intro m
    rw [stat 32 (fun l => l % 8) 2 (by norm_num) le_rfl (fun _ => rfl) rfl m]
    rfl
  · intro m
    rw [stat k (fun _ => 1) 3 (by norm_num) (by omega) (fun _ => rfl) rfl m]
    unfold T0a
    simp
  · intro m
    rw [stat k (fun l => l) 4 (by norm_num) (by omega) (fun _ => rfl) rfl m]
    rfl

end ModSixteenShortLink
end

namespace ModSixteenShortTerm

deriving instance DecidableEq for ModSixteenShortEngine.Low
deriving instance DecidableEq for ModSixteenShortEngine.Column
deriving instance DecidableEq for ModSixteenShortTile.TileOut

end ModSixteenShortTerm

noncomputable section
namespace ModSixteenShortTerm
open Finset ModThreePackedRank ModSixteenShortTile ModSixteenShortTileSound ModSixteenShortFinal

def rowsSpec (g : ℕ) : List ℕ :=
  (List.range 11).map (fun i => ModSixteenShortRows.eight16 (ModThreeRowData.data (11 * g + i)).1
    (ModThreeBasisRows.retain (11 * g + i)) (ModThreeRowData.data (11 * g + i)).2)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg0 : {z : List ℕ // z = rowsSpec 0} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 0 => ?v = rowsSpec 0) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg1 : {z : List ℕ // z = rowsSpec 1} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 1 => ?v = rowsSpec 1) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg2 : {z : List ℕ // z = rowsSpec 2} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 2 => ?v = rowsSpec 2) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg3 : {z : List ℕ // z = rowsSpec 3} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 3 => ?v = rowsSpec 3) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 3)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg4 : {z : List ℕ // z = rowsSpec 4} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 4 => ?v = rowsSpec 4) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg5 : {z : List ℕ // z = rowsSpec 5} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 5 => ?v = rowsSpec 5) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg6 : {z : List ℕ // z = rowsSpec 6} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 6 => ?v = rowsSpec 6) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 6)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg7 : {z : List ℕ // z = rowsSpec 7} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 7 => ?v = rowsSpec 7) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 7)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg8 : {z : List ℕ // z = rowsSpec 8} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 8 => ?v = rowsSpec 8) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 8)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg9 : {z : List ℕ // z = rowsSpec 9} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 9 => ?v = rowsSpec 9) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 9)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg10 : {z : List ℕ // z = rowsSpec 10} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 10 => ?v = rowsSpec 10) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 10)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg11 : {z : List ℕ // z = rowsSpec 11} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 11 => ?v = rowsSpec 11) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 11)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg12 : {z : List ℕ // z = rowsSpec 12} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 12 => ?v = rowsSpec 12) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 12)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg13 : {z : List ℕ // z = rowsSpec 13} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 13 => ?v = rowsSpec 13) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 13)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg14 : {z : List ℕ // z = rowsSpec 14} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 14 => ?v = rowsSpec 14) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 14)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg15 : {z : List ℕ // z = rowsSpec 15} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 15 => ?v = rowsSpec 15) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg16 : {z : List ℕ // z = rowsSpec 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 16 => ?v = rowsSpec 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg17 : {z : List ℕ // z = rowsSpec 17} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 17 => ?v = rowsSpec 17) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 17)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg18 : {z : List ℕ // z = rowsSpec 18} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = rowsSpec 18 => ?v = rowsSpec 18) (by reduce; rfl)
    exact (by decide +kernel : ?v = rowsSpec 18)

noncomputable def groups : List (List ℕ) := [rg0.val, rg1.val, rg2.val, rg3.val, rg4.val, rg5.val, rg6.val, rg7.val, rg8.val, rg9.val, rg10.val, rg11.val, rg12.val, rg13.val, rg14.val, rg15.val, rg16.val, rg17.val, rg18.val]

noncomputable def rowv (r : ℕ) : ℕ := (groups.getD (r / 11) []).getD (r % 11) 0

theorem groups_eq (g : ℕ) (hg : g < 19) : groups.getD g [] = rowsSpec g := by
  interval_cases g
  · exact rg0.2
  · exact rg1.2
  · exact rg2.2
  · exact rg3.2
  · exact rg4.2
  · exact rg5.2
  · exact rg6.2
  · exact rg7.2
  · exact rg8.2
  · exact rg9.2
  · exact rg10.2
  · exact rg11.2
  · exact rg12.2
  · exact rg13.2
  · exact rg14.2
  · exact rg15.2
  · exact rg16.2
  · exact rg17.2
  · exact rg18.2

theorem rowv_lt (r : ℕ) (hr : r < 209) :
    rowv r = ModSixteenShortRows.eight16 (ModThreeRowData.data r).1 (ModThreeBasisRows.retain r)
      (ModThreeRowData.data r).2 := by
  unfold rowv
  rw [groups_eq _ (by omega), rowsSpec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by norm_num)), Option.map_some, Option.getD_some,
    Nat.div_add_mod]

theorem rowv_big (r : ℕ) (hr : 209 ≤ r) : rowv r = 0 := by
  have e : groups.getD (r / 11) [] = [] := by
    apply List.getD_eq_default
    simp only [groups, List.length_cons, List.length_nil]
    omega
  unfold rowv
  rw [e]
  rfl

theorem rows_ok : ∀ r < 256, rowv r = word (2 ^ 24) 32768 (fun t => ModSixteenShortHist.F (32768 * r + t)) := by
  intro r hr
  by_cases h : r < 209
  · rw [rowv_lt r h, ModSixteenShortRows.row_counts r h]
    apply ModSixteenShortWords.word_congr
    intro t _
    unfold ModSixteenShortHist.F
    rw [show ModThreeBasisRows.origin r + t = 1867776 + (32768 * r + t) by
      unfold ModThreeBasisRows.origin; ring]
  · rw [rowv_big r (by omega)]
    symm
    apply ModSixteenShortWords.word_zero
    intro t ht
    exact ModSixteenShortHist.F_zero _ (by omega) (by omega)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv1_v : {_z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 1 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 1 1) => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv1 : {z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // z = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 1 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 1 1)} :=
  ⟨lv1_v.val, (by decide +kernel : lv1_v.val = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 1 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 1 1))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_0_v : {_z : ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 2 0 => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_0 : {z : ModSixteenShortEngine.Column // z = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 2 0} :=
  ⟨lv2_0_v.val, (by decide +kernel : lv2_0_v.val = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 2 0)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_1_v : {_z : ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 2 1 => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv2_1 : {z : ModSixteenShortEngine.Column // z = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 2 1} :=
  ⟨lv2_1_v.val, (by decide +kernel : lv2_1_v.val = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 2 1)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_0_v : {_z : ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 3 0 => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_0 : {z : ModSixteenShortEngine.Column // z = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 3 0} :=
  ⟨lv3_0_v.val, (by decide +kernel : lv3_0_v.val = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 3 0)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_1_v : {_z : ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 3 1 => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv3_1 : {z : ModSixteenShortEngine.Column // z = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 3 1} :=
  ⟨lv3_1_v.val, (by decide +kernel : lv3_1_v.val = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 3 1)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv4_v : {_z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 4 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 4 1) => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv4 : {z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // z = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 4 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 4 1)} :=
  ⟨lv4_v.val, (by decide +kernel : lv4_v.val = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 4 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 4 1))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv5_v : {_z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 5 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 5 1) => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv5 : {z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // z = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 5 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 5 1)} :=
  ⟨lv5_v.val, (by decide +kernel : lv5_v.val = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 5 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 5 1))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv6_v : {_z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 6 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 6 1) => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv6 : {z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // z = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 6 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 6 1)} :=
  ⟨lv6_v.val, (by decide +kernel : lv6_v.val = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 6 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 6 1))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv7_v : {_z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // True} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 7 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 7 1) => True) (by reduce; rfl)
    exact True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def lv7 : {z : ModSixteenShortEngine.Column × ModSixteenShortEngine.Column // z = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 7 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 7 1)} :=
  ⟨lv7_v.val, (by decide +kernel : lv7_v.val = (ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 7 0, ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) 7 1))⟩

/-- Column `g` (classes `4 g, ..., 4 g + 3`) of level `k`. -/
noncomputable def C (k g : ℕ) : ModSixteenShortEngine.Column := (([[lv1.val.1, lv1.val.2], [lv2_0.val, lv2_1.val], [lv3_0.val, lv3_1.val], [lv4.val.1, lv4.val.2], [lv5.val.1, lv5.val.2], [lv6.val.1, lv6.val.2], [lv7.val.1, lv7.val.2]] : List (List ModSixteenShortEngine.Column)).getD (k - 1) []).getD g ⟨[], 0, 0⟩

theorem C_eq (k g : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) (hg : g < 2) :
    C k g = ModSixteenShortEngine.column (ModSixteenShortHist.join rowv 8 0) k g := by
  interval_cases k <;> interval_cases g
  · exact congrArg Prod.fst lv1.2
  · exact congrArg Prod.snd lv1.2
  · exact lv2_0.2
  · exact lv2_1.2
  · exact lv3_0.2
  · exact lv3_1.2
  · exact congrArg Prod.fst lv4.2
  · exact congrArg Prod.snd lv4.2
  · exact congrArg Prod.fst lv5.2
  · exact congrArg Prod.snd lv5.2
  · exact congrArg Prod.fst lv6.2
  · exact congrArg Prod.snd lv6.2
  · exact congrArg Prod.fst lv7.2
  · exact congrArg Prod.snd lv7.2

theorem C_ok (k g : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) (hg : g < 2) : (C k g).ok = 0 := by
  interval_cases k <;> interval_cases g <;> rfl

theorem chk (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    ∀ c < 8, ModSixteenShortEngine.bad (ModSixteenShortHist.join rowv 8 0) k c = 0 := by
  have a := C_ok k 0 h1 h7 (by norm_num)
  have b := C_ok k 1 h1 h7 (by norm_num)
  rw [C_eq k 0 h1 h7 (by norm_num)] at a
  rw [C_eq k 1 h1 h7 (by norm_num)] at b
  simp only [ModSixteenShortEngine.column, Nat.reduceMul, Nat.reduceAdd] at a b
  intro c hc
  interval_cases c <;> omega

noncomputable def P (g k : ℕ) : ℕ := (C k g).packed

theorem tables (c : ℕ) (hc : c < 8) : ∀ k, 1 ≤ k → k ≤ 7 → Table (Acl c) (P (c / 4)) (c % 4) k :=
  fun k h1 h7 => by
    have t := ModSixteenShortLink.table rowv rows_ok k h1 h7 (chk k h1 h7) (c / 4) (by omega)
      (c % 4) (Nat.mod_lt _ (by norm_num)) (P (c / 4))
      (by unfold P; rw [C_eq k (c / 4) h1 h7 (by omega)])
    rwa [Nat.div_add_mod] at t

theorem zeros (c : ℕ) : ∀ k, 1 ≤ k → k ≤ 7 → Acl c k 0 = 0 := fun k h1 _ => Acl_zero c k h1

theorem small (c : ℕ) (hc : c < 8) : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, Acl c k i < 2 ^ 17 := by
  intro k h1 h7 i
  unfold Acl
  split_ifs with hi
  · obtain ⟨e1, hs, _, _, e5⟩ := ModSixteenShortStats.facts k h1 h7
    unfold ModSixteenShortStats.off at e1
    by_cases hlow : i < k * ModThreeBasisBins.first
    · rw [ModSixteenShortStats.cnt, ModSixteenShortCount.count_zero_below k c i hlow]
      norm_num
    · have hw := (ModSixteenShortLevel.word_true rowv rows_ok k c h1 h7 hc (chk k h1 h7 c hc)).2
        (i - k * ModThreeBasisBins.first) (by omega)
      rw [ModSixteenShortStats.binS_count, show k * ModThreeBasisBins.first +
        (i - k * ModThreeBasisBins.first) = i by omega] at hw
      exact hw
  · norm_num

noncomputable def lowOf (k c : ℕ) : ModSixteenShortEngine.Low := (C k (c / 4)).lows.getD (c % 4) ⟨0, 0, 0, 0⟩

noncomputable def s0 (k c : ℕ) : ℕ := (lowOf k c).l0

noncomputable def s1 (k c : ℕ) : ℕ :=
  32 * (lowOf k c).lw + ModSixteenShortStats.off k * (lowOf k c).l0 - (8 * (lowOf k c).lh + (lowOf k c).ll)

noncomputable def init (c : ℕ) : List ℕ :=
  [s0 1 c, s1 1 c, s0 2 c, s1 2 c, s0 3 c, s1 3 c, s0 4 c, s1 4 c, s0 5 c, s1 5 c, s0 6 c, s1 6 c,
    s0 7 c, s1 7 c]

theorem lowOf_eq (k c : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) (hc : c < 8) :
    lowOf k c = ModSixteenShortEngine.low (ModSixteenShortHist.join rowv 8 0) k c := by
  unfold lowOf
  rw [C_eq k (c / 4) h1 h7 (by omega)]
  unfold ModSixteenShortEngine.column
  interval_cases c <;> simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
    List.getD_cons_succ, List.getD_cons_zero]


theorem seed_pair (c k : ℕ) (hc : c < 8) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    s0 k c = ModSixteenShortTileLevel.S0 (Acl c k) 0 ∧ s1 k c = ModSixteenShortTileLevel.S1 (Acl c k) 0 := by
  obtain ⟨l0, lw⟩ := ModSixteenShortStats.low_eq rowv rows_ok k c h1 h7 hc (chk k h1 h7 c hc)
  have e0 : ModSixteenShortTileLevel.S0 (Acl c k) 0 = ModSixteenShortStats.seedC k c := by
    unfold ModSixteenShortTileLevel.S0 ModSixteenShortStats.seedC
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact Acl_eq c k i (by unfold ModSixteenShortTileLevel.jn at this; omega)
  have e1 : ModSixteenShortTileLevel.S1 (Acl c k) 0 = ModSixteenShortStats.seedW k c := by
    unfold ModSixteenShortTileLevel.S1 ModSixteenShortStats.seedW
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Acl_eq c k i (by unfold ModSixteenShortTileLevel.jn at this; omega)]
  unfold s0 s1
  rw [lowOf_eq k c h1 h7 hc, e0, e1]
  exact ⟨l0, by omega⟩

theorem init_eq (c : ℕ) (hc : c < 8) : init c = seedsOf (Acl c) 0 := by
  obtain ⟨a1, b1⟩ := seed_pair c 1 hc le_rfl (by norm_num)
  obtain ⟨a2, b2⟩ := seed_pair c 2 hc (by norm_num) (by norm_num)
  obtain ⟨a3, b3⟩ := seed_pair c 3 hc (by norm_num) (by norm_num)
  obtain ⟨a4, b4⟩ := seed_pair c 4 hc (by norm_num) (by norm_num)
  obtain ⟨a5, b5⟩ := seed_pair c 5 hc (by norm_num) (by norm_num)
  obtain ⟨a6, b6⟩ := seed_pair c 6 hc (by norm_num) (by norm_num)
  obtain ⟨a7, b7⟩ := seed_pair c 7 hc (by norm_num) (by norm_num)
  unfold init seedsOf
  rw [a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7]

noncomputable def lastSeeds (l : List ModSixteenShortTile.TileOut) : List ℕ := (l.getLastD ⟨0, 0, []⟩).seeds

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 0 0 (init 0) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 0 0 (init 0) 16 => ?v = ModSixteenShortTile.chain (P 0) 0 0 (init 0) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 0 0 (init 0) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 0 16 (lastSeeds ch0_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 0 16 (lastSeeds ch0_0.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 0 16 (lastSeeds ch0_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 0 16 (lastSeeds ch0_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 0 32 (lastSeeds ch0_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 0 32 (lastSeeds ch0_1.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 0 32 (lastSeeds ch0_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 0 32 (lastSeeds ch0_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch0_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 0 48 (lastSeeds ch0_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 0 48 (lastSeeds ch0_2.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 0 48 (lastSeeds ch0_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 0 48 (lastSeeds ch0_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 1 0 (init 1) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 1 0 (init 1) 16 => ?v = ModSixteenShortTile.chain (P 0) 1 0 (init 1) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 1 0 (init 1) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 1 16 (lastSeeds ch1_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 1 16 (lastSeeds ch1_0.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 1 16 (lastSeeds ch1_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 1 16 (lastSeeds ch1_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 1 32 (lastSeeds ch1_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 1 32 (lastSeeds ch1_1.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 1 32 (lastSeeds ch1_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 1 32 (lastSeeds ch1_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch1_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 1 48 (lastSeeds ch1_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 1 48 (lastSeeds ch1_2.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 1 48 (lastSeeds ch1_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 1 48 (lastSeeds ch1_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 2 0 (init 2) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 2 0 (init 2) 16 => ?v = ModSixteenShortTile.chain (P 0) 2 0 (init 2) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 2 0 (init 2) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 2 16 (lastSeeds ch2_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 2 16 (lastSeeds ch2_0.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 2 16 (lastSeeds ch2_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 2 16 (lastSeeds ch2_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 2 32 (lastSeeds ch2_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 2 32 (lastSeeds ch2_1.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 2 32 (lastSeeds ch2_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 2 32 (lastSeeds ch2_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch2_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 2 48 (lastSeeds ch2_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 2 48 (lastSeeds ch2_2.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 2 48 (lastSeeds ch2_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 2 48 (lastSeeds ch2_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 3 0 (init 3) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 3 0 (init 3) 16 => ?v = ModSixteenShortTile.chain (P 0) 3 0 (init 3) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 3 0 (init 3) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 3 16 (lastSeeds ch3_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 3 16 (lastSeeds ch3_0.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 3 16 (lastSeeds ch3_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 3 16 (lastSeeds ch3_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 3 32 (lastSeeds ch3_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 3 32 (lastSeeds ch3_1.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 3 32 (lastSeeds ch3_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 3 32 (lastSeeds ch3_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch3_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 0) 3 48 (lastSeeds ch3_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 0) 3 48 (lastSeeds ch3_2.val) 16 => ?v = ModSixteenShortTile.chain (P 0) 3 48 (lastSeeds ch3_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 0) 3 48 (lastSeeds ch3_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch4_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 0 0 (init 4) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 0 0 (init 4) 16 => ?v = ModSixteenShortTile.chain (P 1) 0 0 (init 4) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 0 0 (init 4) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch4_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 0 16 (lastSeeds ch4_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 0 16 (lastSeeds ch4_0.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 0 16 (lastSeeds ch4_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 0 16 (lastSeeds ch4_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch4_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 0 32 (lastSeeds ch4_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 0 32 (lastSeeds ch4_1.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 0 32 (lastSeeds ch4_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 0 32 (lastSeeds ch4_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch4_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 0 48 (lastSeeds ch4_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 0 48 (lastSeeds ch4_2.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 0 48 (lastSeeds ch4_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 0 48 (lastSeeds ch4_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch5_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 1 0 (init 5) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 1 0 (init 5) 16 => ?v = ModSixteenShortTile.chain (P 1) 1 0 (init 5) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 1 0 (init 5) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch5_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 1 16 (lastSeeds ch5_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 1 16 (lastSeeds ch5_0.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 1 16 (lastSeeds ch5_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 1 16 (lastSeeds ch5_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch5_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 1 32 (lastSeeds ch5_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 1 32 (lastSeeds ch5_1.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 1 32 (lastSeeds ch5_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 1 32 (lastSeeds ch5_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch5_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 1 48 (lastSeeds ch5_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 1 48 (lastSeeds ch5_2.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 1 48 (lastSeeds ch5_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 1 48 (lastSeeds ch5_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch6_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 2 0 (init 6) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 2 0 (init 6) 16 => ?v = ModSixteenShortTile.chain (P 1) 2 0 (init 6) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 2 0 (init 6) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch6_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 2 16 (lastSeeds ch6_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 2 16 (lastSeeds ch6_0.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 2 16 (lastSeeds ch6_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 2 16 (lastSeeds ch6_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch6_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 2 32 (lastSeeds ch6_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 2 32 (lastSeeds ch6_1.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 2 32 (lastSeeds ch6_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 2 32 (lastSeeds ch6_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch6_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 2 48 (lastSeeds ch6_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 2 48 (lastSeeds ch6_2.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 2 48 (lastSeeds ch6_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 2 48 (lastSeeds ch6_2.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch7_0 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 3 0 (init 7) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 3 0 (init 7) 16 => ?v = ModSixteenShortTile.chain (P 1) 3 0 (init 7) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 3 0 (init 7) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch7_1 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 3 16 (lastSeeds ch7_0.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 3 16 (lastSeeds ch7_0.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 3 16 (lastSeeds ch7_0.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 3 16 (lastSeeds ch7_0.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch7_2 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 3 32 (lastSeeds ch7_1.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 3 32 (lastSeeds ch7_1.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 3 32 (lastSeeds ch7_1.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 3 32 (lastSeeds ch7_1.val) 16)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def ch7_3 : {z : List ModSixteenShortTile.TileOut // z = ModSixteenShortTile.chain (P 1) 3 48 (lastSeeds ch7_2.val) 16} := by
  refine ⟨?v, ?e⟩
  case e =>
    show (fun _ : ?v = ModSixteenShortTile.chain (P 1) 3 48 (lastSeeds ch7_2.val) 16 => ?v = ModSixteenShortTile.chain (P 1) 3 48 (lastSeeds ch7_2.val) 16) (by reduce; rfl)
    exact (by decide +kernel : ?v = ModSixteenShortTile.chain (P 1) 3 48 (lastSeeds ch7_2.val) 16)

noncomputable def quarters : List (List (List ModSixteenShortTile.TileOut)) :=
  [[ch0_0.val, ch0_1.val, ch0_2.val, ch0_3.val], [ch1_0.val, ch1_1.val, ch1_2.val, ch1_3.val], [ch2_0.val, ch2_1.val, ch2_2.val, ch2_3.val], [ch3_0.val, ch3_1.val, ch3_2.val, ch3_3.val], [ch4_0.val, ch4_1.val, ch4_2.val, ch4_3.val], [ch5_0.val, ch5_1.val, ch5_2.val, ch5_3.val], [ch6_0.val, ch6_1.val, ch6_2.val, ch6_3.val], [ch7_0.val, ch7_1.val, ch7_2.val, ch7_3.val]]

noncomputable def chainQ (c q : ℕ) : List ModSixteenShortTile.TileOut := (quarters.getD c []).getD q []

noncomputable def seedsQ (c : ℕ) : ℕ → List ℕ
  | 0 => init c
  | q + 1 => lastSeeds (chainQ c q)

theorem chainQ_eq (c q : ℕ) (hc : c < 8) (hq : q < 4) :
    chainQ c q = ModSixteenShortTile.chain (P (c / 4)) (c % 4) (16 * q) (seedsQ c q) 16 := by
  interval_cases c <;> interval_cases q
  · exact ch0_0.2
  · exact ch0_1.2
  · exact ch0_2.2
  · exact ch0_3.2
  · exact ch1_0.2
  · exact ch1_1.2
  · exact ch1_2.2
  · exact ch1_3.2
  · exact ch2_0.2
  · exact ch2_1.2
  · exact ch2_2.2
  · exact ch2_3.2
  · exact ch3_0.2
  · exact ch3_1.2
  · exact ch3_2.2
  · exact ch3_3.2
  · exact ch4_0.2
  · exact ch4_1.2
  · exact ch4_2.2
  · exact ch4_3.2
  · exact ch5_0.2
  · exact ch5_1.2
  · exact ch5_2.2
  · exact ch5_3.2
  · exact ch6_0.2
  · exact ch6_1.2
  · exact ch6_2.2
  · exact ch6_3.2
  · exact ch7_0.2
  · exact ch7_1.2
  · exact ch7_2.2
  · exact ch7_3.2

theorem last_map (A : ℕ → ℕ → ℕ) (s : ℕ) :
    lastSeeds ((List.range' s 16).map (tileTrue A)) = seedsOf A (s + 16) := by
  unfold lastSeeds
  rw [show (16 : ℕ) = 15 + 1 from rfl, List.range'_concat, List.map_append, List.map_singleton,
    List.getLastD_concat]
  unfold tileTrue
  rw [Nat.one_mul, Nat.add_assoc]

theorem chain_true (c : ℕ) (hc : c < 8) : ∀ q, q < 4 →
    seedsQ c q = seedsOf (Acl c) (16 * q) ∧
      chainQ c q = (List.range' (16 * q) 16).map (tileTrue (Acl c)) := by
  intro q hq
  induction q with
  | zero =>
    have s0 : seedsQ c 0 = seedsOf (Acl c) (16 * 0) := by rw [seedsQ, init_eq c hc]
    refine ⟨s0, ?_⟩
    rw [chainQ_eq c 0 hc hq, s0]
    exact chain_eq (Acl c) (P (c / 4)) (c % 4) (Nat.mod_lt _ (by norm_num)) (tables c hc) (zeros c)
      (small c hc) 16 (16 * 0) (by norm_num)
  | succ q ih =>
    obtain ⟨_, hl⟩ := ih (by omega)
    have s1 : seedsQ c (q + 1) = seedsOf (Acl c) (16 * (q + 1)) := by
      rw [seedsQ, hl, last_map, show 16 * q + 16 = 16 * (q + 1) by ring]
    refine ⟨s1, ?_⟩
    rw [chainQ_eq c (q + 1) hc hq, s1]
    exact chain_eq (Acl c) (P (c / 4)) (c % 4) (Nat.mod_lt _ (by norm_num)) (tables c hc) (zeros c)
      (small c hc) 16 (16 * (q + 1)) (by omega)

/-- Tile `b` of class `c`. -/
noncomputable def tileAt (c b : ℕ) : ModSixteenShortTile.TileOut :=
  (chainQ c (b / 16)).getD (b % 16) ⟨0, 0, []⟩

/-- Packed short-term scores: lower and upper words of tile `b`, class `c`
(1024 lanes of 96 bits, bias `2 ^ 94`). -/
noncomputable def words (c : Fin 8) (b : ℕ) : ℕ × ℕ := ((tileAt c.val b).lo, (tileAt c.val b).hi)

theorem tileAt_eq (c b : ℕ) (hc : c < 8) (hb : b < 64) : tileAt c b = tileTrue (Acl c) b := by
  unfold tileAt
  rw [(chain_true c hc (b / 16) (by omega)).2, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range' (Nat.mod_lt _ (by norm_num)), Option.map_some, Option.getD_some, Nat.one_mul,
    Nat.div_add_mod]


theorem lo_lt (A : ℕ → ℕ → ℕ) (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) (m : ℕ)
    (hm : ModSixteenShortTileLevel.jn m < 2 ^ 24) (k : ℕ) (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    LO A k m < 2 ^ 78 ∧ HI A k m < 2 ^ 78 :=
  ⟨LO_lt (A k) (hb k h1 h7) k m hm, HI_lt (A k) (hb k h1 h7) k m h7 hm⟩

theorem sides_lt (A : ℕ → ℕ → ℕ) (hb : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i, A k i < 2 ^ 17) (m : ℕ)
    (hm : ModSixteenShortTileLevel.jn m < 2 ^ 24) :
    posLo A m < 2 ^ 88 ∧ negLo A m < 2 ^ 88 ∧ posHi A m < 2 ^ 88 ∧ negHi A m < 2 ^ 88 := by
  obtain ⟨l1, h1⟩ := lo_lt A hb m hm 1 le_rfl (by norm_num)
  obtain ⟨l2, h2⟩ := lo_lt A hb m hm 2 (by norm_num) (by norm_num)
  obtain ⟨l3, h3⟩ := lo_lt A hb m hm 3 (by norm_num) (by norm_num)
  obtain ⟨l4, h4⟩ := lo_lt A hb m hm 4 (by norm_num) (by norm_num)
  obtain ⟨l5, h5⟩ := lo_lt A hb m hm 5 (by norm_num) (by norm_num)
  obtain ⟨l6, h6⟩ := lo_lt A hb m hm 6 (by norm_num) (by norm_num)
  obtain ⟨l7, h7⟩ := lo_lt A hb m hm 7 (by norm_num) (by norm_num)
  have : (2 : ℕ) ^ 78 * 704 ≤ 2 ^ 88 := by norm_num
  unfold posLo negLo posHi negHi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem lane_eq (c : ℕ) (hc : c < 8) (i : ℕ) (hi : i ≤ 64283) :
    lane 96 (i % 1024) (tileTrue (Acl c) (i / 1024)).lo = 2 ^ 94 + posLo (Acl c) i - negLo (Acl c) i ∧
      lane 96 (i % 1024) (tileTrue (Acl c) (i / 1024)).hi = 2 ^ 94 + posHi (Acl c) i - negHi (Acl c) i := by
  have bnd : ∀ r < 1024, posLo (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 ∧
      negLo (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 ∧ posHi (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 ∧
      negHi (Acl c) (1024 * (i / 1024) + r) < 2 ^ 88 := fun r hr =>
    sides_lt (Acl c) (small c hc) _ (ModSixteenShortTileLevel.jn_lt _ r (by omega) hr)
  have big : (2 : ℕ) ^ 94 + 2 ^ 88 ≤ 2 ^ 96 := by norm_num
  unfold tileTrue
  dsimp only
  rw [lane_word 96 1024 _ (fun r hr => by have := bnd r hr; omega) (Nat.mod_lt _ (by norm_num)),
    lane_word 96 1024 _ (fun r hr => by have := bnd r hr; omega) (Nat.mod_lt _ (by norm_num)),
    Nat.div_add_mod]
  exact ⟨rfl, rfl⟩

/-- Integer bounds `(lower, upper)` for node `i`, class `c`, scaled by `SD`. -/
def raw (i : ℕ) (c : Fin 8) : ℤ × ℤ :=
  let p := words c (i / 1024)
  ((lane 96 (i % 1024) p.1 : ℤ) - 2 ^ 94, (lane 96 (i % 1024) p.2 : ℤ) - 2 ^ 94)

theorem raw_eq (i : ℕ) (hi : i ≤ 64283) (c : Fin 8) :
    (raw i c).1 = (posLo (Acl c.val) i : ℤ) - negLo (Acl c.val) i ∧
      (raw i c).2 = (posHi (Acl c.val) i : ℤ) - negHi (Acl c.val) i := by
  have hc := c.isLt
  have b := sides_lt (Acl c.val) (small c.val hc) i (ModSixteenShortTileLevel.jn_lt (i / 1024) (i % 1024)
    (by omega) (Nat.mod_lt _ (by norm_num)) |>.trans_le' (by rw [Nat.div_add_mod]))
  obtain ⟨e1, e2⟩ := lane_eq c.val hc i hi
  have w1 : (words c (i / 1024)).1 = (tileTrue (Acl c.val) (i / 1024)).lo := by
    unfold words; rw [tileAt_eq c.val _ hc (by omega)]
  have w2 : (words c (i / 1024)).2 = (tileTrue (Acl c.val) (i / 1024)).hi := by
    unfold words; rw [tileAt_eq c.val _ hc (by omega)]
  have p88 : (2 : ℕ) ^ 88 ≤ 2 ^ 94 := by norm_num
  unfold raw
  dsimp only
  rw [w1, w2, e1, e2]
  constructor
  · rw [Nat.cast_sub (by omega)]; push_cast; ring
  · rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem short_bounds (i : ℕ) (hi : i ≤ 64283) (c : Fin 8) :
    ((raw i c).1 : ℝ) ≤ (SD : ℝ) * mass c.val i ∧ (SD : ℝ) * mass c.val i ≤ ((raw i c).2 : ℝ) := by
  obtain ⟨e1, e2⟩ := raw_eq i hi c
  obtain ⟨b1, b2⟩ := bracket c.val i c.isLt hi
  rw [e1, e2]
  push_cast
  exact ⟨b1, b2⟩

/-- Same shape as the grid bridge: masses of class `residue c` up to `x`. -/
def prefixMass (f : ℕ → ℝ) (a x : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % 16 = a % 16), f n

def residue (c : Fin 8) : ℕ := ![1, 3, 5, 7, 9, 11, 13, 15] c

theorem residue_eq (c : Fin 8) : residue c % 16 = ModSixteenShortCount.res c.val := by
  fin_cases c <;> rfl

theorem short_input (i : ℕ) (hi : i ≤ 64283) (c : Fin 8) :
    let v := ((420 * 4096 * 524288 : ℤ) : ℝ) *
      ∑ n ∈ Finset.range (ModThreeMicroNodes.node (11955180 + 32 * i) + 1) with
        n % 16 = ![1, 3, 5, 7, 9, 11, 13, 15] c % 16, ModThreeLogMass.shortMass 16000000 n
    ((raw i c).1 : ℝ) ≤ v ∧ v ≤ ((raw i c).2 : ℝ) := by
  have e : ((420 * 4096 * 524288 : ℤ) : ℝ) *
      ∑ n ∈ Finset.range (ModThreeMicroNodes.node (11955180 + 32 * i) + 1) with
        n % 16 = ![1, 3, 5, 7, 9, 11, 13, 15] c % 16, ModThreeLogMass.shortMass 16000000 n =
      (SD : ℝ) * mass c.val i := by
    have r := residue_eq c
    unfold residue at r
    unfold mass SD
    rw [r]
    push_cast
    rfl
  dsimp only
  rw [e]
  exact short_bounds i hi c

/-- The same bounds for the short-term sum written as `D S * V`. -/
theorem short_term (i : ℕ) (hi : i ≤ 64283) (c : Fin 8) (V : ModThreeLogSplit.AF)
    (hV : ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough ModThreeLogShort.wheel
      ↑ArithmeticFunction.zeta) ModThreeBasisBins.top * V = 1) :
    let v := (SD : ℝ) * ∑ n ∈ (range (ModThreeMicroNodes.node (11955180 + 32 * i) + 1)).filter
      (fun n => n % 16 = ModSixteenShortCount.res c.val),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n
    ((raw i c).1 : ℝ) ≤ v ∧ v ≤ ((raw i c).2 : ℝ) := by
  have hx := (node_range i hi).2
  have e : ∑ n ∈ (range (ModThreeMicroNodes.node (11955180 + 32 * i) + 1)).filter
      (fun n => n % 16 = ModSixteenShortCount.res c.val),
      (ModThreeLogSplit.D (ModThreeLogSplit.shortFactors (ModThreeLogSplit.rough
        ModThreeLogShort.wheel ↑ArithmeticFunction.zeta) ModThreeBasisBins.top) * V) n = mass c.val i := by
    unfold mass
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ 700000000000 := by
      have := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_range] at this
      have : ModThreeMicroNodes.node (ModSixteenShortTileLevel.jn i) = ModThreeMicroNodes.node (11955180 + 32 * i) := rfl
      omega
    rw [ModThreeLogShort.short_expansion _ (by unfold ModThreeBasisBins.top; norm_num) V hV n hn']
    rfl
  dsimp only
  rw [e]
  exact short_bounds i hi c

end ModSixteenShortTerm
end

noncomputable section
namespace ModSixteenShortMerge
open ModSixteenGridBridge ModSixteenGridShortAdapter

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st0 : PLift (checkTile ModSixteenShortTerm.words 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st1 : PLift (checkTile ModSixteenShortTerm.words 1=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st2 : PLift (checkTile ModSixteenShortTerm.words 2=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st3 : PLift (checkTile ModSixteenShortTerm.words 3=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st4 : PLift (checkTile ModSixteenShortTerm.words 4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st5 : PLift (checkTile ModSixteenShortTerm.words 5=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st6 : PLift (checkTile ModSixteenShortTerm.words 6=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st7 : PLift (checkTile ModSixteenShortTerm.words 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st8 : PLift (checkTile ModSixteenShortTerm.words 8=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st9 : PLift (checkTile ModSixteenShortTerm.words 9=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st10 : PLift (checkTile ModSixteenShortTerm.words 10=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st11 : PLift (checkTile ModSixteenShortTerm.words 11=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st12 : PLift (checkTile ModSixteenShortTerm.words 12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st13 : PLift (checkTile ModSixteenShortTerm.words 13=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st14 : PLift (checkTile ModSixteenShortTerm.words 14=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st15 : PLift (checkTile ModSixteenShortTerm.words 15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st16 : PLift (checkTile ModSixteenShortTerm.words 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st17 : PLift (checkTile ModSixteenShortTerm.words 17=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st18 : PLift (checkTile ModSixteenShortTerm.words 18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st19 : PLift (checkTile ModSixteenShortTerm.words 19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st20 : PLift (checkTile ModSixteenShortTerm.words 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st21 : PLift (checkTile ModSixteenShortTerm.words 21=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st22 : PLift (checkTile ModSixteenShortTerm.words 22=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st23 : PLift (checkTile ModSixteenShortTerm.words 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st24 : PLift (checkTile ModSixteenShortTerm.words 24=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st25 : PLift (checkTile ModSixteenShortTerm.words 25=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st26 : PLift (checkTile ModSixteenShortTerm.words 26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st27 : PLift (checkTile ModSixteenShortTerm.words 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st28 : PLift (checkTile ModSixteenShortTerm.words 28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st29 : PLift (checkTile ModSixteenShortTerm.words 29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st30 : PLift (checkTile ModSixteenShortTerm.words 30=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st31 : PLift (checkTile ModSixteenShortTerm.words 31=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st32 : PLift (checkTile ModSixteenShortTerm.words 32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st33 : PLift (checkTile ModSixteenShortTerm.words 33=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st34 : PLift (checkTile ModSixteenShortTerm.words 34=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st35 : PLift (checkTile ModSixteenShortTerm.words 35=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st36 : PLift (checkTile ModSixteenShortTerm.words 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st37 : PLift (checkTile ModSixteenShortTerm.words 37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st38 : PLift (checkTile ModSixteenShortTerm.words 38=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st39 : PLift (checkTile ModSixteenShortTerm.words 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st40 : PLift (checkTile ModSixteenShortTerm.words 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st41 : PLift (checkTile ModSixteenShortTerm.words 41=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st42 : PLift (checkTile ModSixteenShortTerm.words 42=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st43 : PLift (checkTile ModSixteenShortTerm.words 43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st44 : PLift (checkTile ModSixteenShortTerm.words 44=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st45 : PLift (checkTile ModSixteenShortTerm.words 45=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st46 : PLift (checkTile ModSixteenShortTerm.words 46=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st47 : PLift (checkTile ModSixteenShortTerm.words 47=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st48 : PLift (checkTile ModSixteenShortTerm.words 48=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st49 : PLift (checkTile ModSixteenShortTerm.words 49=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st50 : PLift (checkTile ModSixteenShortTerm.words 50=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st51 : PLift (checkTile ModSixteenShortTerm.words 51=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st52 : PLift (checkTile ModSixteenShortTerm.words 52=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st53 : PLift (checkTile ModSixteenShortTerm.words 53=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st54 : PLift (checkTile ModSixteenShortTerm.words 54=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st55 : PLift (checkTile ModSixteenShortTerm.words 55=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st56 : PLift (checkTile ModSixteenShortTerm.words 56=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st57 : PLift (checkTile ModSixteenShortTerm.words 57=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st58 : PLift (checkTile ModSixteenShortTerm.words 58=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st59 : PLift (checkTile ModSixteenShortTerm.words 59=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st60 : PLift (checkTile ModSixteenShortTerm.words 60=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st61 : PLift (checkTile ModSixteenShortTerm.words 61=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
def st62 : PLift (checkTile ModSixteenShortTerm.words 62=true) := ⟨by decide +kernel⟩

theorem checked (b : ℕ) (hb : b<63) : checkTile ModSixteenShortTerm.words b=true := by
  interval_cases b
  exacts [st0.down,st1.down,st2.down,st3.down,st4.down,st5.down,st6.down,st7.down,st8.down,st9.down,st10.down,st11.down,st12.down,st13.down,st14.down,st15.down,st16.down,st17.down,st18.down,st19.down,st20.down,st21.down,st22.down,st23.down,st24.down,st25.down,st26.down,st27.down,st28.down,st29.down,st30.down,st31.down,st32.down,st33.down,st34.down,st35.down,st36.down,st37.down,st38.down,st39.down,st40.down,st41.down,st42.down,st43.down,st44.down,st45.down,st46.down,st47.down,st48.down,st49.down,st50.down,st51.down,st52.down,st53.down,st54.down,st55.down,st56.down,st57.down,st58.down,st59.down,st60.down,st61.down,st62.down]

theorem raw_eq_adapter : raw ModSixteenShortTerm.words = ModSixteenShortTerm.raw := rfl

theorem raw_input : ShortInput ModSixteenShortTerm.raw := by
  intro i hi c
  rw [xAt_eq i hi]
  exact ModSixteenShortTerm.short_input i hi c

theorem short_input : ShortInput shortBounds :=
  short_input_of_checked ModSixteenShortTerm.words checked raw_input

end ModSixteenShortMerge
end

namespace ModSixteenGridFinal
open ModSixteenGridBridge

theorem tail16 : TailInput := fun a n ha hn => ModSixteenAnalyticTail.frozen_on_tail a n ha hn

theorem tail14 : ModFourteenFiniteBridge.ModFourteenTailInput := fun a n ha hn =>
  ModFourteenAnalyticTail.frozen_on_tail a n ha hn

end ModSixteenGridFinal

theorem Conjectures.Cuts.Task1bf54398bd03ed7c0822bb8a : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x1 ≤ (16 : ℕ) → (12 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x15 ∈ Finset.range (x3 + (1 : ℕ)) with x15 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x15 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :=
  ModSixteenGridBridge.target_1bf54398_of_inputs ModSixteenGridFinal.tail16 ModSixteenGridFinal.tail14
    ModSixteenLongMerge.long16 ModSixteenShortMerge.short_input
