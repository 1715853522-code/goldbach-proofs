import Mathlib
import Main
import Conjectures.Goldbach.BalancedLinearSquareRoot
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DeepPrimeMovingDiagonal
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

local instance (priority := 2000) mathlibComplexDomain : IsDomain ℂ :=
  @IsDomain.of_isSimpleRing ℂ Complex.commRing
    (@DivisionRing.isSimpleRing ℂ Complex.instField.toDivisionRing)

local instance (priority := 2000) mathlibComplexTopologicalRing : IsTopologicalRing ℂ :=
  (@NormedDivisionRing.to_isTopologicalDivisionRing ℂ
    Complex.instNormedField.toNormedDivisionRing).toIsTopologicalRing

local instance (priority := 2000) mathlibComplexContinuousAdd : ContinuousAdd ℂ :=
  mathlibComplexTopologicalRing.toIsSemitopologicalRing.toIsSemitopologicalSemiring.toContinuousAdd

local instance (priority := 2000) mathlibComplexPolishSpace : PolishSpace ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.polishSpace

section BalancedPowerAlignmentSection

open Complex Finset
open GoldbachBalancedLinear.MinorArcs.Spectrum
open scoped Classical

namespace BalancedPowerInverse

private theorem recurrence_size_upper {Z : ℝ} (hZ : 78337≤Z) : (recurrenceSize (1/Z):ℝ)≤Z^5 := by
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hp : 1/((1/Z)/2) = 2*Z := by field_simp
  have heq : 4896*(1/((1/Z)/2))^4 = 78336*Z^4 := by rw [hp]; ring
  simp only [recurrenceSize,Nat.cast_add,Nat.cast_one,heq]
  have hfloor := Nat.floor_le (by positivity : 0≤78336*Z^4)
  calc _ ≤ 78337*Z^4 := by linarith only [hfloor,one_le_pow₀ hz1 (n:=4)]
       _ ≤ Z*Z^4 := mul_le_mul_of_nonneg_right hZ (pow_nonneg hz.le _)
       _ = _ := by ring

set_option maxHeartbeats 650000 in
/-- Degree-one alignment at an explicit density scale. -/
theorem power_monomial_alignment (A d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ P : ℕ, 2 ≤ P →
      ∀ l : ℝ, 80000 ≤ l → 7000 * l ^ B ≤ (P : ℝ) ^ (1 / (d : ℝ)) → ∀ rows : ℕ→Finset ℕ, (∀ n∈Ico P (2*P), rows n ⊆ Ico P (2*P)) →
      (P:ℝ)^2/l^A ≤ ∑ n∈Ico P (2*P),((rows n).card:ℝ) →
      ∀ ε : ℝ, 0≤ε → ε≤1/((P:ℝ)^(1/(d:ℝ)))^2 → ∀ f g : ℕ→ℂ, (∀ n, ‖f n‖=1) → (∀ n, ‖g n‖=1) →
      (∀ n∈Ico P (2*P), ∀ t∈rows n, ‖(f n)^t-(g t)^n‖≤ε) →
      ∃ Q : ℕ, 0<Q ∧ (Q:ℝ)≤l^B ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ S ⊆ Ico P (2*P), ∃ T ⊆ Ico P (2*P),
        (P:ℝ)^2/l^B ≤ ∑ t∈T,((S.filter (fun n => t∈rows n)).card:ℝ) ∧
        (∀ n∈S, ‖(f n)^Q-v^n‖≤l^B*ε/P) ∧ ∀ t∈T, ‖(g t)^Q-v^t‖≤l^B*ε/P := by
  let a := A+1
  let e := a*2+(a*2+1)*(d+1)+1
  have he1 : 1≤e := by dsimp [e]; omega
  have haE : a*2+1≤e := by dsimp [e]; omega
  have hdreal : 1≤(d:ℝ) := by exact_mod_cast hd
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  refine ⟨e*8,?_⟩
  intro P hP l hl hpower rows hrows hmass ε hε hεp f g hf hg hrel
  let S := l^a
  let Z := l^e
  let D := (P:ℝ)^(1/(d:ℝ))
  let M := ⌈D⌉₊
  let H₀ := ⌈48*S^2⌉₊
  let δ := 1/S
  let η := 1/Z
  have hl1 : 1≤l := by linarith
  have hlp : 0<l := by linarith
  have hlZ : l≤Z := by simpa only [pow_one] using pow_le_pow_right₀ hl1 he1
  have hz1 : 1≤Z := hl1.trans hlZ
  have hz : 0<Z := by linarith
  have hs1 : 1≤S := one_le_pow₀ hl1
  have hs : 0<S := by linarith
  have hP1 : 1≤(P:ℝ) := by exact_mod_cast (show 1≤P by omega)
  have hp : 0<(P:ℝ) := by linarith
  have hD1 : 1≤D := Real.one_le_rpow hP1 (by positivity)
  have hD : 0<D := by linarith
  have hδ : 0<δ := one_div_pos.mpr hs
  have hδ1 : δ≤1 := (div_le_one hs).mpr hs1
  have hη : 0<η := one_div_pos.mpr hz
  have hη1 : η≤1 := (div_le_one hz).mpr hz1
  have hB : l^(e*8)=Z^8 := pow_mul ..
  change 7000*l^(e*8)≤D at hpower
  rw [hB] at hpower
  have hZle : Z≤D := calc
    _ ≤ Z^8 := by simpa only [pow_one] using pow_le_pow_right₀ hz1 (by norm_num : 1≤8)
    _ ≤ 7000*Z^8 := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ _ := hpower
  have hHpos : 0<H₀ := Nat.ceil_pos.mpr (by positivity)
  have hSscale : S^2*l≤Z := calc
    _ = l^(a*2+1) := by dsimp only [S]; rw [pow_succ l (a*2),pow_mul l a 2]
    _ ≤ _ := pow_le_pow_right₀ hl1 haE
  have hS2 : S^2≤Z := (le_mul_of_one_le_right (sq_nonneg S) hl1).trans hSscale
  have hH : (H₀:ℝ)≤Z := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤48*S^2)
    change (H₀:ℝ)<_ at hh
    have hs2 : 1≤S^2 := one_le_pow₀ hs1
    calc _ ≤ 49*S^2 := by linarith
         _ ≤ S^2*l := by linarith only [mul_le_mul_of_nonneg_right (show 49≤l by linarith) (sq_nonneg S)]
         _ ≤ _ := hSscale
  have hMlo : D≤(M:ℝ) := Nat.le_ceil D
  have hMhi : (M:ℝ)≤2*D := by have hh := Nat.ceil_lt_add_one hD.le; change (M:ℝ)<_ at hh; linarith
  have hMP : M≤P := Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1 ((div_le_one hdp).mpr hdreal))
  have hreach : P≤M^d := by
    have hdist : D^d=(P:ℝ) := by
      dsimp only [D]; rw [←Real.rpow_natCast,←Real.rpow_mul hp.le,one_div_mul_cancel hdp.ne',Real.rpow_one]
    have hh := pow_le_pow_left₀ hD.le hMlo d
    rw [hdist] at hh; exact_mod_cast hh
  have hscale : 48 ≤ δ^2*(H₀:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (48*S^2)) (sq_nonneg δ)
    change δ^2*(48*S^2)≤δ^2*(H₀:ℝ) at hh
    exact (by dsimp only [δ]; field_simp : (48:ℝ)=δ^2*(48*S^2)).le.trans hh
  have hZeq : Z = S^2*(S^2*l)^(d+1)*l := by simp only [Z,e,S,pow_add,pow_mul,pow_one]
  have hdens : 4*η≤δ*((δ^2/8)^(d+1)*δ) := by
    have hlow : 1/(S^2*l)≤δ^2/8 := calc
      _ ≤ 1/(S^2*8) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg S))
      _ = _ := by dsimp only [δ]; ring
    calc
      _ ≤ l*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = δ*((1/(S^2*l))^(d+1)*δ) := by dsimp only [η,δ]; rw [hZeq,one_div_pow]; field_simp
      _ ≤ _ := by gcongr
  have hrecip : 1/δ^2=S^2 := by simp only [δ,one_div,inv_pow,inv_inv]
  have hsize : (recurrenceSize η:ℝ) ≤ Z^5 := recurrence_size_upper (by linarith)
  have hbud : (recurrenceSize η:ℝ)*(194*H₀*M*ε/δ^2) ≤ 1/18 := by
    calc
      _ = ((recurrenceSize η:ℝ)*H₀*(1/δ^2))*(194*M*ε) := by ring
      _ ≤ (Z^5*Z*Z)*(194*(2*D)*(1/D^2)) := by rw [hrecip]; gcongr
      _ = 388*Z^7/D := by field_simp; ring
      _ ≤ _ := by
        apply (div_le_iff₀ hD).mpr
        have hh := pow_le_pow_right₀ hz1 (by norm_num : 7≤8)
        linarith only [hpower,hh,pow_nonneg hz.le 7]
  have hdense : 2*δ*(P:ℝ)^2 ≤ ∑ n∈Ico P (2*P),((rows n).card:ℝ) := by
    apply le_trans _ hmass
    calc _ ≤ (l*δ)*(P:ℝ)^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ.le) (sq_nonneg _)
         _ = _ := by change l*(1/l^(A+1))*(P:ℝ)^2=(P:ℝ)^2/l^A; rw [pow_succ]; field_simp
  obtain ⟨Q,hQ,hQcap,v,hv,E,hE,T,hT,hcount,frow,gcol⟩ := monomial_alignment (by omega : 0<P) hHpos
    (by exact_mod_cast hH.trans (hZle.trans hMlo)) hMP hreach rows hrows hδ hδ1 hη hη1 hε hdense hscale hdens hbud f g hf hg hrel
  let count := ∑ t∈T,((E.filter (fun n => t∈rows n)).card:ℝ)
  have hc : 0≤count := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hQ6 : (Q:ℝ)≤Z^6 := (Nat.cast_le.mpr hQcap).trans (by
    rw [Nat.cast_mul]; exact (mul_le_mul hH hsize (Nat.cast_nonneg _) hz.le).trans_eq (by ring))
  have h68 := pow_le_pow_right₀ hz1 (by norm_num : 6≤8)
  have hcount' : (P:ℝ)^2/Z^8 ≤ count := by
    have hn : 4/Z≤δ^2*(δ^2/8)^(d+1) := calc
      _ = 4*η := by dsimp only [η]; ring
      _ ≤ _ := hdens
      _ = _ := by ring
    have he := ((mul_le_mul_of_nonneg_right hn (sq_nonneg (P:ℝ))).trans hcount).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ)≤2)) hc)
    have hz6 : (P:ℝ)^2 ≤ Z^6*count := by
      have hh := mul_le_mul_of_nonneg_left he hz.le
      change Z*(4/Z*P^2)≤Z*(2*Z^5*count) at hh
      have heq : Z*(4/Z*P^2)=4*(P:ℝ)^2 := by field_simp
      rw [heq] at hh
      linarith only [hh,sq_nonneg (P:ℝ)]
    apply (div_le_iff₀ (pow_pos hz _)).mpr
    exact hz6.trans ((mul_le_mul_of_nonneg_right h68 hc).trans_eq (by ring))
  have htol : 770*Q*ε/(δ^2*P) ≤ Z^8*ε/P := calc
    _ = (770*(Q:ℝ)*(1/δ^2))*ε/P := by ring
    _ ≤ (Z*Z^6*Z)*ε/P := by rw [hrecip]; gcongr; linarith
    _ = _ := by ring
  change ∃ Q : ℕ, 0<Q ∧ (Q:ℝ)≤l^(e*8) ∧ _
  refine ⟨Q,hQ,hQ6.trans (h68.trans_eq hB.symm),v,hv,E,hE,T,hT,?_,?_,?_⟩
  · simpa only [←hB] using hcount'
  · intro n hn; exact (frow n hn).trans (htol.trans_eq (by rw [←hB]))
  · intro t ht; exact (gcol t ht).trans (htol.trans_eq (by rw [←hB]))

private theorem incidence_rows {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (r : ι→κ→Prop) [DecidableRel r] : ((S ×ˢ T).filter (fun p => r p.1 p.2)).card = ∑ i∈S,(T.filter (r i)).card := by
  simp only [card_eq_sum_ones,sum_filter,sum_product]

private theorem incidence_columns {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (r : ι→κ→Prop) [DecidableRel r] : ((S ×ˢ T).filter (fun p => r p.1 p.2)).card = ∑ j∈T,(S.filter (fun i => r i j)).card := by
  simp only [card_eq_sum_ones,sum_filter,sum_product_right]

private theorem shared_centers {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (block : ι→κ) (P : κ→Finset ℂ) (good : ι→ℂ→Prop) {K : ℝ}
    (hcount : ∀ y∈I.image block, ((P y).card:ℝ) ≤ K)
    (hcover : ∀ i ∈ I, ∃ z ∈ P (block i), good i z) :
    ∃ v : κ→ℂ, (∀ y∈I.image block, v y∈P y) ∧
      (I.card:ℝ) ≤ K*((I.filter (fun i => good i (v (block i)))).card:ℝ) := by
  let Y := I.image block
  let G := fun y => I.filter (fun i => block i=y)
  let hit := fun y z => (G y).filter (fun i => good i z)
  have choose_one (y : κ) : ∃ w : ℂ, y∈Y → w∈P y ∧ ∀ z∈P y, (hit y z).card ≤ (hit y w).card := by
    by_cases hy : y∈Y
    · obtain ⟨i,hi,he⟩ := mem_image.mp hy
      obtain ⟨u,hu,_⟩ := hcover i hi
      rw [he] at hu
      obtain ⟨w,hw,hm⟩ := (P y).exists_max_image (fun z => (hit y z).card) ⟨u,hu⟩
      exact ⟨w,fun _ => ⟨hw,hm⟩⟩
    · exact ⟨1,fun h => (hy h).elim⟩
  choose v hv using choose_one
  let E := I.filter (fun i => good i (v (block i)))
  have heq (y : κ) : hit y (v y) = E.filter (fun i => block i=y) := by
    ext i
    by_cases he : block i=y <;> simp [hit,G,E,he]
  have hrow (y : κ) (hy : y∈Y) : ((G y).card:ℝ) ≤ K*((E.filter (fun i => block i=y)).card:ℝ) := by
    have hsub : G y ⊆ (P y).biUnion (hit y) := by
      intro i hi
      obtain ⟨hI,hg⟩ := mem_filter.mp hi
      obtain ⟨w,hw,hh⟩ := hcover i hI
      rw [hg] at hw
      exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hi,hh⟩⟩
    have hraw : (G y).card ≤ (P y).card * (hit y (v y)).card := calc
      _ ≤ ∑ z ∈ P y, (hit y z).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _z ∈ P y, (hit y (v y)).card := sum_le_sum (hv y hy).2
      _ = _ := by simp
    rw [←heq]
    exact (Nat.cast_le.mpr hraw).trans ((by simp only [Nat.cast_mul] : (((P y).card*(hit y (v y)).card:ℕ):ℝ) =
      ((P y).card:ℝ)*((hit y (v y)).card:ℝ)).le.trans (mul_le_mul_of_nonneg_right (hcount y hy) (Nat.cast_nonneg _)))
  have hIn : I.card=∑ y ∈ Y,(G y).card := card_eq_sum_card_image block I
  have hE : E.card=∑ y ∈ Y,(E.filter (fun i => block i=y)).card :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem block (mem_filter.mp hi).1)
  refine ⟨v,fun y hy => (hv y hy).1,?_⟩
  change (I.card:ℝ) ≤ K*(E.card:ℝ)
  rw [hIn,hE,Nat.cast_sum,Nat.cast_sum,mul_sum]
  exact sum_le_sum hrow

private theorem choose_phase_lists {P : ℕ} (E : Finset (ℕ×ℕ)) (hE : E ⊆ Ico P (2*P) ×ˢ Ico P (2*P))
    (F G : ℕ→Finset ℂ) {K ε : ℝ} (hK : 0≤K) (hF : ∀ n∈Ico P (2*P), ((F n).card:ℝ)≤K)
    (hG : ∀ n∈Ico P (2*P), ((G n).card:ℝ)≤K) (hFu : ∀ n, ∀ w∈F n, ‖w‖=1) (hGu : ∀ n, ∀ w∈G n, ‖w‖=1)
    (hedge : ∀ p∈E, ∃ u∈F p.1, ∃ v∈G p.2, ‖u^p.2-v^p.1‖≤ε) :
    ∃ f g : ℕ→ℂ, (∀ n, ‖f n‖=1) ∧ (∀ n, ‖g n‖=1) ∧ ∃ D ⊆ E, (E.card:ℝ)≤K^2*D.card ∧
      ∀ p∈D, f p.1∈F p.1 ∧ g p.2∈G p.2 ∧ ‖(f p.1)^p.2-(g p.2)^p.1‖≤ε := by
  let valid := fun (p : ℕ×ℕ) (u : ℂ) => ∃ v∈G p.2, ‖u^p.2-v^p.1‖≤ε
  have hc (n : ℕ) (hn : n∈E.image Prod.fst) : ((F n).card:ℝ)≤K := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hF _ (mem_product.mp (hE hp)).1
  obtain ⟨f₀,hf₀,h₁⟩ := shared_centers E Prod.fst F valid hc hedge
  let B := E.filter (fun p => valid p (f₀ p.1))
  let valid' := fun (p : ℕ×ℕ) (v : ℂ) => ‖(f₀ p.1)^p.2-v^p.1‖≤ε
  have hc' (n : ℕ) (hn : n∈B.image Prod.snd) : ((G n).card:ℝ)≤K := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hG _ (mem_product.mp (hE (mem_filter.mp hp).1)).2
  obtain ⟨g₀,hg₀,h₂⟩ := shared_centers B Prod.snd G valid' hc' (fun p hp => (mem_filter.mp hp).2)
  let D := B.filter (fun p => valid' p (g₀ p.2))
  let f := fun n => if n∈E.image Prod.fst then f₀ n else 1
  let g := fun n => if n∈B.image Prod.snd then g₀ n else 1
  have hf (n : ℕ) : ‖f n‖=1 := by
    by_cases h : n∈E.image Prod.fst
    · simpa only [f,ite_eq_left h] using hFu n _ (hf₀ n h)
    · simp only [f,ite_eq_right h,norm_one]
  have hg (n : ℕ) : ‖g n‖=1 := by
    by_cases h : n∈B.image Prod.snd
    · simpa only [g,ite_eq_left h] using hGu n _ (hg₀ n h)
    · simp only [g,ite_eq_right h,norm_one]
  refine ⟨f,g,hf,hg,D,(filter_subset ..).trans (filter_subset ..),?_,?_⟩
  · have h1 : (E.card:ℝ)≤K*B.card := by
      apply h₁.trans_eq
      apply congrArg (fun s : Finset (ℕ×ℕ) => K*(s.card:ℝ))
      ext p; simp only [B,mem_filter]
    have h2 : (B.card:ℝ)≤K*D.card := by
      apply h₂.trans_eq
      apply congrArg (fun s : Finset (ℕ×ℕ) => K*(s.card:ℝ))
      ext p; simp only [D,mem_filter]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans_eq (by ring))
  · intro p hp
    obtain ⟨hB,hv⟩ := mem_filter.mp hp
    have hE' := (mem_filter.mp hB).1
    have hF' := mem_image_of_mem Prod.fst hE'
    have hG' := mem_image_of_mem Prod.snd hB
    simpa only [f,g,ite_eq_left hF',ite_eq_left hG'] using And.intro (hf₀ _ hF') (And.intro (hg₀ _ hG') hv)

/-- Each dilation may have a short list of possible phases before alignment. -/
theorem power_phase_list_alignment (A J d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ P : ℕ, 2 ≤ P →
      ∀ l : ℝ, 80000 ≤ l → 7000 * l ^ B ≤ (P : ℝ) ^ (1 / (d : ℝ)) → ∀ E : Finset (ℕ×ℕ), E ⊆ Ico P (2*P) ×ˢ Ico P (2*P) →
      (P:ℝ)^2/l^A ≤ E.card → ∀ F G : ℕ→Finset ℂ,
      (∀ n∈Ico P (2*P), ((F n).card:ℝ)≤l^J) → (∀ n∈Ico P (2*P), ((G n).card:ℝ)≤l^J) →
      (∀ n, ∀ w∈F n, ‖w‖=1) → (∀ n, ∀ w∈G n, ‖w‖=1) → ∀ ε : ℝ, 0≤ε → ε≤1/((P:ℝ)^(1/(d:ℝ)))^2 →
      (∀ p∈E, ∃ u∈F p.1, ∃ v∈G p.2, ‖u^p.2-v^p.1‖≤ε) →
      ∃ Q : ℕ, 0<Q ∧ (Q:ℝ)≤l^B ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ D ⊆ E, (P:ℝ)^2/l^B ≤ D.card ∧
      ∃ f g : ℕ→ℂ, ∀ p∈D, f p.1∈F p.1 ∧ g p.2∈G p.2 ∧ ‖(f p.1)^p.2-(g p.2)^p.1‖≤ε ∧
        ‖(f p.1)^Q-v^p.1‖≤l^B*ε/P ∧ ‖(g p.2)^Q-v^p.2‖≤l^B*ε/P := by
  obtain ⟨B,h⟩ := power_monomial_alignment (A+J*2) d hd
  refine ⟨B,?_⟩
  intro P hP l hlarge hpower E hsub hmass F G hF hG hFu hGu ε hε heps hE
  have hl : 0 < l := by linarith
  have hal := h P hP l hlarge hpower
  obtain ⟨f,g,hf,hg,C,hC,hcap,hphase⟩ := choose_phase_lists E hsub F G (pow_nonneg hl.le J) hF hG hFu hGu hE
  let I := Ico P (2*P)
  let row := fun n => I.filter (fun t => (n,t)∈C)
  have hCsub := hC.trans hsub
  have he : (I ×ˢ I).filter (fun p => p∈C)=C := by
    ext p; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hp => hCsub hp
  have hc : C.card=∑ n∈I,(row n).card := by
    have hh := incidence_rows I I (fun n t => (n,t)∈C)
    simpa only [Prod.mk.eta,he] using hh
  have hbig : (P:ℝ)^2/l^(A+J*2) ≤ C.card := calc
    _ = ((P:ℝ)^2/l^A)/(l^J)^2 := by rw [pow_add,pow_mul]; ring
    _ ≤ (E.card:ℝ)/(l^J)^2 := div_le_div_of_nonneg_right hmass (sq_nonneg _)
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (pow_pos hl _))).mpr (by linarith only [hcap])
  have hdense : (P:ℝ)^2/l^(A+J*2) ≤ ∑ n∈I,((row n).card:ℝ) := by
    have hh : (C.card:ℝ)=∑ n∈I,((row n).card:ℝ) := by exact_mod_cast hc
    exact hbig.trans_eq hh
  obtain ⟨Q,hQ,hQb,v,hv,S,hS,T,hT,hsize,houtF,houtG⟩ := hal row (fun _ _ => filter_subset ..) hdense ε hε heps f g hf hg
    (fun n _ t ht => (hphase (n,t) (mem_filter.mp ht).2).2.2)
  let D := (S ×ˢ T).filter (fun p => p∈C)
  have hcard : D.card = ∑ t∈T,(S.filter (fun n => t∈row n)).card := by
    have heq (t : ℕ) (ht : t∈T) : S.filter (fun n => (n,t)∈C)=S.filter (fun n => t∈row n) := by
      exact filter_congr (fun n _ => ⟨fun h => mem_filter.mpr ⟨hT ht,h⟩,fun h => (mem_filter.mp h).2⟩)
    calc _ = ∑ t∈T,(S.filter (fun n => (n,t)∈C)).card := incidence_columns S T (fun n t => (n,t)∈C)
         _ = _ := sum_congr rfl (fun t ht => congrArg card (heq t ht))
  refine ⟨Q,hQ,hQb,v,hv,D,(fun p hp => hC (mem_filter.mp hp).2),?_,f,g,?_⟩
  · rw [hcard,Nat.cast_sum]; exact hsize
  · intro p hp
    obtain ⟨hprod,hmem⟩ := mem_filter.mp hp
    obtain ⟨hf',hg',hpair⟩ := hphase p hmem
    exact ⟨hf',hg',hpair,houtF p.1 (mem_product.mp hprod).1,houtG p.2 (mem_product.mp hprod).2⟩

private def cellStarts (E : Finset ℕ) (M H Z a : ℕ) :=
  E.filter (fun x => Z ≤ a*x+4*(M*H) ∧ a*x ≤ Z+5*(M*H))

private theorem same_cell_distance {a b H : ℕ} (hH : 0 < H) (he : a/H=b/H) : Nat.dist a b<H := by
  have h₁ := Nat.mod_add_div a H
  have h₂ := Nat.mod_add_div b H
  rw [he] at h₁
  rw [Nat.dist]
  have := Nat.mod_lt a hH; have := Nat.mod_lt b hH; omega

private theorem separated_diameter {H k : ℕ} (hH : 0 < H) {S : Finset ℕ} (hs : Separated H S)
    (hdiam : ∀ s∈S, ∀ x∈S, x ≤ s+k*H) : S.card ≤ k+1 := by
  by_cases hne : S.Nonempty
  · let s := S.min' hne
    have hmin : s∈S := S.min'_mem hne
    let cell := fun x : ℕ => x/H
    have hinj : Set.InjOn cell (↑S : Set ℕ) := by
      intro x hx u hu he
      have hb := same_cell_distance hH he
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · rw [Nat.dist_eq_sub_of_le h.le] at hb; have := hs x hx u hu h; omega
      · rw [Nat.dist_eq_sub_of_le_right h.le] at hb; have := hs u hu x hx h; omega
    have hsub : S.image cell ⊆ Icc (s/H) (s/H+k) := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      have h := Nat.div_le_div_right (hdiam s hmin x hx) (c:=H)
      rw [Nat.add_mul_div_right _ _ hH] at h
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (S.min'_le x hx),h⟩
    have h := card_le_card hsub
    rw [card_image_of_injOn hinj,Nat.card_Icc] at h; omega
  · simp [not_nonempty_iff_eq_empty.mp hne]



private theorem cell_count {E : Finset ℕ} {H M a Z : ℕ} (hH : 0 < H) (hM : 0 < M) (ha : M ≤ a)
    (hsep : Separated H E) : (cellStarts E M H Z a).card ≤10 := by
  let S := cellStarts E M H Z a
  have hs : Separated H S := fun x hx u hu => hsep x (mem_filter.mp hx).1 u (mem_filter.mp hu).1
  apply separated_diameter (k:=9) hH hs
  intro s hsm x hxm
  have hl := (mem_filter.mp hsm).2.1
  have hu := (mem_filter.mp hxm).2.2
  apply Nat.le_of_mul_le_mul_left _ (hM.trans_le ha)
  calc
    a*x ≤ Z+5*(M*H) := hu
    _ ≤ (a*s+4*(M*H))+5*(M*H) := Nat.add_le_add_right hl _
    _ = a*s+9*(M*H) := by ring
    _ ≤ a*s+9*(a*H) := Nat.add_le_add_left (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right H ha)) _
    _ = _ := by ring

private theorem projected_cell_count {M H Z : ℕ} {E : Finset ℕ} (hM : 0 < M) (hH : 0 < H) (hsep : Separated H E)
    (R : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (hrows : ∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H Z p.1.2 ∧ p.2.1∈cellStarts E M H Z p.2.2) :
    R.card ≤ 100*(R.image (fun p => (p.1.2,p.2.2))).card := by
  let proj := fun p : (ℕ×ℕ)×(ℕ×ℕ) => (p.1.2,p.2.2)
  let D := R.image proj
  let fiber := fun s => R.filter (fun p => proj p=s)
  have hc (s : ℕ×ℕ) (hs : s∈D) : (fiber s).card ≤100 := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hs
    have h₁ := (hrows p hp).1
    have h₂ := (hrows p hp).2.1
    have hM₁ : M ≤ s.1 := by rw [←he]; exact (mem_Ico.mp h₁).1
    have hM₂ : M ≤ s.2 := by rw [←he]; exact (mem_Ico.mp h₂).1
    let pos := fun p : (ℕ×ℕ)×(ℕ×ℕ) => (p.1.1,p.2.1)
    have hinj : Set.InjOn pos (↑(fiber s) : Set _) := by
      intro p hp u hu heq
      have h := (mem_filter.mp hp).2.trans (mem_filter.mp hu).2.symm
      change (p.1.1,p.2.1)=(u.1.1,u.2.1) at heq
      change (p.1.2,p.2.2)=(u.1.2,u.2.2) at h
      obtain ⟨hx,hy⟩ := Prod.mk.inj heq
      obtain ⟨ha,hb⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.ext hx ha) (Prod.ext hy hb)
    have hmap : (fiber s).image pos ⊆ cellStarts E M H Z s.1 ×ˢ cellStarts E M H Z s.2 := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨hR,heq⟩ := mem_filter.mp hu
      rw [←heq]
      exact mem_product.mpr (hrows u hR).2.2
    have h := card_le_card hmap
    rw [card_image_of_injOn hinj,card_product] at h
    exact h.trans (Nat.mul_le_mul (cell_count hH hM hM₁ hsep) (cell_count hH hM hM₂ hsep))
  rw [card_eq_sum_card_image proj R]
  exact (sum_le_sum hc).trans_eq (by simp [D,proj,Nat.mul_comm])

/-- A populated upper grid cell supplies one phase and many incidences at the larger scale. -/
theorem power_scale_up_cell (A d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ M : ℕ, 2 ≤ M →
      ∀ l : ℝ, 80000 ≤ l → 7000 * l ^ B ≤ (M : ℝ) ^ (1 / (d : ℝ)) → ∀ H Z : ℕ, 0 < H → ∀ E : Finset ℕ, Separated H E →
      ∀ z : ℕ→ℂ, (∀ x∈E, ‖z x‖=1) → ∀ ε : ℝ, 0 ≤ε → ε ≤1/((M:ℝ)^(1/(d:ℝ)))^2 →
      ∀ R : Finset ((ℕ×ℕ)×(ℕ×ℕ)), (M:ℝ)^2/l^A ≤ R.card →
      (∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H Z p.1.2 ∧
        p.2.1∈cellStarts E M H Z p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤ε) →
      ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤l^B ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ D ⊆ Ico M (2*M),
        (M:ℝ)/l^B ≤ D.card ∧ ∀ a∈D, ∃ x∈cellStarts E M H Z a, ‖(z x)^Q-v^a‖≤l^B*ε/M := by
  obtain ⟨B,h⟩ := power_phase_list_alignment (A+1) 1 d hd
  refine ⟨B,?_⟩
  intro M hM l hlarge hpower H Z hH E hs z hz ε hε heps R hsize hpair
  let I := Ico M (2*M)
  have hlog : 100 ≤ l := by linarith
  have hbig := h M hM l hlarge hpower
  have hl : 0 < l := by linarith
  have hm : 0 <(M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  let proj := fun p : (ℕ×ℕ)×(ℕ×ℕ) => (p.1.2,p.2.2)
  let F := fun a => (cellStarts E M H Z a).image z
  let C := R.image proj
  have hC : C ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(hpair r hr).1,(hpair r hr).2.1⟩
  have hcap : R.card ≤ 100*C.card := projected_cell_count (by omega : 0 < M) hH hs R (by
    intro p hp; obtain ⟨ha,hb,hx,hy,_⟩ := hpair p hp; exact ⟨ha,hb,hx,hy⟩)
  have hdense : (M:ℝ)^2/l^(A+1) ≤ C.card := by
    apply (div_le_iff₀ (pow_pos hl _)).mpr
    have hbound := (div_le_iff₀ (pow_pos hl _)).mp hsize
    have hh := mul_le_mul (by exact_mod_cast hcap : (R.card:ℝ) ≤100*C.card) (le_refl (l^A)) (pow_nonneg hl.le _) (by positivity)
    have hfactor := mul_le_mul_of_nonneg_right hlog (mul_nonneg (Nat.cast_nonneg C.card) (pow_nonneg hl.le A))
    rw [pow_succ l A]; linarith only [hbound,hh,hfactor]
  have hcount (a : ℕ) (ha : a∈I) : ((F a).card:ℝ) ≤l^1 := by
    have h₁ : (F a).card ≤ 10 := card_image_le.trans (cell_count hH (by omega : 0 < M) (mem_Ico.mp ha).1 hs)
    rw [pow_one]
    exact (Nat.cast_le.mpr h₁).trans (by change (10:ℝ) ≤ l; linarith)
  have hunit (a : ℕ) (v : ℂ) (hv : v∈F a) : ‖v‖=1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact hz x (mem_filter.mp hx).1
  obtain ⟨Q,hQ,hQb,v,hv,T,hT,hTsize,f,g,hph⟩ := hbig C hC hdense F F hcount hcount hunit hunit ε hε heps (by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,hx,hy,hphase⟩ := hpair r hr
    exact ⟨z r.1.1,mem_image_of_mem z hx,z r.2.1,mem_image_of_mem z hy,hphase⟩)
  let D := T.image Prod.fst
  have hsub : D ⊆ I := by intro a ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp ha; exact (mem_product.mp (hC (hT hp))).1
  have hbox : T ⊆ D ×ˢ I := fun p hp => mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,(mem_product.mp (hC (hT hp))).2⟩
  have hnum : T.card ≤ D.card*M := by have h := card_le_card hbox; rw [card_product,show I.card=M by dsimp only [I]; rw [Nat.card_Ico]; omega] at h; exact h
  refine ⟨Q,hQ,hQb,v,hv,D,hsub,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hm
    have hh := hTsize.trans (by exact_mod_cast hnum : (T.card:ℝ) ≤ D.card*M)
    calc _ = (M:ℝ)^2/l^B := by ring
         _ ≤ _ := hh
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hf,_,_,hal,_⟩ := hph p hp
    obtain ⟨x,hx,he⟩ := mem_image.mp hf
    exact ⟨x,hx,he ▸ hal⟩

private theorem fiber_collision {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (bucket : ι→κ)
    (Y : Finset κ) (hb : ∀ i∈S, bucket i∈Y) :
    S.card^2 ≤ Y.card*((S ×ˢ S).filter (fun p => bucket p.1=bucket p.2)).card := by
  let T := (S ×ˢ S).filter (fun p => bucket p.1=bucket p.2)
  let G := fun b => S.filter (fun e => bucket e=b)
  have h1 : S.card=∑ b ∈ Y,(G b).card := card_eq_sum_card_fiberwise hb
  have hmap (p : ι×ι) (hp : p∈T) : bucket p.1∈Y := hb p.1 (mem_product.mp (mem_filter.mp hp).1).1
  have hgroup (b : κ) : T.filter (fun p => bucket p.1=b) = G b ×ˢ G b := by
    ext p
    simp only [T,G,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,h⟩,he⟩
      exact ⟨⟨h₁,he⟩,h₂,h.symm.trans he⟩
    · rintro ⟨⟨h₁,he⟩,h₂,hf⟩
      exact ⟨⟨⟨h₁,h₂⟩,he.trans hf.symm⟩,he⟩
  have h2 : T.card=∑ b ∈ Y,(G b).card^2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    exact sum_congr rfl (fun b _ => by rw [hgroup,card_product,pow_two])
  have hcs := sum_mul_sq_le_sq_mul_sq (Y) (fun _ => (1:ℕ)) (fun b => (G b).card)
  change S.card^2 ≤ Y.card*T.card
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,←h1,←h2] using hcs

private theorem large_fibers {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (g : ι→κ)
    (Y : Finset κ) (hY : ∀ i∈S, g i∈Y) {t u : ℝ} (ht : 0 ≤ t)
    (hu : ∀ k∈Y, ((S.filter (fun i => g i=k)).card:ℝ) ≤ u) :
    let rich := Y.filter (fun k => t ≤((S.filter (fun i => g i=k)).card:ℝ))
    (S.card:ℝ) ≤ (Y.card:ℝ)*t+(rich.card:ℝ)*u := by
  let f := fun k => ((S.filter (fun i => g i=k)).card:ℝ)
  let rich := Y.filter (fun k => t ≤ f k)
  have hc : (S.card:ℝ) = ∑ k∈Y,f k := by dsimp only [f]; exact_mod_cast card_eq_sum_card_fiberwise hY
  have h₁ : (∑ k∈rich, f k) ≤ (rich.card:ℝ)*u := calc
    _ ≤ ∑ _k∈rich,u := sum_le_sum (fun k hk => hu k (mem_filter.mp hk).1)
    _ = _ := by rw [sum_const,nsmul_eq_mul]
  have h₂ : (∑ k∈Y \ rich, f k) ≤ (Y.card:ℝ)*t := calc
    _ ≤ ∑ _k∈Y \ rich,t := sum_le_sum (fun k hk => (lt_of_not_ge (fun h =>
      (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,h⟩))).le)
    _ = ((Y \ rich).card:ℝ)*t := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) ht
  rw [hc,←sum_sdiff (f:=f) (show rich⊆Y from filter_subset ..)]
  exact add_le_add h₂ h₁

private def crossEdge (p : (ℕ×ℕ)×(ℕ×ℕ)) : (ℕ×ℕ)×(ℕ×ℕ) := ((p.1.1,p.2.2),(p.2.1,p.1.2))

private theorem upper_products {M H a c x u y : ℕ} (ha : a <2*M) (hc : c <2*M)
    (hx : x ≤ a*y+H) (hu : c*y ≤ u+H) : c*x ≤ a*u+4*(M*H) := by
  calc
    _ ≤ c*(a*y+H) := Nat.mul_le_mul_left _ hx
    _ = a*(c*y)+c*H := by ring
    _ ≤ a*(u+H)+c*H := Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
    _ = a*u+(a+c)*H := by ring
    _ ≤ _ := Nat.add_le_add_left ((Nat.mul_le_mul_right H (show a+c ≤4*M by omega)).trans_eq (by ring)) _

private theorem full_cell_capacity {M H Z : ℕ} {E : Finset ℕ} (hM : 0 < M) (hH : 0 < H) (hs : Separated H E)
    (R : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (hdata : ∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H Z p.1.2 ∧ p.2.1∈cellStarts E M H Z p.2.2) :
    R.card ≤100*M^2 := by
  let C := R.image (fun p => (p.1.2,p.2.2))
  let I := Ico M (2*M)
  have hsub : C ⊆ I ×ˢ I := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact mem_product.mpr ⟨(hdata p hp).1,(hdata p hp).2.1⟩
  have hh := card_le_card hsub
  have hI : I.card=M := by dsimp only [I]; rw [Nat.card_Ico]; omega
  rw [card_product,hI,←sq] at hh
  exact (projected_cell_count hM hH hs R hdata).trans (Nat.mul_le_mul_left _ hh)

/-- Crossed pairs of incidences occupy many upper cells with a dense projection onto the dilation indices. -/
theorem populated_cells_at {M H N G A : ℕ} (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hG : 0 < G)
    {l : ℝ} (hl : 100 ≤ l) (hGlog : (G:ℝ) ≤l^A)
    (E Y : Finset ℕ) (hsep : Separated H E) (hx : ∀ x∈E, x ≤ N*G*H) (hY : Y.card ≤ N*G)
    (S : Finset (ℕ×ℕ)) (hS : S ⊆ E ×ˢ Ico M (2*M))
    (hsize : (N:ℝ)*M/l^A ≤ S.card) (base : ℕ×ℕ→ℕ) (hbase : ∀ p∈S, base p∈Y)
    (z v : ℕ→ℂ) (ε : ℝ) (hedge : ∀ p∈S, p.1 ≤ p.2*base p+H ∧ p.2*base p ≤ p.1+H ∧ ‖(z p.1)^p.2-v (base p)‖≤ε) :
    ∃ J ⊆ range (2*N*G+1), (N:ℝ)/(200*(l^A)^3) ≤ J.card ∧ ∀ k∈J,
      ∃ R : Finset ((ℕ×ℕ)×(ℕ×ℕ)), (M:ℝ)^2/l^(A*4+2) ≤ R.card ∧
      ∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H (k*(M*H)) p.1.2 ∧
        p.2.1∈cellStarts E M H (k*(M*H)) p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤2*ε := by
  let D := l^A
  let W := M*H
  let pairs := (S ×ˢ S).filter (fun p => base p.1=base p.2)
  let R := pairs.image crossEdge
  let idx := fun p : (ℕ×ℕ)×(ℕ×ℕ) => p.1.2*p.1.1/W
  let K := range (2*N*G+1)
  let B := fun k => R.filter (fun p => idx p=k)
  let t := (M:ℝ)^2/l^(A*4+2)
  let J := K.filter (fun k => t ≤((B k).card:ℝ))
  change 100 ≤ l at hl
  have hD : 0 < D := pow_pos (by linarith : 0 < l) _
  have hm : 0 <(M:ℝ) := by exact_mod_cast hM
  have hn : 0 <(N:ℝ) := by exact_mod_cast hN
  have hW : 0 < W := Nat.mul_pos hM hH
  have hinj : Function.Injective crossEdge := fun p u h => (congrArg crossEdge h : crossEdge (crossEdge p)=crossEdge (crossEdge u))
  have hR : R.card=pairs.card := card_image_of_injective _ hinj
  have hcnt : (S.card:ℝ)^2 ≤ (N:ℝ)*D*R.card := by
    have h : S.card^2 ≤ Y.card*R.card := hR ▸ fiber_collision S base Y hbase
    have hY' : (Y.card:ℝ) ≤ N*D := (by exact_mod_cast hY : (Y.card:ℝ) ≤(N:ℝ)*G).trans
      (mul_le_mul_of_nonneg_left hGlog hn.le)
    exact (by exact_mod_cast h : (S.card:ℝ)^2 ≤ (Y.card:ℝ)*R.card).trans (mul_le_mul_of_nonneg_right hY' (Nat.cast_nonneg _))
  have hlower : (N:ℝ)*M^2/D^3 ≤ R.card := by
    have hs1 := (pow_le_pow_left₀ (by positivity) hsize 2).trans hcnt
    change ((N:ℝ)*M/D)^2 ≤ (N:ℝ)*D*R.card at hs1
    have hsq := mul_le_mul_of_nonneg_right hs1 (sq_nonneg D)
    have he : ((N:ℝ)*M/D)^2*D^2=(N:ℝ)^2*M^2 := by field_simp
    rw [he] at hsq
    apply (div_le_iff₀ (pow_pos hD _)).mpr
    apply le_of_mul_le_mul_left _ hn
    linarith only [hsq]
  have hdetails (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈R) :
      p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H (idx p*W) p.1.2 ∧
        p.2.1∈cellStarts E M H (idx p*W) p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤2*ε := by
    obtain ⟨⟨⟨x,a⟩,u,c⟩,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hpr,he⟩ := mem_filter.mp hr
    obtain ⟨hea,hec⟩ := mem_product.mp hpr
    obtain ⟨hex,ha⟩ := mem_product.mp (hS hea)
    obtain ⟨heu,hc⟩ := mem_product.mp (hS hec)
    obtain ⟨hax,hxa,hza⟩ := hedge _ hea
    obtain ⟨hcu,huc,hzc⟩ := hedge _ hec
    change base (x,a)=base (u,c) at he
    simp only at hax hxa hza hcu huc hzc
    rw [he] at hax hxa hza
    have hxy := upper_products (mem_Ico.mp ha).2 (mem_Ico.mp hc).2 hax huc
    have hyx := upper_products (mem_Ico.mp hc).2 (mem_Ico.mp ha).2 hcu hxa
    let s := c*x/W*W
    have hlo : s ≤ c*x := Nat.div_mul_le_self _ _
    have hhi : c*x ≤ s+W := by
      have he := Nat.mod_add_div (c*x) W
      have ht := Nat.mod_lt (c*x) hW
      dsimp only [s]; rw [Nat.mul_comm _ W]; omega
    change c∈Ico M (2*M) ∧ a∈Ico M (2*M) ∧ x∈cellStarts E M H s c ∧ u∈cellStarts E M H s a ∧ _
    refine ⟨hc,ha,mem_filter.mpr ⟨hex,by change s ≤ c*x+4*W; omega,by change c*x ≤ s+5*W; omega⟩,
      mem_filter.mpr ⟨heu,by change s ≤ a*u+4*W; change c*x ≤ a*u+4*W at hxy; omega,
        by change a*u ≤ s+5*W; change a*u ≤ c*x+4*W at hyx; omega⟩,?_⟩
    have hdiff := norm_sub_le_norm_sub_add_norm_sub ((z x)^a) (v (base (u,c))) ((z u)^c)
    rw [norm_sub_rev (v (base (u,c))) ((z u)^c)] at hdiff
    exact hdiff.trans ((add_le_add hza hzc).trans_eq (by ring))
  have hmap (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈R) : idx p∈K := by
    obtain ⟨ha,_,hpos,_,_⟩ := hdetails p hp
    have hmax := hx _ (mem_filter.mp hpos).1
    have hpdt : p.1.2*p.1.1 ≤ (2*N*G)*W := (Nat.mul_le_mul (mem_Ico.mp ha).2.le hmax).trans_eq (by dsimp [W]; ring)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ W).trans hpdt) hW
  have hB (k : ℕ) {p : (ℕ×ℕ)×(ℕ×ℕ)} (hp : p∈B k) :
      p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H (k*W) p.1.2 ∧
      p.2.1∈cellStarts E M H (k*W) p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤2*ε := by
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    simpa only [he] using hdetails p hr
  have hcap (k : ℕ) (_ : k∈K) : ((B k).card:ℝ) ≤100*(M:ℝ)^2 := by
    exact_mod_cast full_cell_capacity hM hH hsep (B k) (fun p hp =>
      ⟨(hB k hp).1,(hB k hp).2.1,(hB k hp).2.2.1,(hB k hp).2.2.2.1⟩)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hup := large_fibers R idx K hmap ht hcap
  change (R.card:ℝ) ≤(K.card:ℝ)*t+(J.card:ℝ)*(100*(M:ℝ)^2) at hup
  have hK : (K.card:ℝ) ≤3*(N:ℝ)*D := by
    dsimp only [K]; rw [card_range]; push_cast
    have hng : 1 ≤ N*G := Nat.mul_pos hN hG
    have hNGr : (1:ℝ) ≤(N:ℝ)*G := by exact_mod_cast hng
    linarith only [hNGr,mul_le_mul_of_nonneg_left hGlog hn.le]
  have hthin : (K.card:ℝ)*t ≤ ((N:ℝ)*M^2/D^3)/2 := by
    apply (mul_le_mul_of_nonneg_right hK ht).trans
    have hfrac : 3/l^2 ≤1/2 := (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < l))).mpr
      (by nlinarith [sq_nonneg (l-100)])
    calc _ = ((N:ℝ)*M^2/D^3)*(3/l^2) := by
           dsimp only [t,D]; rw [pow_add,pow_mul]; field_simp [pow_ne_zero A (by linarith : l≠0),show l≠0 by linarith]
         _ ≤ _ := (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by ring)
  refine ⟨J,filter_subset ..,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 <100*(M:ℝ)^2)
    calc _ = ((N:ℝ)*M^2/D^3)/2 := by change (N:ℝ)/(200*D^3)*(100*(M:ℝ)^2)=_; ring
         _ ≤ _ := by linarith only [hlower,hup,hthin]
  · intro k hk
    exact ⟨B k,(mem_filter.mp hk).2,fun _ hp => hB k hp⟩

private theorem popular_key {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (hi : I.Nonempty)
    (f : ι→κ) (K : Finset κ) (hmap : ∀ i∈I, f i∈K) :
    ∃ a∈I.image f, I.card ≤ K.card*(I.filter (fun i => f i=a)).card := by
  let Y := I.image f
  let count := fun a => (I.filter (fun i => f i=a)).card
  obtain ⟨a,ha,hm⟩ := Y.exists_max_image count (hi.image f)
  have hY : Y ⊆ K := by intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact hmap i hi
  refine ⟨a,ha,?_⟩
  calc I.card = ∑ b∈Y,count b := card_eq_sum_card_image f I
       _ ≤ ∑ _b∈Y,count a := sum_le_sum hm
       _ = Y.card*count a := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hY)

/-- The linear phase configuration can be lifted to a larger separated family with a single denominator. -/
theorem power_scale_up_family (A d : ℕ) (hd : 0 < d) : ∃ C : ℕ, ∀ M : ℕ, 2 ≤ M →
      ∀ l : ℝ, 80000 ≤ l → 7000 * l ^ C ≤ (M : ℝ) ^ (1 / (d : ℝ)) →
    ∀ H N G : ℕ, 0 < H → 0 < N → 0 < G → (G:ℝ) ≤ l^A → ∀ E Y : Finset ℕ,
    Separated H E → (∀ x∈E, x ≤ N*G*H) → Y.card ≤ N*G → ∀ S ⊆ E ×ˢ Ico M (2*M),
    (N:ℝ)*M/l^A ≤ S.card → ∀ base : ℕ×ℕ→ℕ, (∀ p∈S, base p∈Y) →
    ∀ z v : ℕ→ℂ, (∀ x∈E, ‖z x‖=1) → ∀ ε : ℝ, 0 ≤ε → 2*ε ≤ 1/((M:ℝ)^(1/(d:ℝ)))^2 →
    (∀ p∈S, p.1 ≤ p.2*base p+H ∧ p.2*base p ≤ p.1+H ∧ ‖(z p.1)^p.2-v (base p)‖≤ε) →
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤l^C ∧ ∃ U : Finset ℕ, Separated (8*(M*H)) U ∧
      (N:ℝ)/l^C ≤ U.card ∧ ∃ w : ℕ→ℂ, ∀ Z∈U, ‖w Z‖=1 ∧ Z ≤2*N*G*(M*H) ∧
      ∃ D ⊆ Ico M (2*M), (M:ℝ)/l^C ≤ D.card ∧ ∀ a∈D, ∃ x∈E,
        Z ≤ a*x+8*(M*H) ∧ a*x ≤ Z+8*(M*H) ∧ ‖(w Z)^a-(z x)^Q‖≤l^C*ε/M := by
  obtain ⟨B,hcell⟩ := power_scale_up_cell (A*4+2) d hd
  let C := A*3+B+2
  refine ⟨C,?_⟩
  intro M hM' l hlarge hpower H N G hH hN hG hGlog E Y hs hx hy S hsub hsize base hbase z v hz ε hε heps hedge
  have hM : 0 < M := by omega
  have hl : 100 ≤ l := by linarith
  have hsubscale : 7000 * l ^ B ≤ (M : ℝ) ^ (1 / (d : ℝ)) := by
    apply le_trans _ hpower
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ l) (by dsimp [C]; omega)) (by norm_num)
  have hlocal := hcell M hM' l hlarge hsubscale
  let W := M*H
  have hW : 0 < W := Nat.mul_pos hM hH
  have hn : 0 <(N:ℝ) := by exact_mod_cast hN
  change 100 ≤ l at hl
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  obtain ⟨J,hJ,hcount,hR⟩ := populated_cells_at hM hH hN hG hl hGlog E Y hs hx hy S hsub hsize base hbase z v ε hedge
  have hpos : J.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < N/(200*(l^A)^3) by positivity).trans_le hcount)
  have data (k : ↥J) : ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ l^B ∧ ∃ r : ℂ, ‖r‖=1 ∧
      ∃ D ⊆ Ico M (2*M), (M:ℝ)/l^B ≤ D.card ∧ ∀ a∈D, ∃ x∈cellStarts E M H (k.val*W) a,
        ‖(z x)^Q-r^a‖ ≤ l^B*(2*ε)/M := by
    obtain ⟨R,hsize,hp⟩ := hR k.val k.property
    exact hlocal H (k.val*W) hH E hs z hz (2*ε) (by positivity) heps R hsize hp
  choose q hq hqbound root hroot D hD hDsize hocc using data
  let key := fun k : ↥J => (q k, k.val % 8)
  let labels := Icc 1 ⌊l^B⌋₊ ×ˢ range 8
  have hmap (k : ↥J) (_ : k∈J.attach) : key k∈labels :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hq k,Nat.le_floor (hqbound k)⟩,mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
  have hattach : J.attach.Nonempty := by obtain ⟨j,hj⟩ := hpos; exact ⟨⟨j,hj⟩,mem_attach _ _⟩
  obtain ⟨pair,hpair,hmajor⟩ := popular_key J.attach hattach key labels hmap
  obtain ⟨s,_,hskey⟩ := mem_image.mp hpair
  let T := J.attach.filter (fun k => key k=pair)
  let U := T.image (fun k => k.val*W)
  have hinj : Function.Injective (fun k : ↥J => k.val*W) := fun _ _ he => Subtype.ext (Nat.eq_of_mul_eq_mul_right hW he)
  have hU : U.card=T.card := card_image_of_injective _ hinj
  have hlabel : (labels.card:ℝ) ≤ l^B*8 := by
    dsimp only [labels]; rw [card_product,Nat.card_Icc,card_range]; simp only [Nat.add_sub_cancel_right,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (pow_nonneg hlp.le _)) (by norm_num)
  have hBC : l^B ≤ l^C := pow_le_pow_right₀ hl1 (by dsimp only [C]; omega)
  have hBC' : 2*l^B ≤ l^C := calc
    _ ≤ l*l^B := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
    _ = l^(B+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [C]; omega)
  have hqeq (k : ↥J) (hk : k∈T) : q k=pair.1 := congrArg Prod.fst (mem_filter.mp hk).2
  have hres (k : ↥J) (hk : k∈T) : k.val % 8 =pair.2 := congrArg Prod.snd (mem_filter.mp hk).2
  have hQ : pair.1=q s := congrArg Prod.fst hskey.symm
  let w := fun Z : ℕ => if h : Z/W∈J then root ⟨Z/W,h⟩ else 1
  have hcenter (k : ↥J) : w (k.val*W)=root k := by simp only [w,Nat.mul_div_left _ hW,dite_eq_left k.property]
  refine ⟨pair.1,hQ ▸ hq s,hQ ▸ (hqbound s).trans hBC,U,?_,?_,w,?_⟩
  · intro x hx u hu hlt
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have hab : a.val < b.val := Nat.lt_of_mul_lt_mul_right hlt
    have ha8 := Nat.mod_add_div a.val 8
    have hb8 := Nat.mod_add_div b.val 8
    have he := (hres a ha).trans (hres b hb).symm
    have hstep : a.val+8 ≤ b.val := by omega
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right W hstep
  · have hmajor' : (J.card:ℝ) ≤(l^B*8)*(T.card:ℝ) := by
      rw [card_attach] at hmajor
      exact (by exact_mod_cast hmajor : (J.card:ℝ) ≤(labels.card:ℝ)*T.card).trans
        (mul_le_mul_of_nonneg_right hlabel (Nat.cast_nonneg _))
    have hncap := (div_le_iff₀ (by positivity : 0 <200*(l^A)^3)).mp (hcount.trans hmajor')
    have hconst : 1600 ≤ l^2 := by nlinarith [sq_nonneg (l-100)]
    have heq : l^C = (l^A)^3*l^B*l^2 := by dsimp only [C]; rw [pow_add,pow_add,pow_mul]
    rw [hU]
    apply (div_le_iff₀ (pow_pos hlp _)).mpr
    rw [heq]
    linarith only [hncap,mul_le_mul_of_nonneg_right hconst (mul_nonneg (Nat.cast_nonneg T.card)
      (mul_nonneg (pow_nonneg (pow_nonneg hlp.le A) 3) (pow_nonneg hlp.le B)))]
  · intro Z hZ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hZ
    rw [hcenter]
    have hkK := Nat.le_of_lt_succ (mem_range.mp (hJ k.property))
    refine ⟨hroot k,Nat.mul_le_mul_right W hkK,D k,hD k,?_,?_⟩
    · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (pow_pos hlp _) hBC).trans (hDsize k)
    · intro a ha
      obtain ⟨x,hx,he⟩ := hocc k a ha
      obtain ⟨hxE,h₁,h₂⟩ := mem_filter.mp hx
      refine ⟨x,hxE,?_,?_,?_⟩
      · change k.val*W ≤ a*x+4*W at h₁; change k.val*W ≤ a*x+8*W; omega
      · change a*x ≤ k.val*W+5*W at h₂; change a*x ≤ k.val*W+8*W; omega
      · rw [norm_sub_rev,←hqeq k hk]
        apply he.trans
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
        linarith only [mul_le_mul_of_nonneg_right hBC' hε]

private theorem completion_scale (r : ℕ) : ∀ᶠ M : ℕ in Filter.atTop,
    (((2*M:ℕ)^(r+1):ℕ):ℝ)*(1+Real.log ((2*M:ℕ)^(r+1):ℕ))^3 ≤ (M:ℝ)^(r+1)*(Real.log M)^7 := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (max ((2:ℝ)^(r+1)) (3*((r:ℝ)+2))),
    Filter.eventually_ge_atTop (2:ℕ)] with M hlog hM
  let l := Real.log (M:ℝ)
  have hp : 0 <(M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₂ : (2:ℝ)^(r+1) ≤ l := le_of_max_le_left hlog
  have h₃ : 3*((r:ℝ)+2) ≤ l := le_of_max_le_right hlog
  have hl : 1 ≤ l := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have harg : 1+Real.log ((2*M:ℕ)^(r+1):ℕ) ≤ l^2 := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
    push_cast
    change 1+((r:ℝ)+1)*(Real.log 2+l) ≤ l^2
    have he := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ l by linarith only [Real.log_two_lt_d9,hl]) (show 0 ≤(r:ℝ)+1 by positivity)
    nlinarith only [he,hl,mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ l),mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (by linarith : 0 ≤ l)]
  have hcoeff : (((2*M:ℕ)^(r+1):ℕ):ℝ) ≤ l*(M:ℝ)^(r+1) := by
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have harg0 : 0 ≤ 1+Real.log ((2*M:ℕ)^(r+1):ℕ) := by linarith [Real.log_natCast_nonneg ((2*M:ℕ)^(r+1))]
  calc _ ≤ (l*(M:ℝ)^(r+1))*(l^2)^3 := mul_le_mul hcoeff (pow_le_pow_left₀ harg0 harg 3) (pow_nonneg harg0 _) (by positivity)
       _ = _ := by ring

/-- A seed records incidences pointing down one scale from the specified upper family. -/
def ScaleSeedAt (l : ℝ) (M H N G A : ℕ) (E : Finset ℕ) (z : ℕ→ℂ) (ε : ℝ) : Prop :=
  ∃ Y : Finset ℕ, Y.card ≤ N*G ∧ ∃ S ⊆ E ×ˢ Ico M (2*M), (N:ℝ)*M/l^A ≤ S.card ∧
    ∃ base : ℕ×ℕ→ℕ, (∀ p∈S, base p∈Y) ∧ ∃ v : ℕ→ℂ, ∀ p∈S,
      p.1 ≤ p.2*base p+H ∧ p.2*base p ≤ p.1+H ∧ ‖(z p.1)^p.2-v (base p)‖≤ε

private theorem prepare_next_seed_at {M H N G A C : ℕ} (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hG : 0 < G)
    {l : ℝ} (hl : 2 ≤ l) (hGlog : (G:ℝ) ≤l^A) (E U : Finset ℕ) (hs : Separated H E) (hspan : ∀ x∈E, x ≤ N*G*H)
    {Q : ℕ} {ε : ℝ} (z v : ℕ→ℂ) (hcount : (N:ℝ)/l^C ≤ U.card)
    (hdata : ∀ Z∈U, ∃ D ⊆ Ico M (2*M), (M:ℝ)/l^C ≤ D.card ∧ ∀ a∈D, ∃ x∈E,
      Z ≤ a*x+8*(M*H) ∧ a*x ≤ Z+8*(M*H) ∧ ‖(v Z)^a-(z x)^Q‖≤l^C*ε/M) :
    ∃ D : ℕ→Finset ℕ, ∃ lowPt : ℕ→ℕ→ℕ, (∀ Z, D Z ⊆ Ico M (2*M)) ∧
      (∀ Z∈U, (M:ℝ)/l^C ≤(D Z).card ∧ ∀ a∈D Z, lowPt Z a∈E ∧
        Z ≤ a*lowPt Z a+8*(M*H) ∧ a*lowPt Z a ≤ Z+8*(M*H) ∧ ‖(v Z)^a-(z (lowPt Z a))^Q‖≤l^C*ε/M) ∧
      (2*G:ℕ) ≤⌊l^(2*C+A+3)⌋₊ ∧
      ScaleSeedAt l M (8*(M*H)) N (2*G) (2*C+A+3) U v (l^C*ε/M) := by
  let I := Ico M (2*M)
  have hlp : 0 < l := by change 2 ≤ l at hl; linarith
  have hl1 : 1 ≤ l := by change 2 ≤ l at hl; linarith
  have extract (Z : ℕ) : ∃ D ⊆ I, ∃ f : ℕ→ℕ, Z∈U → (M:ℝ)/l^C ≤ D.card ∧ ∀ a∈D, f a∈E ∧
      Z ≤ a*f a+8*(M*H) ∧ a*f a ≤ Z+8*(M*H) ∧ ‖(v Z)^a-(z (f a))^Q‖≤ l^C*ε/M := by
    by_cases h : Z∈U
    · obtain ⟨D,hD,hc,hgood⟩ := hdata Z h
      let f := fun a : ℕ => if ha : a∈D then (hgood a ha).choose else 0
      refine ⟨D,hD,f,fun _ => ⟨hc,?_⟩⟩
      intro a ha
      simpa only [f,dite_eq_left ha] using (hgood a ha).choose_spec
    · exact ⟨∅,empty_subset _,fun _ => 0,fun he => (h he).elim⟩
  choose D hD f hgood using extract
  let S := (U ×ˢ I).filter (fun p => p.2∈D p.1)
  have hScard : S.card=∑ x∈U,(D x).card := by
    apply (incidence_rows U I (fun x a => a∈D x)).trans
    apply sum_congr rfl
    intro x _
    apply congrArg card
    ext a; simp only [mem_filter,and_iff_right_iff_imp]; exact fun ha => hD x ha
  have hsource : (N:ℝ)*M/l^(2*C) ≤ (S.card:ℝ) := calc
    _ = ((N:ℝ)/l^C)*((M:ℝ)/l^C) := by rw [Nat.mul_comm 2 C,pow_mul]; ring
    _ ≤ (U.card:ℝ)*((M:ℝ)/l^C) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∑ _x∈U,(M:ℝ)/l^C := by simp
    _ ≤ ∑ x∈U,((D x).card:ℝ) := sum_le_sum (fun x hx => (hgood x hx).1)
    _ = _ := by exact_mod_cast hScard.symm
  have hcardE : E.card ≤ N*(2*G) := by
    have hh := separated_diameter (k:=N*G) hH hs (fun s _ x hx => (hspan x hx).trans (Nat.le_add_left _ s))
    have hng : 1 ≤ N*G := Nat.mul_pos hN hG
    rw [show N*(2*G)=2*(N*G) by ring]; omega
  have hG' : ((2*G:ℕ):ℝ) ≤ l^(2*C+A+3) := calc
    _ ≤ l*l^A := by push_cast; exact mul_le_mul hl hGlog (Nat.cast_nonneg _) hlp.le
    _ = l^(A+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by omega)
  refine ⟨D,f,hD,hgood,Nat.le_floor hG',E,hcardE,S,filter_subset ..,?_,fun p => f p.1 p.2,?_,fun x => (z x)^Q,?_⟩
  · apply le_trans _ hsource
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by omega))
  · intro p hp
    obtain ⟨hprod,ha⟩ := mem_filter.mp hp
    exact (hgood p.1 (mem_product.mp hprod).1).2 p.2 ha |>.1
  · intro p hp
    obtain ⟨hprod,ha⟩ := mem_filter.mp hp
    exact ((hgood p.1 (mem_product.mp hprod).1).2 p.2 ha).2

/-- Repeating the lift a fixed number of times links one upper phase directly to many distinct products over the original starts. -/
theorem power_iterated_links (r A d : ℕ) (hd : 0 < d) : ∃ B U : ℕ, ∀ᶠ M : ℕ in Filter.atTop,
    ∀ l : ℝ, 80000 ≤ l → Real.log M ≤ l →
      7000 * l ^ U ≤ (M : ℝ) ^ (1 / (d : ℝ)) → ∀ H N G : ℕ, 0 < H → 0 < N → 0 < G → (G:ℝ) ≤l^A → ∀ E : Finset ℕ, Separated H E →
    (∀ x∈E, x ≤ N*G*H) → ∀ z : ℕ→ℂ, (∀ x, ‖z x‖=1) → ∀ ε : ℝ, 0 ≤ε → 2*ε ≤1/((M:ℝ)^(1/(d:ℝ)))^2 →
    ScaleSeedAt l M H N G A E z ε → ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤l^B ∧ ∃ Z : ℕ, Z ≤ N*G*(16*M)^r*H ∧
      ∃ w : ℂ, ‖w‖=1 ∧ ∃ T ⊆ Icc (M^r) ((2*M)^r), (M:ℝ)^r/l^B ≤ T.card ∧
      ∀ m∈T, ∃ x∈E, Z ≤ m*x+(r+1)*(8*M)^r*H ∧ m*x ≤ Z+(r+1)*(8*M)^r*H ∧
        ‖w^m-(z x)^Q‖≤l^B*ε/M := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  induction r generalizing A with
  | zero =>
    refine ⟨0, 0, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with M hM
    intro l hl _ _ H N G hH hN hG hlog E hsep hspan z hz ε hε heps hseed
    obtain ⟨Y,hY,S,hS,hcard,base,hbase,v,hdata⟩ := hseed
    have hm : 0 <(M:ℝ) := by exact_mod_cast hM
    have hnr : 0 <(N:ℝ) := by exact_mod_cast hN
    have hlp : 0 < l := by linarith
    have hne : S.Nonempty := card_pos.mp (by exact_mod_cast (show 0 <(N:ℝ)*M/l^A by positivity).trans_le hcard)
    obtain ⟨p,hp⟩ := hne
    have hx := (mem_product.mp (hS hp)).1
    refine ⟨1,by decide,by simp,p.1,by simpa using hspan _ hx,z p.1,hz _,{1},by simp,by simp,?_⟩
    intro m hmem
    obtain rfl := mem_singleton.mp hmem
    refine ⟨p.1,hx,by simp,by simp,?_⟩
    simp only [pow_one,sub_self,norm_zero,pow_zero,one_mul]; positivity
  | succ r ih =>
    obtain ⟨C,hC⟩ := power_scale_up_family A d hd
    obtain ⟨B,U,hB⟩ := ih (2*C+A+3)
    let K := 2*(B+C)+8
    refine ⟨K, max C U, ?_⟩
    filter_upwards [hB, completion_scale r, Filter.eventually_ge_atTop (2:ℕ)]
      with M ihForM hcompleteRaw hM2
    intro l hlarge hroof hpower H N G hH hN hG hGlog E hsep hspan z hz ε hε heps hseed
    have hM : 1 ≤ M := by omega
    have hl : 3 ≤ l := by linarith
    have hlp : 0 < l := by linarith
    have hl1 : 1 ≤ l := by linarith
    have hmr : 0 <(M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM1 : 1 ≤(M:ℝ) := by exact_mod_cast hM
    have hpow (j : ℕ) (hj : j ≤ max C U) :
        7000 * l ^ j ≤ (M : ℝ) ^ (1 / (d : ℝ)) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 hj) (by norm_num : (0 : ℝ) ≤ 7000)).trans hpower
    have hup := hC M hM2 l hlarge (hpow C (le_max_left _ _))
    have hrec := ihForM l hlarge hroof (hpow U (le_max_right _ _))
    have hMexp : (M:ℝ)^(1/(d:ℝ)) ≤ M := calc
      _ ≤ (M:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1
        ((div_le_one (by exact_mod_cast hd)).2 (by exact_mod_cast hd))
      _ = _ := Real.rpow_one _
    have hlM : l^C ≤ M :=
      ((le_mul_of_one_le_left (pow_nonneg hlp.le _) (by norm_num : (1:ℝ) ≤ 7000)).trans
        (hpow C (le_max_left _ _))).trans hMexp
    have hcomplete :
        (((2*M:ℕ)^(r+1):ℕ):ℝ)*(1+Real.log ((2*M:ℕ)^(r+1):ℕ))^3 ≤ (M:ℝ)^(r+1)*l^7 :=
      hcompleteRaw.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hroof _) (by positivity))
    obtain ⟨Y,hY,R,hR,hRsize,base,hbase,v,hinc⟩ := hseed
    obtain ⟨q₁,hq₁,hq₁size,U,hsepU,hUsize,w,hdata⟩ := hup H N G hH hN hG hGlog E Y hsep hspan hY R hR hRsize
      base hbase z v (fun x _ => hz x) ε hε heps hinc
    let H₁ := 8*(M*H)
    let δ := l^C*ε/M
    let w' := fun y => if y∈U then w y else 1
    have hw' (y : ℕ) : ‖w' y‖=1 := by
      by_cases h : y∈U
      · simpa only [w',ite_eq_left h] using (hdata y h).1
      · simp only [w',ite_eq_right h,norm_one]
    have htransfer (y : ℕ) (hy : y∈U) := (hdata y hy).2.2
    obtain ⟨Dant,lowPt,hD,hlinks,hGfloor,hseed'⟩ := prepare_next_seed_at hM hH hN hG (by change 2 ≤ l; linarith)
      hGlog E U hsep hspan (Q:=q₁) (ε:=ε) z w' hUsize (fun y hy => by simpa only [w',ite_eq_left hy] using htransfer y hy)
    have hGsize : ((2*G:ℕ):ℝ) ≤ l^(2*C+A+3) := (Nat.cast_le.mpr hGfloor).trans (Nat.floor_le (pow_nonneg hlp.le _))
    have hmax (y : ℕ) (hy : y∈U) : y ≤ N*(2*G)*H₁ := by
      apply (hdata y hy).2.1.trans
      dsimp only [H₁]; nlinarith [Nat.zero_le (N*G*M*H)]
    have hδ : δ ≤ε := (div_le_iff₀ hmr).mpr (by linarith only [mul_le_mul_of_nonneg_right hlM hε])
    obtain ⟨q₂,hq₂,hq₂size,Z,hZ,wZ,hwZ,I,hI,hIsize,houter⟩ := hrec H₁ N (2*G) (Nat.mul_pos (by decide) (Nat.mul_pos hM hH))
      hN (Nat.mul_pos (by decide) hG) hGsize U hsepU hmax w' hw' δ (by dsimp only [δ]; positivity)
      ((mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤2)).trans heps) hseed'
    let mid := fun b : ℕ => if hb : b∈I then (houter b hb).choose else 0
    have info (b : ℕ) (hb : b∈I) : mid b∈U ∧ Z ≤ b*mid b+(r+1)*(8*M)^r*H₁ ∧ b*mid b ≤ Z+(r+1)*(8*M)^r*H₁ ∧
        ‖wZ^b-(w' (mid b))^q₂‖≤ l^B*δ/M := by simpa only [mid,dite_eq_left hb] using (houter b hb).choose_spec
    let J := fun b => Dant (mid b)
    let low := fun b => lowPt (mid b)
    have hIone : I ⊆ Icc 1 ((2*M)^r) := fun b hb => mem_Icc.mpr
      ⟨(show 1 ≤ M^r from Nat.succ_le_of_lt (pow_pos (show 0 < M by omega) r)).trans (mem_Icc.mp (hI hb)).1,(mem_Icc.mp (hI hb)).2⟩
    have hJone (b : ℕ) (_ : b∈I) : J b ⊆ Icc 1 (2*M) := fun a ha => mem_Icc.mpr
      ⟨hM.trans (mem_Ico.mp (hD (mid b) ha)).1,(mem_Ico.mp (hD (mid b) ha)).2.le⟩
    obtain ⟨T,hT,hTnum,hpaths⟩ := compose_dilation_links I hIone J hJone mid low wZ w' z hwZ hw' hz
      (fun b hb => (info b hb).2) (fun b hb a ha => ((hlinks _ (info b hb).1).2 a ha).2)
    have hsum : (M:ℝ)^(r+1)/l^(B+C) ≤∑ b∈I,((J b).card:ℝ) := calc
      _ = ((M:ℝ)^r/l^B)*((M:ℝ)/l^C) := by rw [pow_succ,pow_add]; ring
      _ ≤ (I.card:ℝ)*((M:ℝ)/l^C) := mul_le_mul_of_nonneg_right hIsize (by positivity)
      _ = ∑ _b∈I,(M:ℝ)/l^C := by simp
      _ ≤ _ := sum_le_sum (fun b hb => (hlinks _ (info b hb).1).1)
    have he : (2*M)*((2*M)^r)=(2*M)^(r+1) := by rw [pow_succ,Nat.mul_comm]
    rw [he] at hTnum hT
    have hcount : (M:ℝ)^(r+1)/l^K ≤ T.card := by
      have hpow := (pow_le_pow_left₀ (by positivity) hsum 2).trans hTnum
      have hc := mul_le_mul_of_nonneg_left hcomplete (Nat.cast_nonneg T.card)
      have hh : ((M:ℝ)^(r+1)/l^(B+C))^2 ≤ (T.card:ℝ)*((M:ℝ)^(r+1)*l^7) := by
        apply hpow.trans
        simpa only [mul_assoc] using hc
      have Hpos := pow_pos hmr (r+1)
      apply (div_le_iff₀ (pow_pos hlp _)).mpr
      apply le_of_mul_le_mul_left _ Hpos
      have htmp := mul_le_mul_of_nonneg_right hh (sq_nonneg (l^(B+C)))
      have hnorm : ((M:ℝ)^(r+1)/l^(B+C))^2*(l^(B+C))^2=((M:ℝ)^(r+1))^2 := by field_simp
      rw [hnorm] at htmp
      have hK : l^7*(l^(B+C))^2 ≤ l^K := calc _ = l^((B+C)*2+7) := by rw [pow_add l ((B+C)*2) 7,pow_mul l (B+C) 2,mul_comm]
                                               _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
      linarith only [htmp,mul_le_mul_of_nonneg_left hK (mul_nonneg Hpos.le (Nat.cast_nonneg T.card))]
    have hQ : ((q₁*q₂:ℕ):ℝ) ≤ l^K := calc
      _ ≤ l^C*l^B := by rw [Nat.cast_mul]; exact mul_le_mul hq₁size hq₂size (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
      _ = l^(C+B) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
    have hTsub : T ⊆ Icc (M^(r+1)) ((2*M)^(r+1)) := by
      intro m hm
      obtain ⟨b,hb,a,ha,hprod,_⟩ := hpaths m hm
      rw [←hprod]
      refine mem_Icc.mpr ⟨?_,?_⟩
      · rw [pow_succ]; exact Nat.mul_le_mul (mem_Icc.mp (hI hb)).1 (mem_Ico.mp (hD _ ha)).1
      · rw [hprod]; exact (mem_Ioc.mp (hT hm)).2
    refine ⟨q₁*q₂,Nat.mul_pos hq₁ hq₂,hQ,Z,hZ.trans_eq (by dsimp only [H₁]; rw [pow_succ]; ring),wZ,hwZ,T,hTsub,hcount,?_⟩
    intro m hm
    obtain ⟨b,hb,a,ha,_,hp,hp',hphase⟩ := hpaths m hm
    have hbR := (mem_Icc.mp (hI hb)).2
    have hbscale : b ≤(8*M)^r := hbR.trans (Nat.pow_le_pow_left (by omega : 2*M ≤8*M) r)
    have hlength : b*H₁+(r+1)*(8*M)^r*H₁ ≤ (r+1+1)*(8*M)^(r+1)*H := calc
      _ ≤ (8*M)^r*H₁+(r+1)*(8*M)^r*H₁ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hbscale) _
      _ = _ := by dsimp only [H₁]; rw [pow_succ]; ring
    have haphys : (a:ℝ) ≤ 2*M := by exact_mod_cast (mem_Ico.mp (hD _ ha)).2.le
    have htol : 3*l^(B+C) ≤ l^K := calc
      _ ≤ l*l^(B+C) := mul_le_mul_of_nonneg_right hl (pow_nonneg hlp.le _)
      _ = l^(B+C+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
    refine ⟨low b a,((hlinks _ (info b hb).1).2 a ha).1,?_,?_,?_⟩
    · exact (hp.trans_eq (Nat.add_assoc ..)).trans (Nat.add_le_add_left hlength _)
    · exact (hp'.trans_eq (Nat.add_assoc ..)).trans (Nat.add_le_add_left hlength _)
    · apply hphase.trans
      calc _ ≤ (2*(M:ℝ))*(l^B*δ/M)+l^B*δ := add_le_add
             (mul_le_mul_of_nonneg_right haphys (by dsimp only [δ]; positivity)) (mul_le_mul_of_nonneg_right hq₂size (by dsimp only [δ]; positivity))
           _ = (3*l^(B+C))*ε/M := by dsimp only [δ]; rw [pow_add]; field_simp; ring
           _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htol hε) hmr.le
private theorem normalized_profile {X H D L Z Q B : ℕ} (hX : 0 < X) (hH : 0 < H) (hL : 0 < L) (hQ : 0 < Q)
    (hgeom : 2*D < X*L) {l R : ℝ} (hl : 78337 ≤ l) (hR : 0 < R)
    (hQcap : (Q:ℝ) ≤ l^B) (hZ : (Z:ℝ) ≤ l*X*R)
    (hlo : R ≤ ((X:ℝ)/H)*L) (hup : (L:ℝ)*((X:ℝ)/H) ≤ l*R)
    (hLbig : 4*l^(B+3) ≤ L) (hHbig : 4*l^((5*(B+3)+1)+B) ≤ H)
    (E P : Finset ℕ) (hE : ∀ x∈E,X ≤ x) (hEc : (E.card:ℝ) ≤ 3*((X:ℝ)/H))
    (hP : R/l^B ≤ P.card) (z : ℕ→ℂ) (hz : ∀ x∈E,‖z x‖=1) {w : ℂ} (hw : ‖w‖=1)
    (hpaths : ∀ m∈P, ∃ x∈E, Z ≤ m*x+D ∧ m*x ≤ Z+D ∧ ‖w^m-(z x)^Q‖ ≤ l^B/H) :
    let e := B+3
    let p := 5*e+1
    let K := p+B+e+3
    ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ l^K ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*l^K ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ l^(B+1)*F.card ∧ ∀ x∈F,
        ‖(z x)^u-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ l^K/H := by
  let e := B+3
  let p := 5*e+1
  let K := p+B+e+3
  let N := (X:ℝ)/H
  let δ := 1/l^e
  let ε := l^B/H
  dsimp only
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hLength : 0 < (L:ℝ) := by exact_mod_cast hL
  have hn : 0 < N := div_pos hx hh
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (pow_pos hlp _)).mpr (one_le_pow₀ hl1)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hscale := pow_le_pow_right₀ hl1 (by dsimp only [e]; omega : 1 ≤ e)
  rw [pow_one] at hscale
  have hbound : (recurrenceSize (δ/2):ℝ) ≤ l^p := calc
    _ = (recurrenceSize (1/(2*l^e)):ℝ) := by congr 2; dsimp only [δ]; ring
    _ ≤ (2*l^e)^5 := recurrence_size_upper (by linarith)
    _ = 32*l^(5*e) := by rw [mul_pow,Nat.mul_comm 5 e,pow_mul]; norm_num
    _ ≤ l*l^(5*e) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
    _ = l^p := by dsimp only [p]; rw [pow_succ,mul_comm]
  have hden : δ*(L:ℝ)*E.card ≤ P.card := by
    apply le_trans _ hP
    calc _ ≤ δ*L*(3*N) := mul_le_mul_of_nonneg_left hEc (by positivity)
         _ = 3*δ*((L:ℝ)*N) := by ring
         _ ≤ 3*δ*(l*R) := mul_le_mul_of_nonneg_left hup (by positivity)
         _ = (R/l^B)*(3/l^2) := by dsimp only [δ,e]; rw [pow_add]; field_simp
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos hlp)).mpr (by nlinarith only [hl,sq_nonneg (l-1)]))
  have hlen : 4 ≤ δ*(L:ℝ) := by
    change 4 ≤ 1/l^e*(L:ℝ)
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hlp _)).mpr hLbig
  have hsmall : (recurrenceSize (δ/2):ℝ)*(2*ε) ≤ 1/2 := calc
    _ ≤ l^p*(2*ε) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (2*l^(p+B))/(H:ℝ) := by dsimp only [ε]; rw [pow_add]; ring
    _ ≤ _ := (div_le_iff₀ hh).mpr (by change 4*l^(p+B) ≤ (H:ℝ) at hHbig; linarith only [hHbig])
  have hpne : P.Nonempty := card_pos.mp (by exact_mod_cast (div_pos hR (pow_pos hlp B)).trans_le hP)
  obtain ⟨q,hq,hql,T,hT,F,hF,hcover,hphase⟩ := paths_to_profile hX hL hgeom E P hE hpne z hz hw hδ hδ1 hε hden hlen hsmall hpaths
  have hqp : (q:ℝ) ≤ l^p := (Nat.cast_le.mpr hql.le).trans hbound
  have hu : ((Q*q:ℕ):ℝ) ≤ l^K := calc
    _ ≤ l^B*l^p := by rw [Nat.cast_mul]; exact mul_le_mul hQcap hqp (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
    _ = l^(B+p) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  have hfrac : 32*(q:ℝ)*ε/(δ*L) ≤ 32*l^p*ε/(δ*L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp (by norm_num)) hε) (by positivity)
  have hcoef : 32*l^(1+p+B+e) ≤ l^K := calc
    _ ≤ l*l^(1+p+B+e) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
    _ = l^(1+p+B+e+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  have hheight : |T| ≤ N^2*l^K := hT.trans (calc
    _ ≤ (l*X*(N*L))*(32*l^p*ε/(δ*L)) := mul_le_mul (hZ.trans (mul_le_mul_of_nonneg_left hlo (by positivity))) hfrac (by positivity) (by positivity)
    _ = N^2*(32*l^(1+p+B+e)) := by dsimp only [δ,ε,N]; simp only [pow_add,pow_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (sq_nonneg N))
  have hFnum : N ≤ l^(B+1)*F.card := by
    have hcov : (P.card:ℝ) ≤ (L:ℝ)*F.card := by exact_mod_cast hcover
    have hc := (div_le_iff₀ (pow_pos hlp B)).mp (hP.trans hcov)
    apply le_of_mul_le_mul_right _ hR
    calc _ ≤ N*((L:ℝ)*F.card*l^B) := mul_le_mul_of_nonneg_left hc hn.le
         _ = ((L:ℝ)*N)*(F.card*l^B) := by ring
         _ ≤ (l*R)*(F.card*l^B) := mul_le_mul_of_nonneg_right hup (by positivity)
         _ = _ := by rw [pow_succ]; ring
  have hDX : (D:ℝ)/X ≤ L := (div_le_iff₀ hx).mpr (by exact_mod_cast (show D ≤ L*X by rw [Nat.mul_comm L X]; omega))
  refine ⟨Q*q,Nat.mul_pos hQ hq,hu,T,hheight,F,hF,hFnum,?_⟩
  intro x hxF
  apply (hphase x hxF).trans
  calc _ ≤ l^p*ε+(L:ℝ)*(32*l^p*ε/(δ*L)) := add_le_add (mul_le_mul_of_nonneg_right hqp hε) (mul_le_mul hDX hfrac (by positivity) hLength.le)
       _ = (l^p*ε)*(1+32*l^e) := by dsimp only [δ]; field_simp
       _ ≤ (l^p*ε)*(l^e*l) := mul_le_mul_of_nonneg_left (by
          have he1 : 1 ≤ l^e := one_le_pow₀ hl1
          linarith only [he1,mul_le_mul_of_nonneg_right (show (33:ℝ) ≤ l by linarith) (pow_nonneg hlp.le e)]) (by positivity)
       _ = l^(p+B+e+1)/H := by dsimp only [ε]; simp only [pow_add,pow_one]; ring
       _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : p+B+e+1 ≤ K)) hh.le

private theorem cell_parameters {X H R D : ℕ} (hX : 0 < X) (hH : 0 < H) (hR : X ≤ R)
    {C l : ℝ} (hC : 1 ≤ C) (hD : (D:ℝ)=C*R*H) (hl : 2*C+1 ≤ l) :
    ∃ L : ℕ, 0 < L ∧ 2*D < X*L ∧ (H:ℝ) ≤ L ∧ (R:ℝ) ≤ ((X:ℝ)/H)*L ∧
      (L:ℝ)*((X:ℝ)/H) ≤ l*R := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hX1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hRX : (X:ℝ) ≤ R := by exact_mod_cast hR
  let L := ⌊2*(D:ℝ)/X⌋₊+1
  have hfloor : 2*(D:ℝ)/X < (L:ℝ) := by simpa only [L,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*(D:ℝ)/X)
  have hc : 2*(D:ℝ) < (L:ℝ)*X := (div_lt_iff₀ hx).mp hfloor
  have hdRH : (R:ℝ)*H ≤ 2*D := by rw [hD]; linarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg (Nat.cast_nonneg R) hh.le),mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) hh.le]
  have htop : (L:ℝ) ≤ 2*(D:ℝ)/X+1 := by
    dsimp only [L]; push_cast; exact add_le_add (Nat.floor_le (by positivity : 0 ≤ 2*(D:ℝ)/X)) le_rfl
  have hN : (X:ℝ)/H ≤ R := (div_le_self hx.le hH1).trans hRX
  refine ⟨L,Nat.zero_lt_succ _,by exact_mod_cast hc.trans_eq (mul_comm ..),?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hx
    calc (H:ℝ)*X ≤ (H:ℝ)*R := mul_le_mul_of_nonneg_left hRX hh.le
         _ = (R:ℝ)*H := mul_comm ..
         _ ≤ _ := hdRH.trans hc.le
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hh).mpr (hdRH.trans (hc.le.trans_eq (mul_comm ..)))
  · calc _ ≤ (2*(D:ℝ)/X+1)*((X:ℝ)/H) := mul_le_mul_of_nonneg_right htop (div_nonneg hx.le hh.le)
         _ = 2*C*R+(X:ℝ)/H := by rw [hD]; field_simp
         _ ≤ (2*C+1)*R := by linarith only [hN]
         _ ≤ _ := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg R)

/-- At a fixed power-sized factor scale below the window, repeated dilation forces a common logarithmic derivative on a dense subfamily. -/
theorem power_seed_inverse_coordinates (A : ℕ) : ∃ K U : ℕ, ∃ L₀ : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H M : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → (X:ℝ)^(1/200:ℝ) ≤ M → (M:ℝ) ≤ (X:ℝ)^(4/9:ℝ) →
    ∀ l : ℝ, L₀ ≤ l → Real.log M ≤ l →
    7000 * l ^ U ≤ (M : ℝ) ^ (1 / (100 : ℝ)) → 4 * l ^ K ≤ H →
    ∀ E ⊆ Ico X (2*X), Separated (4*H) E → ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) →
    ScaleSeedAt l M (4*H) (X/H+1) 4 (A+1) E z ((M:ℝ)/H) →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ l^K ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*l^K ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ l^K*F.card ∧ ∀ x∈F,
        ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ l^K/H := by
  let r := 200
  obtain ⟨B,U,hrep⟩ := power_iterated_links r (A+1) 100 (by decide)
  let e := B+3
  let p := 5*e+1
  let K := p+B+e+3
  let C := ((r:ℝ)+1)*8^r*4
  let C' := 32*(16:ℝ)^r
  let L₀ := max 80000 (max (2*C+1) C')
  obtain ⟨M₀,hrep⟩ := Filter.eventually_atTop.mp hrep
  have hpower := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,U,L₀,?_⟩
  filter_upwards [hpower.eventually_ge_atTop (max 2 (M₀:ℝ)),
    Filter.eventually_ge_atTop (2:ℕ)] with X hthreshold hX
  intro H M hHlo hHX hMlo hMhi l hlog hroof hLg hHg E hE hsep z hz seed
  let N := X/H+1
  let R := M^r
  let D := (r+1)*(8*M)^r*(4*H)
  have hlarge : 80000 ≤ l := (le_max_left _ _).trans hlog
  have hl : 78337 ≤ l := by linarith
  have hlC : 2*C+1 ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
  have hlC' : C' ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx : 0 < X := by omega
  have hxr : 0 < (X:ℝ) := by exact_mod_cast hx
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hhr := (Real.rpow_pos_of_pos hxr _).trans_le hHlo
  have hh : 0 < H := by exact_mod_cast hhr
  have hmf : 2 ≤ (X:ℝ)^(1/200:ℝ) := le_of_max_le_left hthreshold
  have hmp : 0 < (M:ℝ) := (Real.rpow_pos_of_pos hxr _).trans_le hMlo
  have hm : 0 < M := by exact_mod_cast hmp
  have hmx : (M:ℝ) ≤ X := hMhi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4/9:ℝ) ≤ 1))
  have hM₂ : M₀ ≤ M := by exact_mod_cast ((le_of_max_le_right hthreshold).trans hMlo : (M₀:ℝ) ≤ M)
  have hHpow (j : ℕ) (hj : j ≤ K) : 4 * l ^ j ≤ H :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 hj) (by norm_num : (0 : ℝ) ≤ 4)).trans hHg
  have hLbig : 4 * l ^ e ≤ H := hHpow e (by dsimp [K]; omega)
  have hHlarge : 4 * l ^ (p+B) ≤ H := hHpow (p+B) (by dsimp [K]; omega)
  have hN : (N:ℝ) ≤ 2*((X:ℝ)/H) := by
    have hratio : 1 ≤ (X:ℝ)/H := (one_le_div hhr).mpr (Nat.cast_le.mpr hHX)
    dsimp only [N]; push_cast
    linarith only [Nat.cast_div_le (α:=ℝ) (m:=X) (n:=H),hratio]
  have hcoverX : X ≤ N*H := by
    have h := Nat.mod_add_div X H
    have hc := Nat.mod_lt X hh
    dsimp only [N]; rw [Nat.add_mul,Nat.mul_comm (X/H) H,one_mul]; omega
  have hspan (x : ℕ) (hx : x∈E) : x ≤ N*4*(4*H) := by
    have he := (mem_Ico.mp (hE hx)).2
    nlinarith only [hcoverX,he,Nat.zero_le (N*H)]
  have hcard : (E.card:ℝ) ≤ 3*((X:ℝ)/H) := by
    have hc := separated_diameter (k:=N) (by omega : 0 < 4*H) hsep (fun s hs x hx => by
      have h₁ := (mem_Ico.mp (hE hs)).1
      have h₂ := (mem_Ico.mp (hE hx)).2
      nlinarith only [hcoverX,h₁,h₂,Nat.zero_le (N*H)])
    have hc' : (E.card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hc
    linarith only [hc',hN,(one_le_div hhr).mpr (Nat.cast_le.mpr hHX)]
  have hsmall : 2*((M:ℝ)/H) ≤ 1/((M:ℝ)^(1/(100:ℝ)))^2 := by
    have hs := Real.rpow_le_rpow hmp.le hmx (by norm_num : (0:ℝ) ≤ 1/100)
    have hprod : 2*(M:ℝ)*((M:ℝ)^(1/(100:ℝ)))^2 ≤ (H:ℝ) := calc
      _ ≤ ((X:ℝ)^(1/200:ℝ)*(X:ℝ)^(4/9:ℝ))*((X:ℝ)^(1/100:ℝ))^2 :=
        mul_le_mul (mul_le_mul hmf hMhi hmp.le (by positivity)) (pow_le_pow_left₀ (by positivity) hs _) (sq_nonneg _) (by positivity)
      _ = (X:ℝ)^((1/200:ℝ)+4/9+(1/100:ℝ)*2) := by rw [Real.rpow_add hxr,Real.rpow_add hxr,Real.rpow_mul hxr.le]; norm_num
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/200:ℝ)+4/9+(1/100:ℝ)*2 ≤ 17/36)).trans hHlo
    rw [←mul_div_assoc]
    exact (div_le_div_iff₀ hhr (sq_pos_of_pos (Real.rpow_pos_of_pos hmp _))).mpr (by simpa only [one_mul] using hprod)
  have hG : (4:ℝ) ≤ l^(A+1) := (by linarith : (4:ℝ) ≤ l).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by omega : 1 ≤ A+1))
  obtain ⟨Q,hQ,hQcap,Z,hZ,w,hw,S,_,hS,hpaths⟩ := hrep M hM₂ l hlarge hroof hLg
     (4*H) N 4 (by omega) (Nat.zero_lt_succ _) (by decide) (by simpa using hG)
     E hsep hspan z hz ((M:ℝ)/H) (by positivity) (by simpa only [Nat.cast_ofNat] using hsmall) seed
  have hRsq : X ≤ R := by
    have h := pow_le_pow_left₀ (by positivity) hMlo r
    have he : ((X:ℝ)^(1/200:ℝ))^r=(X:ℝ) := by
      dsimp only [r]; rw [←Real.rpow_natCast,←Real.rpow_mul hxr.le]; norm_num
    rw [he] at h; exact_mod_cast h
  have hR : 0 < (R:ℝ) := by exact_mod_cast pow_pos hm r
  have hDe : (D:ℝ)=C*R*H := by dsimp only [D,C,R]; push_cast; rw [mul_pow]; ring
  have hC : 1 ≤ C := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=r)
    dsimp only [C]; nlinarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) r)]
  obtain ⟨L,hL,hgeom,hLX,hlo,hup⟩ := cell_parameters hx hh hRsq hC hDe hlC
  have hZbound : (Z:ℝ) ≤ l*X*R := by
    have he : (Z:ℝ) ≤ (N:ℝ)*4*((16:ℝ)*M)^r*(4*H) := by exact_mod_cast hZ
    apply he.trans
    calc _ ≤ (2*((X:ℝ)/H))*4*((16:ℝ)*M)^r*(4*H) := by gcongr
         _ = C'*X*R := by dsimp only [C',R]; push_cast; rw [mul_pow]; field_simp; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlC' hxr.le) hR.le
  have hSsize : (R:ℝ)/l^B ≤ S.card := by simpa only [R,Nat.cast_pow] using hS
  have hb (m : ℕ) (hm : m∈S) : ∃ x∈E, Z ≤ m*x+D ∧ m*x ≤ Z+D ∧ ‖w^m-(z x)^Q‖ ≤ l^B/H := by
    obtain ⟨x,hx,h₁,h₂,hφ⟩ := hpaths m hm
    exact ⟨x,hx,h₁,h₂,hφ.trans_eq (by field_simp [hmp.ne', hhr.ne'])⟩
  obtain ⟨q,hq,hql,T,hT,F,hFE,hcount,hphase⟩ := normalized_profile hx hh hL hQ hgeom hl hR hQcap hZbound hlo hup
    (hLbig.trans hLX) hHlarge
    E S (fun x hx => (mem_Ico.mp (hE hx)).1) hcard hSsize z (fun x _ => hz x) hw hb
  exact ⟨q,hq,hql,T,hT,F,hFE,hcount.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl1 (by dsimp only [K,p,e]; omega : B+1 ≤ K)) (Nat.cast_nonneg _)),hphase⟩

private theorem bounded_dyadic_seed_at {X H M A B : ℕ} (hH : 0 < H) (hM : 0 < M) (hMH : M ≤ H) (hHX : H ≤ X)
    {l : ℝ} (hl : 160000 ≤ l)
    (E : Finset ℕ) (hE : E ⊆ Ico X (2*X)) (hEc : ((X:ℝ)/H)/l^A ≤ E.card) (z : ℕ→ℂ) (hz : ∀ x∈E, ‖z x‖=1)
    (t : ℕ→ℕ) (ht : ∀ x∈E,t x ≤ H) (α β : ℕ→ℂ) (hα : ∀ a∈Ico M (2*M),‖α a‖ ≤ l^B) (hβ : ∀ n,‖β n‖ ≤ l^B)
    (hsum : ∀ x∈E,(H:ℝ)/l^A ≤ ‖dyadicConvolution α β M x (t x) (z x)‖) :
    let e := A+B+2
    let k := A+5*B+5*e+1
    ScaleSeedAt l M (4*H) (X/H+1) 4 (2*k+1) E z ((M:ℝ)/H) := by
  let e := A+B+2
  let k := A+5*B+5*e+1
  let W := l^B
  let η := 1/l^e
  let N := X/H+1
  let L := H/M+1
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hL : 0 < L := Nat.zero_lt_succ _
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hx : 0 < (X:ℝ) := by exact_mod_cast hH.trans_le hHX
  have hML : H ≤ M*L := by
    have h := Nat.mod_add_div H M
    have h' := Nat.mod_lt H hM
    dsimp only [L]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hMLu : M*L ≤ 2*H := by
    have h := Nat.mul_div_le H M
    dsimp only [L]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hW : 0 < W := pow_pos hlp _
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηW : η ≤ W := ((div_le_one (pow_pos hlp _)).mpr (one_le_pow₀ hl1)).trans (one_le_pow₀ hl1)
  have hlarge (x : ℕ) (hx : x∈E) : 2*W*η*(M:ℝ)*L ≤ ‖dyadicConvolution α β M x (t x) (z x)‖ := by
    apply le_trans _ (hsum x hx)
    calc _ = (2*W*η)*((M:ℝ)*L) := by ring
         _ ≤ (2*W*η)*(2*(H:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hMLu) (by positivity)
         _ = ((H:ℝ)/l^A)*(4/l^2) := by dsimp only [W,η,e]; rw [pow_add l (A+B) 2,pow_add l A B]; field_simp; norm_num
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos hlp)).mpr (by nlinarith only [hl,sq_nonneg (l-1)]))
  obtain ⟨Y,hY,base,v,S,hS,hsize,hlinks⟩ := dyadic_incidences hM hL hML E hE z hz t ht α β hη hηW hα hβ hlarge
  have hYcap : Y.card ≤ N*4 := by
    apply hY.trans
    rw [Nat.div_div_eq_div_mul]
    have ht : (2*X)/(M*L) ≤ (2*X)/H := Nat.div_le_div_left hML hH
    have hR : (2*X)/H < 2*N := (Nat.div_lt_iff_lt_mul hH).mpr (by
      have h := Nat.mod_add_div X H
      have hr := Nat.mod_lt X hH
      have he : X < N*H := by dsimp only [N]; rw [Nat.add_mul,Nat.mul_comm (X/H) H,one_mul]; omega
      nlinarith only [he])
    omega
  have hNup : (N:ℝ) ≤ 2*((X:ℝ)/H) := by
    dsimp only [N]; push_cast; linarith only [Nat.cast_div_le (α:=ℝ) (m:=X) (n:=H),(one_le_div hh).mpr (Nat.cast_le.mpr hHX)]
  have hNrows : (N:ℝ) ≤ 2*(E.card:ℝ)*l^A := hNup.trans (by
    have h := (div_le_iff₀ (pow_pos hlp A)).mp hEc
    linarith only [h])
  let c₀ := 4896*(W/(η/2))^4
  have hmass : (N:ℝ)*M ≤ (S.card:ℝ)*l^k := calc
    _ ≤ (2*(E.card:ℝ)*l^A)*M := mul_le_mul_of_nonneg_right hNrows hm.le
    _ = (2*l^A/η)*(η*M*E.card) := by field_simp
    _ ≤ (2*l^A/η)*(c₀*W*S.card) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (S.card:ℝ)*((156672:ℝ)*l^(A+5*B+5*e)) := by
        dsimp only [c₀,W,η]
        rw [pow_add l (A+5*B) (5*e),pow_add l A (5*B),Nat.mul_comm 5 B,Nat.mul_comm 5 e,pow_mul l B 5,pow_mul l e 5]
        field_simp; ring
    _ ≤ _ := by dsimp only [k]; rw [pow_succ]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith only [mul_le_mul_of_nonneg_right (show 156672 ≤ l by linarith) (pow_nonneg hlp.le (A+5*B+5*e))]
  have hmden : l^k ≤ l^(2*k+1) := pow_le_pow_right₀ hl1 (by omega)
  dsimp only
  refine ⟨Y,hYcap,S,hS,(div_le_iff₀ (pow_pos hlp _)).mpr (hmass.trans (mul_le_mul_of_nonneg_left hmden (Nat.cast_nonneg _))),
    base,fun p hp => (hlinks p hp).1,v,?_⟩
  intro p hp
  obtain ⟨_,h₁,h₂,hφ⟩ := hlinks p hp
  refine ⟨h₁.trans (Nat.add_le_add_left (by nlinarith only [hMLu] : 2*M*L ≤ 4*H) _),h₂.trans (Nat.le_add_right ..),hφ.trans ?_⟩
  have hden : 1/(L:ℝ) ≤ (M:ℝ)/H := (div_le_div_iff₀ hLr hh).mpr (by simpa only [one_mul] using (show (H:ℝ) ≤ M*L by exact_mod_cast hML))
  apply le_trans _ hden
  apply (div_le_div_iff₀ (by positivity : 0 < 32*W*L) hLr).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hηW hLr.le,mul_nonneg hW.le hLr.le]

/-- Large dyadic convolutions with bounded coefficients force a single inverse-coordinate phase on many starts. -/
theorem bounded_dyadic_inverse_at (A B : ℕ) : ∃ K U : ℕ, ∃ L₀ : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H M : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → (X:ℝ)^(1/200:ℝ) ≤ M → (M:ℝ) ≤ (X:ℝ)^(4/9:ℝ) →
    ∀ l : ℝ, L₀ ≤ l → Real.log M ≤ l →
    7000 * l ^ U ≤ (M : ℝ) ^ (1 / (100 : ℝ)) → 4 * l ^ K ≤ H →
    ∀ E ⊆ Ico X (2*X), Separated (4*H) E → ((X:ℝ)/H)/l^A ≤ E.card →
    ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) → ∀ t : ℕ→ℕ, (∀ x∈E,t x ≤ H) → ∀ α β : ℕ→ℂ,
    (∀ a∈Ico M (2*M),‖α a‖ ≤ l^B) → (∀ n, ‖β n‖ ≤ l^B) →
    (∀ x∈E,(H:ℝ)/l^A ≤ ‖dyadicConvolution α β M x (t x) (z x)‖) →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ l^K ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*l^K ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ l^K*F.card ∧ ∀ x∈F,
        ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ l^K/H := by
  let e := A+B+2
  let k := A+5*B+5*e+1
  obtain ⟨K,U,L₀,hprofile⟩ := power_seed_inverse_coordinates (2*k)
  refine ⟨K,U,max 160000 L₀,?_⟩
  filter_upwards [hprofile, Filter.eventually_ge_atTop (2:ℕ)] with X hprofile hX
  intro H M hlo hHX hMlo hMhi l hl hroof hLg hHg E hE hsep hnum z hz t ht α β hα hβ hhit
  have hlog : 160000 ≤ l := (le_max_left _ _).trans hl
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X:ℝ) := by linarith
  have hmpos := (Real.rpow_pos_of_pos hx _).trans_le hMlo
  have hm : 0 < M := by exact_mod_cast hmpos
  have hh : 0 < H := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hMHR : (M:ℝ) ≤ H :=
    hMhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4/9:ℝ) ≤ 17/36)).trans hlo)
  have hMH : M ≤ H := by exact_mod_cast hMHR
  exact hprofile H M hlo hHX hMlo hMhi l ((le_max_right _ _).trans hl) hroof hLg hHg E hE hsep z hz
    (bounded_dyadic_seed_at hh hm hMH hHX hlog E hE hnum z (fun x _ => hz x) t ht α β hα hβ hhit)

/-- Losses can be required to fit below any prescribed positive power. -/
theorem bounded_dyadic_inverse_power (A B : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H M : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → (X:ℝ)^(1/200:ℝ) ≤ M → (M:ℝ) ≤ (X:ℝ)^(4/9:ℝ) →
    ∀ E ⊆ Ico X (2*X), Separated (4*H) E → ((X:ℝ)/H)/((X:ℝ)^ρ)^A ≤ E.card →
    ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) → ∀ t : ℕ→ℕ, (∀ x∈E,t x ≤ H) → ∀ α β : ℕ→ℂ,
    (∀ a∈Ico M (2*M),‖α a‖ ≤ ((X:ℝ)^ρ)^B) → (∀ n, ‖β n‖ ≤ ((X:ℝ)^ρ)^B) →
    (∀ x∈E,(H:ℝ)/((X:ℝ)^ρ)^A ≤ ‖dyadicConvolution α β M x (t x) (z x)‖) →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (X:ℝ)^κ ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*(X:ℝ)^κ ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ (X:ℝ)^κ*F.card ∧ ∀ x∈F,
        ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ (X:ℝ)^κ/H := by
  obtain ⟨K,U,L₀,hInv⟩ := bounded_dyadic_inverse_at A B
  let c : ℝ := min κ (1/40000)
  let s : ℝ := (U:ℝ)+(K:ℝ)+1
  let ρ : ℝ := c/s
  have hc : 0 < c := lt_min hκ (by norm_num)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hρ : 0 < ρ := div_pos hc hs
  have hProd : ρ*s = c := div_mul_cancel₀ _ hs.ne'
  have hcκ : c ≤ κ := min_le_left _ _
  have hc0 : c ≤ (1/40000:ℝ) := min_le_right _ _
  have hKs : (K:ℝ) ≤ s := by dsimp only [s]; linarith [Nat.cast_nonneg (α:=ℝ) U]
  have hUs : (U:ℝ) ≤ s := by dsimp only [s]; linarith [Nat.cast_nonneg (α:=ℝ) K]
  have hρK : ρ*(K:ℝ) ≤ c := (mul_le_mul_of_nonneg_left hKs hρ.le).trans_eq hProd
  have hρU : ρ*(U:ℝ) ≤ c := (mul_le_mul_of_nonneg_left hUs hρ.le).trans_eq hProd
  let hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := hnat.eventually (ThinBoundary.eventual_log_power 1 ρ 1 hρ)
  have hconst := ((tendsto_rpow_atTop (show 0<(1/40000:ℝ) by norm_num)).comp hnat).eventually_ge_atTop 7000
  have hlarge := ((tendsto_rpow_atTop hρ).comp hnat).eventually_ge_atTop L₀
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hInv,hlog,hconst,hlarge,Filter.eventually_ge_atTop (2:ℕ)]
    with X hInv hlog hconst hlarge hX
  intro H M hH hHX hMlo hMhi E hE hsep hdense z hz t ht α β hα hβ hcorr
  let l := (X:ℝ)^ρ
  have hX1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : 0 < (X:ℝ) := by linarith
  have hMX : (M:ℝ)≤X := hMhi.trans
    ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (4/9:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hM0 : 0 < (M:ℝ) := (Real.rpow_pos_of_pos hX0 _).trans_le hMlo
  have hroof : Real.log M ≤ l := (Real.log_le_log hM0 hMX).trans (by simpa only [pow_one,one_mul,l] using hlog)
  have hL (j : ℕ) (a : ℝ) (hj : ρ*(j:ℝ) ≤ a) : l^j ≤ (X:ℝ)^a := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 hj
  have hU : 7000*l^U ≤ (M:ℝ)^(1/100:ℝ) := calc
    _ ≤ (X:ℝ)^(1/40000:ℝ)*(X:ℝ)^(1/40000:ℝ) :=
      mul_le_mul hconst (hL U _ (hρU.trans hc0)) (by positivity) (by positivity)
    _ = (X:ℝ)^(1/20000:ℝ) := by rw [←Real.rpow_add hX0]; congr 1; norm_num
    _ ≤ _ := by
      have hh := Real.rpow_le_rpow (by positivity) hMlo (show 0 ≤ (1/100:ℝ) by norm_num)
      rwa [←Real.rpow_mul hX0.le,show (1/200:ℝ)*(1/100:ℝ)=1/20000 by norm_num] at hh
  have hK : 4*l^K ≤ (H:ℝ) := calc
    _ ≤ (X:ℝ)^(1/40000:ℝ)*(X:ℝ)^(1/40000:ℝ) :=
      mul_le_mul ((by norm_num : (4:ℝ)≤7000).trans hconst) (hL K _ (hρK.trans hc0)) (by positivity) (by positivity)
    _ = (X:ℝ)^(1/20000:ℝ) := by rw [←Real.rpow_add hX0]; congr 1; norm_num
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hH
  obtain ⟨q,hq,hqb,T,hT,F,hFE,hcount,hphase⟩ :=
    hInv H M hH hHX hMlo hMhi l hlarge hroof hU hK E hE hsep hdense z hz t ht α β hα hβ hcorr
  have hκ' := hL K κ (hρK.trans hcκ)
  exact ⟨q,hq,hqb.trans hκ',T,hT.trans (mul_le_mul_of_nonneg_left hκ' (sq_nonneg _)),
    F,hFE,hcount.trans (mul_le_mul_of_nonneg_right hκ' (Nat.cast_nonneg _)), fun x hx =>
      (hphase x hx).trans (div_le_div_of_nonneg_right hκ' (Nat.cast_nonneg _))⟩


end BalancedPowerInverse

end BalancedPowerAlignmentSection

section BalancedGroupPowerSection

open Finset Filter
open scoped Topology Interval Classical

/- Divisor estimates from goldbach-proofs, Taskaff37cc2582121318628cf4b, Apache-2.0 (racerace, 7a2ea728). -/
namespace BalancedDivisorPower

noncomputable section

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

end
end BalancedDivisorPower

namespace BalancedGroupPower

open GoldbachBalancedLinear ShortAPBoxedHB ShortPrimeWindows
noncomputable section

private theorem complex_coeff_product {ι : Type*} (S : Finset ι) (f : ι→ArithmeticFunction ℝ) :
    ShortAPSmoothedFactor.complexCoeffs (∏ i∈S,f i)=∏ i∈S,ShortAPSmoothedFactor.complexCoeffs (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext n; by_cases h : n=1 <;> simp [h]
  | @insert i S hi ih =>
    simp only [prod_insert hi,←ih]
    ext n
    simp [ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

private theorem log_mono_nat {m n : ℕ} (h : m≤n) : Real.log (m:ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with he | hp
  · simpa [he] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)

private theorem log_three_mul {X : ℕ} (hX : 3≤X) :
    Real.log ((3*X:ℕ):ℝ) ≤ 2*Real.log X := by
  have hx : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)]

private theorem log_degree_cap {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤3*X) (d : ℕ) (hd : d ≤1) :
    (Real.log (n:ℝ))^d ≤ 3*Real.log X := by
  have hmax := (log_mono_nat hn).trans (log_three_mul hX)
  have hl1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < X by omega))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have h3 : 1 ≤3*Real.log X := by linarith
  calc _ ≤ (3*Real.log X)^d := pow_le_pow_left₀ (Real.log_natCast_nonneg n) (by linarith only [hmax,hl1]) _
       _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ h3 hd


private theorem zeta_pow_le_divisors (k n : ℕ) :
    (ArithmeticFunction.zeta^k) n ≤ n.divisors.card^k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,ArithmeticFunction.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    rw [pow_succ ArithmeticFunction.zeta, ArithmeticFunction.mul_zeta_apply, pow_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    calc
      _ ≤ ∑ _d ∈ n.divisors, n.divisors.card ^ k := by
        apply sum_le_sum
        intro d hd
        exact (ih d).trans (Nat.pow_le_pow_left
          (card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors hd))) _)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- A box with a fixed number of factors has a pointwise subpower bound, uniformly over boxes. -/
theorem coefficient_power (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, ∀ j : Fin k, ∀ b : Choice j.val,
      ∀ S : Finset (↥(blockIndices j.val)), ∀ n : ℕ, n≤3*X →
      |groupFactor U b S n| ≤ (X:ℝ)^ρ := by
  let s : ℕ := 2*k
  let ε : ℝ := (ρ/4)/((s:ℝ)+1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C,hC,hdiv⟩ := BalancedDivisorPower.card_divisors_le_rpow (half_pos hε)
  have hgrow := (tendsto_rpow_atTop (half_pos hε)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hθ : 0 < ρ/2 := half_pos hρ
  have hlog := ((isLittleO_log_rpow_rpow_atTop (1:ℝ) hθ).bound
    (show (0:ℝ)<1/3 by norm_num))
  filter_upwards [hgrow.eventually_ge_atTop (C*(3:ℝ)^(ε/2)), 
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog, eventually_ge_atTop (3:ℕ)]
    with X hsize hlogX hX
  intro U j b S n hn
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1≤X)
  have hlog' : 3*Real.log X ≤ (X:ℝ)^(ρ/2) := by
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hlogX
    linarith only [hlogX]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simpa only [ArithmeticFunction.map_zero,abs_zero] using Real.rpow_nonneg hx.le ρ
  have hτ : (n.divisors.card:ℝ) ≤ (X:ℝ)^ε := calc
    _ ≤ C*(n:ℝ)^(ε/2) := hdiv n hn0.ne'
    _ ≤ C*((3:ℝ)*X)^(ε/2) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) (by positivity)) hC.le
    _ = (C*(3:ℝ)^(ε/2))*(X:ℝ)^(ε/2) := by rw [Real.mul_rpow (by norm_num) hx.le]; ring
    _ ≤ (X:ℝ)^(ε/2)*(X:ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by rw [← Real.rpow_add hx,add_halves]
  let f := fun i : ↥(blockIndices j.val) =>
    ShortAPSmoothedFactor.complexCoeffs (boxFactor U j.val i.val (b i.val i.property))
  let deg := fun i : ↥(blockIndices j.val) => ShortAPSmoothedFactor.logDegree i.val
  have he := congrArg (fun g : ArithmeticFunction ℂ => g n)
    (complex_coeff_product S (fun i => boxFactor U j.val i.val (b i.val i.property)))
  change (groupFactor U b S n:ℂ)=(∏ i∈S,f i) n at he
  have hcoef := ShortAPComplementSampling.convolution_product_coeff S f deg (fun i _ m hm =>
    ShortAPSmallConductorProduct.sampling_coeff U j.val i.val (b i.val i.property) m hm) n
  rw [←he,Complex.norm_real,Real.norm_eq_abs] at hcoef
  have hdg : (∑ i∈S,deg i) ≤1 :=
    (sum_le_sum_of_subset (show S ⊆ (blockIndices j.val).attach from fun _ _ => mem_attach ..)).trans
    (ShortAPSmallConductorProduct.sampling_degree j.val)
  have hcard : S.card ≤ s := by
    refine (card_le_card (show S ⊆ (blockIndices j.val).attach from
      fun _ _ => mem_attach ..)).trans ?_
    simpa only [s,card_attach,blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt
  have hεcap : ε*(S.card:ℝ)+ρ/2 ≤ ρ := by
    have hη : ε*((s:ℝ)+1)=ρ/4 := by dsimp only [ε]; field_simp
    have hc : (S.card:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast hcard.trans (Nat.le_succ _)
    linarith only [hη,mul_le_mul_of_nonneg_left hc hε.le,hρ]
  refine hcoef.trans ?_
  calc
    _ ≤ (n.divisors.card:ℝ)^S.card*(3*Real.log X) := by
      apply mul_le_mul
      · exact_mod_cast zeta_pow_le_divisors S.card n
      · exact log_degree_cap hX hn _ hdg
      · positivity
      · positivity
    _ ≤ ((X:ℝ)^ε)^S.card*(X:ℝ)^(ρ/2) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ _) hlog' (by positivity) (by positivity)
    _ = (X:ℝ)^(ε*(S.card:ℝ)+ρ/2) := by
      rw [← Real.rpow_natCast ((X:ℝ)^ε), ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hεcap

theorem norm_clip (f : ArithmeticFunction ℝ) {l : ℝ} (hl : 0≤l) (n : ℕ) :
    |MinorArcs.clipCoefficient f l n| ≤ l := by
  change |if |f n| ≤ l then f n else 0| ≤ l
  split
  · assumption
  · simpa only [abs_zero] using hl

theorem clip_ne_zero {f : ArithmeticFunction ℝ} {l : ℝ} {n : ℕ}
    (hn : MinorArcs.clipCoefficient f l n≠0) : f n≠0 := by
  intro h
  apply hn
  change (if |f n|≤l then f n else 0)=0
  simp [h]

theorem mul_clip_eq {f g : ArithmeticFunction ℝ} {l : ℝ} {n : ℕ}
    (h : ∀ d≤n, |f d|≤l) : (MinorArcs.clipCoefficient f l*g) n=(f*g) n := by
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro p hp
  have hd : p.1 ∣ n := ⟨p.2,(Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hp).2
  have hc : MinorArcs.clipCoefficient f l p.1=f p.1 := by
    exact if_pos (h _ (Nat.le_of_dvd hn hd))
  rw [hc]

end
end BalancedGroupPower

end BalancedGroupPowerSection

section BalancedIntermediateBoxPowerSection

open Finset Complex Filter
open scoped Interval Classical Topology

noncomputable section
namespace BalancedTypeIIBox

open GoldbachBalancedLinear ShortPrimeWindows ShortAPBoxedHB
open MinorArcs.Spectrum

private theorem popular_key {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (hi : I.Nonempty)
    (f : ι→κ) (K : Finset κ) (hmap : ∀ i∈I, f i∈K) :
    ∃ a∈I.image f, I.card ≤ K.card*(I.filter (fun i => f i=a)).card := by
  let Y := I.image f
  let count := fun a => (I.filter (fun i => f i=a)).card
  obtain ⟨a,ha,hm⟩ := Y.exists_max_image count (hi.image f)
  have hY : Y ⊆ K := by intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact hmap i hi
  refine ⟨a,ha,?_⟩
  calc I.card = ∑ b∈Y,count b := card_eq_sum_card_image f I
       _ ≤ ∑ _b∈Y,count a := sum_le_sum hm
       _ = Y.card*count a := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hY)

theorem common_choice {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (K : Finset κ) (hI : I.Nonempty)
    (P : ι→κ→Prop) (h : ∀ i∈I,∃ j∈K,P i j) : ∃ j∈K, ∃ F ⊆ I,I.card ≤ K.card*F.card ∧ ∀ i∈F,P i j := by
  choose key hk hv using (fun i : ↥I => h i i.property)
  have hne : I.attach.Nonempty := by obtain ⟨i,hi⟩ := hI; exact ⟨⟨i,hi⟩,mem_attach ..⟩
  obtain ⟨j,hj,hcount⟩ := popular_key I.attach hne key K (fun i _ => hk i)
  let D := I.attach.filter (fun i => key i=j)
  let F := D.image Subtype.val
  have hF : F.card=D.card := card_image_of_injective _ Subtype.val_injective
  obtain ⟨i,_,he⟩ := mem_image.mp hj
  refine ⟨j,he ▸ hk i,F,?_,?_,?_⟩
  · intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact a.property
  · rw [hF]; simpa only [card_attach] using hcount
  · intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp ha).2 ▸ hv a

theorem separated_subfamily (I : Finset ℕ) (hI : I.Nonempty) {H : ℕ} (hH : 0 < H) :
    ∃ F ⊆ I, MinorArcs.Spectrum.Separated H F ∧ I.card ≤ H*F.card := by
  let key := fun x : ℕ => x % H
  obtain ⟨j,_,hc⟩ := popular_key I hI key (range H) (fun x _ => mem_range.mpr (Nat.mod_lt x hH))
  let F := I.filter (fun x => key x=j)
  refine ⟨F,filter_subset ..,?_,by simpa only [card_range] using hc⟩
  intro x hx y hy hxy
  have he : x % H=y % H := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hx' := Nat.mod_add_div x H
  have hy' := Nat.mod_add_div y H
  have hdiv : x/H < y/H := lt_of_not_ge (fun h => by have hmul := Nat.mul_le_mul_left H h; omega)
  have hmul := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hdiv)
  rw [Nat.mul_succ] at hmul
  omega

private theorem dyadic_log_count {X : ℕ} (hl : 4 ≤ Real.log X) : ((Nat.log 2 X+1:ℕ):ℝ) ≤ (Real.log X)^2 := by
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hn : (Nat.log 2 X:ℝ) ≤ 2*Real.log X := by
    rw [←Real.natFloor_logb_natCast]
    exact (Nat.floor_le (div_nonneg hx (by linarith : 0 ≤ Real.log 2))).trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
      (by linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*Real.log X)]))
  push_cast; nlinarith only [hn,hl,sq_nonneg (Real.log (X:ℝ)-2)]


set_option maxHeartbeats 800000 in
/-- A dense family of large intermediate Heath–Brown boxes forces one common Mellin height. -/
theorem intermediate_box_inverse (A k : ℕ) {κ : ℝ} (hκ : 0<κ) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ᶠ X : ℕ in atTop, let l := (X:ℝ)^ρ;
      ∀ H : ℕ,(X:ℝ)^(17/36:ℝ)≤H → H≤X →
      ∀ E ⊆ Ico X (2*X),Separated (4*H) E → ((X:ℝ)/H)/l^A≤E.card →
      ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) → ∀ t : ℕ→ℕ,(∀ x∈E,t x≤H) →
      ∀ (U : ℕ) (j : Fin k) (d : Choice j.val) (S : Finset (↥(blockIndices j.val))),
      (∀ n : ℕ,groupFactor U d S n≠0 → (X:ℝ)^(1/100:ℝ)≤n ∧ (n:ℝ)≤(X:ℝ)^(31/72:ℝ)) →
      (∀ x∈E,(H:ℝ)/l^A≤‖∑ n∈Ioc x (x+t x),(boxProduct U j.val d n:ℂ)*(z x)^n‖) →
      ∃ q : ℕ,0<q ∧ (q:ℝ)≤(X:ℝ)^κ ∧ ∃ T : ℝ, |T|≤((X:ℝ)/H)^2*(X:ℝ)^κ ∧
      ∃ F ⊆ E,(X:ℝ)/H≤(X:ℝ)^κ*F.card ∧ ∀ x∈F,
        ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖≤(X:ℝ)^κ/H := by
  let A' := A+3
  obtain ⟨ρ,hρ,hInv⟩ := BalancedPowerInverse.bounded_dyadic_inverse_power A' 1 κ hκ
  refine ⟨ρ,hρ,?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hScale := (isLittleO_log_rpow_rpow_atTop (1:ℝ) hρ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hInv,BalancedGroupPower.coefficient_power k hρ,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/200)).comp hn).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4, hn.eventually hScale,
    Filter.eventually_ge_atTop (3:ℕ)] with X hinv hC hpow hlog4 hscale hX
  intro l H hlo hHX E hE hs hEc z hz t ht U j d S hsupport hhit
  change 4≤Real.log (X:ℝ) at hlog4
  have hxp : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (by omega : 1≤X)
  have hlogL : Real.log X≤l := by
    simpa only [l,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hxp.le _),one_mul] using hscale
  have hlp : 0<l := by linarith only [hlogL,hlog4]
  have hl1 : 1≤l := by linarith only [hlogL,hlog4]
  have hh := (Real.rpow_pos_of_pos hxp _).trans_le hlo
  let α₀ := groupFactor U d S
  let S' := (blockIndices j.val).attach \ S
  let β₀ := groupFactor U d S'
  let α := MinorArcs.clipCoefficient α₀ l
  let β := MinorArcs.clipCoefficient β₀ l
  have hc (n : ℕ) (hn : α n≠0) := hsupport n (by
    intro he; apply hn; change (if |groupFactor U d S n| ≤ l then groupFactor U d S n else 0)=0
    rw [he]; split <;> rfl)
  have hα (n : ℕ) (hn : X < n) : α n=0 := by
    by_contra he
    have h := (hc n he).2.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (31/72:ℝ) ≤ 1))
    exact (not_le_of_gt hn) (by exact_mod_cast h)
  have hcoef (f : ArithmeticFunction ℝ) (n : ℕ) : ‖(MinorArcs.clipCoefficient f l n:ℂ)‖ ≤ l := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BalancedGroupPower.norm_clip f hlp.le n

  have hcomp (x : ℕ) (hx : x∈E) : ((H:ℝ)/l^A)/2 ≤
      ‖∑ n∈Ioc x (x+t x),((α*β) n:ℂ)*(z x)^n‖ := by
    have hEq : (∑ n∈Ioc x (x+t x),(boxProduct U j.val d n:ℂ)*(z x)^n) =
        ∑ n∈Ioc x (x+t x),((α*β) n:ℂ)*(z x)^n := by
      rw [split_box U d S]
      apply sum_congr rfl
      intro n hn
      have hcap : n≤3*X := by
        have h₁ := (mem_Ioc.mp hn).2
        have h₂ := (mem_Ico.mp (hE hx)).2
        have h₃ := ht x hx
        omega
      have hαeq := BalancedGroupPower.mul_clip_eq (f:=α₀) (g:=β) (l:=l)
        (fun v hv => hC U j d S v (hv.trans hcap))
      have hβeq := BalancedGroupPower.mul_clip_eq (f:=β₀) (g:=α₀) (l:=l)
        (fun v hv => hC U j d S' v (hv.trans hcap))
      change (((α₀*β₀) n:ℂ)*(z x)^n)=((α*β) n:ℂ)*(z x)^n
      change (α*β) n=(α₀*β) n at hαeq
      change (β*α₀) n=(β₀*α₀) n at hβeq
      rw [hαeq,mul_comm α₀ β,hβeq,mul_comm β₀ α₀]
    rw [←hEq]
    exact (div_le_self (by positivity) (by norm_num)).trans (hhit x hx)
  let J := range (Nat.log 2 X+1)
  let P := fun x u : ℕ => (X:ℝ)^(1/100:ℝ) ≤ 2*((2^u:ℕ):ℝ) ∧ ((2^u:ℕ):ℝ) ≤ (X:ℝ)^(31/72:ℝ) ∧
    ((H:ℝ)/l^A)/2 ≤ (Nat.log 2 X+1:ℕ)*‖MinorArcs.Spectrum.dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) (2^u) x (t x) (z x)‖
  have hne : E.Nonempty := card_pos.mp (by exact_mod_cast (div_pos (div_pos hxp hh) (pow_pos hlp A)).trans_le hEc)
  obtain ⟨u,_,F,hFE,hcount,hrow⟩ := common_choice E J hne P (fun x hx => by
    obtain ⟨u,hu,hr⟩ := MinorArcs.Spectrum.dyadic_witness α β hα (by positivity : 0 < ((H:ℝ)/l^A)/2) hc (hcomp x hx)
    exact ⟨u,mem_range.mpr (Nat.lt_succ_of_le hu),hr⟩)
  let M := 2^u
  have hJ : (J.card:ℝ) ≤ l^2 := by simpa only [J,card_range] using (dyadic_log_count hlog4).trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlogL 2)
  have hFnum : ((X:ℝ)/H)/l^A' ≤ F.card := by
    have hC : (E.card:ℝ) ≤ (J.card:ℝ)*F.card := by exact_mod_cast hcount
    apply (div_le_iff₀ (pow_pos hlp _)).mpr
    have hbase := (div_le_iff₀ (pow_pos hlp _)).mp hEc
    have htot := mul_le_mul_of_nonneg_right (hC.trans (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg F.card))) (pow_nonneg hlp.le A)
    apply hbase.trans (htot.trans _)
    have hi := pow_le_pow_right₀ hl1 (by dsimp only [A']; omega : A+2 ≤ A')
    rw [pow_add l A 2] at hi
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg F.card)]
  have hFn : F.Nonempty := card_pos.mp (by exact_mod_cast (div_pos (div_pos hxp hh) (pow_pos hlp _)).trans_le hFnum)
  obtain ⟨x,hx⟩ := hFn
  obtain ⟨hloM,hhiM,_⟩ := hrow x hx
  have hMlo : (X:ℝ)^(1/200:ℝ) ≤ M := by
    have he : (X:ℝ)^(1/200:ℝ)*(X:ℝ)^(1/200:ℝ)=(X:ℝ)^(1/100:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
    change 2 ≤ (X:ℝ)^(1/200:ℝ) at hpow
    linarith only [hloM,he,mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxp.le (1/200:ℝ))]
  have hMhi := hhiM.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (31/72:ℝ) ≤ 4/9))
  have hDense : ∀ y∈F, (H:ℝ)/l^A' ≤
      ‖dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) M y (t y) (z y)‖ := by
    intro y hy
    let V := ‖MinorArcs.Spectrum.dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) M y (t y) (z y)‖
    have hv : 0 ≤ V := norm_nonneg _
    have ht := (hrow y hy).2.2
    change ((H:ℝ)/l^A)/2 ≤ (Nat.log 2 X+1:ℕ)*V at ht
    have h := ht.trans (mul_le_mul_of_nonneg_right (show ((Nat.log 2 X+1:ℕ):ℝ)≤l^2 by simpa only [J,card_range] using hJ) hv)
    apply (div_le_iff₀ (pow_pos hlp _)).mpr
    have he := (div_le_iff₀ (pow_pos hlp A)).mp (show (H:ℝ)/l^A ≤ 2*(l^2*V) by linarith only [h])
    dsimp only [A']; rw [pow_add l A 3]
    linarith only [he,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ l by linarith only [hlog4,hlogL]) (mul_nonneg (mul_nonneg (sq_nonneg l) hv) (pow_nonneg hlp.le A))]

  obtain ⟨q,hq,hqD,T,hT,F',hsub,hm,hnear⟩ := hinv H M hlo hHX hMlo hMhi F (hFE.trans hE)
    (fun x hx y hy => hs x (hFE hx) y (hFE hy)) hFnum z hz t (fun x hx => ht x (hFE hx))
    (fun n => (α n:ℂ)) (fun n => (β n:ℂ))
    (fun a _ => by simpa only [pow_one] using hcoef _ a)
    (fun n => by simpa only [pow_one] using hcoef _ n) hDense
  exact ⟨q,hq,hqD,T,hT,F',hsub.trans hFE,hm,hnear⟩


end BalancedTypeIIBox

end
end BalancedIntermediateBoxPowerSection

section BalancedOuterFrequencySection

open Complex

namespace BalancedOuterFrequency

noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)

private theorem norm_phase (θ : ℝ) : ‖phase θ‖=1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (θ β : ℝ) : phase (θ+β)=phase θ * phase β := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast; ring

theorem phase_nat_mul (n : ℕ) (θ : ℝ) : phase ((n:ℝ)*θ)=(phase θ)^n := by
  unfold phase
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast; ring

private theorem phase_int (a : ℤ) : phase (a:ℝ)=1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

theorem round_distance (θ : ℝ) : 4*|θ-(round θ:ℝ)| ≤ ‖phase θ-1‖ := by
  let d := θ-(round θ:ℝ)
  have he : phase θ=phase d := by
    calc _ = phase (d+(round θ:ℝ)) := by dsimp only [d]; rw [sub_add_cancel]
         _ = _ := by rw [phase_add,phase_int,mul_one]
  have hd : |d|≤1/2 := abs_sub_round θ
  have hangle : |Real.pi*d|≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hd Real.pi_pos.le).trans_eq (by ring)
  have hsin : 2*|d|≤|Real.sin (Real.pi*d)| := calc
    _ = 2/Real.pi*|Real.pi*d| := by rw [abs_mul,abs_of_pos Real.pi_pos]; field_simp
    _ ≤ _ := Real.mul_abs_le_abs_sin hangle
  rw [he,phase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*d/2=Real.pi*d by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) <2)]
  change 4*|d|≤ _; linarith only [hsin]

theorem large_height_of_minor_inverse {q : ℕ} {α T x H Q ρ : ℝ}
    (hx : 0 < x) (hH : 0 < H) (hNear : ‖(phase α)^q - Complex.exp (I*((T/x:ℝ):ℂ))‖ ≤ ρ)
    (hFar : ∀ a : ℤ, (q:ℝ)*Q/H ≤ |(q:ℝ)*α-(a:ℝ)|)
    (hbudget : ρ/4 ≤ ((q:ℝ)*Q/H)/2) :
    ((q:ℝ)*Q/H)/2 ≤ |T|/(2*Real.pi*x) := by
  let b : ℝ := T/(2*Real.pi*x)
  let θ := (q:ℝ)*α-b
  let a := round θ
  have hb : phase b = Complex.exp (I*((T/x:ℝ):ℂ)) := by
    have h : 2*Real.pi*b = T/x := by dsimp only [b]; field_simp [Real.pi_ne_zero, hx.ne']
    unfold phase
    rw [h,mul_comm]
  have hre : phase ((q:ℝ)*α)-phase b = (phase θ-1)*phase b := by
    rw [sub_mul,←phase_add,one_mul]
    dsimp only [θ]
    rw [sub_add_cancel]
  rw [←phase_nat_mul q α,←hb,hre,norm_mul,norm_phase,mul_one] at hNear
  have hsmall : |θ-(a:ℝ)| ≤ ρ/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact (round_distance θ).trans hNear
  have hsum : |(q:ℝ)*α-(a:ℝ)| ≤ |θ-(a:ℝ)|+|b| := by
    convert abs_add_le (θ-(a:ℝ)) b using 2 <;> dsimp only [θ] <;> ring
  have hnorm : |b| = |T|/(2*Real.pi*x) := by
    dsimp only [b]
    rw [abs_div,abs_of_pos (show (0:ℝ)<2*Real.pi*x by positivity)]
  rw [←hnorm]
  linarith [hFar a,hsum,hsmall]

end BalancedOuterFrequency

end BalancedOuterFrequencySection

section BalancedTypeIBoxPowerSection

open Finset Complex
open scoped Interval Classical

noncomputable section
namespace BalancedShortMinor

open GoldbachBalancedLinear ShortAPBoxedHB ShortPrimeWindows
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337

def phase := BalancedOuterFrequency.phase

/-- The width is measured in the original additive frequency. -/
def onMajor (H : ℕ) (Q θ : ℝ) : Prop :=
  ∃ a : ℤ, ∃ q : ℕ, 0<q ∧ (q:ℝ)≤Q ∧ |(q:ℝ)*θ-(a:ℝ)|≤Q/H

theorem far_phase_power {H : ℕ} {Q θ L : ℝ} (hH : 0<H) (hL : L≤Q) (hoff : ¬onMajor H Q θ) :
    ¬∃ q : ℕ, 0<q ∧ (q:ℝ)≤L ∧ 2*(H:ℝ)*‖(phase θ)^q-1‖≤L := by
  rintro ⟨q,hq,hqL,hsmall⟩
  have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hhp : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  let a := round ((q:ℝ)*θ)
  have hnear := BalancedOuterFrequency.round_distance ((q:ℝ)*θ)
  change 4*|(q:ℝ)*θ-(a:ℝ)| ≤ _ at hnear
  rw [BalancedOuterFrequency.phase_nat_mul] at hnear
  refine hoff ⟨a,q,hq,hqL.trans hL,?_⟩
  apply (le_div_iff₀ hhp).mpr
  change 4*|(q:ℝ)*θ-(a:ℝ)| ≤ ‖(phase θ)^q-1‖ at hnear
  have hm := mul_le_mul_of_nonneg_left hnear hhp.le
  have hb : 0 ≤ |(q:ℝ)*θ-(a:ℝ)| * (H:ℝ) := by positivity
  linarith only [hm,hsmall,hL,hb]


private theorem rational_approximant {H : ℕ} {Q θ : ℝ} (hQ : 1≤Q) (hHQ : Q≤H) (hoff : ¬onMajor H Q θ) :
    ∃ a : ℤ, ∃ q : ℕ, 0<q ∧ IsCoprime a (q:ℤ) ∧ |θ-(a:ℝ)/q|≤1/(q:ℝ)^2 ∧ Q < q ∧ (q:ℝ)≤H/Q := by
  have hQp : 0<Q := by linarith
  let M := ⌊(H:ℝ)/Q⌋₊
  have hM : 0<M := Nat.le_floor ((one_le_div hQp).mpr hHQ)
  obtain ⟨u,hu,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hM
  let q := u.den
  let a := u.num
  have hq : 0<q := u.pos
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hcop : IsCoprime a (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,q] using u.reduced)
  have hnear : |θ-(a:ℝ)/q|≤1/(((M:ℝ)+1)*q) := by simpa only [Rat.cast_def] using hu
  have hmax : (q:ℝ)≤H/Q := (Nat.cast_le.mpr hden).trans (Nat.floor_le (by positivity))
  have hMq : (q:ℝ)≤M+1 := by exact_mod_cast hden.trans (Nat.le_succ M)
  have hacc : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2 := by
    refine hnear.trans (one_div_le_one_div_of_le (pow_pos hqR _) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hMq hqR.le
  refine ⟨a,q,hq,hcop,hacc,lt_of_not_ge (fun hsmall => hoff ⟨a,q,hq,hsmall,?_⟩),hmax⟩
  have hfloor : (H:ℝ)/Q < M+1 := Nat.lt_floor_add_one _
  have hHp : 0<(H:ℝ) := lt_of_lt_of_le hQp hHQ
  have hMp : 0<(M:ℝ)+1 := by positivity
  have hqeq : (q:ℝ)*θ-(a:ℝ)=q*(θ-(a:ℝ)/q) := by field_simp
  rw [hqeq,abs_mul,abs_of_pos hqR]
  calc
    _ ≤ (q:ℝ)*(1/(((M:ℝ)+1)*q)) := mul_le_mul_of_nonneg_left hnear hqR.le
    _ = 1/((M:ℝ)+1) := by field_simp
    _ ≤ Q/H := by
      apply (le_div_iff₀ hHp).mpr
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hMp]
      linarith only [(div_lt_iff₀ hQp).mp hfloor]


private theorem hyperbolic_short_bound {X H D q : ℕ} {Q : ℝ} (hQ : 1≤Q) (hl : 2≤Real.log X) (hHX : H≤X)
    (hq : 0<q) (hD : (D:ℝ)≤H/Q)
    (hlo : Q≤q) (hhi : (q:ℝ)≤H/Q) :
    RealTypeI.hyperbolicCost (2*(H:ℝ)) D q ≤ 72*((H:ℝ)/Q)*Real.log X := by
  let l := Real.log (X:ℝ)
  let R := (H:ℝ)/Q
  change 2≤l at hl
  have hR : 0≤R := div_nonneg (Nat.cast_nonneg _) (by linarith only [hQ])
  have hRH : R≤(H:ℝ) := div_le_self (Nat.cast_nonneg _) hQ
  have hRX := hRH.trans (Nat.cast_le.mpr hHX : (H:ℝ)≤X)
  have hqpos : 0<(q:ℝ) := by exact_mod_cast hq
  have hX1 : (1:ℝ)≤X := (show (1:ℝ)≤q by exact_mod_cast hq).trans (hhi.trans hRX)
  have hXp : 0<(X:ℝ) := by linarith
  have hlog : 1+Real.log (2*(X:ℝ)) ≤ 3*l := by
    rw [Real.log_mul (by norm_num) hXp.ne']
    change 1+(Real.log 2+l)≤3*l
    linarith [Real.log_two_lt_d9]
  have hlogq : 1+Real.log (2*(q:ℝ)) ≤ 3*l := by
    apply le_trans _ hlog
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith only [hhi.trans hRX])
  have hlogD : 1+Real.log ((D:ℝ)+1) ≤ 3*l := by
    apply le_trans _ hlog
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith only [hD.trans hRX,hX1])
  have hquot : (H:ℝ)/q≤R := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith only [hQ]) hlo
  have hfirst : 8*((D:ℝ)+q)≤16*R := by linarith only [hD,hhi]
  have hsecond : 4*(2*(H:ℝ))/q≤8*R := calc
    _ = 8*((H:ℝ)/q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hquot (by norm_num)
  unfold RealTypeI.hyperbolicCost
  calc
    _ ≤ (16*R)*(3*l)+(8*R)*(3*l) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hlogq (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right hfirst (by positivity))
      · exact mul_le_mul_of_nonneg_left hlogD (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right hsecond (by positivity))
    _ = _ := by ring


/-- Deterministic Type I estimate for the power-sized arcs. -/
theorem single_long_box_at {X H x t D k : ℕ} (hX : 4≤X) (hlog : 2≤Real.log X) (hx : x∈Ico X (2*X))
    (ht : t≤H) (hH : H≤X) {Q l : ℝ} (hQ : 1≤Q) (hHQ : Q≤H) (hD : (D:ℝ)≤H/Q) (hl : 0≤l)
    (θ : ℝ) (hoff : ¬onMajor H Q θ) (U : ℕ) (j : Fin k) (b : Choice j.val) (i : ↥(blockIndices j.val))
    (hi : i.val < j.val+1)
    (hs : ∀ n>D,groupFactor U b ((blockIndices j.val).attach.erase i) n=0)
    (hc : ∀ n≤3*X, |groupFactor U b ((blockIndices j.val).attach.erase i) n|≤l) :
    ‖∑ n∈Ioc x (x+t),(boxProduct U j.val b n:ℂ)*(phase θ)^n‖ ≤ 576*l*(Real.log X)^2*(H/Q) := by
  let S := (blockIndices j.val).attach.erase i
  let α := groupFactor U b S
  let β := boxFactor U j.val i.val (b i.val i.property)
  let c := MinorArcs.clipCoefficient α l
  have hbox : boxProduct U j.val b=α*β := by
    unfold boxProduct
    exact (prod_erase_mul _ (fun i : ↥(blockIndices j.val) =>
        boxFactor U j.val i.val (b i.val i.property)) (mem_attach _ i)).symm
  have hclip (n : ℕ) (hn : D<n) : c n=0 := by
    by_contra he
    exact BalancedGroupPower.clip_ne_zero he (hs n hn)
  have hDH : D≤H := by exact_mod_cast hD.trans (div_le_self (Nat.cast_nonneg H) hQ)
  have hx' := (mem_Ico.mp hx).2
  have hconv : (∑ n∈Ioc x (x+t),(boxProduct U j.val b n:ℂ)*(phase θ)^n) =
      ∑ n∈Ioc x (x+t),((c*β) n:ℂ)*(phase θ)^n := by
    rw [hbox]
    apply sum_congr rfl
    intro n hn
    rw [BalancedGroupPower.mul_clip_eq (fun d hd => hc d (by have hb := (mem_Ioc.mp hn).2; omega))]
  obtain ⟨a,q,hq,hcop,hacc,hlo,hhi⟩ := rational_approximant hQ hHQ hoff
  have hcost := hyperbolic_short_bound hQ hlog hH hq hD hlo.le hhi
  have hmain := smooth_typeI_cost hX (by omega : x+1+t≤4*X) ht hDH c hclip hl
    (BalancedGroupPower.norm_clip α hl) U j.val i.val (b i.val i.property) hi θ a q hq hcop hacc
  rw [hconv]
  refine hmain.trans ?_
  calc
    _ ≤ l*(8*Real.log X)*(72*(H/Q)*Real.log X) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hl (by positivity))
    _ = _ := by ring

end BalancedShortMinor

end
end BalancedTypeIBoxPowerSection

section BalancedCofactorPeriodsSection

open Finset Complex
open GoldbachBalancedLinear
open GoldbachBalancedLinear.MinorArcs.Spectrum
open scoped Classical

namespace BalancedCofactor

private theorem popular_key {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (hi : I.Nonempty)
    (f : ι→κ) (K : Finset κ) (hmap : ∀ i∈I, f i∈K) :
    ∃ a∈I.image f, I.card ≤ K.card*(I.filter (fun i => f i=a)).card := by
  let Y := I.image f
  let count := fun a => (I.filter (fun i => f i=a)).card
  obtain ⟨a,ha,hm⟩ := Y.exists_max_image count (hi.image f)
  have hY : Y ⊆ K := by intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact hmap i hi
  refine ⟨a,ha,?_⟩
  calc I.card = ∑ b∈Y,count b := card_eq_sum_card_image f I
       _ ≤ ∑ _b∈Y,count a := sum_le_sum hm
       _ = Y.card*count a := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hY)

theorem common_choice {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (K : Finset κ) (hI : I.Nonempty)
    (P : ι→κ→Prop) (h : ∀ i∈I,∃ j∈K,P i j) : ∃ j∈K, ∃ F ⊆ I,I.card ≤ K.card*F.card ∧ ∀ i∈F,P i j := by
  choose key hk hv using (fun i : ↥I => h i i.property)
  have hne : I.attach.Nonempty := by obtain ⟨i,hi⟩ := hI; exact ⟨⟨i,hi⟩,mem_attach ..⟩
  obtain ⟨j,hj,hcount⟩ := popular_key I.attach hne key K (fun i _ => hk i)
  let D := I.attach.filter (fun i => key i=j)
  let F := D.image Subtype.val
  have hF : F.card=D.card := card_image_of_injective _ Subtype.val_injective
  obtain ⟨i,_,he⟩ := mem_image.mp hj
  refine ⟨j,he ▸ hk i,F,?_,?_,?_⟩
  · intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact a.property
  · rw [hF]; simpa only [card_attach] using hcount
  · intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp ha).2 ▸ hv a

private theorem recurrence_size_upper {Z : ℝ} (hZ : 78337≤Z) : (recurrenceSize (1/Z):ℝ)≤Z^5 := by
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hp : 1/((1/Z)/2) = 2*Z := by field_simp
  have heq : 4896*(1/((1/Z)/2))^4 = 78336*Z^4 := by rw [hp]; ring
  simp only [recurrenceSize,Nat.cast_add,Nat.cast_one,heq]
  have hfloor := Nat.floor_le (by positivity : 0≤78336*Z^4)
  calc _ ≤ 78337*Z^4 := by linarith only [hfloor,one_le_pow₀ hz1 (n:=4)]
       _ ≤ Z*Z^4 := mul_le_mul_of_nonneg_right hZ (pow_nonneg hz.le _)
       _ = _ := by ring

theorem cofactor_periods_at (a b s : ℕ) : ∃ K : ℕ, ∀ (X : ℕ), 2 ≤ X → ∀ l : ℝ, 100000 ≤ l →
    2*l^K ≤ (X:ℝ)^(1/4:ℝ) → ∀ H D N : ℕ,
    (X:ℝ)^(17/36:ℝ) ≤ H → 0 < D → (D:ℝ) ≤ (X:ℝ)^(1/40:ℝ) → (N:ℝ) ≤ l^s*D →
    ∀ S ⊆ Ico D N, (D:ℝ)/l^a ≤ S.card → ∀ z : ℂ, ‖z‖=1 →
    (∀ d∈S, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ l^b ∧ ‖(z^d)^q-1‖ ≤ l^b*D/H) →
    ∃ q : ℕ, 0<q ∧ (q:ℝ)≤l^K ∧ 2*(H:ℝ)*‖z^q-1‖≤l^K := by
  let u := a+b+s+1
  let r := 5*u
  let K := b+r+1
  refine ⟨K,?_⟩
  intro X hX l hlog hsaveK H D N hHlo hD hDcap hN S hS hSc z hz hret
  have hsave : 2*l^(r+b) ≤ (X:ℝ)^(1/4:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ l)
      (by dsimp [K]; omega : r+b≤K)) (by norm_num : (0:ℝ)≤2)).trans hsaveK
  let δ := 1/l^u
  let ε := l^b*D/H
  change 100000 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X:ℝ) := by linarith
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hHlo
  have hdn : 0 < (D:ℝ) := by exact_mod_cast hD
  have hne : S.Nonempty := card_pos.mp (by exact_mod_cast (div_pos hdn (pow_pos hlp a)).trans_le hSc)
  let I := Icc 1 ⌊l^b⌋₊
  let close := fun d q : ℕ => ‖(z^d)^q-1‖ ≤ ε
  obtain ⟨q,hq,F,hF,hcard,hper⟩ := common_choice S I hne close (fun d hd => by
    obtain ⟨q,hq,hcap,he⟩ := hret d hd; exact ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hcap⟩,he⟩)
  have hqp := (mem_Icc.mp hq).1
  have hIq : (I.card:ℝ) ≤ l^b := by simpa only [I,Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le (pow_nonneg hlp.le b)
  have hqcap := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (pow_nonneg hlp.le b))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (pow_pos hlp _)).mpr (one_le_pow₀ hl1)
  let R := MinorArcs.Spectrum.recurrenceSize δ
  have hrpos : 78337 ≤ l^u := by
    have he := pow_le_pow_right₀ hl1 (by dsimp only [u]; omega : 1 ≤ u)
    rw [pow_one] at he; linarith
  have hR : (R:ℝ) ≤ l^r := (recurrence_size_upper hrpos).trans_eq (by dsimp only [r]; rw [Nat.mul_comm 5 u,pow_mul])
  have hη : 4896*(1/(δ/2))^4 < (R:ℝ) := by
    simp only [R,MinorArcs.Spectrum.recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hsmall : (R:ℝ)*ε ≤ 1/2 := by
    have hbudget : 2*l^(r+b)*(D:ℝ) ≤ H := calc
      _ ≤ (X:ℝ)^(1/4:ℝ)*(X:ℝ)^(1/40:ℝ) := mul_le_mul hsave hDcap hdn.le (by positivity)
      _ = (X:ℝ)^((1/4:ℝ)+1/40) := (Real.rpow_add hx ..).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/4:ℝ)+1/40 ≤ 17/36)).trans hHlo
    calc _ ≤ l^r*ε := mul_le_mul_of_nonneg_right hR (by dsimp only [ε]; positivity)
         _ = (l^(r+b)*D)/(H:ℝ) := by dsimp only [ε]; rw [pow_add]; ring
         _ ≤ _ := (div_le_iff₀ hh).mpr (by linarith only [hbudget])
  have hFn : 0 < N := by
    obtain ⟨m,hm⟩ := hne
    exact (Nat.zero_le _).trans_lt (mem_Ico.mp (hS hm)).2
  have hmass : δ*(N:ℝ) ≤ F.card := by
    have hc : (S.card:ℝ) ≤ (I.card:ℝ)*F.card := by exact_mod_cast hcard
    have hd := (div_le_iff₀ (pow_pos hlp _)).mp (hSc.trans (hc.trans (mul_le_mul_of_nonneg_right hIq (Nat.cast_nonneg F.card))))
    change 1/l^u*(N:ℝ) ≤ _
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hlp u)).mpr
    calc _ ≤ l^s*((l^b*F.card)*l^a) := hN.trans (mul_le_mul_of_nonneg_left hd (pow_nonneg hlp.le _))
         _ = (F.card:ℝ)*l^(a+b+s) := by rw [pow_add l (a+b) s,pow_add l a b]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by dsimp only [u]; omega)) (Nat.cast_nonneg _)
  have hu : ‖z^q‖=1 := by rw [norm_pow,hz,one_pow]
  obtain ⟨m,hm,hmR,hφ⟩ := MinorArcs.Spectrum.rotation_recurrence hD hFn F (hF.trans hS) hδ hδ1 hmass hη hsmall hu (fun d hd => by
    have h := hper d hd
    change ‖(z^d)^q-1‖ ≤ ε at h
    rwa [←pow_mul,Nat.mul_comm d q,pow_mul] at h)
  have hmc := (Nat.cast_le.mpr hmR.le).trans hR
  have hq' : ((q*m:ℕ):ℝ) ≤ l^K := calc
    _ ≤ l^b*l^r := by rw [Nat.cast_mul]; exact mul_le_mul hqcap hmc (Nat.cast_nonneg m) (pow_nonneg hlp.le _)
    _ = l^(b+r) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  refine ⟨q*m,Nat.mul_pos hqp hm,hq',?_⟩
  rw [pow_mul]
  have hcast := mul_le_mul_of_nonneg_left hφ (show 0 ≤ 2*(H:ℝ) by positivity)
  apply hcast.trans
  calc _ = 4*m*l^b := by dsimp only [ε]; field_simp; ring
       _ ≤ 4*l^r*l^b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmc (by norm_num)) (pow_nonneg hlp.le _)
       _ ≤ l*l^r*l^b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)) (pow_nonneg hlp.le _)
       _ = _ := by dsimp only [K]; rw [pow_succ,pow_add]; ring

end BalancedCofactor

end BalancedCofactorPeriodsSection

section BalancedTypeIIGeometrySection

open Finset
open scoped Classical

noncomputable section
namespace BalancedTangent

private theorem tangent_parameters {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T)
    {x H M : ℕ} (hx : 0 < x) (hH : 0 < H) (hM : 0 < M)
    (hxl : Y/2 ≤ x) (hxu : (x:ℝ) ≤ 2*Y) (hHl : T ≤ H) (hHu : (H:ℝ) ≤ 2*T)
    (hM2 : (M:ℝ)^2 ≤ 16*x) (hfit : (M:ℝ)^2 ≤ Y*T) (hraw : 2 ≤ (M:ℝ)/(Y*T)^(1/4:ℝ)) :
    let R := (Y*T)^(1/4:ℝ)
    let Q := ⌊(M:ℝ)/R⌋₊
    let U := ⌈3*(Q:ℝ)*x/(M:ℝ)^2⌉₊
    let L := (H:ℝ)*Q/M
    0 < Q ∧ (M:ℝ)/(2*R) ≤ Q ∧ Q^2 ≤ M ∧ (M:ℝ)^4 ≤ 256*(x:ℝ)*H*(Q:ℝ)^4 ∧
    (Q:ℝ)/16 ≤ U ∧ T/(2*R) ≤ L ∧
    (U:ℝ)*Q*L^2 ≤ 80*H ∧ (H:ℝ) ≤ 32*((U:ℝ)*Q*L^2) := by
  let R := (Y*T)^(1/4:ℝ)
  let Q := ⌊(M:ℝ)/R⌋₊
  let U := ⌈3*(Q:ℝ)*x/(M:ℝ)^2⌉₊
  let L := (H:ℝ)*Q/M
  have hxp : 0 < (x:ℝ) := by exact_mod_cast hx
  have hhp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hr : 0 < R := Real.rpow_pos_of_pos (mul_pos hY hT) _
  have hfour : R^4=Y*T := by dsimp only [R]; rw [←Real.rpow_natCast,←Real.rpow_mul (mul_nonneg hY.le hT.le)]; norm_num
  have hqu : (Q:ℝ) ≤ (M:ℝ)/R := Nat.floor_le (div_nonneg hm.le hr.le)
  have hfloor := Nat.lt_floor_add_one ((M:ℝ)/R)
  change (M:ℝ)/R < (Q:ℝ)+1 at hfloor
  change 2 ≤ (M:ℝ)/R at hraw
  have hql : (M:ℝ)/(2*R) ≤ Q := by
    rw [show (M:ℝ)/(2*R)=(M/R)/2 by ring]
    linarith only [hfloor,hraw]
  have hqp := (div_pos hm (mul_pos (by norm_num) hr)).trans_le hql
  have hq : 0 < Q := by exact_mod_cast hqp
  have hq1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hsq : (Q:ℝ)^2 ≤ M := by
    have hmr : (M:ℝ) ≤ R^2 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (sq_nonneg R)
      simpa only [←pow_mul,show 2*2=4 by decide,hfour] using hfit
    apply (pow_le_pow_left₀ hqp.le hqu 2).trans
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by rw [sq (M:ℝ)]; exact mul_le_mul_of_nonneg_left hmr hm.le)
  have hYt : Y*T ≤ 2*((x:ℝ)*H) := calc
    _ ≤ (2*(x:ℝ))*(H:ℝ) := mul_le_mul (by linarith) hHl hT.le (by positivity)
    _ = _ := by ring
  have hyt : (x:ℝ)*H ≤ 4*(Y*T) := (mul_le_mul hxu hHu hhp.le (by positivity)).trans_eq (by ring)
  have hscale : (M:ℝ)^4 ≤ 32*((x:ℝ)*H*(Q:ℝ)^4) := calc
    _ ≤ ((Q:ℝ)*(2*R))^4 := pow_le_pow_left₀ hm.le ((div_le_iff₀ (mul_pos (by norm_num) hr)).mp hql) 4
    _ = 16*R^4*(Q:ℝ)^4 := by ring
    _ ≤ _ := by rw [hfour]; linarith only [mul_le_mul_of_nonneg_right hYt (pow_nonneg hqp.le 4)]
  have hupper : (x:ℝ)*H*(Q:ℝ)^4 ≤ 4*(M:ℝ)^4 := calc
    _ ≤ (4*(Y*T))*((M:ℝ)/R)^4 := mul_le_mul hyt (pow_le_pow_left₀ hqp.le hqu 4) (pow_nonneg hqp.le _) (by positivity)
    _ = _ := by rw [←hfour]; field_simp
  let Z := (Q:ℝ)*x/(M:ℝ)^2
  have hz : 0 < Z := by dsimp only [Z]; positivity
  have hZ : 1 ≤ 16*Z := by
    have h := hM2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hxp.le hq1) (by norm_num : (0:ℝ) ≤ 16))
    change 1 ≤ 16*((Q:ℝ)*x/(M:ℝ)^2)
    rw [←mul_div_assoc]; exact (one_le_div (sq_pos_of_pos hm)).mpr h
  have hUlo : 3*Z ≤ U := (le_of_eq (by dsimp only [Z]; ring)).trans (Nat.le_ceil (3*(Q:ℝ)*x/(M:ℝ)^2))
  have hUhi : (U:ℝ) ≤ 20*Z := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*(Q:ℝ)*x/(M:ℝ)^2)
    have he : 3*(Q:ℝ)*x/(M:ℝ)^2=3*Z := by dsimp only [Z]; ring
    change (U:ℝ) < _ at h; rw [he] at h
    linarith only [h,hZ,le_of_lt hz]
  have hQty : (Q:ℝ)/16 ≤ U := by
    apply le_trans _ hUlo
    dsimp only [Z]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 16) (sq_pos_of_pos hm)).mpr
    linarith only [mul_le_mul_of_nonneg_left hM2 hqp.le,mul_nonneg hqp.le hxp.le]
  have hLc : T/(2*R) ≤ L := calc
    _ = T*((M:ℝ)/(2*R))/M := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hHl hql (by positivity) hhp.le) hm.le
  have hcap : (U:ℝ)*Q*L^2 ≤ 80*H := calc
    _ ≤ (20*Z)*Q*L^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUhi hqp.le) (sq_nonneg L)
    _ = (20*(H:ℝ)/(M:ℝ)^4)*((x:ℝ)*H*(Q:ℝ)^4) := by dsimp only [L,Z]; ring
    _ ≤ (20*(H:ℝ)/(M:ℝ)^4)*(4*(M:ℝ)^4) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by field_simp; norm_num
  have hfloor' : (H:ℝ) ≤ 32*((U:ℝ)*Q*L^2) := calc
    _ ≤ (H:ℝ)/(M:ℝ)^4*(32*((x:ℝ)*H*(Q:ℝ)^4)) := by
       have h := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (H:ℝ)/(M:ℝ)^4)
       exact (le_of_eq (by field_simp : (H:ℝ)=H/(M:ℝ)^4*(M:ℝ)^4)).trans h
    _ = 32*(Z*Q*L^2) := by dsimp only [Z,L]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hUlo,hz] : Z ≤ U) hqp.le) (sq_nonneg L)) (by norm_num)
  exact ⟨hq,hql,by exact_mod_cast hsq,(hscale.trans (by linarith only [mul_nonneg (mul_nonneg hxp.le hhp.le) (pow_nonneg hqp.le 4)])),hQty,hLc,hcap,hfloor'⟩

noncomputable def tangentDen (G H d M : ℕ) : ℕ :=
  ⌊(M:ℝ)/(((G:ℝ)/d)*((H:ℝ)/d))^(1/4:ℝ)⌋₊

private theorem division_gap (x : ℕ) {d : ℕ} (hd : 0 < d) : (x:ℝ)/d < ((x/d:ℕ):ℝ)+1 := by
  apply (div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
  have he := Nat.mod_add_div x d
  have hr := Nat.mod_lt x hd
  exact_mod_cast (show x < (x/d+1)*d by rw [Nat.add_mul,Nat.mul_comm (x/d) d,one_mul]; omega)

/-- The same denominator height works for all starts sharing the two factor scales and the outer cofactor. -/
theorem physical_tangent_parameters_at (G p : ℕ) (l : ℝ) (hG : 2 ≤ G)
    (hpow : 128 ≤ (G:ℝ)^(1/100:ℝ)) (hlog : l^(p*10000) ≤ (G:ℝ)^(1/100:ℝ)) :
    ∀ H d M : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → (H:ℝ) ≤ (G:ℝ)^(51/100:ℝ) → 0 < d → (d:ℝ) ≤ (G:ℝ)^(1/40:ℝ) →
    (G:ℝ)^(5/12:ℝ) ≤ M → d*M^2 ≤ 6*G → ∀ x∈Ico G (2*G),
    let y := x/d
    let h := H/d+1
    let Q := tangentDen G H d M
    let U := ⌈3*(Q:ℝ)*y/(M:ℝ)^2⌉₊
    let L := (h:ℝ)*Q/M
    let P := l^p
    0 < y ∧ h ≤ y ∧ Q^2 ≤ M ∧ 128 ≤ Q ∧ (G:ℝ)^(1/100:ℝ) ≤ Q ∧ (M:ℝ)^2 ≤ 16*y ∧
    (M:ℝ)^4 ≤ 256*(y:ℝ)*h*(Q:ℝ)^4 ∧ P^10000 ≤ Q ∧ P^10000 ≤ U ∧ P^10000 ≤ L ∧
    (U:ℝ)*Q*L^2 ≤ 80*h ∧ (h:ℝ) ≤ 32*((U:ℝ)*Q*L^2) := by
  intro H d M hlo hHG hHhi hd hdc hmc hmd x hx
  let Y := (G:ℝ)/d
  let T := (H:ℝ)/d
  let R := (Y*T)^(1/4:ℝ)
  let Q := tangentDen G H d M
  let h := H/d+1
  let y := x/d
  let U := ⌈3*(Q:ℝ)*y/(M:ℝ)^2⌉₊
  let L := (h:ℝ)*Q/M
  let P := l^p
  have hG1 : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hGp : 0 < (G:ℝ) := by linarith
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hhr := (Real.rpow_pos_of_pos hGp _).trans_le hlo
  have hmr := (Real.rpow_pos_of_pos hGp _).trans_le hmc
  have hmp : 0 < M := by exact_mod_cast hmr
  have hTp : 0 < T := div_pos hhr hdr
  have hYp : 0 < Y := div_pos hGp hdr
  have hRp : 0 < R := Real.rpow_pos_of_pos (mul_pos hYp hTp) _
  change 128 ≤ (G:ℝ)^(1/100:ℝ) at hpow
  have hcmp {s t : ℝ} (hst : s ≤ t) : (G:ℝ)^s ≤ (G:ℝ)^t := Real.rpow_le_rpow_of_exponent_le hG1 hst
  have hTlow : (G:ℝ)^(11/25:ℝ) ≤ T := (le_div_iff₀ hdr).mpr (calc
    _ ≤ (G:ℝ)^(11/25:ℝ)*(G:ℝ)^(1/40:ℝ) := mul_le_mul_of_nonneg_left hdc (by positivity)
    _ = (G:ℝ)^((11/25:ℝ)+1/40) := (Real.rpow_add hGp ..).symm
    _ ≤ _ := (hcmp (by norm_num : (11/25:ℝ)+1/40 ≤ 17/36)).trans hlo)
  have hT128 : 128 ≤ T := hpow.trans ((hcmp (by norm_num : (1/100:ℝ) ≤ 11/25)).trans hTlow)
  have hTY : T ≤ Y := div_le_div_of_nonneg_right (Nat.cast_le.mpr hHG) hdr.le
  have hRcap : R ≤ (G:ℝ)^(19/50:ℝ) := calc
    _ ≤ ((G:ℝ)*(G:ℝ)^(51/100:ℝ))^(1/4:ℝ) := Real.rpow_le_rpow (mul_nonneg hYp.le hTp.le) (mul_le_mul (div_le_self hGp.le hd1)
        ((div_le_self hhr.le hd1).trans hHhi) hTp.le hGp.le) (by norm_num)
    _ = (G:ℝ)^(((1:ℝ)+51/100)*(1/4)) := by rw [Real.rpow_mul hGp.le,Real.rpow_add hGp,Real.rpow_one]
    _ ≤ _ := hcmp (by norm_num)
  have hraw : 2*(G:ℝ)^(1/50:ℝ) ≤ (M:ℝ)/R := (le_div_iff₀ hRp).mpr (calc
    _ ≤ ((G:ℝ)^(1/100:ℝ)*(G:ℝ)^(1/50:ℝ))*(G:ℝ)^(19/50:ℝ) := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [hpow] : 2 ≤ (G:ℝ)^(1/100:ℝ)) (by positivity)) hRcap hRp.le (by positivity)
    _ = (G:ℝ)^((1/100:ℝ)+1/50+19/50) := by rw [Real.rpow_add hGp,Real.rpow_add hGp]
    _ ≤ _ := (hcmp (by norm_num : (1/100:ℝ)+1/50+19/50 ≤ 5/12)).trans hmc)
  have hlogP : P^10000 ≤ (G:ℝ)^(1/100:ℝ) := by simpa only [P,←pow_mul] using hlog
  have hyu : (y:ℝ) ≤ 2*Y := (Nat.cast_div_le (α:=ℝ) (m:=x) (n:=d)).trans (calc
    _ ≤ (2*(G:ℝ))/d := div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hx).2.le) hdr.le
    _ = _ := by dsimp only [Y]; ring)
  have hyl : Y/2 ≤ (y:ℝ) := by
    have h := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hx).1 : (G:ℝ) ≤ x) hdr.le).trans_lt (division_gap x hd)
    change Y < (y:ℝ)+1 at h
    linarith only [h,hTY,hT128]
  have hyl' : 0 < y := by exact_mod_cast (div_pos hYp (by norm_num : (0:ℝ) < 2)).trans_le hyl
  have hHu : (h:ℝ) ≤ 2*T := by
    dsimp only [h]; push_cast
    have h := Nat.cast_div_le (α:=ℝ) (m:=H) (n:=d)
    change _ ≤ T at h; linarith only [h,hT128]
  have hHl : T ≤ (h:ℝ) := by simpa only [h,Nat.cast_add,Nat.cast_one] using (division_gap H hd).le
  have hM2 : (M:ℝ)^2 ≤ 6*Y := by
    change _ ≤ 6*((G:ℝ)/d)
    rw [←mul_div_assoc]; apply (le_div_iff₀ hdr).mpr
    have he : (d:ℝ)*(M:ℝ)^2 ≤ 6*G := by exact_mod_cast hmd
    linarith only [he]
  have hM2x : (M:ℝ)^2 ≤ 16*y := by linarith only [hM2,hyl,hYp]
  have hfit : (M:ℝ)^2 ≤ Y*T := hM2.trans (by linarith only [mul_le_mul_of_nonneg_left (show 6 ≤ T by linarith) hYp.le])
  have h₂ : 2 ≤ (M:ℝ)/R := (by linarith only [Real.one_le_rpow hG1 (by norm_num : (0:ℝ) ≤ 1/50)] : 2 ≤ 2*(G:ℝ)^(1/50:ℝ)).trans hraw
  obtain ⟨hqp,hqlo,hqs,hbal,hUlo,hLlo,hcap,hcap'⟩ := tangent_parameters hYp hTp hyl' (Nat.succ_pos _) hmp hyl hyu hHl hHu hM2x hfit h₂
  have hQlo : (G:ℝ)^(1/50:ℝ) ≤ Q := by
    change M/(2*R) ≤ (Q:ℝ) at hqlo
    rw [show (M:ℝ)/(2*R)=(M/R)/2 by ring] at hqlo
    linarith only [hqlo,hraw]
  have hUbig : (G:ℝ)^(1/100:ℝ) ≤ U := by
    apply le_trans _ hUlo
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
    calc _ ≤ (G:ℝ)^(1/100:ℝ)*(G:ℝ)^(1/100:ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hpow]) (by positivity)
         _ = (G:ℝ)^(1/50:ℝ) := by rw [←Real.rpow_add hGp]; norm_num
         _ ≤ _ := hQlo
  have hLbig : (G:ℝ)^(1/100:ℝ) ≤ L := by
    apply le_trans _ hLlo
    apply (le_div_iff₀ (mul_pos (by norm_num) hRp)).mpr
    calc _ ≤ (G:ℝ)^(1/100:ℝ)*((G:ℝ)^(1/100:ℝ)*(G:ℝ)^(19/50:ℝ)) := mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith only [hpow]) hRcap hRp.le (by positivity)) (by positivity)
         _ = (G:ℝ)^((1/100:ℝ)+(1/100+19/50)) := by rw [Real.rpow_add hGp,Real.rpow_add hGp]
         _ ≤ _ := (hcmp (by norm_num : (1/100:ℝ)+(1/100+19/50) ≤ 11/25)).trans hTlow
  have hYG : 4*(H:ℝ) ≤ G := calc
    _ ≤ (G:ℝ)^(1/100:ℝ)*(G:ℝ)^(51/100:ℝ) := mul_le_mul (by linarith only [hpow]) hHhi hhr.le (by positivity)
    _ = (G:ℝ)^((1/100:ℝ)+51/100) := (Real.rpow_add hGp ..).symm
    _ ≤ _ := by simpa only [Real.rpow_one] using hcmp (by norm_num : (1/100:ℝ)+51/100 ≤ 1)
  have hhy : h ≤ y := by
    have h : 4*T ≤ Y := by dsimp only [T,Y]; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hYG hdr.le
    exact_mod_cast hHu.trans (by linarith only [h,hyl] : 2*T ≤ (y:ℝ))
  have hQ' := (hcmp (by norm_num : (1/100:ℝ) ≤ 1/50)).trans hQlo
  exact ⟨hyl',hhy,hqs,by exact_mod_cast hpow.trans hQ',hQ',hM2x,hbal,hlogP.trans hQ',hlogP.trans hUbig,hlogP.trans hLbig,hcap,hcap'⟩

end BalancedTangent

end
end BalancedTypeIIGeometrySection

section BalancedShallowPowerSection

open Finset Filter BalancedTangent
open scoped Classical

noncomputable section
namespace BalancedTangentShallow

private theorem incidence_rows {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (r : ι→κ→Prop) [DecidableRel r] : ((S ×ˢ T).filter (fun p => r p.1 p.2)).card = ∑ i∈S,(T.filter (r i)).card := by
  simp only [card_eq_sum_ones,sum_filter,sum_product]

private theorem log_mono_nat {m n : ℕ} (h : m≤n) : Real.log (m:ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with he | hp
  · simpa [he] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)


open Finset

private def strip (m q a B N : ℕ) := (Icc 1 N).filter (fun n => q*n ≤ a*m+B ∧ a*m ≤ q*n+B)

private theorem strip_count (m q a B N : ℕ) (hq : 0 < q) : (strip m q a B N).card ≤2*B/q+1 := by
  let S := strip m q a B N
  change S.card ≤ 2*B/q+1
  by_cases hne : S.Nonempty
  · let s := S.min' hne
    have hs := (mem_filter.mp (S.min'_mem hne)).2
    change q*s ≤ a*m+B ∧ a*m ≤ q*s+B at hs
    have hsub : S ⊆ Icc s (s+2*B/q) := by
      intro n hn
      have hsn := S.min'_le n hn
      obtain ⟨_,hn₁,_⟩ := mem_filter.mp hn
      have he : q*(n-s) ≤2*B := by
        rw [Nat.mul_sub]; change q*n ≤ a*m+B at hn₁; omega
      have hd : n-s ≤2*B/q := (Nat.le_div_iff_mul_le hq).mpr (by rwa [Nat.mul_comm _ q])
      exact mem_Icc.mpr ⟨hsn,by omega⟩
    simpa only [Nat.card_Icc,Nat.add_assoc,Nat.add_sub_cancel_left] using card_le_card hsub
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]; exact Nat.zero_le _

noncomputable def closeAt (m q Q N : ℕ) := (Icc 1 N).filter (fun n => ∃ a : ℕ, q*n ≤ a*m+m/Q ∧ a*m ≤ q*n+m/Q)

private theorem fixed_direction_count {M m q Q N : ℕ} (hM : 0 < M) (hm : m∈Ico M (2*M)) (hq : 0 < q) (hQ : 0 < Q) :
    ((closeAt m q Q N).card:ℝ) ≤ ((q:ℝ)*N/M+2)*(4*M/(Q*(q:ℝ))+1) := by
  let B := m/Q
  let A := (q*N+B)/m
  let S := closeAt m q Q N
  have hmpos : 0 < m := hM.trans_le (mem_Ico.mp hm).1
  have hr : 0 <(M:ℝ) := by exact_mod_cast hM
  have hmr : 0 <(m:ℝ) := by exact_mod_cast hmpos
  have hqr : 0 <(q:ℝ) := by exact_mod_cast hq
  have hQr : 0 <(Q:ℝ) := by exact_mod_cast hQ
  have hsub : S ⊆ (range (A+1)).biUnion (fun a => strip m q a B N) := by
    intro n hn
    obtain ⟨hnI,a,h₁,h₂⟩ := mem_filter.mp hn
    have ha : a ≤ A := (Nat.le_div_iff_mul_le hmpos).mpr (h₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_left q (mem_Icc.mp hnI).2) B))
    exact mem_biUnion.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),mem_filter.mpr ⟨hnI,h₁,h₂⟩⟩
  have hcount : S.card ≤(A+1)*(2*B/q+1) := calc
    _ ≤ ∑ a∈range (A+1),(strip m q a B N).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _a∈range (A+1),(2*B/q+1) := sum_le_sum (fun a _ => strip_count m q a B N hq)
    _ = _ := by simp
  have hB : (B:ℝ) ≤(m:ℝ)/Q := Nat.cast_div_le
  have hB1 : (B:ℝ) ≤ m := Nat.cast_le.mpr (Nat.div_le_self m Q)
  have hAr : (A:ℝ) ≤ (q:ℝ)*N/M+1 := calc
    _ ≤ (((q*N+B:ℕ):ℝ)/(m:ℝ)) := Nat.cast_div_le
    _ ≤ ((q:ℝ)*N+m)/m := by push_cast; gcongr
    _ = (q:ℝ)*N/m+1 := by rw [add_div,div_self hmr.ne']
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (by positivity) hr (Nat.cast_le.mpr (mem_Ico.mp hm).1)) _
  have hBr : ((2*B/q:ℕ):ℝ) ≤4*M/(Q*(q:ℝ)) := calc
    _ ≤ ((2*B:ℕ):ℝ)/q := Nat.cast_div_le
    _ ≤ (2*((2*(M:ℝ))/Q))/q := by push_cast; gcongr; exact hB.trans (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hm).2.le) hQr.le)
    _ = _ := by ring
  apply (Nat.cast_le.mpr hcount).trans
  push_cast
  exact mul_le_mul (by linarith only [hAr]) (by linarith only [hBr]) (by positivity) (by positivity)

/-- Lattice points whose slope is approximated with a short denominator, counted before a window is chosen. -/
noncomputable def smallDirectionPairs (M N D Q : ℕ) := (Ico M (2*M) ×ˢ Icc 1 N).filter (fun p => ∃ q∈Ioc 0 D, p.2∈closeAt p.1 q Q N)

theorem small_direction_count {M N D Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) :
    ((smallDirectionPairs M N D Q).card:ℝ) ≤ 4*M*N*D/Q+(N:ℝ)*D^2+8*(M:ℝ)^2*(1+Real.log D)/Q+2*M*D := by
  let I := Ico M (2*M)
  let F := fun m => (Icc 1 N).filter (fun n => ∃ q∈Ioc 0 D,n∈closeAt m q Q N)
  have hrows : (smallDirectionPairs M N D Q).card=∑ m∈I,(F m).card :=
    incidence_rows I (Icc 1 N) (fun m n => ∃ q∈Ioc 0 D,n∈closeAt m q Q N)
  have hr : 0 <(M:ℝ) := by exact_mod_cast hM
  have hQr : 0 <(Q:ℝ) := by exact_mod_cast hQ
  let bound := fun q : ℕ => 4*(N:ℝ)/Q+(D:ℝ)*N/M+(8*(M:ℝ)/Q)*(q:ℝ)⁻¹+2
  have hrow (m : ℕ) (hm : m∈I) : ((F m).card:ℝ) ≤ ∑ q∈Ioc 0 D,bound q := by
    have hsub : F m ⊆ (Ioc 0 D).biUnion (fun q => closeAt m q Q N) := by
      intro n hn
      have hmem : n∈Icc 1 N ∧ ∃ q∈Ioc 0 D,n∈closeAt m q Q N := by simpa only [F,mem_filter] using hn
      obtain ⟨_,q,hq,hh⟩ := hmem
      exact mem_biUnion.mpr ⟨q,hq,hh⟩
    have hc : (F m).card ≤∑ q∈Ioc 0 D,(closeAt m q Q N).card := (card_le_card hsub).trans card_biUnion_le
    apply (by exact_mod_cast hc : ((F m).card:ℝ) ≤∑ q∈Ioc 0 D,((closeAt m q Q N).card:ℝ)).trans
    apply sum_le_sum
    intro q hq
    have hqp : 0 <(q:ℝ) := by exact_mod_cast (mem_Ioc.mp hq).1
    apply (fixed_direction_count hM hm (mem_Ioc.mp hq).1 hQ).trans
    calc _ = 4*(N:ℝ)/Q+(q:ℝ)*N/M+(8*(M:ℝ)/Q)*(q:ℝ)⁻¹+2 := by field_simp; ring
         _ ≤ _ := by dsimp only [bound]; gcongr; exact_mod_cast (mem_Ioc.mp hq).2
  have hI : I.card=M := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have he : (∑ q∈Ioc 0 D,bound q) = D*(4*(N:ℝ)/Q+D*N/M)+(8*M/Q)*(harmonic D:ℝ)+D*2 := by
    dsimp only [bound]
    rw [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.DivisorSquareMean.real_harmonic_eq_sum]
    simp only [sum_add_distrib,←mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    ring
  rw [hrows,Nat.cast_sum]
  apply (sum_le_sum hrow).trans
  rw [sum_const,hI,nsmul_eq_mul,he]
  calc _ ≤ (M:ℝ)*(D*(4*(N:ℝ)/Q+D*N/M)+(8*M/Q)*(1+Real.log D)+D*2) := by
           gcongr; exact harmonic_le_one_add_log D
       _ = _ := by field_simp

/-- Denominators shorter than a logarithmic fraction of the chosen scale contribute negligible total mass. -/
theorem short_direction_saving_at (A X : ℕ) (l : ℝ) (hX : 2≤X)
    (hlog : 8≤l) (hlogX : Real.log X≤l) :
    ∀ M N Q : ℕ, 0 < M → M ≤ N → N ≤ X → 16*l^(A+2)≤(Q:ℝ) → Q^2≤M →
      ((smallDirectionPairs M N ⌊(Q:ℝ)/l^(A+1)⌋₊ Q).card:ℝ) ≤ M*N/l^A := by
  let K := A+1
  intro M N Q hM hMN hNX hgrow hQsq
  have hMNX : M ≤ X := hMN.trans hNX
  have hlarge : 1 ≤ (Q:ℝ) := by
    have hh := one_le_pow₀ (by linarith : 1 ≤ l) (n:=A+2)
    linarith only [hgrow, mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤16 by norm_num)]
  let L := l^K
  let D := ⌊(Q:ℝ)/L⌋₊
  change 8 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hL : 0 < L := pow_pos hlp _
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hxp : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hqp : 0 <(Q:ℝ) := zero_lt_one.trans_le hlarge
  have hq : 0 < Q := by exact_mod_cast hqp
  have hD : (D:ℝ) ≤(Q:ℝ)/L := Nat.floor_le (by positivity)
  have hDM : D ≤ Q := by exact_mod_cast hD.trans (div_le_self (Nat.cast_nonneg Q) hL1)
  have hQN : Q ≤ N := (show Q ≤ Q^2 by simpa [sq] using Nat.le_mul_self Q).trans (hQsq.trans hMN)
  have hdlog : Real.log D ≤ l :=
    (log_mono_nat (hDM.trans (hQN.trans hNX))).trans hlogX
  have hbudget : 8*(1+Real.log D)*L ≤(Q:ℝ) := calc
    _ ≤ 16*l*L := by linarith only [mul_le_mul_of_nonneg_right hdlog hL.le,mul_le_mul_of_nonneg_right hl1 hL.le]
    _ = 16*l^(K+1) := by rw [pow_succ]; dsimp only [L]; ring
    _ ≤ _ := hgrow
  have hfirst : 4*(M:ℝ)*N*D/Q ≤ 4*(M:ℝ)*N/L := by
    calc _ ≤ 4*(M:ℝ)*N*(Q/L)/Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) hqp.le
         _ = _ := by field_simp
  have hdsq : (D:ℝ)^2 ≤(M:ℝ)/L := calc
    _ ≤ ((Q:ℝ)/L)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2
    _ = ((Q:ℝ)^2/L)*(1/L) := by ring
    _ ≤ ((M:ℝ)/L)*1 := mul_le_mul (div_le_div_of_nonneg_right (by exact_mod_cast hQsq) hL.le)
      ((div_le_one hL).mpr hL1) (by positivity) (by positivity)
    _ = _ := mul_one _
  have hthird : 8*(M:ℝ)^2*(1+Real.log D)/Q ≤ (M:ℝ)*N/L := by
    calc _ ≤ (M:ℝ)^2/L := (div_le_div_iff₀ hqp hL).mpr (by linarith only [mul_le_mul_of_nonneg_right hbudget (sq_nonneg (M:ℝ))])
         _ ≤ _ := div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMN) (Nat.cast_nonneg M)) hL.le
  have hDN : (D:ℝ) ≤(N:ℝ)/L := hD.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hQN) hL.le)
  apply (small_direction_count (M:=M) (N:=N) (D:=D) hM hq).trans
  calc _ ≤ 4*(M:ℝ)*N/L+(N:ℝ)*((M:ℝ)/L)+(M:ℝ)*N/L+2*(M:ℝ)*((N:ℝ)/L) := by
            exact add_le_add (add_le_add (add_le_add hfirst (mul_le_mul_of_nonneg_left hdsq (Nat.cast_nonneg N))) hthird)
              (mul_le_mul_of_nonneg_left hDN (by positivity))
       _ = 8*((M:ℝ)*N/L) := by ring
       _ = ((M:ℝ)*N/l^A)*(8/l) := by dsimp only [L,K]; rw [pow_succ]; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hlog)

private theorem point_multiplicity (I : Finset ℕ) (n H : ℕ) : (I.filter (fun x => n∈Ioc x (x+H))).card ≤ H := by
  have hsub : I.filter (fun x => n∈Ioc x (x+H)) ⊆ Ico (n-H) n := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).2
    exact mem_Ico.mpr ⟨by omega,hl⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

/-- Averaging the short directions over the starting point costs at most the physical length of the window. -/
theorem short_direction_window_mass_at (A X : ℕ) (l : ℝ) (hX : 2≤X)
    (hlog : 8≤l) (hlogX : Real.log X≤l)
    (M N Q : ℕ) (hM : 0<M) (hMN : M≤N) (hNX : N≤X)
    (hsave : 16*l^(A+2)≤(Q:ℝ)) (hQ : Q^2≤M) (H d : ℕ) :
    let P := smallDirectionPairs M N ⌊(Q:ℝ)/l^(A+1)⌋₊ Q
    (∑ x∈Ico X (2*X),((P.filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card:ℝ)) ≤ (H:ℝ)*(M*N/l^A) := by
  let P := smallDirectionPairs M N ⌊(Q:ℝ)/l^(A+1)⌋₊ Q
  let I := Ico X (2*X)
  have he : (∑ x∈I,(P.filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card) =
      ∑ p∈P,(I.filter (fun x => d*p.1*p.2∈Ioc x (x+H))).card := by
    simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
  have hc : (∑ p∈P,(I.filter (fun x => d*p.1*p.2∈Ioc x (x+H))).card) ≤ P.card*H :=
    (sum_le_sum (fun p _ => point_multiplicity I (d*p.1*p.2) H)).trans_eq (by simp)
  apply le_trans (by exact_mod_cast he.le.trans hc : (∑ x∈I,((P.filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card:ℝ)) ≤(P.card:ℝ)*H)
  rw [mul_comm (P.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (short_direction_saving_at A X l hX hlog hlogX M N Q hM hMN hNX hsave hQ) (Nat.cast_nonneg H)

noncomputable def shallowCount (l : ℝ) (G H M N v d x : ℕ) : ℕ :=
  let Q := tangentDen G H d M
  ((smallDirectionPairs M N ⌊(Q:ℝ)/l^v⌋₊ Q).filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card

theorem shallow_family_at (A B G : ℕ) (C l : ℝ) (hG : 2≤G) (hl : 8≤l) (hlC : C≤l)
    (hlogG : Real.log G≤l) (hpow : 128≤(G:ℝ)^(1/100:ℝ)) (hSave : 16*l^(A+B+5)≤(G:ℝ)^(1/100:ℝ)) :
    ∀ H M N D : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → (H:ℝ)≤(G:ℝ)^(51/100:ℝ) → (G:ℝ)^(5/12:ℝ) ≤ M → M ≤ N → N ≤ G →
    (M:ℝ)*N*D ≤ C*G → ∀ S : Finset ℕ, (S.card:ℝ) ≤ l*D →
    (∀ d∈S,0 < d ∧ (d:ℝ) ≤ (G:ℝ)^(1/40:ℝ) ∧ d*M^2 ≤ 6*G) →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ G/l^A ∧ ∀ x∈Ico G (2*G),x∉E →
      (∑ d∈S,(shallowCount l G H M N (A+B+3+1) d x:ℝ)) ≤ H/l^B := by
  let e := A+B+3
  intro H M N D hlo hHG hr hM hMN hNG hprod S hSc hS
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hgp : 0 < G := by omega
  have hx : 0 < (G:ℝ) := by exact_mod_cast hgp
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hm : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hM
  let I := Ico G (2*G)
  let mass := fun x => ∑ d∈S,(shallowCount l G H M N (e+1) d x:ℝ)
  let E := I.filter (fun x => (H:ℝ)/l^B < mass x)
  have per (d : ℕ) (hd : d∈S) : (∑ x∈I,(shallowCount l G H M N (e+1) d x:ℝ)) ≤ H*((M:ℝ)*N/l^e) := by
    obtain ⟨hdp,hdX,hfit⟩ := hS d hd
    have hg := physical_tangent_parameters_at G 0 l hG hpow (by
      simpa using (show (1:ℝ)≤(G:ℝ)^(1/100:ℝ) by linarith)) H d M hlo hHG hr hdp hdX hM hfit
      G (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    exact short_direction_window_mass_at e G l hG hl hlogG M N (tangentDen G H d M) hm hMN hNG
      (hSave.trans hg.2.2.2.2.1) hg.2.2.1 H d
  have htotal : (∑ x∈I,mass x) ≤ (H:ℝ)*G/l^(A+B) := calc
    _ = ∑ d∈S,∑ x∈I,(shallowCount l G H M N (e+1) d x:ℝ) := sum_comm
    _ ≤ (S.card:ℝ)*(H*((M:ℝ)*N/l^e)) := (sum_le_sum per).trans_eq (by rw [sum_const,nsmul_eq_mul])
    _ ≤ (l*D)*(H*((M:ℝ)*N/l^e)) := mul_le_mul_of_nonneg_right hSc (by positivity)
    _ = (l*H/l^e)*((M:ℝ)*N*D) := by ring
    _ ≤ (l*H/l^e)*(l*G) := mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_right hlC hx.le)) (by positivity)
    _ = ((H:ℝ)*G/l^(A+B))/l := by dsimp only [e]; rw [pow_add l (A+B) 3]; field_simp
    _ ≤ _ := div_le_self (by positivity) hl1
  refine ⟨E,?_,fun x hx he => le_of_not_gt (fun h => he (mem_filter.mpr ⟨hx,h⟩))⟩
  apply le_of_mul_le_mul_right _ (div_pos hh (pow_pos hlp B))
  calc _ = ∑ _x∈E,(H:ℝ)/l^B := by rw [sum_const,nsmul_eq_mul]
       _ ≤ ∑ x∈E,mass x := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
       _ ≤ ∑ x∈I,mass x := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sum_nonneg (fun d _ => Nat.cast_nonneg _))
       _ ≤ _ := htotal.trans_eq (by change (H:ℝ)*G/l^(A+B)=(G:ℝ)/l^A*(H/l^B); rw [pow_add]; ring)


end BalancedTangentShallow

end
end BalancedShallowPowerSection

section BalancedSmoothBlockPowerSection

open Finset Complex
open scoped Interval Classical
open GoldbachBalancedLinear GoldbachBalancedLinear.HyperbolaCover
open BalancedTangent BalancedTangentShallow

noncomputable section
namespace BalancedSmoothBlock

def ambient (X H M : ℕ) : Finset (ℕ×ℕ) :=
  (Ico M (2*M) ×ˢ Icc 1 ((X+H)/M)).filter (fun p => p.1*p.2∈Ioc X (X+H))

private noncomputable def slope (p : ℕ×ℕ) : ℝ := (p.2:ℝ)/p.1

noncomputable def pairWeight (U j i i' b b' : ℕ) (w : ℂ) (p : ℕ×ℕ) :=
  (ShortAPBoxedHB.boxFactor U j i b p.1:ℂ)*(ShortAPBoxedHB.boxFactor U j i' b' p.2:ℂ)*w^(p.1*p.2)

private theorem divided_length (x t H : ℕ) {d : ℕ} (hd : 0 < d) (ht : t ≤ H) : (x+t)/d-x/d ≤ H/d+1 := by
  rw [Nat.add_div (a:=x) (b:=t) hd,Nat.add_assoc,Nat.add_sub_cancel_left]
  split
  · exact Nat.add_le_add_right (Nat.div_le_div_right ht) 1
  · rw [Nat.add_zero]; exact (Nat.div_le_div_right ht).trans (Nat.le_succ _)

theorem product_in_window {x t d m n : ℕ} (hd : 0 < d) :
    m*n∈Ioc (x/d) ((x+t)/d) ↔ d*m*n∈Ioc x (x+t) := by
  simp only [mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd]
  rw [show m*n*d=d*m*n by ring]

private theorem division_gap (x : ℕ) {d : ℕ} (hd : 0 < d) : (x:ℝ)/d < ((x/d:ℕ):ℝ)+1 := by
  apply (div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
  have he := Nat.mod_add_div x d
  have hr := Nat.mod_lt x hd
  exact_mod_cast (show x < (x/d+1)*d by rw [Nat.add_mul,Nat.mul_comm (x/d) d,one_mul]; omega)

private theorem log_mono_nat {m n : ℕ} (h : m≤n) : Real.log (m:ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with he | hp
  · simpa [he] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)

private theorem log_three_mul {X : ℕ} (hX : 3≤X) :
    Real.log ((3*X:ℕ):ℝ) ≤ 2*Real.log X := by
  have hx : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)]

private theorem log_degree_cap {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤3*X) (d : ℕ) (hd : d ≤1) :
    (Real.log (n:ℝ))^d ≤ 3*Real.log X := by
  have hmax := (log_mono_nat hn).trans (log_three_mul hX)
  have hl1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < X by omega))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have h3 : 1 ≤3*Real.log X := by linarith
  calc _ ≤ (3*Real.log X)^d := pow_le_pow_left₀ (Real.log_natCast_nonneg n) (by linarith only [hmax,hl1]) _
       _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ h3 hd

private theorem single_slot_norm {G n : ℕ} (hG : 3 ≤ G) (hn : 0 < n) (hcap : n ≤ 3*G) (Z j i b : ℕ) :
    ‖(ShortAPBoxedHB.boxFactor Z j i b n:ℂ)‖ ≤ 3*Real.log G := by
  have h := ShortAPSmallConductorProduct.sampling_coeff Z j i b n hn
  rw [ShortAPSmoothedFactor.complexCoeffs_apply] at h
  exact h.trans (log_degree_cap hG hcap _ (ShortAPSmoothedFactor.logDegree_le_one _))

private theorem outer_mass_selection {A p u D H : ℕ} {l : ℝ} (hl : 8 ≤ l) (hD : 0 < D) (hH : 0 < H)
    (S : Finset ℕ) (g : ℕ→ℝ) (hS : (S.card:ℝ) ≤ l*D)
    (hcap : ∀ d∈S,g d ≤ 2*l^(7*u)*H/D) (hmass : (H:ℝ)/(2*l^A) ≤ l^p*(∑ d∈S,g d)) :
    let ρ := A+p+3
    let F := S.filter (fun d => (H:ℝ)/(D*l^ρ) ≤ g d)
    (D:ℝ)/l^(A+p+7*u+1) ≤ F.card := by
  let ρ := A+p+3
  let F := S.filter (fun d => (H:ℝ)/(D*l^ρ) ≤ g d)
  change (D:ℝ)/l^(A+p+7*u+1) ≤ F.card
  have hp : 0 < l := by linarith
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hlarge : (∑ d∈F,g d) ≤ F.card*(2*l^(7*u)*H/D) :=
    (sum_le_sum (s:=F) (fun d hd => hcap d (mem_filter.mp hd).1)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hsmall : (∑ d∈S \ F,g d) ≤ (l*D)*((H:ℝ)/(D*l^ρ)) := calc
    _ ≤ ∑ _d∈S \ F,(H:ℝ)/(D*l^ρ) := sum_le_sum (fun d hd => (lt_of_not_ge (fun he => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,he⟩))).le)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hS) (by positivity)
  have he := sum_sdiff (f:=g) (show F ⊆ S from filter_subset ..)
  have hsum := hmass.trans (mul_le_mul_of_nonneg_left (show (∑ d∈S,g d) ≤ F.card*(2*l^(7*u)*H/D)+(l*D)*((H:ℝ)/(D*l^ρ)) by
    linarith only [he,hlarge,hsmall]) (pow_nonneg hp.le _))
  have hbudget : l^p*((l*D)*((H:ℝ)/(D*l^ρ))) ≤ (H:ℝ)/(4*l^A) := calc
    _ = (H:ℝ)/(l^2*l^A) := by dsimp only [ρ]; rw [pow_add l (A+p) 3,pow_add l A p]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hh.le (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith only [hl,sq_nonneg (l-1)] : 4 ≤ l^2) (pow_nonneg hp.le A))
  have hr : (H:ℝ)/(4*l^A) ≤ l^p*(F.card*(2*l^(7*u)*H/D)) := by
    linarith only [hsum,hbudget,show (H:ℝ)/(2*l^A)=H/(4*l^A)+H/(4*l^A) by ring]
  have hc := (div_le_iff₀ (by positivity : 0 < 4*l^A)).mp hr
  have h := mul_le_mul_of_nonneg_right hc hd.le
  have hid : (l^p*(F.card*(2*l^(7*u)*H/D))*(4*l^A))*D=(8*l^(A+p+7*u))*F.card*H := by rw [pow_add l (A+p) (7*u),pow_add l A p]; field_simp; ring
  rw [hid] at h
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  apply le_of_mul_le_mul_right _ hh
  rw [mul_comm (D:ℝ) (H:ℝ)]
  apply h.trans
  rw [pow_succ l (A+p+7*u)]
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (mul_nonneg (pow_nonneg hp.le (A+p+7*u)) (Nat.cast_nonneg F.card)) hh.le)]

private theorem narrow_rows_at {G H x t d M N Q v : ℕ} (l : ℝ) (hl : 0<l) (hlog : Real.log G≤l) (hG : 3 ≤ G) (hx : x∈Ico G (2*G)) (ht : t ≤ H) (hHG : H ≤ G)
    (hd : 0 < d) (hm : 0 < M) (hQ : Q=tangentDen G H d M) (Z j i i' b b' : ℕ) (w : ℂ) (hw : ‖w‖=1)
    (hsupp : ∀ n : ℕ,ShortAPBoxedHB.boxFactor Z j i' b' n≠0 → n ≤ N) (label : ℕ×ℕ→ℚ) :
    let y := x/d
    let u := (x+t)/d-x/d
    let P := ambient y u M
    let U := P.filter (fun p => (Q:ℝ) ≤ l^v*(label p).den)
    (∀ p∈P, (label p).den ≤ Q ∧ 0 ≤ (label p).num ∧ (label p).num.natAbs.Coprime (label p).den ∧
      Nat.dist ((label p).den*p.2) ((label p).num.natAbs*p.1) ≤ p.1/Q) →
    ‖∑ p∈P \ U,pairWeight Z j i i' b b' w p‖ ≤ (9*l^2)*(shallowCount l G H M N v d x:ℝ) := by
  let P := ambient (x/d) ((x+t)/d-x/d) M
  let U := P.filter (fun p => (Q:ℝ) ≤ l^v*(label p).den)
  let R := (P \ U).filter (fun p => ShortAPBoxedHB.boxFactor Z j i' b' p.2≠0)
  let W := fun p => pairWeight Z j i i' b b' w p
  dsimp only
  intro hdir
  have he : (∑ p∈P \ U,W p)=∑ p∈R,W p := Eq.symm (sum_subset (filter_subset ..) (fun p hp hn => by
    have hz : ShortAPBoxedHB.boxFactor Z j i' b' p.2=0 := not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
    simp only [W,pairWeight,hz,Complex.ofReal_zero,mul_zero,zero_mul]))
  have endpoint := Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t) (c:=d))
  have hraw (p : ℕ×ℕ) (hp : p∈R) : p.1∈Ico M (2*M) ∧ p.2∈Icc 1 N ∧ d*p.1*p.2∈Ioc x (x+t) ∧
      ∃ q∈Ioc 0 ⌊(Q:ℝ)/l^v⌋₊,p.2∈BalancedTangentShallow.closeAt p.1 q Q N := by
    obtain ⟨hs,hne⟩ := mem_filter.mp hp
    obtain ⟨hP,hU⟩ := mem_sdiff.mp hs
    obtain ⟨hp',hprod⟩ := mem_filter.mp hP
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp'
    have hn : p.2∈Icc 1 N := mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,hsupp _ hne⟩
    rw [endpoint] at hprod
    have hlow : (l^v)*((label p).den:ℝ) < Q := lt_of_not_ge (fun h => hU (mem_filter.mpr ⟨hP,h⟩))
    have hcap : (label p).den ≤ ⌊(Q:ℝ)/l^v⌋₊ := Nat.le_floor ((le_div_iff₀ (pow_pos hl _)).mpr (by linarith only [hlow]))
    have herr := (hdir p hP).2.2.2
    rw [Nat.dist] at herr
    exact ⟨h₁,hn,(product_in_window hd).mp hprod,(label p).den,mem_Ioc.mpr ⟨(label p).den_pos,hcap⟩,
      mem_filter.mpr ⟨hn,(label p).num.natAbs,by omega,by omega⟩⟩
  have hcard : R.card ≤ shallowCount l G H M N v d x := by
    apply card_le_card
    intro p hp
    obtain ⟨h₁,h₂,hwin,hq⟩ := hraw p hp
    simp only [BalancedTangentShallow.smallDirectionPairs,mem_filter,mem_product]
    exact ⟨⟨⟨h₁,h₂⟩,by simpa only [hQ] using hq⟩,mem_Ioc.mpr ⟨(mem_Ioc.mp hwin).1,(mem_Ioc.mp hwin).2.trans (Nat.add_le_add_left ht x)⟩⟩
  rw [he]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _p∈R,9*l^2 := sum_le_sum (fun p hp => by
          obtain ⟨h₁,h₂,hwin,_⟩ := hraw p hp
          have hmp := hm.trans_le (mem_Ico.mp h₁).1
          have hnp := (mem_Icc.mp h₂).1
          have hprod : p.1*p.2 ≤ 3*G := by
            have he := (Nat.le_mul_of_pos_left (p.1*p.2) hd).trans_eq (by ring : d*(p.1*p.2)=d*p.1*p.2)
            have hh := (mem_Ioc.mp hwin).2; have hh' := (mem_Ico.mp hx).2; omega
          dsimp only [W,pairWeight]
          rw [norm_mul,norm_mul,norm_pow,hw,one_pow,mul_one]
          have h₁' := (single_slot_norm hG hmp ((Nat.le_mul_of_pos_right _ hnp).trans hprod) Z j i b).trans
            (mul_le_mul_of_nonneg_left hlog (by norm_num))
          have h₂' := (single_slot_norm hG hnp ((Nat.le_mul_of_pos_left _ hmp).trans hprod) Z j i' b').trans
            (mul_le_mul_of_nonneg_left hlog (by norm_num))
          exact (mul_le_mul h₁' h₂' (norm_nonneg _) (by positivity)).trans_eq (by ring))

       _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm (9*l^2)]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

theorem smooth_block_minor_at (A p C : ℕ) : ∃ K J : ℕ,
    ∀ (G : ℕ), 3≤G → ∀ l : ℝ, max 100000 ((C:ℝ)+1) ≤ l → Real.log G≤l →
    128 ≤ (G:ℝ)^(1/100:ℝ) → 2*l^K ≤ (G:ℝ)^(1/4:ℝ) →
    16*l^J ≤ (G:ℝ)^(1/100:ℝ) → ∀ H M N D : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → (H:ℝ)≤(G:ℝ)^(51/100:ℝ) → 0 < D → (D:ℝ) ≤ (G:ℝ)^(1/40:ℝ) →
    (G:ℝ)^(5/12:ℝ) ≤ M → M ≤ N → N ≤ G → (M:ℝ)*N*D ≤ (C:ℝ)*G → ∀ S ⊆ Ico D (C*D+1),
    (∀ d∈S,(d:ℝ) ≤ (G:ℝ)^(1/40:ℝ) ∧ d*M^2 ≤ 6*G) →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ G/l^A ∧ ∀ x∈Ico G (2*G), x∉E → ∀ t ≤ H,
    ∀ z : ℂ, ‖z‖=1 → ¬(∃ q : ℕ, 0<q ∧ (q:ℝ)≤l^K ∧ 2*(H:ℝ)*‖z^q-1‖≤l^K) → ∀ α : ℕ→ℂ, (∀ d∈S, ‖α d‖ ≤ l^p) →
    ∀ Z j i i' b₁ b₂ : ℕ, i < j+1 → i' < j+1 → (∀ n : ℕ,ShortAPBoxedHB.boxFactor Z j i' b₂ n≠0 → n ≤ N) →
    ‖∑ d∈S,α d*(∑ r∈ambient (x/d) ((x+t)/d-x/d) M,pairWeight Z j i i' b₁ b₂ (z^d) r)‖ ≤ H/l^A := by
  let B := A+p+5
  let v := A+B+3+1
  let ρ := A+p+3
  let u := v+ρ+4
  let a := A+p+7*u+1
  let r := u*6000+1
  obtain ⟨K,hreturn⟩ := BalancedCofactor.cofactor_periods_at a r 1
  let J := u*10000+(A+B+5)
  refine ⟨K,J,?_⟩
  intro G hG l hlog hlogG hpow hloss hgeom H M N D hlo hHG hr hD hDcap hM hMN hNG hprod S hS hphys
  let P := l^u
  let V := l^v
  have hl : 100000 ≤ l := le_of_max_le_left hlog
  have hlC : (C:ℝ)+1 ≤ l := le_of_max_le_right hlog
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hx : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  have hx1 : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hH : 0 < H := by exact_mod_cast hh
  have hm : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hM
  have hDr : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hDp : 0 < (D:ℝ) := by linarith
  have hdN : ((C*D+1:ℕ):ℝ) ≤ l*D := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hlC hDp.le,hDr]
  have hSc : (S.card:ℝ) ≤ l*D := calc
    _ ≤ ((C*D+1:ℕ):ℝ) := by exact_mod_cast ((card_le_card hS).trans (by rw [Nat.card_Ico]; omega) : S.card ≤ C*D+1)
    _ ≤ _ := hdN
  have hdp (d : ℕ) (hd : d∈S) : 0 < d := hD.trans_le (mem_Ico.mp (hS hd)).1
  have hshPow : 16*l^(A+B+5)≤(G:ℝ)^(1/100:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by dsimp [J]; omega)) (by norm_num : 0≤(16:ℝ))).trans hgeom
  have hgeoPow : l^(u*10000)≤(G:ℝ)^(1/100:ℝ) := calc
    _ ≤ l^J := pow_le_pow_right₀ hl1 (by dsimp [J]; omega)
    _ ≤ 16*(l^J) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ _ := hgeom
  obtain ⟨E,hE,hgood⟩ := shallow_family_at A B G C l (by omega) (by linarith)
    (by linarith) hlogG hpow hshPow H M N D hlo hHG hr hM hMN hNG hprod S hSc
    (fun d hd => ⟨hdp d hd,hphys d hd⟩)
  have hgeo := physical_tangent_parameters_at G u l (by omega) hpow hgeoPow
  refine ⟨E,hE,?_⟩
  intro x hxI he t ht z hz hoff α hα Z j i i' b₁ b₂ hi hi' hncap
  let y := fun d => x/d
  let h := fun d => H/d+1
  let len := fun d => (x+t)/d-x/d
  let Q := fun d => tangentDen G H d M
  let reg := fun d => ambient (y d) (len d) M
  let f := fun d => pairWeight Z j i i' b₁ b₂ (z^d)
  have gp (d : ℕ) (hd : d∈S) := hgeo H d M hlo hHG hr (hdp d hd) (hphys d hd).1 hM (hphys d hd).2 x hxI
  have pick (d : ℕ) : ∃ g : ℕ×ℕ→ℚ,d∈S →
      (∀ p∈reg d,(g p).den ≤ Q d ∧ 0 ≤ (g p).num ∧ (g p).num.natAbs.Coprime (g p).den ∧ Nat.dist ((g p).den*p.2) ((g p).num.natAbs*p.1) ≤ p.1/Q d) ∧
      (∀ p∈reg d,∀ a∈reg d,∀ r∈reg d,slope p ≤ slope a → slope a ≤ slope r → g p=g r → g a=g p) := by
    by_cases hg : d∈S
    · obtain ⟨g,ha,hb⟩ := assigned_directions (y d) (len d) hm (Q:=Q d) (by have h := (gp d hg).2.2.2.1; change 128 ≤ Q d at h; omega)
      exact ⟨g,fun _ => ⟨ha,hb⟩⟩
    · exact ⟨fun _ => 0,fun he => (hg he).elim⟩
  choose label hlabel using pick
  let W := fun d => (reg d).filter (fun p => (Q d:ℝ) ≤ V*(label d p).den)
  let g := fun d => ‖∑ p∈W d,f d p‖
  have hP : 100000 ≤ P := hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by dsimp only [u]; omega : 1 ≤ u))
  have hPp : 0 < P := by linarith
  have hweight : 432*l^2 ≤ P := calc
    _ ≤ l*l^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = l^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [u]; omega)
  have hlocal (d : ℕ) (hd : d∈S) : g d ≤ P^7*(h d:ℝ) ∧
      ((h d:ℝ)/P ≤ g d → ∃ k : ℕ,0 < k ∧ (k:ℝ) ≤ P^6000 ∧ ‖(z^d)^k-1‖ ≤ P^6000/(h d:ℝ)) := by
    obtain ⟨hy,hhy,_,hQ,_,hM2,hbal,hq,hu,hL,hcap,hcap'⟩ := gp d hd
    let n := ⌈3*(Q d:ℝ)*(y d)/(M:ℝ)^2⌉₊
    let L := (h d:ℝ)*(Q d)/M
    have hhG : y d+len d ≤ 3*G := by
      dsimp only [y,len]; rw [Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t))]
      apply (Nat.div_le_self ..).trans
      have he := (mem_Ico.mp hxI).2; omega
    have hcl : 80*(h d:ℝ) ≤ P*(h d:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hcl' : (h d:ℝ) ≤ P*((n:ℝ)*(Q d)*L^2) := le_trans hcap' (mul_le_mul_of_nonneg_right (by linarith : 32 ≤ P) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (Q d))) (sq_nonneg L)))
    exact wide_direction_period hy (Nat.succ_pos _) hm (divided_length x t H (hdp d hd) ht) hhy hG hhG hP (one_le_pow₀ hl1)
      (pow_le_pow_right₀ hl1 (by dsimp only [u]; omega : v ≤ u))
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlogG 2)
        (by norm_num : (0:ℝ)≤432)).trans hweight) hQ hM2 (Nat.le_ceil _) rfl hbal hq hu hL
      (hcap.trans hcl) hcl' (label d) (hlabel d hd).1 (hlabel d hd).2 Z j i i' b₁ b₂ hi hi' (by rw [norm_pow,hz,one_pow])
  have hsize (d : ℕ) (hd : d∈S) : (H:ℝ)/d ≤ h d ∧ (h d:ℝ) ≤ 2*((H:ℝ)/D) := by
    have hDH := (hphys d hd).1.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/40:ℝ) ≤ 17/36)).trans hlo)
    have hdr : 0 < (d:ℝ) := by exact_mod_cast hdp d hd
    refine ⟨by simpa only [h,Nat.cast_add,Nat.cast_one] using (division_gap H (hdp d hd)).le,?_⟩
    have he := Nat.cast_div_le (α:=ℝ) (m:=H) (n:=d)
    dsimp only [h]; push_cast
    linarith only [he,(one_le_div hdr).mpr hDH,div_le_div_of_nonneg_left hh.le hDp (Nat.cast_le.mpr (mem_Ico.mp (hS hd)).1)]
  have hsmall (d : ℕ) (hd : d∈S) :
      ‖∑ r∈reg d,f d r‖ ≤ 9*l^2*(shallowCount l G H M N v d x:ℝ)+g d := by
    rw [←sum_sdiff (f:=f d) (show W d ⊆ reg d from filter_subset ..)]
    apply (norm_add_le ..).trans (add_le_add _ le_rfl)
    exact narrow_rows_at l hlp hlogG hG hxI ht hHG (hdp d hd) hm (Q:=Q d) rfl Z j i i' b₁ b₂ (z^d) (by rw [norm_pow,hz,one_pow]) hncap (label d) (hlabel d hd).1
  by_contra! hhit
  have hsum : (H:ℝ)/l^A ≤ l^p*(9*l^2*(∑ d∈S,(shallowCount l G H M N v d x:ℝ))+∑ d∈S,g d) := by
    apply hhit.le.trans ((norm_sum_le ..).trans _)
    rw [show 9*l^2*(∑ d∈S,(shallowCount l G H M N v d x:ℝ))=∑ d∈S,9*l^2*(shallowCount l G H M N v d x:ℝ) by rw [mul_sum],←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro d hd
    rw [norm_mul]
    exact mul_le_mul (hα d hd) (hsmall d hd) (norm_nonneg _) (pow_nonneg hlp.le _)
  have herr : l^p*(9*l^2*∑ d∈S,(shallowCount l G H M N v d x:ℝ)) ≤ (H:ℝ)/(2*l^A) := calc
    _ ≤ l^p*(9*l^2*((H:ℝ)/l^B)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgood x hxI he) (by positivity)) (pow_nonneg hlp.le _)
    _ = ((H:ℝ)/l^A)*(9/l^3) := by dsimp only [B]; rw [pow_add l (A+p) 5,pow_add l A p]; field_simp
    _ ≤ ((H:ℝ)/l^A)*(1/2) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (pow_pos hlp _) (by norm_num : (0:ℝ) < 2)).mpr (by
          have h := pow_le_pow_right₀ hl1 (by norm_num : 1 ≤ 3); rw [pow_one] at h; linarith)) (by positivity)
    _ = _ := by ring
  have hmass : (H:ℝ)/(2*l^A) ≤ l^p*∑ d∈S,g d := by
    linarith only [hsum,herr,show (H:ℝ)/l^A=H/(2*l^A)+H/(2*l^A) by ring]
  let F := S.filter (fun d => (H:ℝ)/(D*l^ρ) ≤ g d)
  have hF : (D:ℝ)/l^a ≤ F.card := outer_mass_selection (A:=A) (p:=p) (u:=u) (by linarith : 8 ≤ l) hD hH S g hSc (fun d hd =>
    (hlocal d hd).1.trans (calc _ ≤ P^7*(2*((H:ℝ)/D)) := mul_le_mul_of_nonneg_left (hsize d hd).2 (pow_nonneg hPp.le _)
                               _ = 2*l^(7*u)*H/D := by dsimp only [P]; rw [Nat.mul_comm 7 u,pow_mul]; ring)) hmass
  apply hoff (hreturn G (by omega) l hl hloss H D (C*D+1) hlo hD hDcap (by simpa only [pow_one] using hdN) F ((filter_subset ..).trans hS) hF z hz _)
  intro d hd
  obtain ⟨hdS,hg⟩ := mem_filter.mp hd
  have hthreshold : (h d:ℝ)/P ≤ g d := by
    apply le_trans _ hg
    have hlP : 2*l^ρ ≤ P := calc
      _ ≤ l*l^ρ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
      _ = l^(ρ+1) := by rw [pow_succ l ρ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [u]; omega)
    calc _ ≤ (2*((H:ℝ)/D))/P := div_le_div_of_nonneg_right (hsize d hdS).2 hPp.le
         _ ≤ _ := (div_le_div_iff₀ hPp (mul_pos hDp (pow_pos hlp _))).mpr (by
           have he : (2*((H:ℝ)/D))*(D*l^ρ)=H*(2*l^ρ) := by field_simp
           rw [he]; exact mul_le_mul_of_nonneg_left hlP hh.le)
  obtain ⟨q,hq,hqc,hhit⟩ := (hlocal d hdS).2 hthreshold
  have hdn : (d:ℝ) ≤ l*D := (Nat.cast_le.mpr (mem_Ico.mp (hS hdS)).2.le).trans hdN
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hdp d hdS
  refine ⟨q,hq,hqc.trans ?_,hhit.trans ?_⟩
  · change (l^u)^6000 ≤ l^(u*6000+1)
    rw [←pow_mul]; exact pow_le_pow_right₀ hl1 (Nat.le_succ _)
  · calc _ ≤ P^6000/((H:ℝ)/d) := div_le_div_of_nonneg_left (pow_nonneg hPp.le _) (div_pos hh hdr) (hsize d hdS).1
         _ = l^(u*6000)*d/H := by dsimp only [P]; rw [pow_mul]; field_simp
         _ ≤ l^(u*6000)*(l*D)/H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdn (pow_nonneg hlp.le _)) hh.le
         _ = _ := by change _=l^(u*6000+1)*D/H; rw [pow_succ l (u*6000)]; ring


end BalancedSmoothBlock

end
end BalancedSmoothBlockPowerSection

section BalancedTwoSmoothBoxPowerSection

open Finset Complex
open scoped Interval Classical

noncomputable section
namespace BalancedTwoSmoothBox

open GoldbachBalancedLinear BalancedSmoothBlock
open ShortAPBoxedHB ShortAPDyadicPartition ShortAPHeathBrown ShortPrimeWindows

private noncomputable def intervalSum (a : ArithmeticFunction ℝ) (x t : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Ioc x (x+t), (a k:ℂ)*z^k

private theorem window_convolution (a b : ArithmeticFunction ℝ) (D x t : ℕ) (z : ℂ)
    (hs : ∀ d>D, a d=0) :
    intervalSum (a*b) x t z = ∑ d ∈ Ioc 0 D, (a d:ℂ)*
      ∑ n ∈ (Ioc x (x+t)).filter (fun n => d ∣ n), (b (n/d):ℂ)*z^n := by
  let I := Ioc x (x+t)
  let J := Ioc 0 D
  let f := fun n d : ℕ => if d ∣ n then (a d:ℂ)*((b (n/d):ℂ)*z^n) else 0
  have hrow (n : ℕ) (hn : n∈I) : ((a*b) n:ℂ)*z^n = ∑ d ∈ J, f n d := by
    let T := J.filter (fun d => d ∣ n)
    have hn0 : n≠0 := (lt_of_le_of_lt (Nat.zero_le x) (mem_Ioc.mp hn).1).ne'
    have hsub : T ⊆ n.divisors := fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn0⟩
    have he : ∑ d ∈ T, a d * b (n/d) = ∑ d ∈ n.divisors, a d * b (n/d) := by
      apply sum_subset hsub
      intro d hd hnot
      have hpos := Nat.pos_of_mem_divisors hd
      have hfar : D < d := by
        by_contra! h
        exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,h⟩,(Nat.mem_divisors.mp hd).1⟩)
      rw [hs d hfar,zero_mul]
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => a i * b j),
      ←he,Complex.ofReal_sum,sum_mul]
    simp only [T,sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd : d ∣ n <;> simp [f,hd,mul_assoc]
  change (∑ n ∈ I, ((a*b) n:ℂ)*z^n) = _
  calc
    _ = ∑ n ∈ I, ∑ d ∈ J,f n d := sum_congr rfl hrow
    _ = ∑ d ∈ J, ∑ n ∈ I, f n d := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      simp only [f,I,mul_sum,sum_filter,mul_ite,mul_zero]

private theorem divided_reindex (β : ℕ→ℂ) {a : ℕ} (ha : 0 < a) (x t : ℕ) (z : ℂ) :
    (∑ n∈(Ioc x (x+t)).filter (fun m => a ∣ m),β (n/a)*z^n)=MinorArcs.Spectrum.dividedSum β 0 x t a z := by
  rw [MinorArcs.Spectrum.dividedSum,Nat.zero_max]
  symm
  apply sum_nbij' (fun j : ℕ => a*j) (fun n : ℕ => n/a)
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨
      by simpa only [Nat.mul_comm j a] using (Nat.div_lt_iff_lt_mul ha).mp hl,
      by simpa only [Nat.mul_comm j a] using (Nat.le_div_iff_mul_le ha).mp hu⟩,
      dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    have he := Nat.mul_div_cancel' hd
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm,he]; exact (mem_Ioc.mp hi).1),
      (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm,he]; exact (mem_Ioc.mp hi).2)⟩
  · intro j _
    exact Nat.mul_div_cancel_left j ha
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro j _
    rw [Nat.mul_div_cancel_left j ha,pow_mul]


private theorem divided_as_region {M : ℕ} (hM : 0 < M) (α β : ℕ→ℂ) (x t : ℕ) (w : ℂ) :
    MinorArcs.Spectrum.dyadicConvolution α β M x t w=
      ∑ p∈ambient x t M, α p.1*β p.2*w^(p.1*p.2) := by
  unfold MinorArcs.Spectrum.dyadicConvolution ambient
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  have ha' := hM.trans_le (mem_Ico.mp ha).1
  let J := Icc 1 ((x+t)/M)
  have he : J.filter (fun n => a*n∈Ioc x (x+t))=Ioc (x/a) ((x+t)/a) := by
    ext n
    simp only [J,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨_,hl,hu⟩
      exact ⟨(Nat.div_lt_iff_lt_mul ha').mpr (by rwa [Nat.mul_comm]),(Nat.le_div_iff_mul_le ha').mpr (by rwa [Nat.mul_comm])⟩
    · rintro ⟨hl,hu⟩
      exact ⟨⟨(Nat.zero_le (x/a)).trans_lt hl,hu.trans (Nat.div_le_div_left (mem_Ico.mp ha).1 hM)⟩,
        by simpa only [Nat.mul_comm n a] using (Nat.div_lt_iff_lt_mul ha').mp hl,
        by simpa only [Nat.mul_comm n a] using (Nat.le_div_iff_mul_le ha').mp hu⟩
  change α a*MinorArcs.Spectrum.dividedSum β 0 x t a w=∑ n∈J,if a*n∈Ioc x (x+t) then α a*β n*w^(a*n) else 0
  rw [←sum_filter,he,MinorArcs.Spectrum.dividedSum,Nat.zero_max,mul_sum]
  apply sum_congr rfl; intro n _; rw [pow_mul,mul_assoc]

private theorem smooth_regions (α β : ArithmeticFunction ℝ) {M : ℕ} (hm : 0 < M)
    (hs : ∀ n : ℕ,α n≠0 → M ≤ n ∧ n < 4*M) (y t : ℕ) (w : ℂ) :
    intervalSum (α*β) y t w =
      (∑ p∈ambient y t M,(α p.1:ℂ)*(β p.2:ℂ)*w^(p.1*p.2))+
      (∑ p∈ambient y t (2*M),(α p.1:ℂ)*(β p.2:ℂ)*w^(p.1*p.2)) := by
  let f := fun a : ℕ => (α a:ℂ)*MinorArcs.Spectrum.dividedSum (fun n => (β n:ℂ)) 0 y t a w
  have hz (d : ℕ) (hd : 4*M < d) : α d=0 := by by_contra h; have := (hs _ h).2; omega
  have hsum : intervalSum (α*β) y t w=∑ a∈Ioc 0 (4*M),f a := by
    rw [window_convolution α β (4*M) y t w hz]
    apply sum_congr rfl; intro a ha
    exact congrArg (fun g => (α a:ℂ)*g) (divided_reindex (fun n => (β n:ℂ)) (mem_Ioc.mp ha).1 y t w)
  have hsub : Ico M (4*M) ⊆ Ioc 0 (4*M) := fun a ha => mem_Ioc.mpr ⟨hm.trans_le (mem_Ico.mp ha).1,(mem_Ico.mp ha).2.le⟩
  have hcut : (∑ a∈Ico M (4*M),f a)=∑ a∈Ioc 0 (4*M),f a := sum_subset hsub (fun a _ hout => by
    have h : α a=0 := by by_contra ha; exact hout (mem_Ico.mpr (hs a ha))
    simp only [f,h,Complex.ofReal_zero,zero_mul])
  rw [hsum,←hcut,←divided_as_region hm (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) y t w,
    ←divided_as_region (Nat.mul_pos (by decide : 0 < (2:ℕ)) hm) (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) y t w]
  change (∑ a∈Ico M (4*M),f a)=(∑ a∈Ico M (2*M),f a)+∑ a∈Ico (2*M) (2*(2*M)),f a
  rw [show 2*(2*M)=4*M by ring,sum_Ico_consecutive f (by omega : M ≤ 2*M) (by omega : 2*M ≤ 4*M)]

private theorem scaled_window_convolution (α β : ArithmeticFunction ℝ) (S : Finset ℕ) (hS : ∀ n∈S,0 < n)
    (hs : ∀ n : ℕ, α n≠0 → n∈S) (x t : ℕ) (w : ℂ) :
    intervalSum (α*β) x t w =
      ∑ d∈S,(α d:ℂ)*intervalSum β (x/d) ((x+t)/d-x/d) (w^d) := by
  let D := S.sup id
  have hD (n : ℕ) (hn : n∈S) : n ≤ D := le_sup (f:=id) hn
  have hzero (n : ℕ) (hn : D < n) : α n=0 := by by_contra he; exact (not_le_of_gt hn) (hD n (hs n he))
  have hsub : S ⊆ Ioc 0 D := fun n hn => mem_Ioc.mpr ⟨hS n hn,hD n hn⟩
  rw [window_convolution α β D x t w hzero]
  symm
  apply sum_subset_zero_on_sdiff hsub
  · intro d hd
    have hz : α d=0 := by by_contra he; exact (mem_sdiff.mp hd).2 (hs d he)
    rw [hz,Complex.ofReal_zero,zero_mul]
  · intro d hd
    have h := divided_reindex (fun n => (β n:ℂ)) (hS d hd) x t w
    rw [h,MinorArcs.Spectrum.dividedSum,Nat.zero_max]
    dsimp only [intervalSum]
    rw [Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t))]

private theorem one_le_scale_nat {b : ℕ} (hb : 1 ≤ ShortAPDyadicPartition.scale b) :
    ∃ M : ℕ, 0 < M ∧ (M:ℝ)=ShortAPDyadicPartition.scale b := by
  cases b with
  | zero => norm_num [ShortAPDyadicPartition.scale] at hb
  | succ b =>
    refine ⟨2^b,pow_pos (by decide) _,?_⟩
    simp only [ShortAPDyadicPartition.scale,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring

private theorem smooth_support {j i : ℕ} (hi : i < j+1) (U b n : ℕ) (h : ShortAPBoxedHB.boxFactor U j i b n≠0) :
    ShortAPDyadicPartition.scale b ≤ n ∧ (n:ℝ) < 4*ShortAPDyadicPartition.scale b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => h (by rw [he]; exact ArithmeticFunction.map_zero))
  have hp := ShortAPDyadicPartition.scale_pos b
  have hcoef := ShortAPSmoothedFactor.boxFactor_coeff (H:=U) (b:=b) hi hn
  change (ShortAPBoxedHB.boxFactor U j i b n:ℂ)=_ at hcoef
  have hw : ShortAPDyadicPartition.smoothWeight ((n:ℝ)/ShortAPDyadicPartition.scale b)≠0 := by
    intro he
    have hz : (ShortAPBoxedHB.boxFactor U j i b n:ℂ)=0 := by rw [hcoef]; simp only [ShortAPSmoothedFactor.smoothCutoff,he,Complex.ofReal_zero,mul_zero]
    exact h (Complex.ofReal_eq_zero.mp hz)
  have hc := ShortAPDyadicPartition.support_smoothWeight (Set.mem_ofPred_eq.mpr hw)
  exact ⟨(by simpa only [one_mul] using (lt_div_iff₀ hp).mp hc.1 : ShortAPDyadicPartition.scale b < n).le,(div_lt_iff₀ hp).mp hc.2⟩

private theorem remove_outside_scale {G H x t M : ℕ} (hx : x∈Ico G (2*G)) (ht : t ≤ H) (hHG : H ≤ G)
    (I : Finset ℕ) (hd : ∀ d∈I,0 < d) (α : ℕ→ℂ) (Z j i i' b b' : ℕ) (w : ℂ)
    (hmin : ∀ n : ℕ,ShortAPBoxedHB.boxFactor Z j i' b' n≠0 → M ≤ 2*n) :
    let g := fun d => α d*(∑ p∈ambient (x/d) ((x+t)/d-x/d) M,pairWeight Z j i i' b b' (w^d) p)
    (∑ d∈I,g d)=∑ d∈I.filter (fun d => d*M^2 ≤ 6*G),g d := by
  dsimp only
  symm
  apply sum_subset (filter_subset ..)
  intro d hdI hout
  have hbig : 6*G < d*M^2 := lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hdI,he⟩))
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p hp
  have he := (mem_filter.mp hp).2
  rw [Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t))] at he
  have hprod := (product_in_window (hd d hdI)).mp he
  have hm := (mem_Ico.mp (mem_product.mp (mem_filter.mp hp).1).1).1
  have hzero : ShortAPBoxedHB.boxFactor Z j i' b' p.2=0 := by
    by_contra h
    have hs : d*M^2 ≤ 2*(d*p.1*p.2) := by
      rw [sq]
      exact (Nat.mul_le_mul_left d (Nat.mul_le_mul hm (hmin _ h))).trans_eq (by ring)
    have h₁ := (mem_Ioc.mp hprod).2
    have h₂ := (mem_Ico.mp hx).2
    omega
  simp only [pairWeight,hzero,Complex.ofReal_zero,mul_zero,zero_mul]

def pairConstant (k : ℕ) := 24*(2^(2*k)+4^(2*k)+1)

/-- The natural supports provide two integer dyadic intervals for the shorter smooth slot. -/
private theorem ordered_pair_geometry {G k Z : ℕ} (hG : 2 ≤ G) (hdim : 12*(2:ℝ)^(2*k) ≤ (G:ℝ)^(5/12:ℝ))
    (j : Fin k) (d : ShortAPBoxedHB.Choice j.val) (hd : d∈ShortAPBoxedHB.activeChoices (3*G) Z j.val G (3*G:ℕ))
    (i i' : ↥(ShortAPBoxedHB.blockIndices j.val)) (hne : i≠i')
    (hM : (G:ℝ)^(5/12:ℝ) < ShortAPDyadicPartition.scale (d i.val i.property))
    (hord : ShortAPDyadicPartition.scale (d i.val i.property) ≤ ShortAPDyadicPartition.scale (d i'.val i'.property)) :
    let S := (ShortAPBoxedHB.blockIndices j.val).attach \ {i,i'}
    let R := ShortPrimeWindows.groupLength d S
    let D := ⌈R⌉₊
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ (M:ℝ)=ShortAPDyadicPartition.scale (d i.val i.property) ∧
      (N:ℝ)=ShortAPDyadicPartition.scale (d i'.val i'.property) ∧ M ≤ N ∧ 4*N ≤ G ∧
      (2*(M:ℝ))*(4*N)*D ≤ (pairConstant k:ℝ)*G ∧ 0 < D ∧
      ∀ n : ℕ, ShortPrimeWindows.groupFactor Z d S n≠0 → D ≤ n ∧ n ≤ pairConstant k*D := by
  let I := (ShortAPBoxedHB.blockIndices j.val).attach
  let F : Finset (↥(ShortAPBoxedHB.blockIndices j.val)) := {i,i'}
  let S := I \ F
  let s := fun t : ↥(ShortAPBoxedHB.blockIndices j.val) => ShortAPDyadicPartition.scale (d t.val t.property)
  let R := ShortPrimeWindows.groupLength d S
  let D := ⌈R⌉₊
  let B := (2:ℝ)^(2*k)
  let C := pairConstant k
  have hr : 0 < R := prod_pos (fun t _ => ShortAPDyadicPartition.scale_pos _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hS : S.card ≤ 2*k := (card_le_card sdiff_subset).trans (by simpa only [I,card_attach,ShortAPBoxedHB.blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt)
  have hsub : F ⊆ I := fun _ _ => mem_attach ..
  have hOne : 1 ≤ (2:ℝ)^S.card*R := calc
    _ = ∏ _t∈S,(1:ℝ) := by simp
    _ ≤ ∏ t∈S,2*s t := prod_le_prod₀ (fun _ _ => zero_le_one) (fun t _ => by have h := ShortAPDyadicPartition.one_half_le_scale (d t.val t.property); change 1/2 ≤ s t at h; linarith)
    _ = _ := by rw [prod_mul_distrib,prod_const]; rfl
  have hBOne : 1 ≤ B*R := hOne.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) hr.le)
  have hDcap : (D:ℝ) ≤ (B+1)*R := by have h := (Nat.ceil_lt_add_one hr.le).le; change (D:ℝ) ≤ R+1 at h; linarith only [h,hBOne]
  have hx1 : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hmin := (Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 5/12)).trans hM.le
  obtain ⟨M,hmp,hMs⟩ := one_le_scale_nat hmin
  obtain ⟨N,hnp,hNs⟩ := one_le_scale_nat (hmin.trans hord)
  have hprod : R*(M:ℝ)*N ≤ 3*G := by
    have h := (ShortAPBoxedHB.active_box_scales hd).2
    have he : ShortAPBoxedHB.scales j.val d=R*(M:ℝ)*N := calc
      _ = (∏ t∈S,s t)*(∏ t∈F,s t) := (prod_sdiff hsub).symm
      _ = _ := by dsimp only [F]; rw [prod_insert ((by simpa only [mem_singleton] using hne : i∉{i'})),prod_singleton,hMs,hNs]; change R*(s i*s i')=R*s i*s i'; ring
    rw [he] at h; simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  have hsize : 12*B ≤ (M:ℝ) := hdim.trans (hM.le.trans_eq hMs.symm)
  have hRM : 12 ≤ R*(M:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hBOne (by norm_num : (0:ℝ) ≤ 12),mul_le_mul_of_nonneg_left hsize hr.le]
  have hNcap : (4:ℝ)*N ≤ G := by linarith only [hprod,mul_le_mul_of_nonneg_right hRM (Nat.cast_nonneg N)]
  have hC : 24*(B+1) ≤ (C:ℝ) := by dsimp only [B,C,pairConstant]; push_cast; linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (2*k)]
  have hg : (2*(M:ℝ))*(4*N)*D ≤ (C:ℝ)*G := calc
    _ ≤ (2*(M:ℝ))*(4*N)*((B+1)*R) := mul_le_mul_of_nonneg_left hDcap (by positivity)
    _ = (8*(B+1))*(R*M*N) := by ring
    _ ≤ (8*(B+1))*(3*G) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg G)]
  refine ⟨M,N,hmp,hnp,hMs,hNs,by exact_mod_cast (hMs.le.trans (hord.trans_eq hNs.symm)),by exact_mod_cast hNcap,hg,Nat.ceil_pos.mpr hr,?_⟩
  intro n hn
  obtain ⟨hl,hu⟩ := ShortPrimeWindows.group_support Z d S hn
  refine ⟨Nat.ceil_le.mpr hl,?_⟩
  have hq : (4:ℝ)^(2*k) ≤ (C:ℝ) := by dsimp only [C,pairConstant]; push_cast; linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (2*k),pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (2*k)]
  have he := hu.trans (mul_le_mul ((pow_le_pow_right₀ (by norm_num) hS).trans hq) (Nat.le_ceil R) hr.le (Nat.cast_nonneg C))
  exact_mod_cast he

open ShortAPBoxedHB ShortAPDyadicPartition ShortAPHeathBrown ShortPrimeWindows


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Power-saving window bound for a Heath–Brown box with two long, smooth slots. -/
theorem ordered_pair_at (A k : ℕ) : ∃ K J : ℕ, ∀ G : ℕ, 3≤G →
    ∀ l : ℝ, max 100000 ((pairConstant k:ℝ)+1) ≤ l → Real.log G≤l →
    128 ≤ (G:ℝ)^(1/100:ℝ) → 2*l^K ≤ (G:ℝ)^(1/4:ℝ) →
    16*l^J ≤ (G:ℝ)^(1/100:ℝ) → 12*(2:ℝ)^(2*k) ≤ (G:ℝ)^(5/12:ℝ) →
    ∀ H : ℕ, (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → (H:ℝ)≤(G:ℝ)^(51/100:ℝ) →
    (∀ U : ℕ, ∀ j : Fin k, ∀ b : Choice j.val, ∀ S : Finset (↥(blockIndices j.val)),
      ∀ n : ℕ, n≤3*G → |groupFactor U b S n|≤l) →
    ∀ d∈family G k, ∀ i i' : ↥(blockIndices d.1.val), i≠i' → i.val < d.1.val+1 → i'.val < d.1.val+1 →
    (G:ℝ)^(5/12:ℝ) < scale (d.2 i.val i.property) → scale (d.2 i.val i.property) ≤ scale (d.2 i'.val i'.property) →
    (∀ n : ℕ,groupFactor (rangeCutoff ((3*G:ℕ):ℝ) k) d.2 ((blockIndices d.1.val).attach \ {i,i'}) n≠0 →
        (n:ℝ) ≤ (G:ℝ)^(1/40:ℝ)) →
    ∃ E : Finset ℕ,(E.card:ℝ) ≤ 2*G/l^A ∧ ∀ x∈Ico G (2*G),x∉E → ∀ t≤H, ∀ z : ℂ, ‖z‖=1 →
      ¬(∃ q : ℕ, 0<q ∧ (q:ℝ)≤l^K ∧ 2*(H:ℝ)*‖z^q-1‖≤l^K) →
        ‖boxSum G x t d (fun n => z^n)‖ ≤ 2*H/l^A := by
  let C := pairConstant k
  obtain ⟨K,J,hBlock⟩ := smooth_block_minor_at A 1 C
  refine ⟨K,J,?_⟩
  intro G hG l hlog hlogG hpow hloss hgeom hbig H hlo hHG hr hCoef d hd i i' hne hi hi' hMs hord hsupp
  let I := (blockIndices d.1.val).attach
  let F : Finset (↥(blockIndices d.1.val)) := {i,i'}
  let R := I \ F
  let D := ⌈groupLength d.2 R⌉₊
  let Z := rangeCutoff ((3*G:ℕ):ℝ) k
  let f₁ := boxFactor Z d.1.val i.val (d.2 i.val i.property)
  let f₂ := boxFactor Z d.1.val i'.val (d.2 i'.val i'.property)
  let α := groupFactor Z d.2 R
  let α' := MinorArcs.clipCoefficient α l
  have hcomp : I \ R=F := by
    ext v
    have hu : v∈I := mem_attach ..
    simp only [R,mem_sdiff,hu,true_and,not_not]
  have hpair : groupFactor Z d.2 F=f₁*f₂ := by change (∏ t∈{i,i'},boxFactor Z d.1.val t.val (d.2 t.val t.property))=_; rw [prod_insert ((by simpa only [mem_singleton] using hne : i∉{i'})),prod_singleton]
  have hbox : boxProduct Z d.1.val d.2=α*(f₁*f₂) := (split_box Z d.2 R).trans (by change α*groupFactor Z d.2 (I \ R)=_; rw [hcomp,hpair])
  have hactive : ∃ n : ℕ,α n≠0 := by
    obtain ⟨n,_,hn⟩ := (mem_filter.mp (mem_sigma.mp hd).2).2
    by_contra! h
    have hz : α=0 := by ext m; exact h m
    apply hn; rw [hbox,hz,zero_mul]; rfl
  obtain ⟨M,N,hmp,hnp,hMe,hNe,hMN,hNG,hprod,hD,hα⟩ := ordered_pair_geometry (by omega : 2 ≤ G) hbig d.1 d.2 (mem_sigma.mp hd).2 i i' hne hMs hord
  change (2*(M:ℝ))*(4*N)*D ≤ (C:ℝ)*G at hprod
  change 0 < D at hD
  have hDcap : (D:ℝ) ≤ (G:ℝ)^(1/40:ℝ) := by
    obtain ⟨n,hn⟩ := hactive
    exact (Nat.cast_le.mpr (hα n hn).1).trans (hsupp n hn)
  have hlp : 0 < l := (by norm_num : (0:ℝ)<100000).trans_le (le_of_max_le_left hlog)
  have hH : 0 < H := by
    have hx : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
    exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hlo
  let S := (Ico D (C*D+1)).filter (fun d => α d≠0)
  have hS : S ⊆ Ico D (C*D+1) := filter_subset ..
  have hSd (n : ℕ) (hn : n∈S) : 0 < n := hD.trans_le (mem_Ico.mp (hS hn)).1
  have hsα (n : ℕ) (hn : α' n≠0) : n∈S := by
    have ha := BalancedGroupPower.clip_ne_zero hn
    obtain ⟨h₁,h₂⟩ := hα n ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,Nat.lt_succ_of_le h₂⟩,ha⟩
  have hclip (n : ℕ) : ‖(α' n:ℂ)‖ ≤ l := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact BalancedGroupPower.norm_clip α hlp.le n
  have hsupport₁ (n : ℕ) (hn : f₁ n≠0) : M ≤ n ∧ n < 4*M := by
    obtain ⟨hh,hr⟩ := smooth_support hi Z (d.2 i.val i.property) n hn
    rw [←hMe] at hh hr
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hr⟩
  have hsupport₂ (n : ℕ) (hn : f₂ n≠0) : N ≤ n ∧ n ≤ 4*N := by
    obtain ⟨hh,hr⟩ := smooth_support hi' Z (d.2 i'.val i'.property) n hn
    rw [←hNe] at hh hr
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hr.le⟩
  let mass := fun (m x t : ℕ) (z : ℂ) => ∑ e∈S,(α' e:ℂ)*
    (∑ r∈ambient (x/e) ((x+t)/e-x/e) m,(f₁ r.1:ℂ)*(f₂ r.2:ℂ)*(z^e)^(r.1*r.2))
  have block (m : ℕ) (hm : M ≤ m) (hmu : m ≤ 2*M) : ∃ E : Finset ℕ,(E.card:ℝ) ≤ G/l^A ∧
      ∀ x∈Ico G (2*G),x∉E → ∀ t ≤ H, ∀ z : ℂ,‖z‖=1 → ¬(∃ q : ℕ,0<q ∧ (q:ℝ)≤l^K ∧ 2*(H:ℝ)*‖z^q-1‖≤l^K) → ‖mass m x t z‖ ≤ H/l^A := by
    let S' := S.filter (fun d => d*m^2 ≤ 6*G)
    have hM : (G:ℝ)^(5/12:ℝ) ≤ m := hMs.le.trans (hMe.symm.le.trans (Nat.cast_le.mpr hm))
    have hN : m ≤ 4*N := hmu.trans (by omega)
    have hpr : (m:ℝ)*((4*N:ℕ):ℝ)*D ≤ (C:ℝ)*G := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hmu) (by positivity)) (Nat.cast_nonneg D)).trans hprod
    obtain ⟨E,hE,hgood⟩ := hBlock G hG l hlog hlogG hpow hloss hgeom H m (4*N) D hlo hHG hr hD hDcap hM hN hNG hpr S' ((filter_subset ..).trans hS)
      (fun e he => ⟨hsupp e (mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩)
    refine ⟨E,hE,?_⟩
    intro x hx he t ht z hz hoff
    have hcut := remove_outside_scale hx ht hHG S hSd (fun e => (α' e:ℂ)) Z d.1.val i.val i'.val (d.2 i.val i.property) (d.2 i'.val i'.property) z
      (M:=m) (fun n hn => hmu.trans (Nat.mul_le_mul_left 2 (hMN.trans (hsupport₂ n hn).1)))
    change ‖∑ e∈S,(α' e:ℂ)*∑ r∈ambient (x/e) ((x+t)/e-x/e) m,pairWeight Z d.1.val i.val i'.val (d.2 i.val i.property) (d.2 i'.val i'.property) (z^e) r‖ ≤ _
    rw [hcut]
    exact hgood x hx he t ht z hz hoff (fun e => (α' e:ℂ)) (fun e _ => by simpa only [pow_one] using hclip e) Z d.1.val i.val i'.val
      (d.2 i.val i.property) (d.2 i'.val i'.property) hi hi' (fun n hn => (hsupport₂ n hn).2)

  obtain ⟨E₁,hE₁,hgood₁⟩ := block M le_rfl (by omega)
  obtain ⟨E₂,hE₂,hgood₂⟩ := block (2*M) (by omega) le_rfl
  refine ⟨E₁ ∪ E₂,?_,?_⟩
  · have he : ((E₁ ∪ E₂).card:ℝ) ≤ (E₁.card:ℝ)+E₂.card := by exact_mod_cast card_union_le E₁ E₂
    linarith only [he,hE₁,hE₂,show 2*(G:ℝ)/l^A=G/l^A+G/l^A by ring]
  · intro x hx he t ht z hz hoff
    let value := intervalSum (α'*(f₁*f₂)) x t z
    have hactual : boxSum G x t d (fun n => z^n) = value := by
      change (∑ n∈Ioc x (x+t),(boxProduct Z d.1.val d.2 n:ℂ)*z^n)=
        ∑ n∈Ioc x (x+t),((α'*(f₁*f₂)) n:ℂ)*z^n
      rw [hbox]
      apply sum_congr rfl
      intro n hn
      rw [BalancedGroupPower.mul_clip_eq (fun e he => hCoef Z d.1 d.2 R e
        (by
          have h₁ := (mem_Ioc.mp hn).2
          have h₂ := (mem_Ico.mp hx).2
          omega))]
    have hv : value=mass M x t z+mass (2*M) x t z := by
      rw [show value=∑ e∈S,(α' e:ℂ)*intervalSum (f₁*f₂) (x/e) ((x+t)/e-x/e) (z^e) from
        scaled_window_convolution α' (f₁*f₂) S hSd hsα x t z]
      dsimp only [mass]
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [smooth_regions f₁ f₂ hmp hsupport₁,mul_add]
    rw [hactual,hv]
    have h₁ := hgood₁ x hx (fun hbad => he (mem_union_left _ hbad)) t ht z hz hoff
    have h₂ := hgood₂ x hx (fun hbad => he (mem_union_right _ hbad)) t ht z hz hoff
    exact ((norm_add_le ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end BalancedTwoSmoothBox

end
end BalancedTwoSmoothBoxPowerSection

section BalancedPrimePowerWindowSection

open Finset Complex
open scoped Classical Interval

noncomputable section
namespace BalancedLocalPowers

open GoldbachBalancedLinear (primeWeight)
open ArithmeticFunction

private theorem close_power_bases {a p q k s H : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hk : 2 ≤ k) (hpq : p ≤ q) (hH : H^2 ≤ 16*s)
    (hl : s ≤ a*p^k) (hu : a*q^k ≤ s+H) : q ≤ p+4 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  let d := a*p^(j+1)
  have hd : 0 < d := Nat.mul_pos ha (pow_pos hp _)
  have hpD : p ≤ d := by
    calc
      p = p^1 := (pow_one p).symm
      _ ≤ p^(j+1) := Nat.pow_le_pow_right hp (by omega)
      _ ≤ d := by dsimp [d]; exact Nat.le_mul_of_pos_left _ ha
  have heq : a*p^(j+2) = d*p := by dsimp [d]; rw [pow_succ p (j+1)]; ring
  have hs : s ≤ d^2 := hl.trans (heq.le.trans (by simpa [sq] using Nat.mul_le_mul_left d hpD))
  have hle : H ≤ 4*d := by
    have hsq : H^2 ≤ (4*d)^2 := (hH.trans (Nat.mul_le_mul_left 16 hs)).trans_eq (by ring)
    by_contra! hgt
    exact (not_lt_of_ge hsq) (by simpa only [sq] using Nat.mul_self_lt_mul_self hgt)
  have hq : d*q ≤ a*q^(j+2) := by
    dsimp [d]
    rw [pow_succ q (j+1), Nat.mul_assoc]
    exact Nat.mul_le_mul_left a (Nat.mul_le_mul_right q (Nat.pow_le_pow_left hpq _))
  have hprod : d*q ≤ d*(p+4) := by
    calc _ ≤ s+H := hq.trans hu
         _ ≤ d*p+4*d := Nat.add_le_add (hl.trans heq.le) hle
         _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hprod hd

private def powerBases (a s H k : ℕ) : Finset ℕ :=
  (range (s+H+1)).filter fun p => p.Prime ∧ s ≤ a*p^k ∧ a*p^k ≤ s+H

private theorem powerBases_card {a s H k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hw : H^2 ≤ 16*s) :
    (powerBases a s H k).card ≤ 5 := by
  let P := powerBases a s H k
  by_cases hP : P.Nonempty
  · let p := P.min' hP
    have hp : p ∈ P := P.min'_mem hP
    obtain ⟨hpprime,hlo,_⟩ := (mem_filter.mp hp).2
    have hsub : P ⊆ Icc p (p+4) := by
      intro q hq
      have hpq : p ≤ q := P.min'_le q hq
      exact mem_Icc.mpr ⟨hpq, close_power_bases ha hpprime.pos hk hpq hw hlo (mem_filter.mp hq).2.2.2⟩
    apply (card_le_card hsub).trans
    rw [Nat.card_Icc]
    omega
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hP)).le.trans (Nat.zero_le _)


private theorem count_proper_powers (x t : ℕ) (ht : t^2≤16*x) :
    ((Ioc x (x+t)).filter (fun n => vonMangoldt n≠primeWeight n)).card≤5*(Nat.log 2 (x+t)+1) := by
  let K := Icc 2 (Nat.log 2 (x+t))
  let B (k : ℕ) := (powerBases 1 x t k).image (fun p => p^k)
  have hb : (Ioc x (x+t)).filter (fun n => vonMangoldt n≠primeWeight n) ⊆ K.biUnion B := by
    intro n hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    have hI := mem_Ioc.mp hn
    have hnp : ¬n.Prime := by
      intro hp
      apply hbad
      simp only [primeWeight,hp,ite_true,vonMangoldt_apply_prime hp]
    have hne : vonMangoldt n≠0 := by
      simpa [primeWeight,hnp] using hbad
    obtain ⟨k,hkL,hk,p,hp',heq,hp⟩ := (isPrimePow_nat_iff_bounded_log n).mp (vonMangoldt_ne_zero_iff.mp hne)
    have hk2 : 2≤k := by
      by_contra! hh
      have h1 : k=1 := by omega
      apply hnp
      simpa [heq,h1] using hp
    have hpK : p∈powerBases 1 x t k := by
      have hpN : p≤n := by
        rw [heq]
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1≤k by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by simpa [one_mul,←heq] using hI.1.le,
        by simpa [one_mul,←heq] using hI.2⟩
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk2,hkL.trans (Nat.log_mono_right hI.2)⟩,mem_image.mpr ⟨p,hpK,heq.symm⟩⟩
  calc
    _ ≤ ∑ k∈K,(B k).card := (card_le_card hb).trans card_biUnion_le
    _ ≤ ∑ _k∈K,5 := sum_le_sum fun _ hk => card_image_le.trans
      (powerBases_card (by decide) (mem_Icc.mp hk).1 ht)
    _ ≤ _ := by simp only [sum_const,smul_eq_mul,K,Nat.card_Icc]; omega

theorem prime_weight_error (x t : ℕ) (ht : t^2≤16*x) (w : ℕ→ℂ)
    (hw : ∀ n∈Ioc x (x+t), ‖w n‖≤1) :
    ‖(∑ n∈Ioc x (x+t),(vonMangoldt n:ℂ)*w n)-
      (∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*w n)‖ ≤
        ((5*(Nat.log 2 (x+t)+1):ℕ):ℝ)*Real.log (x+t) := by
  let B := (Ioc x (x+t)).filter (fun n => vonMangoldt n≠primeWeight n)
  have he : (∑ n∈Ioc x (x+t),(vonMangoldt n:ℂ)*w n)-
      (∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*w n) =
      ∑ n∈B,((vonMangoldt n-primeWeight n:ℝ):ℂ)*w n := by
    rw [←sum_sub_distrib]
    simp only [←sub_mul,←Complex.ofReal_sub,B,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : vonMangoldt n=primeWeight n <;> simp [hn]
  rw [he]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _n∈B,Real.log (x+t) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hbad⟩ := mem_filter.mp hn
      have hp : ¬n.Prime := by
        intro hp; apply hbad; simp [primeWeight,hp,vonMangoldt_apply_prime hp]
      have hnp := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
      rw [primeWeight,ite_eq_right hp,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right vonMangoldt_nonneg (hw n hn)).trans
        (vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hnp)
          (by exact_mod_cast (mem_Ioc.mp hn).2)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_proper_powers x t ht))
        (by simpa only [Nat.cast_add] using Real.log_natCast_nonneg (x+t))

theorem norm_prime_weight (n : ℕ) : ‖(primeWeight n:ℂ)‖≤Real.log n := by
  rw [primeWeight]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
  · simpa only [Complex.ofReal_zero,norm_zero] using Real.log_natCast_nonneg n

end BalancedLocalPowers

end
end BalancedPrimePowerWindowSection

section BalancedMinorAssemblySection

open Finset Filter Complex
open scoped Classical Interval Topology

noncomputable section
namespace BalancedMinorAssembly

open GoldbachBalancedLinear ShortPrimeWindows ShortAPBoxedHB
open ShortAPHeathBrown (rangeCutoff)
open BalancedShortMinor (phase onMajor)
open MinorArcs.Spectrum (Separated)

def familyCap (X k : ℕ) := k*(Nat.log 2 (3*X)+2)^(2*k)

def hasIntermediate (X k : ℕ) (d : BoxSlot k) : Prop :=
  ∃ S : Finset (↥(blockIndices d.1.val)), ∀ n : ℕ,
    groupFactor (rangeCutoff ((3*X:ℕ):ℝ) k) d.2 S n≠0 →
      (X:ℝ)^(1/100:ℝ)≤n ∧ (n:ℝ)≤(X:ℝ)^(31/72:ℝ)

def largePrefix (X H Q : ℕ) (l : ℝ) (x : ℕ) : Prop :=
  ∃ t≤H, ∃ θ : ℝ, ¬onMajor H Q θ ∧ (H:ℝ)/l <
    ‖∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*(phase θ)^n‖

private theorem union_exceptions {ι : Type*} [DecidableEq ι] (I : Finset ι) (P : ι→ℕ→Prop) {V : ℝ}
    (h : ∀ i∈I, ∃ E : Finset ℕ,(E.card:ℝ) ≤ V ∧ ∀ x∉E,P i x) :
    ∃ E : Finset ℕ,(E.card:ℝ) ≤ I.card*V ∧ ∀ x∉E,∀ i∈I,P i x := by
  choose B hB hv using (fun i : ↥I => h i i.property)
  let E := I.attach.biUnion B
  refine ⟨E,?_,?_⟩
  · have hh : (E.card:ℝ) ≤ ∑ i∈I.attach,((B i).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=I.attach) (t:=B))
    exact hh.trans ((sum_le_sum (fun i _ => hB i)).trans_eq (by rw [sum_const,card_attach,nsmul_eq_mul]))
  · intro x hx i hi; exact hv ⟨i,hi⟩ x (fun h => hx (mem_biUnion.mpr ⟨⟨i,hi⟩,mem_attach ..,h⟩))


theorem familyCap_log (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((familyCap X k:ℕ):ℝ)*(2:ℝ)^k≤(Real.log X)^(2*k+2) := by
  let C := (k:ℝ)*8^(2*k)*2^k
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 8 C),
    eventually_ge_atTop (3:ℕ)] with X hlg hX
  let l := Real.log (X:ℝ)
  have h8 : 8≤l := le_of_max_le_left hlg
  have hl : 0<l := by linarith
  have hC : C≤l := le_of_max_le_right hlg
  have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hlog : Real.log ((3*X:ℕ):ℝ)≤2*l := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hX0.ne']
    have h3 := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)
    linarith only [h3]
  have hn : (Nat.log 2 (3*X):ℝ)≤6*l := by
    rw [←Real.natFloor_logb_natCast]
    have h2 : 1/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (by linarith : 0≤Real.log 2))).trans
    apply (div_le_iff₀ (by linarith : 0<Real.log 2)).mpr
    linarith only [hlog,hl,mul_le_mul_of_nonneg_left h2 (by positivity : 0≤6*l)]
  calc
    _ ≤ (k:ℝ)*(8*l)^(2*k)*2^k := by
      unfold familyCap
      push_cast
      have h := pow_le_pow_left₀ (show 0≤(Nat.log 2 (3*X):ℝ)+2 by positivity)
        (show (Nat.log 2 (3*X):ℝ)+2 ≤ 8*l by linarith only [hn,h8]) (2*k)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (by positivity)
    _ = C*l^(2*k) := by dsimp only [C]; rw [mul_pow]; ring
    _ ≤ _ := by
      change _ ≤ l^(2*k+2)
      rw [pow_add]
      have h1 : l≤l^2 := by rw [sq]; exact le_mul_of_one_le_left hl.le (by linarith)
      exact (mul_le_mul_of_nonneg_right (hC.trans h1) (by positivity)).trans_eq (by ring)

theorem outside_boxes_at {k X H Q K J e : ℕ} {l : ℝ} (hX : 4≤X) (hH : 0<H) (hlog : 2≤Real.log X)
    (hlo : (X:ℝ)^(17/36:ℝ)≤H) (hHX : H≤X) (hHhi : (H:ℝ)≤(X:ℝ)^(51/100:ℝ))
    (hQ : 1≤(Q:ℝ)) (hHQ : Q≤H) (hD : ((⌊(X:ℝ)^(1/40:ℝ)⌋₊:ℕ):ℝ)≤H/(Q:ℝ))
    (hl : max 100000 ((BalancedTwoSmoothBox.pairConstant k:ℝ)+1)≤l) (hLogL : Real.log X≤l)
    (hQK : l^K≤(Q:ℝ)) (hloss : 576*l^(e+3)≤(Q:ℝ))
    (hC : ∀ U : ℕ, ∀ j : Fin k, ∀ b : Choice j.val, ∀ S : Finset (↥(blockIndices j.val)),
      ∀ n : ℕ, n≤3*X → |groupFactor U b S n|≤l)
    (hShape : ∀ d∈family X k, hasIntermediate X k d ∨
      ∃ F : Finset (↥(blockIndices d.1.val)),1≤F.card ∧ F.card≤2 ∧
        (∀ i∈F,isSharp d.1.val i.val=false ∧ (X:ℝ)^(5/12:ℝ)<ShortAPDyadicPartition.scale (d.2 i.val i.property)) ∧
        ∀ n : ℕ,groupFactor (rangeCutoff ((3*X:ℕ):ℝ) k) d.2 ((blockIndices d.1.val).attach \ F) n≠0 →
          (n:ℝ)≤(X:ℝ)^(1/40:ℝ))
    (hTwo : ∀ d∈family X k, ∀ i i' : ↥(blockIndices d.1.val), i≠i' → i.val<d.1.val+1 → i'.val<d.1.val+1 →
      (X:ℝ)^(5/12:ℝ)<ShortAPDyadicPartition.scale (d.2 i.val i.property) →
      ShortAPDyadicPartition.scale (d.2 i.val i.property)≤ShortAPDyadicPartition.scale (d.2 i'.val i'.property) →
      (∀ n : ℕ,groupFactor (rangeCutoff ((3*X:ℕ):ℝ) k) d.2 ((blockIndices d.1.val).attach \ {i,i'}) n≠0 →
          (n:ℝ)≤(X:ℝ)^(1/40:ℝ)) →
      ∃ E : Finset ℕ,(E.card:ℝ)≤2*X/l^e ∧ ∀ x∈Ico X (2*X),x∉E → ∀ t≤H, ∀ z : ℂ,‖z‖=1 →
        ¬(∃ q : ℕ,0<q ∧ (q:ℝ)≤l^K ∧ 2*(H:ℝ)*‖z^q-1‖≤l^K) →
        ‖boxSum X x t d (fun n => z^n)‖≤2*H/l^e) :
    ∀ d∈family X k, ∃ E : Finset ℕ,(E.card:ℝ)≤2*X/l^e ∧
      ∀ x∈Ico X (2*X),x∉E → ∀ t≤H,∀ θ : ℝ, ¬onMajor H Q θ →
        hasIntermediate X k d ∨ ‖boxSum X x t d (fun n => (phase θ)^n)‖≤2*H/l^e := by
  intro d hd
  have hlp : 0<l := (by norm_num : (0:ℝ)<100000).trans_le (le_of_max_le_left hl)
  rcases hShape d hd with hm | ⟨F,hF1,hF2,hslot,hsupp⟩
  · exact ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,fun _ _ _ _ _ _ _ => Or.inl hm⟩
  by_cases hF : F.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hF
    refine ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
    intro x hx _ t ht θ hOff
    apply Or.inr
    have hi : i.val<d.1.val+1 := by simpa [isSharp] using (hslot i (mem_singleton_self _)).1
    let U := rangeCutoff ((3*X:ℕ):ℝ) k
    have hrest (n : ℕ) (hn : ⌊(X:ℝ)^(1/40:ℝ)⌋₊<n) :
        groupFactor U d.2 ((blockIndices d.1.val).attach.erase i) n=0 := by
      by_contra h
      apply (not_le.mpr hn)
      exact Nat.le_floor (hsupp n (by simpa only [sdiff_singleton_eq_erase] using h))
    have h := BalancedShortMinor.single_long_box_at hX hlog hx ht hHX hQ (Nat.cast_le.mpr hHQ) hD hlp.le θ hOff U d.1 d.2 i hi hrest
      (fun n hn => hC U d.1 d.2 _ n hn)
    refine h.trans ?_
    have hh : 576*l*(Real.log X)^2≤576*l^3 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hLogL 2)
        (show 0≤576*l by positivity)
      exact h.trans_eq (by ring)
    calc
      _ ≤ (576*l^3)*(H/(Q:ℝ)) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ (H:ℝ)/l^e := by
        rw [←mul_div_assoc,div_le_div_iff₀ (zero_lt_one.trans_le hQ) (pow_pos hlp _)]
        rw [pow_add l e 3] at hloss
        linarith only [mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg H)]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg H : (0:ℝ)≤H)]) (pow_nonneg hlp.le _)
  · have hF' : F.card=2 := by omega
    have hOrder : ∃ i i' : ↥(blockIndices d.1.val),i≠i' ∧ F={i,i'} ∧
        ShortAPDyadicPartition.scale (d.2 i.val i.property)≤ShortAPDyadicPartition.scale (d.2 i'.val i'.property) := by
      obtain ⟨u,v,hne,he⟩ := card_eq_two.mp hF'
      rcases le_total (ShortAPDyadicPartition.scale (d.2 u.val u.property))
        (ShortAPDyadicPartition.scale (d.2 v.val v.property)) with h | h
      · exact ⟨u,v,hne,he,h⟩
      · exact ⟨v,u,hne.symm,he.trans (pair_comm u v),h⟩
    obtain ⟨i,i',hne,rfl,hord⟩ := hOrder
    obtain ⟨hi,hM⟩ := hslot i (mem_insert_self ..)
    obtain ⟨hi',_⟩ := hslot i' (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨E,hE,hGood⟩ := hTwo d hd i i' hne (by simpa [isSharp] using hi) (by simpa [isSharp] using hi') hM hord hsupp
    refine ⟨E,hE,fun x hx hb t ht θ hOff => Or.inr ?_⟩
    exact hGood x hx hb t ht _ (Complex.norm_exp_ofReal_mul_I _) (BalancedShortMinor.far_phase_power hH hQK hOff)

set_option maxHeartbeats 1100000 in
theorem minor_count_at {X H Q k : ℕ} (hX : 3≤X) (hH : 0<H) (hHX : H≤X) (hk : 0<k)
    {l : ℝ} (hl : 8≤l) (hCap : (familyCap X k:ℝ)*(2:ℝ)^k≤l^(2*k+2))
    (hPow : ∀ x∈Ico X (2*X),∀ t≤H,
      ((5*(Nat.log 2 (x+t)+1):ℕ):ℝ)*Real.log (x+t)≤(H:ℝ)/(2*l))
    (hHs : H^2≤X)
    (hBoxes : ∀ d∈family X k,∃ E : Finset ℕ,(E.card:ℝ)≤2*X/l^(4*k+8) ∧
      ∀ x∈Ico X (2*X),x∉E → ∀ t≤H,∀ θ : ℝ,¬onMajor H Q θ →
        hasIntermediate X k d ∨ ‖boxSum X x t d (fun n => (phase θ)^n)‖≤2*H/l^(4*k+8))
    (hSolve : ∀ F ⊆ Ico X (2*X),Separated (4*H) F → ((X:ℝ)/H)/l^(2*k+4)≤F.card →
      ∀ θ : ℕ→ℝ, (∀ x∈F, ¬onMajor H Q (θ x)) →
      (∀ x∈F, ∃ t≤H, (H:ℝ)/l≤‖∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*(phase (θ x))^n‖) →
      ∀ t : ℕ→ℕ, (∀ x∈F,t x≤H) → ∀ d∈family X k, hasIntermediate X k d →
      (∀ x∈F, (H:ℝ)/l^(2*k+4)≤‖boxSum X x (t x) d (fun n => (phase (θ x))^n)‖) → False) :
    ∃ B : Finset ℕ,(B.card:ℝ)≤(X:ℝ)/l ∧ ∀ x∈Ico X (2*X),x∉B →
      ∀ t≤H,∀ θ : ℝ,¬onMajor H Q θ →
        ‖∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*(phase θ)^n‖≤(H:ℝ)/l := by
  let c := 2*k+2
  let e := 4*k+8
  have he : e=c+c+4 := by dsimp only [e,c]; omega
  have hlp : 0<l := by linarith
  have hl1 : 1≤l := by linarith
  have hx : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hh : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hCap' : (familyCap X k:ℝ)≤l^c :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans hCap
  have hFam : ((family X k).card:ℝ)≤l^c :=
    (Nat.cast_le.mpr (family_count (by omega) hk)).trans hCap'
  let P (d : BoxSlot k) (x : ℕ) : Prop := x∈Ico X (2*X) → ∀ t≤H,∀ θ : ℝ, ¬onMajor H Q θ →
    hasIntermediate X k d ∨ ‖boxSum X x t d (fun n => (phase θ)^n)‖≤2*H/l^e
  obtain ⟨E,hE,hGood⟩ := union_exceptions (family X k) P (V:=2*X/l^e) (fun d hd => by
    obtain ⟨B,hB,h⟩ := hBoxes d hd
    exact ⟨B,hB,fun x hb hx => h x hx hb⟩)
  have hEcap : (E.card:ℝ)≤X/(2*l) := by
    refine hE.trans ((mul_le_mul_of_nonneg_right hFam (by positivity)).trans ?_)
    rw [he,show c+c+4=c+(c+4) by omega,pow_add l c (c+4)]
    calc
      _ = 2*(X:ℝ)/l^(c+4) := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (pow_pos hlp _) (by positivity)]
        have h := pow_le_pow_right₀ hl1 (show 2≤c+4 by omega)
        have hs : 4*l≤l^2 := by rw [sq]; nlinarith only [mul_le_mul_of_nonneg_right (show 4≤l by linarith) hlp.le]
        linarith only [mul_le_mul_of_nonneg_right (hs.trans h) hx.le]
  let R := ((Ico X (2*X)) \ E).filter (largePrefix X H Q l)
  have hR : (R.card:ℝ)≤X/(2*l) := by
    by_contra! hbad
    have hne : R.Nonempty := card_pos.mp (by exact_mod_cast (div_pos hx (by positivity)).trans hbad)
    obtain ⟨S,hSR,hSep,hMany⟩ := BalancedTypeIIBox.separated_subfamily R hne (H:=4*H) (by omega)
    have hs0 : (X:ℝ)/(2*l)<(4*(H:ℝ))*S.card := by
      exact hbad.trans_le (by exact_mod_cast hMany)
    have hS : S.Nonempty := card_pos.mp (by
      by_contra! h; have h0 : S.card=0 := by omega
      simp only [h0,Nat.cast_zero,mul_zero] at hs0
      exact (not_lt.mpr (div_nonneg hx.le (by positivity))) hs0)
    have hS' (x : ℕ) (hx : x∈S) := mem_filter.mp (hSR hx)
    choose t ht θ hθ hlarge using (fun x : ↥S => (hS' x.val x.property).2)
    let t' := fun x : ℕ => if h : x∈S then t ⟨x,h⟩ else 0
    let θ' := fun x : ℕ => if h : x∈S then θ ⟨x,h⟩ else 0
    have hData (x : ℕ) (hx : x∈S) : t' x≤H ∧ ¬onMajor H Q (θ' x) ∧ (H:ℝ)/l<
        ‖∑ n∈Ioc x (x+t' x),(primeWeight n:ℂ)*(phase (θ' x))^n‖ := by
      simpa only [t',θ',hx,dite_true] using
        And.intro (ht ⟨x,hx⟩) (And.intro (hθ ⟨x,hx⟩) (hlarge ⟨x,hx⟩))
    have hWitness (x : ℕ) (hxS : x∈S) : (H:ℝ)/(2*l)≤‖∑ n∈Ioc x (x+t' x),
        (ArithmeticFunction.vonMangoldt n:ℂ)*(phase (θ' x))^n‖ := by
      let w := fun n : ℕ => (phase (θ' x))^n
      have hxI := (mem_sdiff.mp (hS' x hxS).1).1
      have ht' := (hData x hxS).1
      have hsq : (t' x)^2≤16*x := (Nat.pow_le_pow_left ht' 2).trans (hHs.trans
        ((mem_Ico.mp hxI).1.trans (show x≤16*x by omega)))
      have hpow := BalancedLocalPowers.prime_weight_error x (t' x) hsq w
        (fun n _ => by dsimp only [w]; rw [norm_pow,show ‖phase (θ' x)‖=1 from Complex.norm_exp_ofReal_mul_I _,one_pow])
      have he := hpow.trans (hPow x hxI (t' x) ht')
      let SΛ := ∑ n∈Ioc x (x+t' x),(ArithmeticFunction.vonMangoldt n:ℂ)*w n
      let Sθ := ∑ n∈Ioc x (x+t' x),(primeWeight n:ℂ)*w n
      change ‖SΛ-Sθ‖≤_ at he
      have hv : (H:ℝ)/l < ‖Sθ‖ := (hData x hxS).2.2
      change _≤‖SΛ‖
      have h := norm_le_norm_sub_add Sθ SΛ
      rw [norm_sub_rev] at h
      linarith only [h,he,hv,show (H:ℝ)/l=2*((H:ℝ)/(2*l)) by ring]
    have hStart (x : ℕ) (hx : x∈S) : X≤x ∧ x+t' x≤3*X := by
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_sdiff.mp (hS' x hx).1).1
      exact ⟨h₁,by have := (hData x hx).1; omega⟩
    obtain ⟨d,hd,F,hFS,hCount,hBox⟩ := common_box (show 0<X by omega) hk S hS t'
      (fun x n => (phase (θ' x))^n) hStart (div_pos hh (by positivity)) hWitness
    have hFI (x : ℕ) (hx : x∈F) := (mem_sdiff.mp (hS' x (hFS hx)).1).1
    have hFE (x : ℕ) (hx : x∈F) := (mem_sdiff.mp (hS' x (hFS hx)).1).2
    have hIF : ((X:ℝ)/H)/l^(c+2)≤F.card := by
      have hC : (S.card:ℝ)≤(familyCap X k:ℝ)*F.card := by exact_mod_cast hCount
      have hC' := hC.trans (mul_le_mul_of_nonneg_right hCap' (Nat.cast_nonneg F.card))
      rw [div_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have h1 := (div_lt_iff₀ (by positivity : 0<2*l)).mp hs0
      have h2 := mul_le_mul_of_nonneg_right hC' (show 0≤(4*(H:ℝ))*(2*l) by positivity)
      rw [pow_add l c 2]
      nlinarith only [h1,h2,mul_le_mul_of_nonneg_right hl (show 0≤(H:ℝ)*F.card*l^c*l by positivity)]
    have hLarge (x : ℕ) (hx : x∈F) : (H:ℝ)/l^(c+2)≤‖boxSum X x (t' x) d (fun n => (phase (θ' x))^n)‖ := by
      let V := ‖boxSum X x (t' x) d (fun n => (phase (θ' x))^n)‖
      have hv : 0≤V := norm_nonneg _
      have h := (hBox x hx).trans (mul_le_mul_of_nonneg_right hCap hv)
      apply (div_le_iff₀ (pow_pos hlp _)).mpr
      have h' := (div_le_iff₀ (by positivity : 0<2*l)).mp h
      rw [pow_add l c 2]
      nlinarith only [h',mul_le_mul_of_nonneg_right (show 2≤l by linarith) (show 0≤V*l^c*l by positivity)]
    have hFs : F.Nonempty := card_pos.mp (by
      exact_mod_cast (div_pos (div_pos hx hh) (pow_pos hlp _)).trans_le hIF)
    obtain ⟨x,hxf⟩ := hFs
    have hmid : hasIntermediate X k d := by
      have hg := hGood x (hFE x hxf) d hd (hFI x hxf) (t' x) (hData x (hFS hxf)).1 (θ' x) (hData x (hFS hxf)).2.1
      exact hg.resolve_right (fun hv => by
        have hh' := (hLarge x hxf).trans hv
        rw [div_le_div_iff₀ (pow_pos hlp _) (pow_pos hlp _)] at hh'
        have h := (pow_le_pow_right₀ hl1 (show c+3≤e by omega))
        rw [pow_succ l (c+2)] at h
        nlinarith only [hh',mul_le_mul_of_nonneg_left h hh.le,
          mul_lt_mul_of_pos_left (show 2<l by linarith) (mul_pos hh (pow_pos hlp (c+2)))])
    apply hSolve F hFI (fun x hx y hy => hSep x (hFS hx) y (hFS hy)) hIF θ'
      (fun x hx => (hData x (hFS hx)).2.1)
      (fun x hx => ⟨t' x,(hData x (hFS hx)).1,(hData x (hFS hx)).2.2.le⟩) t' (fun x hx => (hData x (hFS hx)).1) d hd hmid hLarge
  refine ⟨E ∪ R,?_,?_⟩
  · have h := (Nat.cast_le.mpr (card_union_le E R) : ((E∪R).card:ℝ)≤((E.card+R.card:ℕ):ℝ))
    rw [Nat.cast_add] at h
    exact (h.trans (add_le_add hEcap hR)).trans_eq (by ring)
  · intro x hx hb t ht θ hOff
    apply le_of_not_gt
    intro h
    exact hb (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hx,fun hxE => hb (mem_union_left _ hxE)⟩,t,ht,θ,hOff,h⟩))

end BalancedMinorAssembly

end
end BalancedMinorAssemblySection

section ShortWindowContourTailSection

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace ShortWindowContourTail

private def right (t : ℝ) : ℂ := 2 + (t : ℂ)*I

theorem right_log_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Goldbach.contourLog χ (right t) = -logDeriv (DirichletCharacter.LFunction χ) (right t) := by
  have hre : (right t).re = 2 := by simp [right]
  have hne : right t ≠ 1 := by
    intro he
    rw [he] at hre
    norm_num at hre
  have hz := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
    (by rw [hre]; norm_num)
  unfold Goldbach.contourLog
  rw [Goldbach.logDeriv_regularizedL_eq χ hne hz]
  ring

private def mangoldtTerm (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private theorem uniform_right_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Goldbach.contourLog χ (right t)‖ ≤ A := by
  have hU : Summable (fun n => ‖LSeries.term mangoldtTerm (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2:ℂ)) (by norm_num))
  let A := ∑' n, ‖LSeries.term mangoldtTerm (2 : ℂ) n‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨A+1, by linarith, ?_⟩
  intro q _ χ t
  have hre : (right t).re = 2 := by simp [right]
  have hs : 1 < (right t).re := by rw [hre]; norm_num
  have hθ (n : ℕ) : ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ ‖mangoldtTerm n‖ := by
    unfold GoldbachSmoothing.twistedCoefficient
    rw [Pi.mul_apply, norm_mul]
    change ‖χ (n : ZMod q)‖ * ‖mangoldtTerm n‖ ≤ ‖mangoldtTerm n‖
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod q)) (norm_nonneg (mangoldtTerm n))
  have hterm (n : ℕ) :
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ ≤
        ‖LSeries.term mangoldtTerm (2:ℂ) n‖ :=
    (LSeries.norm_term_le (right t) (hθ n)).trans
      (LSeries.norm_term_le_of_re_le_re mangoldtTerm (by rw [hre]; norm_num) n)
  have hSummable := hU.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [right_log_eq χ t, ← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs]
  calc
    _ ≤ ∑' n, ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ :=
      norm_tsum_le_tsum_norm hSummable
    _ ≤ A := hSummable.tsum_le_tsum hterm hU
    _ ≤ _ := by linarith

private def tailEnvelope (u : ℝ) : ℝ := (1+|u|) ^ (-2 : ℝ)

private theorem tailEnvelope_integrable : Integrable tailEnvelope := by
  unfold tailEnvelope
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (r := (2:ℝ)) (μ := volume) (by simp [Module.finrank_self]))

private theorem envelope_dominates {T M t : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (ht : T ≤ |t|) :
    M / |t|^2 ≤ (4*M/T^2)*tailEnvelope (t/T) := by
  have habs : 0 < |t| := hT.trans_le ht
  have hTt : 0 < T+|t| := by positivity
  have hsq : (T+|t|)^2 ≤ 4*|t|^2 := by
    calc
      _ ≤ (2*|t|)^2 := (sq_le_sq₀ hTt.le (by positivity)).2 (by linarith)
      _ = _ := by ring
  have he : (4*M/T^2)*tailEnvelope (t/T) = 4*M/(T+|t|)^2 := by
    unfold tailEnvelope
    rw [abs_div, abs_of_pos hT, Real.rpow_neg (by positivity)]
    have h : 1 + |t| / T = (T+|t|)/T := by field_simp [hT.ne']
    have hPow : (1+|t|/T) ^ (2:ℝ) = (1+|t|/T) ^ (2:ℕ) := by norm_num
    simp only [hPow]
    rw [h, div_pow]
    field_simp [hT.ne', hTt.ne']
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq hM]

/-- Discarding either tail of an absolutely convergent vertical integral costs a factor 1/T. -/
theorem integral_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℂ}, Integrable f →
      ∀ (lo hi T M : ℝ), 0 < T → lo ≤ -T → T ≤ hi → 0 ≤ M →
      (∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ M/|t|^2) →
      ‖(∫ t : ℝ, f t) - ∫ t in lo..hi, f t‖ ≤ C*M/T := by
  let J := ∫ u : ℝ, tailEnvelope u
  have hJ : 0 ≤ J := integral_nonneg fun u => by unfold tailEnvelope; positivity
  refine ⟨4*J+1, by linarith, ?_⟩
  intro f hf lo hi T M hT hlo hhi hM hbound
  have hlohi : lo ≤ hi := by linarith
  have hS : MeasurableSet (Ioc lo hi : Set ℝ) := measurableSet_Ioc
  rw [intervalIntegral.integral_of_le hlohi, ← integral_add_compl hS hf, add_sub_cancel_left,
    ← integral_indicator hS.compl]
  have hg := (integrable_comp_div_iff tailEnvelope hT.ne').2 tailEnvelope_integrable
  have hpos (t : ℝ) :
      ‖(Ioc lo hi)ᶜ.indicator f t‖ ≤ (4*M/T^2)*tailEnvelope (t/T) := by
    by_cases ht : t ∈ Ioc lo hi
    · rw [indicator_of_notMem (show t ∉ (Ioc lo hi)ᶜ from not_not.mpr ht), norm_zero]
      unfold tailEnvelope
      positivity
    · rw [indicator_of_mem (show t ∈ (Ioc lo hi)ᶜ from ht)]
      have habs : T ≤ |t| := by
        rcases not_and_or.mp (show ¬ (lo < t ∧ t ≤ hi) from ht) with h | h
        · exact (show T ≤ -t by linarith [le_of_not_gt h]).trans (neg_le_abs t)
        · exact hhi.trans ((le_of_lt (lt_of_not_ge h)).trans (le_abs_self t))
      exact (hbound t habs).trans (envelope_dominates hT hM habs)
  calc
    _ ≤ ∫ t : ℝ, ‖(Ioc lo hi)ᶜ.indicator f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (4*M/T^2)*tailEnvelope (t/T) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hg.const_mul _) (Filter.Eventually.of_forall hpos)
    _ = (4*J)*M/T := by
      rw [integral_const_mul, Measure.integral_comp_div, smul_eq_mul, abs_of_pos hT]
      change (4*M/T^2)*(T*J) = _
      field_simp [hT.ne']
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) hT.le

def rightIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x h t : ℝ) : ℂ := Goldbach.contourLog χ (right t)*GoldbachSmoothing.kernel x h (right t)

/-- Quantitative truncation on the absolutely convergent line at real part 2. -/
theorem uniform_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (x h lo hi T : ℝ), 0 < x → 0 < h → 0 < T → lo ≤ -T → T ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ x h t) -
        ∫ t in lo..hi, rightIntegrand χ x h t‖ ≤ C*((x+h)^3+x^3)/(h*T) := by
  obtain ⟨A, hA, hright⟩ := uniform_right_bound
  obtain ⟨D, hD, htail⟩ := integral_tail_bound
  refine ⟨D*A, mul_pos hD hA, ?_⟩
  intro q _ χ x h lo hi T hx hh hT hlo hhi
  have hf : Integrable (rightIntegrand χ x h) := by
    unfold rightIntegrand
    simp_rw [right_log_eq χ]
    exact GoldbachSmoothing.integrable_twist_vertical χ hx hh
  let B := (x+h)^3+x^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := A * B / h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (t : ℝ) (ht : T ≤ |t|) : ‖rightIntegrand χ x h t‖ ≤ M/|t|^2 := by
    have hta : 0 < |t| := hT.trans_le ht
    let s := right t
    have hsr : s.re = 2 := by simp [s, right]
    have hIm : |t| ≤ ‖s‖ := by simpa [s,right] using Complex.abs_im_le_norm s
    have hIm' : |t| ≤ ‖s+1‖ := by simpa [s,right] using Complex.abs_im_le_norm (s+1)
    have hDen : h * |t|^2 ≤ h * ‖s‖ * ‖s+1‖ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hIm hIm' hta.le (norm_nonneg _)) hh.le
    have hK : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*|t|^2) := by
      have hK' : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*‖s‖*‖s+1‖) := by
        convert GoldbachSmoothing.norm_kernel_le_tail hx hh (s := s) using 2
        simp [B, hsr, show (2:ℝ)+1=3 by norm_num]
      exact hK'.trans (div_le_div_of_nonneg_left hB (by positivity) hDen)
    change ‖Goldbach.contourLog χ s * GoldbachSmoothing.kernel x h s‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ A * (B/(h*|t|^2)) := mul_le_mul (hright q χ t) hK (norm_nonneg _) hA.le
      _ = _ := by dsimp [M]; ring
  refine (htail hf lo hi T M hT hlo hhi hM hnorm).trans_eq ?_
  dsimp [M, B]
  ring

-- These two local bounds come from Conjectures.Goldbach.GrhProgressionError.
private theorem horizontal_log_sq_le {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ |t|) :
    Real.log (2 * q * (2 + |t|)) ^ 2 ≤ 24 * q * |t| := by
  let v : ℝ := 2 * q * (2 + |t|)
  have hq₀ : 0 < q := by linarith only [hq]
  have hv₁ : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith only [hq])
    (by linarith only [ht])
  have hv₀ := zero_le_one.trans hv₁
  have hsqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv₀
  have hlog : Real.log v ≤ 2 * Real.sqrt v := calc
    _ = Real.log ((Real.sqrt v) ^ 2) := by rw [hsqrt]
    _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (Real.sqrt_nonneg _)) (by norm_num)
  change Real.log v ^ 2 ≤ 24 * q * |t|
  calc
    _ ≤ (2 * Real.sqrt v) ^ 2 :=
      (sq_le_sq₀ (Real.log_nonneg hv₁) (by positivity)).mpr hlog
    _ = 4 * v := by nlinarith only [hsqrt]
    _ = (8 * q) * (2 + |t|) := by dsimp [v]; ring
    _ ≤ (8 * q) * (3 * |t|) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ = _ := by ring

private theorem norm_horizontal_kernel_le {x h σ t : ℝ} (hx : 2 ≤ x) (hh : 0 < h)
    (hσ : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2) := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzNextIm : (z + 1).im = t := by simp [hzIm]
  have hAbs₀ : 0 < |t| := zero_lt_one.trans_le ht
  have htZ : |t| ≤ ‖z‖ := by simpa only [hzIm] using Complex.abs_im_le_norm z
  have htZNext : |t| ≤ ‖z + 1‖ := by simpa only [hzNextIm] using Complex.abs_im_le_norm (z + 1)
  have hExp : z.re + 1 ≤ (3 : ℝ) := by linarith only [hzRe, hσ]
  have hXOne : (1 : ℝ) ≤ x := by linarith only [hx]
  have hXHOne : (1 : ℝ) ≤ x + h := by linarith only [hx, hh]
  have hNum : (x + h) ^ (z.re + 1) + x ^ (z.re + 1) ≤ (x + h) ^ 3 + x ^ 3 := by
    have h := add_le_add (Real.rpow_le_rpow_of_exponent_le hXHOne hExp)
      (Real.rpow_le_rpow_of_exponent_le hXOne hExp)
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h
  have hDen : h * |t| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := calc
    _ = h * (|t| * |t|) := by rw [pow_two]
    _ ≤ h * (‖z‖ * ‖z + 1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htZ htZNext (abs_nonneg _) (norm_nonneg _)) hh.le
    _ = _ := by ring
  change ‖GoldbachSmoothing.kernel x h z‖ ≤ ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2)
  calc
    _ ≤ ((x + h) ^ (z.re + 1) + x ^ (z.re + 1)) / (h * ‖z‖ * ‖z + 1‖) :=
      GoldbachSmoothing.norm_kernel_le_tail (by linarith only [hx]) hh
    _ ≤ ((x + h) ^ 3 + x ^ 3) / (h * ‖z‖ * ‖z + 1‖) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

def cubeBudget : ℝ := 9*(3*Real.exp 1)^3

private theorem cubeBudget_nonneg : 0 ≤ cubeBudget := by unfold cubeBudget; positivity

def shape (z h : ℝ) : ℝ := ((z+h)^3+z^3)/h

private theorem relative_shape_bound {X z : ℝ} (hX : 2 ≤ X) (hz : X ≤ z)
    (hzUp : z ≤ (3*Real.exp 1)*X) : shape z (z/X) ≤ cubeBudget*X^3 := by
  have hX0 : 0 < X := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hh0 : 0 ≤ z/X := by positivity
  have hh1 : 1 ≤ z/X := (le_div_iff₀ hX0).2 (by simpa using hz)
  have hh2 : z/X ≤ z := div_le_self hz0 (by linarith)
  unfold shape cubeBudget
  calc
    _ ≤ (z+z/X)^3+z^3 := div_le_self (by positivity) hh1
    _ ≤ (2*z)^3+z^3 := by
      have hbase : z+z/X ≤ 2*z := by linarith
      exact add_le_add (pow_le_pow_left₀ (add_nonneg hz0 hh0) hbase 3) (le_refl (z^3))
    _ = 9*z^3 := by ring
    _ ≤ 9*(((3*Real.exp 1)*X)^3) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz0 hzUp 3) (by norm_num)
    _ = _ := by ring

def horizontalWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x h y k t : ℝ) : ℂ :=
  ∫ σ in (9/20 : ℝ)..2,
    Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I) *
      (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
       GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))

set_option maxHeartbeats 800000 in
private theorem horizontalWindow_bound_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h y k A t : ℝ}
    (hx : 2 ≤ x) (hh : 0 < h) (hy : 2 ≤ y) (hk : 0 < k) (hA : 0 ≤ A)
    (ht : 1 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ x h y k t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x h + shape y k))/|t| := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht0 : 0 < |t| := by linarith
  have hS : 0 ≤ shape x h + shape y k := by unfold shape; positivity
  have hb (σ : ℝ) (hσ : σ ∈ uIoc (9/20:ℝ) 2) :
      ‖Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I) *
        (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
         GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))‖ ≤
        A*(24*(q:ℝ))*(shape x h+shape y k)/|t| := by
    rw [uIoc_of_le (by norm_num : (9/20:ℝ) ≤ 2)] at hσ
    let z : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hKx : ‖GoldbachSmoothing.kernel x h z‖ ≤ shape x h / |t|^2 := by
      have hD : shape x h / |t|^2 = ((x+h)^3+x^3)/(h*|t|^2) := by
        unfold shape
        field_simp [hh.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hx hh hσ.2 ht
    have hKy : ‖GoldbachSmoothing.kernel y k z‖ ≤ shape y k / |t|^2 := by
      have hD : shape y k / |t|^2 = ((y+k)^3+y^3)/(k*|t|^2) := by
        unfold shape
        field_simp [hk.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hy hk hσ.2 ht
    have hK : ‖GoldbachSmoothing.kernel y k z - GoldbachSmoothing.kernel x h z‖ ≤
        (shape x h+shape y k)/|t|^2 := by
      calc
        _ ≤ ‖GoldbachSmoothing.kernel y k z‖ + ‖GoldbachSmoothing.kernel x h z‖ := norm_sub_le _ _
        _ ≤ shape y k / |t|^2 + shape x h / |t|^2 := add_le_add hKy hKx
        _ = _ := by ring
    have hL := (hLog σ ⟨hσ.1.le,hσ.2⟩).trans
      (mul_le_mul_of_nonneg_left (horizontal_log_sq_le hq ht) hA)
    change ‖Goldbach.contourLog χ z * _‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (A*(24*(q:ℝ)*|t|))*((shape x h+shape y k)/|t|^2) :=
        mul_le_mul hL hK (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ht0.ne']
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  change ‖horizontalWindow χ x h y k t‖ ≤ _
  refine hI.trans ?_
  rw [show |(2:ℝ) - 9/20| = 2 - 9/20 by norm_num]
  calc
    _ ≤ (A*(24*(q:ℝ))*(shape x h+shape y k)/|t|)*2 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem horizontalWindow_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X x y A t : ℝ} (hX : 2 ≤ X) (hqx : (q:ℝ) ≤ X)
    (hx : X ≤ x) (hxu : x ≤ (3*Real.exp 1)*X)
    (hy : X ≤ y) (hyu : y ≤ (3*Real.exp 1)*X)
    (hA : 0 ≤ A) (ht : X^4 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ x (x/X) y (y/X) t‖ ≤ 96*A*cubeBudget := by
  have hX0 : 0 < X := by linarith
  have hX4 : (1:ℝ) ≤ X^4 := one_le_pow₀ (by linarith)
  have ht0 : 0 < |t| := by linarith
  have hxdiv : 0 < x/X := div_pos (by linarith) hX0
  have hydiv : 0 < y/X := div_pos (by linarith) hX0
  have hAux : ‖horizontalWindow χ x (x/X) y (y/X) t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x (x/X)+shape y (y/X)))/|t| :=
    horizontalWindow_bound_aux χ (x := x) (h := x/X) (y := y) (k := y/X)
      (hX.trans hx) hxdiv (hX.trans hy) hydiv hA (hX4.trans ht) hLog
  have hShape := add_le_add (relative_shape_bound hX hx hxu) (relative_shape_bound hX hy hyu)
  have hx0 := hX0.trans_le hx
  have hy0 := hX0.trans_le hy
  have hS0 : 0 ≤ shape x (x/X) + shape y (y/X) := by unfold shape; positivity
  have hFactor : 2*A*(24*(q:ℝ)) ≤ 2*A*(24*X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqx (by norm_num)) (by positivity)
  have hNum : (2*A*(24*(q:ℝ)))*(shape x (x/X)+shape y (y/X)) ≤
      (2*A*(24*X))*(cubeBudget*X^3+cubeBudget*X^3) :=
    mul_le_mul hFactor hShape hS0 (by positivity)
  exact hAux.trans ((div_le_iff₀ ht0).2 (calc
    _ ≤ _ := hNum
    _ = 96*A*cubeBudget*X^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity : 0 ≤ 96*A) cubeBudget_nonneg)))

theorem uniform_relative_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X x lo hi : ℝ), 2 ≤ X → X ≤ x → x ≤ (3*Real.exp 1)*X →
      lo ≤ -X^4 → X^4 ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ x (x/X) t) -
        ∫ t in lo..hi, rightIntegrand χ x (x/X) t‖ ≤ C := by
  obtain ⟨D,hD,hBound⟩ := uniform_right_tail
  refine ⟨D*cubeBudget, by unfold cubeBudget; positivity, ?_⟩
  intro q _ χ X x lo hi hX hx hxu hlo hhi
  have hX0 : 0 < X := by linarith
  have hh : 0 < x/X := div_pos (by linarith) hX0
  have h := hBound q χ x (x/X) lo hi (X^4) (by linarith) hh (by positivity) hlo hhi
  have h3 : X^3 ≤ X^4 := by
    have h1 : 1 ≤ X := by linarith
    nlinarith [mul_nonneg (pow_nonneg hX0.le 3) (sub_nonneg.mpr h1)]
  calc
    _ ≤ _ := h
    _ = D * shape x (x/X) / X^4 := by
      unfold shape
      field_simp [hh.ne',pow_ne_zero 4 hX0.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < X^4)).2
      calc
        _ ≤ D*(cubeBudget*X^3) := mul_le_mul_of_nonneg_left (relative_shape_bound hX hx hxu) hD.le
        _ ≤ D*(cubeBudget*X^4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 cubeBudget_nonneg) hD.le
        _ = _ := by ring

end ShortWindowContourTail

end
end ShortWindowContourTailSection

section RelativePerronWindowSection

open Complex

noncomputable section

namespace RelativePerronWindow

private theorem kernel_scale {a x h : ℝ} (ha : 0 < a) (hx : 0 < x) (hh : 0 < h)
    {s : ℂ} (hs : 0 < s.re) :
    GoldbachSmoothing.kernel (a * x) (a * h) s =
      (a : ℂ) ^ s * GoldbachSmoothing.kernel x h s := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hsC : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp only [add_re, one_re, zero_re] at h
    linarith
  unfold GoldbachSmoothing.kernel
  rw [← mul_add]
  simp only [ofReal_mul]
  rw [mul_cpow_ofReal_nonneg ha.le (by positivity),
    mul_cpow_ofReal_nonneg ha.le hx.le, cpow_add _ _ haC, cpow_one]
  field_simp [haC, hhC, hsC, hs1]

/-- Use the same relative smoothing width at both endpoints. -/
def relativeKernel (τ x : ℝ) (s : ℂ) : ℂ := GoldbachSmoothing.kernel x (x * τ) s

theorem relativeKernel_eq {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) {s : ℂ}
    (hs : 0 < s.re) :
    relativeKernel τ x s = (x : ℂ) ^ s * GoldbachSmoothing.kernel 1 τ s := by
  simpa [relativeKernel] using (kernel_scale hx zero_lt_one hτ hs)

theorem relativeKernel_difference {x τ ell : ℝ} (hx : 0 < x) (hτ : 0 < τ)
    {s : ℂ} (hs : 0 < s.re) :
    relativeKernel τ (x * Real.exp ell) s - relativeKernel τ x s =
      (x : ℂ) ^ s * (s * GoldbachSmoothing.kernel 1 τ s) *
        ((Complex.exp (s * (ell : ℂ)) - 1) / s) := by
  have he := Real.exp_pos ell
  have hsC : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hepow : ((Real.exp ell : ℝ) : ℂ) ^ s = Complex.exp (s * (ell : ℂ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr he.ne'), ← ofReal_log he.le, Real.log_exp, mul_comm]
  rw [relativeKernel_eq (mul_pos hx he) hτ hs, relativeKernel_eq hx hτ hs,
    ofReal_mul, mul_cpow_ofReal_nonneg hx.le he.le, hepow]
  field_simp [hsC]

/-- The extra factor from relative averaging costs only a bounded multiplier. -/
theorem norm_relative_multiplier_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re ≤ 1) :
    ‖s * GoldbachSmoothing.kernel 1 τ s‖ ≤ 2 := by
  have hsC : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  rw [norm_mul]
  calc
    _ ≤ ‖s‖ * ((1 + τ) ^ s.re / ‖s‖) := mul_le_mul_of_nonneg_left
      (GoldbachSmoothing.norm_kernel_le zero_lt_one hτ hs) (norm_nonneg _)
    _ = (1 + τ) ^ s.re := by field_simp [norm_ne_zero_iff.mpr hsC]
    _ ≤ (1 + τ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
    _ ≤ 2 := by rw [Real.rpow_one]; linarith

open Finset MeasureTheory Set
open scoped Interval

theorem relativeKernel_analytic {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    AnalyticOnNhd ℂ (relativeKernel τ x) {s : ℂ | 0 < s.re} :=
  GoldbachSmoothing.kernel_analytic hx (mul_pos hx hτ)

theorem relativeKernel_pole_difference {x τ ell : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    relativeKernel τ (x * Real.exp ell) 1 - relativeKernel τ x 1 =
      (((1 + τ / 2) * x * (Real.exp ell - 1) : ℝ) : ℂ) := by
  unfold relativeKernel
  rw [GoldbachSmoothing.kernel_at_one (by positivity), GoldbachSmoothing.kernel_at_one (by positivity)]
  push_cast
  ring

/-- Fix the rectangle and its zeros before choosing the window kernel. -/
theorem exists_common_contour (hGRH : Goldbach.GRH) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (∀ t : ℝ, ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          A * Goldbach.logHeight q t) ∧
        ∀ T : ℝ, 1 ≤ T → ∃ lo ∈ Icc (-T-1) (-T), ∃ hi ∈ Icc T (T+1),
          ∃ Z : Finset ℂ,
            (∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ Goldbach.regularizedL χ ρ = 0 ∧ lo < ρ.im ∧ ρ.im < hi) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖Goldbach.contourLog χ ((σ : ℂ) + (lo : ℂ) * I)‖ ≤ B * Goldbach.logHeight q lo ^ 2) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖Goldbach.contourLog χ ((σ : ℂ) + (hi : ℂ) * I)‖ ≤ B * Goldbach.logHeight q hi ^ 2) ∧
            ∀ K : ℂ → ℂ, AnalyticOnNhd ℂ K {s : ℂ | 0 < s.re} →
              let J := fun z : ℂ => Goldbach.contourLog χ z * K z
              (∫ t in lo..hi, J (2 + (t : ℂ) * I)) =
                (∫ t in lo..hi, J (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) +
                2 * (Real.pi : ℂ) * (Goldbach.principalFlag χ * K 1 -
                  ∑ ρ ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) * K ρ) +
                I * ((∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (lo : ℂ) * I)) -
                  ∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (hi : ℂ) * I)) := by
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds hGRH Goldbach.uniform_dirichlet_log_control
  refine ⟨A, B, hA, hB, ?_⟩
  intro q _ χ
  obtain ⟨hLeft, hHeights⟩ := hBounds q χ
  refine ⟨hLeft, ?_⟩
  intro T hT
  obtain ⟨lo, hlo, hloZero, hloBound⟩ := hHeights (-T-1) (Or.inr (by linarith))
  obtain ⟨hi, hhi, hhiZero, hhiBound⟩ := hHeights T (Or.inl hT)
  have hlo' : lo ∈ Icc (-T-1) (-T) := by
    exact ⟨hlo.1, by linarith [hlo.2]⟩
  obtain ⟨Z, hZ, hInside, hReal⟩ :=
    Goldbach.exists_regularizedL_contourZeros χ hGRH lo hi hloZero hhiZero
  refine ⟨lo, hlo', hi, hhi, Z, ?_, hloBound, hhiBound, ?_⟩
  · intro ρ hρ
    exact ⟨Goldbach.regularizedL_zero_line χ hGRH (hReal ρ hρ).1 (hReal ρ hρ).2,
      (hReal ρ hρ).2, (hInside ρ hρ).2.1, (hInside ρ hρ).2.2⟩
  intro K hK
  have hFanalytic : AnalyticOnNhd ℂ (Goldbach.regularizedL χ)
      (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lo hi) :=
    (Goldbach.analytic_regularizedL χ).mono (subset_univ _)
  have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lo hi) := by
    apply hK.mono
    intro z hz
    exact (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz.1.1
  have hR := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    (Goldbach.regularizedL χ) K Z (Goldbach.principalFlag χ)
    (by norm_num : (9 / 20 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (show lo < 0 by linarith [hlo'.2]) (show 0 < hi by linarith [hhi.1])
    hFanalytic hKanalytic
    (fun z hz => ⟨fun hz0 => (hZ z).2 ⟨hz, hz0⟩, fun hs => ((hZ z).1 hs).2⟩)
    (fun z hz => ⟨(hInside z hz).1.1, (hInside z hz).1.2,
      (hInside z hz).2.1, (hInside z hz).2.2⟩)
    (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
    (Goldbach.regularizedL_ne_zero_at_one χ)
  simpa only [Goldbach.contourLog, ofReal_ofNat] using Goldbach.right_vertical_integral_of_rect hR

/-- At a real endpoint, smoothing of width h changes at most h + 1 integer terms. -/
theorem real_cutoff_sub_sharp (a : ℕ → ℂ) {x h M : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) (hM : 0 ≤ M)
    (hA : ∀ n : ℕ, (n : ℝ) ≤ x + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * GoldbachSmoothing.cutoff x h n) -
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n‖ ≤ (h+1)*M := by
  let A := ⌊x⌋₊
  let B := ⌊x+h⌋₊
  have hAB : A ≤ B := Nat.floor_mono (le_add_of_nonneg_right hh.le)
  have hxA : (A : ℝ) ≤ x := Nat.floor_le hx
  have hxA' : x < (A : ℝ)+1 := Nat.lt_floor_add_one _
  have hxB : (B : ℝ) ≤ x+h := Nat.floor_le (add_nonneg hx hh.le)
  have hxB' : x+h < (B : ℝ)+1 := Nat.lt_floor_add_one _
  have hfinite : (∑' n, a n*GoldbachSmoothing.cutoff x h n) =
      ∑ n ∈ Finset.range (B+1), a n*GoldbachSmoothing.cutoff x h n := by
    apply tsum_eq_sum
    intro n hn
    have hBn : (B:ℝ)+1 ≤ (n:ℝ) := by
      have hN : B+1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
      exact_mod_cast hN
    rw [GoldbachSmoothing.cutoff_eq_zero hh.le (hxB'.le.trans hBn), mul_zero]
  have hfixed : (∑ n ∈ Finset.range (A+1), a n*GoldbachSmoothing.cutoff x h n) =
      ∑ n ∈ Finset.range (A+1), a n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hna : n ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnAR : (n:ℝ) ≤ (A:ℝ) := by exact_mod_cast hna
    rw [GoldbachSmoothing.cutoff_eq_one hh (hnAR.trans hxA), mul_one]
  have hsize : ((Finset.Ico (A+1) (B+1)).card : ℝ) ≤ h+1 := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hAB]
    linarith
  change ‖(∑' n, a n * GoldbachSmoothing.cutoff x h n) - ∑ n ∈ Finset.range (A+1), a n‖ ≤ _
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hAB 1),
    hfixed, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (A+1) (B+1), ‖a n*GoldbachSmoothing.cutoff x h n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (A+1) (B+1), M := by
      apply Finset.sum_le_sum
      intro n hn
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnR : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left
          (GoldbachSmoothing.norm_cutoff_le_one x hh n) (norm_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using hA n (hnR.trans hxB)
    _ = ((Finset.Ico (A+1) (B+1)).card : ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize hM

end RelativePerronWindow

end
end RelativePerronWindowSection

section ShortWindowVerticalMeanSection

open MeasureTheory Set FourierTransform
open scoped SchwartzMap FourierTransform ContDiff Interval

noncomputable section

namespace ShortWindowVerticalMean

-- The ordinary-integral Plancherel proof below comes from
-- Conjectures.Goldbach.ShortProgressionsMeanTheta, namespace ShortAP.

private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

/-- Identify the ordinary Fourier integral with the L² transform by testing
against compactly supported smooth functions. Box functions need not be smooth. -/
private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

private theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h

/-- The vertical-line Fourier integral with angular frequency. -/
def verticalPhase (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) * f t

theorem verticalPhase_eq_fourier (f : ℝ → ℂ) (u : ℝ) :
    verticalPhase f u = (𝓕 f) (u / (-(2 * Real.pi))) := by
  unfold verticalPhase
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hphase : -2 * Real.pi * t * (u / (-(2 * Real.pi))) = t * u := by
    field_simp [hπ, Real.pi_ne_zero]
  simp only [hphase, smul_eq_mul]

theorem line_plancherel {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun u => ‖verticalPhase f u‖ ^ 2) ∧
      (∫ u : ℝ, ‖verticalPhase f u‖ ^ 2) = (2 * Real.pi) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  let g : ℝ → ℝ := fun y => ‖(𝓕 f) y‖ ^ 2
  obtain ⟨hg, hgI⟩ := box_plancherel hf hf₂
  have hπ : 0 < 2 * Real.pi := by positivity
  have hPhaseEq : (fun u : ℝ => ‖verticalPhase f u‖ ^ 2) =
      fun u => g (u / (-(2 * Real.pi))) := by
    funext u
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (verticalPhase_eq_fourier f u)
  rw [hPhaseEq]
  refine ⟨(integrable_comp_div_iff g (neg_ne_zero.mpr hπ.ne')).2 hg, ?_⟩
  calc
    _ = |-(2 * Real.pi)| • (∫ y : ℝ, g y) := Measure.integral_comp_div g _
    _ = (2 * Real.pi) * ∫ y : ℝ, g y := by rw [abs_neg, abs_of_pos hπ, smul_eq_mul]
    _ = _ := congrArg (fun z : ℝ => (2 * Real.pi) * z) hgI

/-- A bound for the vertical side of a Mellin contour on a physical dyadic range. -/
theorem physical_vertical_mean {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {X σ : ℝ} (hX : 0 < X) (hσ : 0 ≤ σ) :
    (∫ x in X..3*X, x ^ (2*σ) * ‖verticalPhase f (Real.log x)‖ ^ 2) ≤
      (3*X) ^ (2*σ+1) * (2 * Real.pi) * (∫ t : ℝ, ‖f t‖ ^ 2) := by
  let g (v : ℝ) := ‖verticalPhase f v‖ ^ 2
  let w (x : ℝ) := x⁻¹ * g (Real.log x)
  let A := (3*X) ^ (2*σ+1)
  have hX3 : X ≤ 3*X := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hgInt, hgMean⟩ := line_plancherel hf hf₂
  have hwInt : IntegrableOn w (Ioi (0 : ℝ)) := by
    simpa only [w, smul_eq_mul] using (integrableOn_comp_log_Ioi_zero g).2 hgInt
  have hSub : Ioc X (3*X) ⊆ Ioi (0 : ℝ) := fun x hx => hX.trans hx.1
  have hWin : IntervalIntegrable w volume X (3*X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX3).2 (hwInt.mono_set hSub)
  have hOrd := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hContPhase : Continuous (verticalPhase f) := by
    rw [show verticalPhase f = (fun u : ℝ => (𝓕 f) (u / (-(2 * Real.pi)))) from
      funext (verticalPhase_eq_fourier f)]
    exact hOrd.comp (by fun_prop)
  have hG : Continuous g := hContPhase.norm.pow 2
  have hLog : ContinuousOn Real.log (Icc X (3*X)) := by
    intro x hx
    exact (Real.continuousAt_log (hX.trans_le hx.1).ne').continuousWithinAt
  have hPow : ContinuousOn (fun x : ℝ => x ^ (2*σ)) (Icc X (3*X)) :=
    continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)
  have hWhole := hPow.mul (hG.comp_continuousOn hLog)
  have hDom (x : ℝ) (hx : x ∈ Icc X (3*X)) :
      x ^ (2*σ) * g (Real.log x) ≤ A * w x := by
    have hx0 : 0 < x := hX.trans_le hx.1
    have he : x ^ (2*σ+1) * x⁻¹ = x ^ (2*σ) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
      field_simp [hx0.ne']
    have hb : x ^ (2*σ+1) ≤ A :=
      Real.rpow_le_rpow hx0.le hx.2 (by positivity)
    have hw : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr hx0.le) (sq_nonneg _)
    simpa only [w, ← mul_assoc, he] using mul_le_mul_of_nonneg_right hb hw
  have hWholeMean : (∫ x in X..3*X, w x) ≤ ∫ x in Ioi (0 : ℝ), w x := by
    rw [intervalIntegral.integral_of_le hX3]
    exact setIntegral_mono_set hwInt
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg (inv_nonneg.mpr hx.le) (sq_nonneg _)) hSub.eventuallySubset
  have hWholeLog : (∫ x in Ioi (0 : ℝ), w x) = ∫ v : ℝ, g v := by
    simpa only [w, smul_eq_mul] using integral_comp_log_Ioi_zero g
  calc
    _ ≤ ∫ x in X..3*X, A * w x :=
      intervalIntegral.integral_mono_on hX3
        (hWhole.intervalIntegrable_of_Icc hX3) (hWin.const_mul A) hDom
    _ = A * ∫ x in X..3*X, w x := by rw [intervalIntegral.integral_const_mul]
    _ ≤ A * (∫ x in Ioi (0 : ℝ), w x) := mul_le_mul_of_nonneg_left hWholeMean hA
    _ = _ := by rw [hWholeLog]; change A * (∫ v : ℝ, ‖verticalPhase f v‖ ^ 2) = _; rw [hgMean]; ring

end ShortWindowVerticalMean

end
end ShortWindowVerticalMeanSection

section ShortWindowLogBoundSection

open MeasureTheory

noncomputable section

namespace ShortWindowLogBound

def envelope (v : ℝ) : ℝ := (1 + |v|) ^ (-(3 / 2) : ℝ)

def coefficient (q ell t : ℝ) : ℝ :=
  min ell (1 + |t|)⁻¹ * Real.log (2*q*(2+|t|))

private theorem envelope_integrable : Integrable envelope := by
  unfold envelope
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (r := (3/2 : ℝ)) (μ := volume)
      (by norm_num [Module.finrank_self]))

private theorem weight_le {ell t : ℝ} (he : 0 < ell) :
    min ell (1 + |t|)⁻¹ ≤ 2*ell / (1 + ell*|t|) := by
  have hpos : 0 < 1 + ell*|t| := by positivity
  by_cases h : ell*|t| ≤ 1
  · exact (min_le_left ell _).trans ((le_div_iff₀ hpos).2 (by
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr h)]))
  · refine (min_le_right ell _).trans ?_
    rw [← one_div (1+|t|)]
    exact (div_le_div_iff₀ (by positivity) hpos).2 (by
      nlinarith [lt_of_not_ge h, abs_nonneg t])

private theorem log_nonneg {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    0 ≤ Real.log (2*q*(2+|t|)) := by
  apply Real.log_nonneg
  calc
    (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (by linarith [abs_nonneg t]) (by norm_num) (by linarith)

private theorem log_scale_lower {q ell : ℝ} (hq : 1 ≤ q) (he : 0 < ell)
    (he1 : ell ≤ 1) : 1 ≤ Real.log (4*q/ell) := by
  have h₄ : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    norm_num at h
    linarith
  apply h₄.trans
  apply Real.log_le_log (by norm_num)
  exact (le_div_iff₀ he).2 (by linarith)

private theorem coefficient_sq_le {q ell : ℝ} (hq : 1 ≤ q)
    (he : 0 < ell) (he1 : ell ≤ 1) (t : ℝ) :
    coefficient q ell t ^ 2 ≤
      (100 * ell ^ 2 * Real.log (4*q/ell) ^ 2) * envelope (ell*t) := by
  let y := 1 + ell * |t|
  let L := Real.log (4*q/ell)
  have hL : 1 ≤ L := log_scale_lower hq he he1
  have hL0 : 0 ≤ L := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hy : 1 ≤ y := by
    dsimp [y]
    linarith [mul_nonneg he.le (abs_nonneg t)]
  have hy0 : 0 < y := by linarith
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  have harg : 2*q*(2+|t|) ≤ (4*q/ell)*y := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ he).2
    have he₀ : ell*(2+|t|) ≤ 2*y := by
      dsimp [y]
      nlinarith [mul_nonneg he.le (abs_nonneg t)]
    nlinarith [mul_le_mul_of_nonneg_left he₀ (show 0 ≤ 2*q by positivity)]
  have hlog : Real.log (2*q*(2+|t|)) ≤ L + Real.log y := by
    have h := Real.log_le_log (by positivity : 0 < 2*q*(2+|t|)) harg
    rw [Real.log_mul (by positivity) hy0.ne'] at h
    exact h
  have hrpow : 1 ≤ y ^ (1/4 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hlt : Real.log y ≤ 4 * y ^ (1/4 : ℝ) := by
    have hv := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1/4 by norm_num)
    norm_num [div_eq_mul_inv] at hv
    linarith
  have hlogB : Real.log (2*q*(2+|t|)) ≤ 5*L*y ^ (1/4 : ℝ) := by
    calc
      _ ≤ L + Real.log y := hlog
      _ ≤ L * (1 + Real.log y) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) hlogy]
      _ ≤ L * (5*y ^ (1/4 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hL0
      _ = _ := by ring
  have hw : min ell ((1+|t|)⁻¹) ≤ 2*ell/y := weight_le he
  have hMul : coefficient q ell t ≤ (2*ell/y) * (5*L*y ^ (1/4 : ℝ)) := by
    unfold coefficient
    exact mul_le_mul hw hlogB (log_nonneg hq t) (by positivity)
  have hCoeff : 0 ≤ coefficient q ell t := by
    unfold coefficient
    exact mul_nonneg (le_min he.le (by positivity)) (log_nonneg hq t)
  have hbase : ((2*ell/y) * (5*L*y ^ (1/4 : ℝ))) =
      (10 * ell * L) * y ^ (-(3/4) : ℝ) := by
    rw [show (-(3/4) : ℝ) = 1/4 - 1 by norm_num, Real.rpow_sub hy0, Real.rpow_one]
    ring
  have hpow : (y ^ (-(3/4) : ℝ)) ^ (2 : ℕ) = y ^ (-(3/2) : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0.le]
    norm_num
  have hsq : coefficient q ell t ^ 2 ≤ ((2*ell/y) * (5*L*y ^ (1/4 : ℝ))) ^ 2 := by
    gcongr
  calc
    _ ≤ _ := hsq
    _ = _ := by
      rw [hbase, mul_pow, hpow]
      simp only [envelope, abs_mul, abs_of_pos he]
      change (10*ell*L)^2 * y^(-(3/2):ℝ) = (100*ell^2*L^2) * y^(-(3/2):ℝ)
      ring

theorem coefficient_square_integrable {q ell : ℝ} (hq : 1 ≤ q)
    (he : 0 < ell) (he1 : ell ≤ 1) : Integrable (fun t : ℝ => coefficient q ell t ^ 2) := by
  have hEnv : Integrable (fun t => envelope (ell * t)) :=
    (integrable_comp_mul_left_iff envelope he.ne').2 envelope_integrable
  refine (hEnv.const_mul (100 * ell ^ 2 * Real.log (4*q/ell) ^ 2)).mono' ?_ ?_
  · unfold coefficient
    fun_prop
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact coefficient_sq_le hq he he1 t

/-- The uniform integral estimate for a window coefficient times the log derivative bound. -/
theorem coefficient_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ell : ℝ), 1 ≤ q → 0 < ell → ell ≤ 1 →
      (∫ t : ℝ, coefficient q ell t ^ 2) ≤ C * ell * Real.log (4*q/ell) ^ 2 := by
  let I₀ := ∫ v : ℝ, envelope v
  have hI₀ : 0 ≤ I₀ := integral_nonneg (by intro v; unfold envelope; positivity)
  refine ⟨100*I₀+1, by linarith, ?_⟩
  intro q ell hq he he1
  let K := 100 * ell ^ 2 * Real.log (4*q/ell) ^ 2
  have hEnv : Integrable (fun t => envelope (ell * t)) :=
    (integrable_comp_mul_left_iff envelope he.ne').2 envelope_integrable
  have hB := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => sq_nonneg (coefficient q ell t))
    (hEnv.const_mul K)
    (Filter.Eventually.of_forall (coefficient_sq_le hq he he1))
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, abs_of_pos he] at hB
  change (∫ t : ℝ, coefficient q ell t ^ 2) ≤ _ 
  refine hB.trans ?_
  change K * (ell⁻¹ * I₀) ≤ (100*I₀+1)*ell*Real.log (4*q/ell) ^ 2
  dsimp only [K]
  have heq : (100 * ell ^ 2 * Real.log (4*q/ell) ^ 2) * (ell⁻¹ * I₀) =
      (100*I₀)*ell*Real.log (4*q/ell) ^ 2 := by
    field_simp [he.ne']
  rw [heq]
  gcongr
  linarith

end ShortWindowLogBound

end
end ShortWindowLogBoundSection

section ShortWindowZeroKernelSection

open Finset

noncomputable section

namespace ShortWindowZeroKernel

def kernel (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

private theorem tail_term (k : ℕ) :
    kernel ((k : ℝ) + 1) ≤
      2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have hb : 0 < (k : ℝ) + 2 := by positivity
  have hc : 0 < 1 + ((k : ℝ) + 1) ^ 2 := by positivity
  have he : 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp
    ring
  unfold kernel
  rw [he]
  exact (div_le_div_iff₀ hc (mul_pos ha hb)).2 (by
    nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k])

private theorem telescope (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

private theorem kernel_sum_range (N : ℕ) :
    (∑ k ∈ Finset.range N, kernel k) ≤ 3 := by
  cases N with
  | zero => norm_num
  | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_succ]
      have ht : (∑ k ∈ Finset.range n, kernel ((k : ℝ) + 1)) ≤
          2 * (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => tail_term k
      rw [telescope] at ht
      norm_num [kernel] at ht ⊢
      have h : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      linarith

private def bin (x : ℝ) := ⌊|x|⌋₊

private theorem kernel_le_bin (x : ℝ) : kernel x ≤ kernel (bin x) := by
  have ha : (bin x : ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
  have hb : (0 : ℝ) ≤ bin x := Nat.cast_nonneg _
  unfold kernel
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (abs_nonneg x) hb)]

theorem row_sum_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (x B : ℝ) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, (((Z.filter fun i => |γ i - t| ≤ 1).card : ℕ) : ℝ) ≤ B) :
    (∑ i ∈ Z, kernel (γ i - x)) ≤ 6 * B := by
  classical
  let P : ι → ℕ := fun i => bin (γ i - x)
  have hBin : ∀ k : ℕ, ((Z.filter fun i => P i = k).card : ℝ) ≤ 2 * B := by
    intro k
    let A := Z.filter fun i => |γ i - (x + (k : ℝ))| ≤ 1
    let C := Z.filter fun i => |γ i - (x - (k : ℝ))| ≤ 1
    have hsub : Z.filter (fun i => P i = k) ⊆ A ∪ C := by
      classical
      intro i hi
      obtain ⟨hiZ, hk⟩ := Finset.mem_filter.mp hi
      have hk' : ⌊|γ i - x|⌋₊ = k := hk
      have hlo := Nat.floor_le (abs_nonneg (γ i - x))
      have hhi := Nat.lt_floor_add_one (γ i - x |> abs)
      rw [hk'] at hlo hhi
      rw [Finset.mem_union]
      by_cases hpos : 0 ≤ γ i - x
      · left
        refine Finset.mem_filter.mpr ⟨hiZ, abs_le.mpr ?_⟩
        rw [abs_of_nonneg hpos] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · right
        refine Finset.mem_filter.mpr ⟨hiZ, abs_le.mpr ?_⟩
        rw [abs_of_neg (lt_of_not_ge hpos)] at hlo hhi
        exact ⟨by linarith, by linarith⟩
    have h1 : ((Z.filter fun i => P i = k).card : ℝ) ≤ ((A ∪ C).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : ((A ∪ C).card : ℝ) ≤ (A.card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast Finset.card_union_le A C
    linarith [hCount (x + (k : ℝ)), hCount (x - (k : ℝ))]
  let M := (Z.image P).sup id + 1
  have hsub : Z.image P ⊆ Finset.range M := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hSum : (∑ k ∈ Z.image P, kernel k) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by
      unfold kernel
      positivity)).trans (kernel_sum_range M)
  calc
    _ ≤ ∑ i ∈ Z, kernel (P i) := Finset.sum_le_sum fun i _ => kernel_le_bin (γ i - x)
    _ = ∑ k ∈ Z.image P, ((Z.filter fun i => P i = k).card : ℝ) * kernel k := by
      rw [← Finset.sum_fiberwise_of_maps_to' (fun i hi => Finset.mem_image_of_mem P hi)
        (fun k => kernel k)]
      simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Z.image P, (2 * B) * kernel k := by
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hBin k) (by
        unfold kernel
        positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hSum (show 0 ≤ 2 * B by positivity)]

/-- Bound the square-decay pair sum using a zero count on unit neighborhoods. -/
theorem pair_sum_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i - t| ≤ 1).card : ℝ) ≤ B) :
    (∑ i ∈ Z, ∑ j ∈ Z, ‖c i‖ * ‖c j‖ * kernel (γ j - γ i)) ≤
      (6 * B) * (∑ i ∈ Z, ‖c i‖ ^ 2) := by
  have hsym : ∀ i j, kernel (γ j - γ i) = kernel (γ i - γ j) := by
    intro i j
    unfold kernel
    ring_nf
  refine (OAI.Problem337.VaughanBilinear.symmetric_weighted_sum_le Z (fun i => ‖c i‖)
    (fun i j => kernel (γ j - γ i)) (fun i _ j _ => by unfold kernel; positivity)
    (fun i _ j _ => hsym i j)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (6 * B)]
  exact mul_le_mul_of_nonneg_left (row_sum_le Z γ (γ i) B hB hCount) (sq_nonneg _)

open MeasureTheory
open scoped Interval

/-- The difference of the two endpoint factors of a zero at logarithmic width `ell`. -/
def windowCoefficient (ell : ℝ) (ρ : ℂ) : ℂ :=
  (Complex.exp (ρ * (ell : ℂ)) - 1) / ρ

theorem windowCoefficient_bound {ell : ℝ} (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1)
    {ρ : ℂ} (hline : ρ.re = 1 / 2) :
    ‖windowCoefficient ell ρ‖ ≤ Real.exp (1 / 2) * ell ∧
      ‖windowCoefficient ell ρ‖ ≤ 3 * (Real.exp (1 / 2) + 1) / (1 + |ρ.im|) := by
  have hρ : ρ ≠ 0 := by
    intro h
    rw [h] at hline
    norm_num at hline
  have exp_bound (t : ℝ) (ht : t ≤ 1) :
      ‖Complex.exp (ρ * (t : ℂ))‖ ≤ Real.exp (1 / 2) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, hline]
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · have hint : (∫ t in (0 : ℝ)..ell, Complex.exp (ρ * (t : ℂ))) =
        windowCoefficient ell ρ := by
      rw [integral_exp_mul_complex hρ]
      simp [windowCoefficient]
    rw [← hint]
    simpa [abs_of_nonneg hell0] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := ell) (C := Real.exp (1 / 2))
        (f := fun t => Complex.exp (ρ * (t : ℂ))) (fun t ht => by
          rw [Set.uIoc_of_le hell0] at ht
          exact exp_bound t (ht.2.trans hell1)))
  · have hRe : (1 / 2 : ℝ) ≤ ‖ρ‖ := by simpa [hline] using Complex.re_le_norm ρ
    have hIm := Complex.abs_im_le_norm ρ
    have hscale : 1 + |ρ.im| ≤ 3 * ‖ρ‖ := by linarith
    unfold windowCoefficient
    rw [norm_div]
    calc
      _ ≤ (Real.exp (1 / 2) + 1) / ‖ρ‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by simpa using exp_bound ell hell1)
      _ ≤ 3 * (Real.exp (1 / 2) + 1) / (1 + |ρ.im|) := by
        apply (div_le_div_iff₀ (norm_pos_iff.mpr hρ) (by positivity)).2
        calc
          _ ≤ (Real.exp (1 / 2) + 1) * (3 * ‖ρ‖) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring

end ShortWindowZeroKernel

end
end ShortWindowZeroKernelSection

section ShortWindowSpectralMeanSection

open Finset MeasureTheory Complex
open scoped Interval ComplexConjugate

noncomputable section

namespace ShortWindowSpectralMean

private def oscillation (a t : ℝ) : ℂ :=
  Complex.exp (I * (a : ℂ) * (t : ℂ))

private theorem conj_oscillation (a t : ℝ) :
    conj (oscillation a t) = oscillation (-a) t := by
  unfold oscillation
  rw [← exp_conj]
  simp [map_mul, neg_mul, mul_neg]

private theorem oscillation_mul (a b t : ℝ) :
    oscillation a t * oscillation b t = oscillation (a + b) t := by
  unfold oscillation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def spectralSum {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ Z, c i * oscillation (γ i) t

private def gaussianTerm (a t : ℝ) : ℂ :=
  oscillation a t * Complex.exp (-((t : ℂ) ^ 2))

def gaussianMass : ℝ := ‖((Real.pi : ℂ) ^ (1 / 2 : ℂ))‖

private theorem gaussianTerm_integrable (a : ℝ) : Integrable (gaussianTerm a) := by
  convert integrable_cexp_quadratic (b := 1) (by norm_num) (I * (a : ℂ)) 0 using 1
  funext t
  simp [gaussianTerm, oscillation, ← Complex.exp_add, add_comm]

private theorem gaussianTerm_integral_norm (a : ℝ) :
    ‖∫ t : ℝ, gaussianTerm a t‖ = gaussianMass * Real.exp (-(a ^ 2) / 4) := by
  have h : (∫ t : ℝ, gaussianTerm a t) =
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((a : ℂ) ^ 2) / 4) := by
    simpa [gaussianTerm, oscillation] using
      (fourierIntegral_gaussian (b := 1) (by norm_num) (a : ℂ))
  have hexp : -((a : ℂ) ^ 2) / (4 : ℂ) = ((-(a ^ 2) / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, hexp, norm_mul, Complex.norm_exp, Complex.ofReal_re]
  rfl

private theorem gaussian_le_kernel (a : ℝ) :
    Real.exp (-(a ^ 2) / 4) ≤ 4 * ShortWindowZeroKernel.kernel (-a) := by
  have h : 1 + a ^ 2 ≤ 4 * Real.exp (a ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (a ^ 2 / 4)]
  rw [show -(a ^ 2) / 4 = -(a ^ 2 / 4) by ring, Real.exp_neg]
  unfold ShortWindowZeroKernel.kernel
  rw [neg_sq, mul_one_div]
  rw [← one_div (Real.exp (a ^ 2 / 4))]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2 (by simpa using h)

private def pairTerm {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ) (i j : ι) (t : ℝ) : ℂ :=
  (c i * conj (c j)) * gaussianTerm (γ i - γ j) t

private def energy {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2)) * ‖spectralSum Z γ c t‖ ^ 2

private theorem energy_expansion {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (t : ℝ) :
    (energy Z γ c t : ℂ) = ∑ i ∈ Z, ∑ j ∈ Z, pairTerm γ c i j t := by
  have hSquare :
      spectralSum Z γ c t * conj (spectralSum Z γ c t) =
        ∑ i ∈ Z, ∑ j ∈ Z, (c i * conj (c j)) * oscillation (γ i - γ j) t := by
    rw [spectralSum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, conj_oscillation, sub_eq_add_neg, ← oscillation_mul]
    ring
  have hGauss : ((Real.exp (-(t ^ 2))) : ℂ) = Complex.exp (-((t : ℂ) ^ 2)) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  unfold energy
  rw [Complex.ofReal_mul, hGauss, Complex.ofReal_pow, ← Complex.mul_conj', hSquare]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  unfold pairTerm gaussianTerm
  ring

private theorem pairTerm_integrable {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ) (i j : ι) :
    Integrable (pairTerm γ c i j) :=
  (gaussianTerm_integrable (γ i - γ j)).const_mul _

private theorem energy_integrable {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) :
    Integrable (energy Z γ c) := by
  have h : Integrable (fun t : ℝ => ∑ i ∈ Z, ∑ j ∈ Z, pairTerm γ c i j t) :=
    integrable_finsetSum Z fun i hi =>
      integrable_finsetSum Z fun j hj => pairTerm_integrable γ c i j
  have h' : Integrable (fun t : ℝ => (energy Z γ c t : ℂ)) := by
    simpa only [energy_expansion] using h
  have hr := Complex.reCLM.integrable_comp h'
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hr

private theorem energy_integral_bound {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i - t| ≤ 1).card : ℝ) ≤ B) :
    (∫ t : ℝ, energy Z γ c t) ≤
      (24 * gaussianMass * B) * (∑ i ∈ Z, ‖c i‖ ^ 2) := by
  have hInt : (∫ t : ℝ, (energy Z γ c t : ℂ)) =
      ∑ i ∈ Z, ∑ j ∈ Z, (c i * conj (c j)) * ∫ t : ℝ, gaussianTerm (γ i - γ j) t := by
    simp_rw [energy_expansion]
    rw [integral_finsetSum Z (fun i hi => integrable_finsetSum Z
      (fun j hj => pairTerm_integrable γ c i j))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum Z (fun j hj => pairTerm_integrable γ c i j)]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_const_mul _ _
  have hreal : (∫ t : ℝ, energy Z γ c t) = ‖∫ t : ℝ, (energy Z γ c t : ℂ)‖ := by
    have hcast : (∫ t : ℝ, (energy Z γ c t : ℂ)) =
        Complex.ofReal (∫ t : ℝ, energy Z γ c t) := integral_complex_ofReal
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact integral_nonneg (fun t => by unfold energy; positivity)
  rw [hreal, hInt]
  calc
    _ ≤ ∑ i ∈ Z, ∑ j ∈ Z, ‖(c i * conj (c j)) * ∫ t : ℝ, gaussianTerm (γ i - γ j) t‖ := by
      apply le_trans (norm_sum_le _ _)
      apply Finset.sum_le_sum
      intro i hi
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ Z, ∑ j ∈ Z, (4 * gaussianMass) *
        (‖c i‖ * ‖c j‖ * ShortWindowZeroKernel.kernel (γ j - γ i)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_mul, Complex.norm_conj, gaussianTerm_integral_norm]
      have h := gaussian_le_kernel (γ i - γ j)
      rw [neg_sub] at h
      calc
        _ ≤ ‖c i‖ * ‖c j‖ * (gaussianMass * (4 * ShortWindowZeroKernel.kernel (γ j - γ i))) := by
          gcongr
          exact norm_nonneg _
        _ = _ := by ring
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left
        (ShortWindowZeroKernel.pair_sum_le Z γ c B hB hCount)
        (show 0 ≤ 4 * gaussianMass by unfold gaussianMass; positivity)
      exact h.trans (by
        ring_nf
        exact le_rfl)

theorem interval_mean_square_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ)
    (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i - t| ≤ 1).card : ℝ) ≤ B) :
    (∫ t in (0 : ℝ)..L, ‖spectralSum Z γ c t‖ ^ 2) ≤
      (Real.exp 1 * (24 * gaussianMass * B)) * (∑ i ∈ Z, ‖c i‖ ^ 2) := by
  have hEnergy := energy_integrable Z γ c
  have hSpec : Continuous (fun t => ‖spectralSum Z γ c t‖ ^ 2) := by
    unfold spectralSum oscillation
    fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..L, Real.exp 1 * energy Z γ c t := by
      apply intervalIntegral.integral_mono_on hL (hSpec.intervalIntegrable 0 L)
        (hEnergy.const_mul (Real.exp 1)).intervalIntegrable
      intro t ht
      have hp : Real.exp 0 ≤ Real.exp (1 - t ^ 2) := by
        apply Real.exp_le_exp.mpr
        simpa using (show 0 ≤ 1 - t ^ 2 from by
          have ht1 := ht.2.trans hL1
          nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht1)])
      unfold energy
      rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (sq_nonneg _) (by simpa [sub_eq_add_neg] using hp)
    _ ≤ ∫ t : ℝ, Real.exp 1 * energy Z γ c t := by
      rw [intervalIntegral.integral_of_le hL]
      exact setIntegral_le_integral (hEnergy.const_mul _) (Filter.Eventually.of_forall fun t => by
        unfold energy
        positivity)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (energy_integral_bound Z γ c B hB hCount)
        (Real.exp_pos _).le

end ShortWindowSpectralMean

end
end ShortWindowSpectralMeanSection

section ShortWindowCriticalMeanSection

open Finset MeasureTheory
open scoped Interval

noncomputable section

namespace ShortWindowCriticalMean

open ShortWindowZeroKernel

private theorem scaled_count_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) {B ell : ℝ}
    (he : 0 < ell) (he1 : ell ≤ 1) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i-t| ≤ 1).card : ℝ) ≤ B) (x : ℝ) :
    ((Z.filter fun i => |ell*γ i-x| ≤ 1).card : ℝ) ≤ 3*B/ell := by
  classical
  let a := (x-1)/ell
  let N := ⌊2/ell⌋₊
  let bins (j : ℕ) := Z.filter fun i => |γ i-(a+j)| ≤ 1
  have hSub : Z.filter (fun i => |ell*γ i-x| ≤ 1) ⊆ (Finset.range (N+1)).biUnion bins := by
    intro i hi
    obtain ⟨hiZ, hdist⟩ := Finset.mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
    have heq : ell*a = x-1 := by dsimp [a]; field_simp [he.ne']
    have hlow : 0 ≤ γ i - a := by
      apply nonneg_of_mul_nonneg_left _ he
      rw [mul_comm, mul_sub, heq]
      linarith
    have hup : γ i - a ≤ 2/ell := by
      apply (le_div_iff₀ he).2
      rw [mul_comm, mul_sub, heq]
      linarith
    let j := ⌊γ i - a⌋₊
    have hj : j ≤ N := Nat.floor_mono hup
    have hj₀ := Nat.floor_le hlow
    have hj₁ := Nat.lt_floor_add_one (γ i-a)
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    have hdist' : |γ i - (a + (j:ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by dsimp [j]; linarith [hj₀])]
      dsimp [j]
      linarith
    exact Finset.mem_filter.mpr ⟨hiZ, hdist'⟩
  have hCount' : ((Z.filter fun i => |ell*γ i-x| ≤ 1).card : ℝ) ≤
      ∑ j ∈ Finset.range (N+1), ((bins j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hN : (N : ℝ) ≤ 2/ell := Nat.floor_le (by positivity)
  have hN' : (N : ℝ) + 1 ≤ 3/ell := by
    calc
      _ ≤ 2/ell+1 := by linarith
      _ ≤ _ := by
        have hEq : 2/ell+1 = (2+ell)/ell := by field_simp [he.ne']
        rw [hEq]
        exact div_le_div_of_nonneg_right (by linarith) he.le
  calc
    _ ≤ _ := hCount'
    _ ≤ ∑ j ∈ Finset.range (N+1), B := Finset.sum_le_sum fun j _ => hCount (a+j)
    _ = ((N : ℝ) + 1) * B := by simp [nsmul_eq_mul]
    _ ≤ (3/ell)*B := mul_le_mul_of_nonneg_right hN' hB
    _ = _ := by ring

private theorem square_weight_le {ell : ℝ} (he : 0 < ell) (t : ℝ) :
    min ell (1+|t|)⁻¹ ^ 2 ≤ (2 * ell^2) * kernel (ell*t) := by
  have hlt : 0 ≤ ell * |t| := by positivity
  have hN : (ell*t)^2 = (ell*|t|)^2 := by rw [mul_pow, mul_pow, sq_abs]
  have hmin : 0 ≤ min ell (1+|t|)⁻¹ := le_min he.le (by positivity)
  have hd : 0 < 1+(ell*|t|)^2 := by positivity
  unfold kernel
  rw [hN, mul_one_div]
  by_cases h : ell*|t| ≤ 1
  · have hs : (ell*|t|)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ hlt (by norm_num : (0:ℝ) ≤ 1)).2 h
    refine (show (min ell (1+|t|)⁻¹)^2 ≤ ell^2 by
      exact (sq_le_sq₀ hmin he.le).2 (min_le_left _ _)).trans ?_
    apply (le_div_iff₀ hd).2
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ell)]
  · have hs : 1 ≤ (ell*|t|)^2 := by
      simpa using (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hlt).2 (le_of_not_ge h)
    have ht : ell*|t| ≤ ell*(1+|t|) := mul_le_mul_of_nonneg_left (by linarith) he.le
    have hS : (ell*|t|)^2 ≤ (ell*(1+|t|))^2 :=
      (sq_le_sq₀ hlt (by positivity)).2 ht
    refine (show (min ell (1+|t|)⁻¹)^2 ≤ ((1+|t|)⁻¹)^2 by
      exact (sq_le_sq₀ hmin (by positivity)).2 (min_le_right _ _)).trans ?_
    rw [inv_pow, ← one_div]
    apply (div_le_div_iff₀ (by positivity) hd).2
    rw [one_mul]
    rw [mul_pow] at hS
    nlinarith

/-- Squared short-window weights have total mass proportional to the width. -/
theorem square_weights_sum_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ)
    {B ell : ℝ} (he : 0 < ell) (he1 : ell ≤ 1) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i-t| ≤ 1).card : ℝ) ≤ B) :
    (∑ i ∈ Z, (min ell (1+|γ i|)⁻¹)^2) ≤ 36*B*ell := by
  have hs := row_sum_le Z (fun i => ell*γ i) 0 (3*B/ell)
    (by positivity) (scaled_count_le Z γ he he1 hB hCount)
  simp only [sub_zero] at hs
  calc
    _ ≤ ∑ i ∈ Z, (2*ell^2)*kernel (ell*γ i) :=
      Finset.sum_le_sum fun i _ => square_weight_le he (γ i)
    _ = (2*ell^2)*∑ i ∈ Z, kernel (ell*γ i) := by rw [Finset.mul_sum]
    _ ≤ (2*ell^2)*(6*(3*B/ell)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      field_simp [he.ne']
      ring

private theorem norm_window_le {ell : ℝ} (he : 0 ≤ ell) (he1 : ell ≤ 1)
    {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    ‖windowCoefficient ell ρ‖ ≤
      (3*(Real.exp (1 / 2) + 1)) * min ell (1+|ρ.im|)⁻¹ := by
  obtain ⟨hSmall, hLarge⟩ := windowCoefficient_bound he he1 hr
  by_cases h : ell ≤ (1+|ρ.im|)⁻¹
  · rw [min_eq_left h]
    exact hSmall.trans (mul_le_mul_of_nonneg_right (by
      nlinarith [Real.exp_pos (1 / 2)]) he)
  · rw [min_eq_right (le_of_not_ge h), ← div_eq_mul_inv]
    exact hLarge

/-- The finite critical-line part has a mean square saving linear in the window width.
The factors `d` include bounded normalization and arbitrary changes of log origin. -/
theorem critical_window_mean {ι : Type*} (Z : Finset ι) (ρ : ι → ℂ) (d : ι → ℂ)
    {B ell L : ℝ} (he : 0 < ell) (he1 : ell ≤ 1) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hB : 0 ≤ B) (hLine : ∀ i ∈ Z, (ρ i).re = 1 / 2)
    (hD : ∀ i ∈ Z, ‖d i‖ ≤ 2)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |(ρ i).im-t| ≤ 1).card : ℝ) ≤ B) :
    (∫ v in (0 : ℝ)..L, ‖ShortWindowSpectralMean.spectralSum Z (fun i => (ρ i).im)
      (fun i => d i * windowCoefficient ell (ρ i)) v‖ ^ 2) ≤
      (Real.exp 1 * (24 * ShortWindowSpectralMean.gaussianMass * B)) *
        ((6*(Real.exp (1 / 2)+1))^2 * (36*B*ell)) := by
  have hW := square_weights_sum_le Z (fun i => (ρ i).im) he he1 hB hCount
  let M := 6*(Real.exp (1 / 2)+1)
  have hCoeff : (∑ i ∈ Z, ‖d i * windowCoefficient ell (ρ i)‖ ^ 2) ≤ M^2 * (36*B*ell) := by
    calc
      _ ≤ ∑ i ∈ Z, M^2 * (min ell (1 + |(ρ i).im|)⁻¹)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hNorm := norm_window_le he.le he1 (hLine i hi)
        have hMin : 0 ≤ min ell (1+|(ρ i).im|)⁻¹ := le_min he.le (by positivity)
        have hC : ‖d i * windowCoefficient ell (ρ i)‖ ≤ M * min ell (1+|(ρ i).im|)⁻¹ := by
          rw [norm_mul]
          calc
            _ ≤ 2 * ((3*(Real.exp (1 / 2)+1)) * min ell (1+|(ρ i).im|)⁻¹) :=
              mul_le_mul (hD i hi) hNorm (norm_nonneg _) (by norm_num)
            _ = _ := by dsimp [M]; ring
        simpa only [mul_pow] using
          (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ M * min ell (1+|(ρ i).im|)⁻¹ by
            exact mul_nonneg (by dsimp [M]; positivity) hMin)).2 hC
      _ = _ := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (sq_nonneg M)
  refine (ShortWindowSpectralMean.interval_mean_square_le Z (fun i => (ρ i).im)
    (fun i => d i * windowCoefficient ell (ρ i)) B L hB hL hL1 hCount).trans ?_
  exact mul_le_mul_of_nonneg_left hCoeff (by unfold ShortWindowSpectralMean.gaussianMass; positivity)

end ShortWindowCriticalMean

end
end ShortWindowCriticalMeanSection

section ShortWindowDirichletZerosSection

open Complex Finset MeasureTheory Set
open scoped Interval

noncomputable section

namespace ShortWindowDirichletZeros

/-- Distinct complex zeros are tagged with an index below their multiplicity. -/
def tagged (Z : Finset ℂ) (m : ℂ → ℕ) : Finset (Sigma (fun _ : ℂ => ℕ)) :=
  Z.sigma (fun z => Finset.range (m z))

theorem sum_tagged (Z : Finset ℂ) (m : ℂ → ℕ) (a : ℂ → ℂ) :
    (∑ i ∈ tagged Z m, a i.1) = ∑ z ∈ Z, (m z : ℂ) * a z := by
  rw [tagged, Finset.sum_sigma]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem card_tagged_filter (Z : Finset ℂ) (m : ℂ → ℕ)
    (P : ℂ → Prop) [DecidablePred P] :
    ((tagged Z m).filter fun i => P i.1).card = ∑ z ∈ Z.filter P, m z := by
  rw [Finset.card_filter, tagged, Finset.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : P z <;> simp [h]

def multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℕ :=
  analyticOrderNatAt (Goldbach.regularizedL χ) z

/-- The local density required by the finite zero-sum estimate, for an actual truncated rectangle. -/
theorem uniform_tagged_zero_count (hGRH : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ t : ℝ,
        (((tagged Z (multiplicity χ)).filter (fun i => |i.1.im-t| ≤ 1)).card : ℝ) ≤
          D * Real.log (2*(q:ℝ)*(T+4)) := by
  classical
  obtain ⟨D, hD, hCount⟩ := Goldbach.uniform_dirichlet_zero_slice hGRH
  refine ⟨D, hD, ?_⟩
  intro q _ χ T hT Z hZ t
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : 0 < (q:ℝ) := by linarith
  have htarg : 1 ≤ 2*(q:ℝ)*(T+4) := by
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  rw [card_tagged_filter Z (multiplicity χ) (fun z : ℂ => |z.im-t| ≤ 1)]
  by_cases ht : |t| ≤ T+2
  · obtain ⟨hfinite, hDcount⟩ := hCount q χ t
    let S := Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) t
    let W := hfinite.toFinset
    let m (z : ℂ) : ℝ := multiplicity χ z
    have hSubset : Z.filter (fun z => |z.im-t| ≤ 1) ⊆ W := by
      intro z hz
      obtain ⟨hzZ, hzI⟩ := Finset.mem_filter.mp hz
      obtain ⟨hRe, hzero, _⟩ := hZ z hzZ
      apply hfinite.mem_toFinset.mpr
      exact ⟨by linarith, by linarith, hzI, hzero⟩
    have hSup : Function.support (S.indicator m) ⊆ (W : Set ℂ) := by
      intro z hz
      apply hfinite.mem_toFinset.mpr
      by_contra hh
      exact hz (indicator_of_notMem hh _)
    have hEq : (∑ᶠ z : ℂ, S.indicator m z) = ∑ z ∈ W, m z := by
      rw [finsum_eq_sum_of_support_subset _ hSup]
      exact Finset.sum_congr rfl fun z hz => indicator_of_mem (hfinite.mem_toFinset.mp hz) _
    push_cast
    change (∑ z ∈ Z.filter (fun z => |z.im-t| ≤ 1), m z) ≤ _
    calc
      _ ≤ ∑ z ∈ W, m z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ => by dsimp [m]; positivity)
      _ = _ := hEq.symm
      _ ≤ D * Real.log (2*(q:ℝ)*(2+|t|)) := hDcount
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.log_le_log (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hempty : Z.filter (fun z => |z.im-t| ≤ 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro z hz hnear
      apply ht
      obtain ⟨_, _, hlim⟩ := hZ z hz
      obtain ⟨hl, hu⟩ := abs_le.mp hlim
      obtain ⟨hl', hu'⟩ := abs_le.mp hnear
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hempty, Finset.sum_empty, Nat.cast_zero]
    exact mul_nonneg hD.le (Real.log_nonneg htarg)

def zeroDifference (Z : Finset ℂ) (m : ℂ → ℕ) (τ ell x : ℝ) : ℂ :=
  ∑ z ∈ Z, (m z : ℂ) *
    (RelativePerronWindow.relativeKernel τ (x * Real.exp ell) z -
     RelativePerronWindow.relativeKernel τ x z)

private def weight (τ X : ℝ) (z : ℂ) : ℂ :=
  (z * GoldbachSmoothing.kernel 1 τ z) *
    Complex.exp (I * (z.im : ℂ) * (Real.log X : ℂ))

private theorem weight_norm_le {τ X : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {z : ℂ} (hline : z.re = 1/2) : ‖weight τ X z‖ ≤ 2 := by
  have hE : ‖Complex.exp (I * (z.im : ℂ) * (Real.log X : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  unfold weight
  rw [norm_mul, hE, mul_one]
  exact RelativePerronWindow.norm_relative_multiplier_le hτ hτ1
    (by norm_num [hline]) (by norm_num [hline])

private theorem cpow_critical {x : ℝ} (hx : 0 < x) {z : ℂ} (hline : z.re = 1/2) :
    (x : ℂ)^z = (Real.sqrt x : ℂ) * Complex.exp (I * (z.im : ℂ) * (Real.log x : ℂ)) := by
  have hZ : z = ((1/2 : ℝ) : ℂ) + (z.im : ℂ)*I := by
    simpa only [hline] using (Complex.re_add_im z).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [hZ]
  push_cast
  ring

private theorem zeroDifference_as_spectral (Z : Finset ℂ) (m : ℂ → ℕ) {τ X x ell : ℝ}
    (hτ : 0 < τ) (hX : 0 < X) (hx : 0 < x) (hline : ∀ z ∈ Z, z.re = 1/2) :
    zeroDifference Z m τ ell x = (Real.sqrt x : ℂ) *
      ShortWindowSpectralMean.spectralSum (tagged Z m) (fun i => i.1.im)
        (fun i => weight τ X i.1 * ShortWindowZeroKernel.windowCoefficient ell i.1)
        (Real.log (x/X)) := by
  unfold zeroDifference
  rw [← sum_tagged]
  change _ = (Real.sqrt x : ℂ) * ∑ i ∈ tagged Z m,
    (weight τ X i.1 * ShortWindowZeroKernel.windowCoefficient ell i.1) *
      Complex.exp (I * (i.1.im : ℂ) * (Real.log (x/X) : ℂ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiZ : i.1 ∈ Z := (Finset.mem_sigma.mp hi).1
  have hRe := hline i.1 hiZ
  have hPos : 0 < i.1.re := by rw [hRe]; norm_num
  rw [RelativePerronWindow.relativeKernel_difference hx hτ hPos, cpow_critical hx hRe]
  unfold weight ShortWindowZeroKernel.windowCoefficient
  have hshift : Complex.exp (I * (i.1.im : ℂ) * (Real.log x : ℂ)) =
      Complex.exp (I * (i.1.im : ℂ) * (Real.log X : ℂ)) *
        Complex.exp (I * (i.1.im : ℂ) * (Real.log (x/X) : ℂ)) := by
    rw [← Complex.exp_add, Real.log_div hx.ne' hX.ne']
    congr 1
    push_cast
    ring
  rw [hshift]
  ring

/-- Change a log-coordinate mean square on one dyadic window to the physical interval. -/
private theorem physicalize {F : ℝ → ℂ} (hF : Continuous F) {X : ℝ} (hX : 0 < X) :
    (∫ x in X..2*X, x*‖F (Real.log (x/X))‖^2) ≤
      (4*X^2)*∫ u in (0 : ℝ)..Real.log 2, ‖F u‖^2 := by
  let P (v : ℝ) := X * Real.exp v
  let g (x : ℝ) := x*‖F (Real.log (x/X))‖^2
  let L := Real.log 2
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hLexp : Real.exp L = 2 := Real.exp_log (by norm_num)
  have hP : Continuous P := by unfold P; fun_prop
  have hP0 (v : ℝ) : 0 < P v := mul_pos hX (Real.exp_pos _)
  have hLog : ContinuousOn (fun x => Real.log (x/X)) (Ioi (0 : ℝ)) := by
    exact Real.continuousOn_log.comp (continuous_id.div_const X).continuousOn
      (fun x hx => (div_pos (show 0 < x from hx) hX).ne')
  have hg : ContinuousOn g (Ioi (0 : ℝ)) :=
    continuous_id.continuousOn.mul (hF.norm.pow 2 |>.comp_continuousOn hLog)
  have hsubst : (∫ v in (0 : ℝ)..L, g (P v) * P v) = ∫ x in X..2*X, g x := by
    have hd (v : ℝ) : HasDerivAt P (P v) v := (Real.hasDerivAt_exp v).const_mul X
    have hgi : ContinuousOn g (P '' uIcc (0 : ℝ) L) := by
      apply hg.mono
      rintro x ⟨v, _, rfl⟩
      exact hP0 v
    have h := intervalIntegral.integral_comp_mul_deriv' (fun v _ => hd v) hP.continuousOn hgi
    simpa only [Function.comp_def, P, Real.exp_zero, mul_one, hLexp, mul_comm X 2] using h
  have hCont : Continuous (fun v => g (P v) * P v) := by
    exact (hg.comp_continuous hP hP0).mul hP
  have hdom (v : ℝ) (hv : v ∈ Icc (0 : ℝ) L) :
      g (P v) * P v ≤ (4*X^2)*‖F v‖^2 := by
    have hp : P v ≤ 2*X := by
      calc
        _ ≤ X * Real.exp L := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hX.le
        _ = _ := by rw [hLexp]; ring
    have hpS : (P v)^2 ≤ 4*X^2 := by
      calc
        _ ≤ (2*X)^2 := (sq_le_sq₀ (hP0 v).le (by positivity)).2 hp
        _ = _ := by ring
    have hlog : Real.log (P v/X) = v := by
      rw [show P v / X = Real.exp v by dsimp [P]; field_simp [hX.ne'], Real.log_exp]
    change (P v * ‖F (Real.log (P v/X))‖^2) * P v ≤ _
    rw [hlog]
    calc
      _ = (P v)^2 * ‖F v‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpS (sq_nonneg _)
  change (∫ x in X..2*X, g x) ≤ (4*X^2)*∫ u in (0 : ℝ)..L, ‖F u‖^2
  rw [← hsubst, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hL (hCont.intervalIntegrable _ _)
    (((hF.norm.pow 2).const_mul (4*X^2)).intervalIntegrable _ _) hdom

/-- The bound for the actual zero contribution on a dyadic physical window. -/
theorem physical_critical_mean (Z : Finset ℂ) (m : ℂ → ℕ)
    {B τ ell X : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (he : 0 < ell) (he1 : ell ≤ 1)
    (hX : 0 < X) (hline : ∀ z ∈ Z, z.re = 1/2)
    (hCount : ∀ t : ℝ, (((tagged Z m).filter (fun i => |i.1.im-t| ≤ 1)).card : ℝ) ≤ B) :
    (∫ x in X..2*X, ‖zeroDifference Z m τ ell x‖^2) ≤ (4*X^2) *
      ((Real.exp 1 * (24*ShortWindowSpectralMean.gaussianMass*B)) *
        ((6*(Real.exp (1/2)+1))^2*(36*B*ell))) := by
  let S := tagged Z m
  let ρ : (Sigma (fun _ : ℂ => ℕ)) → ℂ := fun i => i.1
  let d := fun i => weight τ X (ρ i)
  let F := ShortWindowSpectralMean.spectralSum S (fun i => (ρ i).im)
    (fun i => d i * ShortWindowZeroKernel.windowCoefficient ell (ρ i))
  have hF : Continuous F := by
    change Continuous (fun v : ℝ => ∑ i ∈ S, (d i * ShortWindowZeroKernel.windowCoefficient ell (ρ i)) *
      Complex.exp (I * ((ρ i).im : ℂ) * (v : ℂ)))
    fun_prop
  have hLog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hFi (i) (hi : i ∈ S) : (ρ i).re = 1/2 := hline i.1 ((Finset.mem_sigma.mp hi).1)
  have hD (i) (hi : i ∈ S) : ‖d i‖ ≤ 2 := weight_norm_le hτ hτ1 (hFi i hi)
  have hFmean := ShortWindowCriticalMean.critical_window_mean S ρ d he he1
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hLog hB hFi hD hCount
  have hEq : (∫ x in X..2*X, ‖zeroDifference Z m τ ell x‖^2) =
      (∫ x in X..2*X, x*‖F (Real.log (x/X))‖^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hEnd : X ≤ 2*X := by linarith
    have hx' : x ∈ Icc X (2*X) := by simpa only [uIcc_of_le hEnd] using hx
    have hx0 : 0 < x := hX.trans_le hx'.1
    change ‖zeroDifference Z m τ ell x‖^2 = x * ‖F (Real.log (x/X))‖^2
    rw [zeroDifference_as_spectral Z m hτ hX hx0 hline, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), mul_pow, Real.sq_sqrt hx0.le]
  rw [hEq]
  exact (physicalize hF hX).trans (mul_le_mul_of_nonneg_left hFmean (by positivity))

theorem uniform_dirichlet_finite_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ (τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..2*X, ‖zeroDifference Z (multiplicity χ) τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(T+4))^2 := by
  obtain ⟨D, hD, hCount⟩ := uniform_tagged_zero_count hGRH
  let C₀ := 4 * Real.exp 1 * (24*ShortWindowSpectralMean.gaussianMass) *
    (6*(Real.exp (1/2)+1))^2*36*D^2
  have hMass : 0 ≤ ShortWindowSpectralMean.gaussianMass := by
    unfold ShortWindowSpectralMean.gaussianMass
    positivity
  refine ⟨C₀+1, by dsimp [C₀]; positivity, ?_⟩
  intro q _ χ T hT Z hZ τ ell X hτ hτ1 he he1 hX
  let L := Real.log (2*(q:ℝ)*(T+4))
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  have hh := physical_critical_mean Z (multiplicity χ) (B := D*L)
    (mul_nonneg hD.le hL) hτ hτ1 he he1 hX (fun z hz => (hZ z hz).1) (hCount q χ T hT Z hZ)
  refine hh.trans ?_
  calc
    _ = C₀*X^2*ell*L^2 := by dsimp only [C₀]; ring
    _ ≤ _ := by
      gcongr
      linarith

theorem zeroDifference_continuousOn (Z : Finset ℂ) (m : ℂ → ℕ) {τ ell : ℝ}
    (hτ : 0 < τ) (hline : ∀ z ∈ Z, z.re = 1/2) :
    ContinuousOn (zeroDifference Z m τ ell) (Ioi (0:ℝ)) := by
  let S := tagged Z m
  let w (i : Sigma (fun _ : ℂ => ℕ)) :=
    weight τ (1:ℝ) i.1 * ShortWindowZeroKernel.windowCoefficient ell i.1
  let F := ShortWindowSpectralMean.spectralSum S (fun i => i.1.im) w
  have hF : Continuous F := by
    change Continuous (fun v : ℝ => ∑ i ∈ S, w i * Complex.exp (I * (i.1.im : ℂ) * (v : ℂ)))
    fun_prop
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0 < x from hx).ne'
  have hSqrt : Continuous (fun x : ℝ => (Real.sqrt x : ℂ)) := by fun_prop
  have hNorm := hSqrt.continuousOn.mul (hF.comp_continuousOn hLog)
  apply hNorm.congr
  intro x hx
  simpa only [div_one, Pi.mul_apply, Function.comp_def, F, S, w] using
    (zeroDifference_as_spectral Z m (X := (1:ℝ)) hτ zero_lt_one hx hline)

theorem uniform_dirichlet_finite_mean_three (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ (τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..3*X, ‖zeroDifference Z (multiplicity χ) τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(T+4))^2 := by
  obtain ⟨C, hC, hbound⟩ := uniform_dirichlet_finite_mean hGRH
  refine ⟨5*C, by positivity, ?_⟩
  intro q _ χ T hT Z hZ τ ell X hτ hτ1 he he1 hX
  let g (x : ℝ) := ‖zeroDifference Z (multiplicity χ) τ ell x‖^2
  have hg : ContinuousOn g (Ioi (0:ℝ)) :=
    (zeroDifference_continuousOn Z (multiplicity χ) hτ (fun z hz => (hZ z hz).1)).norm.pow 2
  have hint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (hg.mono (show Icc a b ⊆ Ioi (0 : ℝ) from fun x hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  have h2X : 0 < 2*X := by positivity
  have h12 : X ≤ 2*X := by linarith
  have h23 : 2*X ≤ 3*X := by linarith
  have h24 : 2*X ≤ 2*(2*X) := by linarith
  have h34 : 3*X ≤ 2*(2*X) := by linarith
  have hfirst := hbound q χ T hT Z hZ τ ell X hτ hτ1 he he1 hX
  have hsecond := hbound q χ T hT Z hZ τ ell (2*X) hτ hτ1 he he1 h2X
  change (∫ x in X..3*X, g x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hX h12) (hint h2X h23)]
  have hsub : (∫ x in 2*X..3*X, g x) ≤ ∫ x in 2*X..2*(2*X), g x :=
    intervalIntegral.integral_mono_interval le_rfl h23 h34
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hint h2X h24)
  exact (add_le_add hfirst (hsub.trans hsecond)).trans_eq (by ring)

end ShortWindowDirichletZeros

end
end ShortWindowDirichletZerosSection

section ShortWindowScaleTransferSection

open MeasureTheory Set Function
open scoped Interval

noncomputable section

namespace ShortWindowScaleTransfer

def incrementSq (F : ℝ → ℂ) (x h : ℝ) : ℝ := ‖F (x + h) - F x‖ ^ 2

def relativeSq (F : ℝ → ℂ) (x δ : ℝ) : ℝ := incrementSq F x (x * δ)

private theorem increment_nonneg (F : ℝ → ℂ) (x h : ℝ) : 0 ≤ incrementSq F x h :=
  sq_nonneg _

private theorem relative_nonneg (F : ℝ → ℂ) (x δ : ℝ) : 0 ≤ relativeSq F x δ :=
  increment_nonneg _ _ _

private theorem common_endpoint_bound (F : ℝ → ℂ) (x h u : ℝ) :
    incrementSq F x h ≤ 2 * (incrementSq F x u + incrementSq F (x + h) (u - h)) := by
  let a := F (x + u) - F x
  let b := F (x + u) - F (x + h)
  have hdiff : F (x + h) - F x = a - b := by
    dsimp [a, b]
    abel
  change ‖F (x+h)-F x‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖F (x+h+(u-h))-F (x+h)‖ ^ 2)
  rw [hdiff, show x + h + (u - h) = x + u by ring]
  change ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)
  calc
    _ ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem rescale_window (F : ℝ → ℂ) {z : ℝ} (hz : 0 < z) (a b : ℝ) :
    (∫ u in a..b, incrementSq F z u) =
      z * ∫ δ in a/z..b/z, relativeSq F z δ := by
  calc
    _ = ∫ u in a..b, relativeSq F z (u / z) := by
      apply intervalIntegral.integral_congr
      intro u hu
      change incrementSq F z u = incrementSq F z (z * (u / z))
      have hzu : z * (u / z) = u := by field_simp [hz.ne']
      rw [hzu]
    _ = _ := by
      rw [intervalIntegral.integral_comp_div _ hz.ne', smul_eq_mul]

private theorem enlarge_relative {F : ℝ → ℂ} (hF : Continuous F)
    {X h z a b : ℝ} (hX : 0 < X) (hh : 0 < h)
    (hz₀ : X ≤ z) (hz₁ : z ≤ 3 * X) (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * h) :
    (∫ u in a..b, incrementSq F z u) ≤
      3 * X * (∫ δ in h / (3*X)..3*h/X, relativeSq F z δ) := by
  have hz := hX.trans_le hz₀
  have hX3 : 0 < 3 * X := by positivity
  have hleft : h / (3 * X) ≤ a / z := by
    apply (div_le_div_iff₀ hX3 hz).2
    exact (mul_le_mul_of_nonneg_left hz₁ hh.le).trans
      (mul_le_mul_of_nonneg_right ha hX3.le)
  have hright : b / z ≤ 3 * h / X := by
    apply (div_le_div_iff₀ hz hX).2
    exact (mul_le_mul_of_nonneg_right hb hX.le).trans
      (mul_le_mul_of_nonneg_left hz₀ (by positivity))
  have hmid := div_le_div_of_nonneg_right hab hz.le
  have hg : Continuous (relativeSq F z) := by
    unfold relativeSq incrementSq
    fun_prop
  have hint : (∫ δ in a/z..b/z, relativeSq F z δ) ≤
      ∫ δ in h/(3*X)..3*h/X, relativeSq F z δ :=
    intervalIntegral.integral_mono_interval hleft hmid hright
      (Filter.Eventually.of_forall fun δ => relative_nonneg F z δ) (hg.intervalIntegrable _ _)
  rw [rescale_window F hz]
  refine (mul_le_mul_of_nonneg_left hint hz.le).trans ?_
  exact mul_le_mul_of_nonneg_right hz₁
    (intervalIntegral.integral_nonneg (hleft.trans (hmid.trans hright)) fun δ _ => relative_nonneg F z δ)

private theorem averaged_endpoint_bound {F : ℝ → ℂ} (hF : Continuous F)
    {X h x : ℝ} (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X) (hxl : X ≤ x) (hxu : x ≤ 2*X) :
    h * incrementSq F x h ≤
      6 * X * ((∫ δ in h/(3*X)..3*h/X, relativeSq F x δ) +
        (∫ δ in h/(3*X)..3*h/X, relativeSq F (x+h) δ)) := by
  have ha : Continuous (incrementSq F x) := by unfold incrementSq; fun_prop
  have hb : Continuous (fun u => incrementSq F (x+h) (u-h)) := by unfold incrementSq; fun_prop
  have hsum := (ha.add hb).const_mul (2 : ℝ)
  have hTwoThree : 2*h ≤ 3*h := by linarith
  have hfirst := enlarge_relative hF hX hh hxl (by linarith : x ≤ 3*X)
    (by linarith : h ≤ 2*h) hTwoThree (le_refl (3*h))
  have hsecond : (∫ u in 2*h..3*h, incrementSq F (x+h) (u-h)) ≤
      3*X*(∫ δ in h/(3*X)..3*h/X, relativeSq F (x+h) δ) := by
    rw [intervalIntegral.integral_comp_sub_right, show 2*h - h = h by ring,
      show 3*h - h = 2*h by ring]
    exact enlarge_relative hF hX hh (by linarith) (by linarith) le_rfl (by linarith) hTwoThree
  calc
    _ = ∫ _ in 2*h..3*h, incrementSq F x h := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      ring
    _ ≤ ∫ u in 2*h..3*h, 2*(incrementSq F x u + incrementSq F (x+h) (u-h)) := by
      apply intervalIntegral.integral_mono_on hTwoThree intervalIntegrable_const (hsum.intervalIntegrable _ _)
      exact fun u _ => common_endpoint_bound F x h u
    _ = 2 * ((∫ u in 2*h..3*h, incrementSq F x u) +
        (∫ u in 2*h..3*h, incrementSq F (x+h) (u-h))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
    _ ≤ _ := by linarith [hfirst, hsecond]

/-- Saffari--Vaughan window transfer by integrating over a common right endpoint. -/
theorem fixed_window_le_relative_mean {F : ℝ → ℂ} (hF : Continuous F)
    {X h : ℝ} (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X) :
    h * (∫ x in X..2*X, incrementSq F x h) ≤
      12 * X * (∫ δ in h/(3*X)..3*h/X, ∫ x in X..3*X, relativeSq F x δ) := by
  let a := h / (3 * X)
  let b := 3 * h / X
  let A (x : ℝ) := ∫ δ in a..b, relativeSq F x δ
  have hab : a ≤ b := by
    dsimp [a,b]
    apply (div_le_div_iff₀ (by positivity) hX).2
    nlinarith [mul_pos hX hh]
  have hXtwo : X ≤ 2*X := by linarith
  have hXthree : X ≤ 3*X := by linarith
  have hcont : Continuous (Function.uncurry (relativeSq F)) := by
    unfold Function.uncurry relativeSq incrementSq
    fun_prop
  have hK : IsCompact (Icc X (3*X) ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hProd : IntegrableOn (Function.uncurry (relativeSq F)) (Ioc X (3*X) ×ˢ Ioc a b) :=
    (hcont.continuousOn.integrableOn_compact hK).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hProd' : Integrable (Function.uncurry (relativeSq F))
      ((volume.restrict (Ioc X (3*X))).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hProd
  have hA : IntervalIntegrable A volume X (3*X) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hXthree).2
    simpa only [A, intervalIntegral.integral_of_le hab, Function.uncurry, IntegrableOn] using hProd'.integral_prod_left
  have hpos : ∀ x, 0 ≤ A x :=
    fun x => intervalIntegral.integral_nonneg hab fun δ _ => relative_nonneg F x δ
  have hAl : IntervalIntegrable A volume X (2*X) := by
    apply hA.mono_set
    rw [uIcc_of_le hXtwo, uIcc_of_le hXthree]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hAr : IntervalIntegrable A volume (X+h) (2*X+h) := by
    apply hA.mono_set
    rw [uIcc_of_le (by linarith : X+h ≤ 2*X+h), uIcc_of_le hXthree]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hShift : IntervalIntegrable (fun x => A (x+h)) volume X (2*X) := by
    simpa using hAr.comp_add_right h
  have hInc : Continuous (fun x => incrementSq F x h) := by unfold incrementSq; fun_prop
  have hSwap : (∫ x in X..3*X, A x) =
      ∫ δ in a..b, ∫ x in X..3*X, relativeSq F x δ := by
    apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le hXthree, uIoc_of_le hab]
    exact hProd
  have hleft : (∫ x in X..2*X, A x) ≤ ∫ x in X..3*X, A x :=
    intervalIntegral.integral_mono_interval le_rfl hXtwo (by linarith)
      (Filter.Eventually.of_forall hpos) hA
  have hright : (∫ x in X..2*X, A (x+h)) ≤ ∫ x in X..3*X, A x := by
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hpos) hA
  calc
    _ = ∫ x in X..2*X, h * incrementSq F x h := by rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ x in X..2*X, (6*X)*(A x + A (x+h)) := by
      apply intervalIntegral.integral_mono_on hXtwo ((hInc.const_mul h).intervalIntegrable _ _)
        ((hAl.add hShift).const_mul (6*X))
      intro x hx
      exact averaged_endpoint_bound hF hX hh hhX hx.1 hx.2
    _ = (6*X)*((∫ x in X..2*X, A x) + (∫ x in X..2*X, A (x+h))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hAl hShift]
    _ ≤ (12*X)*(∫ x in X..3*X, A x) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hleft hright) (show 0 ≤ 6*X by positivity)
      exact h.trans_eq (by ring)
    _ = _ := by rw [hSwap]

end ShortWindowScaleTransfer

end
end ShortWindowScaleTransferSection

section BalancedMellinMeanCheckSection

open Complex MeasureTheory DirichletCharacter Filter Set Finset
open scoped Interval

noncomputable section

namespace BalancedShiftedContour

def seriesCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (n : ℕ) : ℂ :=
  GoldbachSmoothing.twistedCoefficient χ n * (n : ℂ) ^ ((T : ℂ) * I)

@[simp] theorem seriesCoefficient_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :
    seriesCoefficient χ T 0 = 0 := by
  simp [seriesCoefficient, GoldbachSmoothing.twistedCoefficient_zero]

theorem series_term_translate {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (seriesCoefficient χ T) s n =
      LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (s - (T : ℂ) * I) n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    unfold seriesCoefficient
    have hp : (n : ℂ) ^ s = (n : ℂ) ^ (s - (T : ℂ) * I) * (n : ℂ) ^ ((T : ℂ) * I) := by
      simpa only [sub_add_cancel] using (cpow_add (s - (T : ℂ) * I) ((T : ℂ) * I) hnC)
    rw [hp]
    have hnphase : (n : ℂ) ^ ((T : ℂ) * I) ≠ 0 := by
      rw [cpow_def_of_ne_zero hnC]
      exact exp_ne_zero _
    exact mul_div_mul_right _ _ hnphase

theorem norm_term_translate {q : ℕ} (χ : DirichletCharacter ℂ q) (T σ : ℝ) (n : ℕ) :
    ‖LSeries.term (seriesCoefficient χ T) (σ : ℂ) n‖ =
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (σ : ℂ) n‖ := by
  rw [series_term_translate]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), sub_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, sub_zero]

theorem log_derivative_of_shifted_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (seriesCoefficient χ T) s = -logDeriv (LFunction χ) (s - (T : ℂ) * I) := by
  have hs' : 1 < (s - (T : ℂ) * I).re := by simpa using hs
  rw [← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs']
  exact tsum_congr (series_term_translate χ T s)

theorem summable_shifted_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Summable (fun n => ‖LSeries.term (seriesCoefficient χ T) (2 : ℂ) n‖) := by
  have hAbs : Summable (fun n => ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  exact hAbs.congr (fun n => (norm_term_translate χ T 2 n).symm)

def shiftedLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) : ℂ :=
  Goldbach.contourLog χ (s - (T : ℂ) * I)

noncomputable def rightIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T x h t : ℝ) : ℂ :=
  shiftedLog χ T (2 + (t : ℂ) * I) * GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I)

theorem right_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Goldbach.contourLog χ (2 + (v : ℂ) * I) = -logDeriv (LFunction χ) (2 + (v : ℂ) * I) := by
  let s : ℂ := 2 + (v : ℂ) * I
  have hs : s.re = 2 := by simp [s]
  have hne : s ≠ 1 := fun h => by simp [h] at hs
  have hL : LFunction χ s ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
    (by rw [hs]; norm_num)
  change Goldbach.contourLog χ s = -logDeriv (LFunction χ) s
  unfold Goldbach.contourLog
  rw [Goldbach.logDeriv_regularizedL_eq χ hne hL]
  ring

theorem rightIntegrand_eq_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x h t : ℝ) :
    rightIntegrand χ T x h t =
      LSeries (seriesCoefficient χ T) (2 + (t : ℂ) * I) *
        GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I) := by
  unfold rightIntegrand shiftedLog
  have hs : 1 < (2 + (t : ℂ) * I).re := by norm_num
  rw [log_derivative_of_shifted_series χ T hs,
    show 2 + (t : ℂ) * I - (T : ℂ) * I = 2 + ((t - T : ℝ) : ℂ) * I by push_cast; ring, right_log]

theorem mellin_shifted_cutoff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, seriesCoefficient χ T n * GoldbachSmoothing.cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, rightIntegrand χ T x h t) := by
  rw [GoldbachSmoothing.cutoff_tsum_eq_vertical (seriesCoefficient χ T)
    (seriesCoefficient_zero χ T) hx hh (σ := 2) (by norm_num) (summable_shifted_series χ T)]
  simp only [rightIntegrand_eq_series, ofReal_ofNat]

theorem integrable_rightIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (rightIntegrand χ T x h) := by
  rw [show rightIntegrand χ T x h = _ from funext (rightIntegrand_eq_series χ T x h)]
  simpa only [ofReal_ofNat] using GoldbachSmoothing.integrable_LSeries_mul_kernel
    (seriesCoefficient χ T) hx hh (σ := 2) (by norm_num) (summable_shifted_series χ T)

set_option maxHeartbeats 1100000 in
/-- Select heights for the unshifted Dirichlet function, then translate the kernel
and the contour coordinates. Multiplicities remain those of the original zeros. -/
theorem exists_shifted_rectangle (hGRH : Goldbach.GRH) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
        (∀ t : ℝ, ‖shiftedLog χ T (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          A * Goldbach.logHeight q (t - T)) ∧
        ∀ W : ℝ, |T| + 2 ≤ W → ∃ lo ∈ Icc (-W - 1) (-W),
          ∃ hi ∈ Icc W (W + 1), ∃ Z : Finset ℂ,
            (∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ Goldbach.regularizedL χ ρ = 0 ∧
              lo < ρ.im + T ∧ ρ.im + T < hi) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖shiftedLog χ T ((σ : ℂ) + (lo : ℂ) * I)‖ ≤ B * Goldbach.logHeight q (lo - T) ^ 2) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖shiftedLog χ T ((σ : ℂ) + (hi : ℂ) * I)‖ ≤ B * Goldbach.logHeight q (hi - T) ^ 2) ∧
            ∀ K : ℂ → ℂ, AnalyticOnNhd ℂ K {s : ℂ | 0 < s.re} →
              let J := fun z : ℂ => shiftedLog χ T z * K z
              (∫ t in lo..hi, J (2 + (t : ℂ) * I)) =
                (∫ t in lo..hi, J (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) +
                2 * (Real.pi : ℂ) * (Goldbach.principalFlag χ * K (1 + (T : ℂ) * I) -
                  ∑ ρ ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
                    K (ρ + (T : ℂ) * I)) +
                I * ((∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (lo : ℂ) * I)) -
                  ∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (hi : ℂ) * I)) := by
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds hGRH Goldbach.uniform_dirichlet_log_control
  refine ⟨A, B, hA, hB, ?_⟩
  intro q _ χ T
  obtain ⟨hLeft, hHeights⟩ := hBounds q χ
  have hLog (σ t : ℝ) :
      shiftedLog χ T ((σ : ℂ) + (t : ℂ) * I) =
        Goldbach.contourLog χ ((σ : ℂ) + ((t - T : ℝ) : ℂ) * I) := by
    unfold shiftedLog
    congr 1
    push_cast
    ring
  refine ⟨fun t => by rw [hLog]; exact hLeft (t - T), ?_⟩
  intro W hW
  obtain ⟨a, ha, haZero, haBound⟩ := hHeights (-W - T - 1)
    (Or.inr (by linarith [neg_abs_le T]))
  obtain ⟨b, hb, hbZero, hbBound⟩ := hHeights (W - T)
    (Or.inl (by linarith [le_abs_self T]))
  obtain ⟨Z, hZ, hInside, hReal⟩ :=
    Goldbach.exists_regularizedL_contourZeros χ hGRH a b haZero hbZero
  refine ⟨a + T, ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    b + T, ⟨by linarith [hb.1], by linarith [hb.2]⟩, Z, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact ⟨Goldbach.regularizedL_zero_line χ hGRH (hReal ρ hρ).1 (hReal ρ hρ).2,
      (hReal ρ hρ).2, by linarith [(hInside ρ hρ).2.1],
      by linarith [(hInside ρ hρ).2.2]⟩
  · intro σ hσ
    simpa only [hLog, add_sub_cancel_right] using haBound σ hσ
  · intro σ hσ
    simpa only [hLog, add_sub_cancel_right] using hbBound σ hσ
  intro K hK
  let K' := fun z : ℂ => K (z + (T : ℂ) * I)
  let J := fun z : ℂ => shiftedLog χ T z * K z
  change (∫ t in a+T..b+T, J (2+(t:ℂ)*I)) = _
  have hFanalytic : AnalyticOnNhd ℂ (Goldbach.regularizedL χ)
      (Icc (9 / 20 : ℝ) 2 ×ℂ Icc a b) :=
    (Goldbach.analytic_regularizedL χ).mono (subset_univ _)
  have hKanalytic : AnalyticOnNhd ℂ K' (Icc (9 / 20 : ℝ) 2 ×ℂ Icc a b) := by
    intro z hz
    have hs : 0 < (z + (T : ℂ) * I).re := by
      simpa using (by norm_num : (0 : ℝ) < 9/20).trans_le hz.1.1
    exact (hK _ hs).comp (analyticAt_id.add analyticAt_const)
  have hRect := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    (Goldbach.regularizedL χ) K' Z (Goldbach.principalFlag χ)
    (by norm_num : (9 / 20 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (show a < 0 by linarith [ha.2, neg_abs_le T])
    (show 0 < b by linarith [hb.1, le_abs_self T]) hFanalytic hKanalytic
    (fun z hz => ⟨fun hz0 => (hZ z).2 ⟨hz, hz0⟩, fun hs => ((hZ z).1 hs).2⟩)
    (fun z hz => ⟨(hInside z hz).1.1, (hInside z hz).1.2,
      (hInside z hz).2.1, (hInside z hz).2.2⟩)
    (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
    (Goldbach.regularizedL_ne_zero_at_one χ)
  have hTranslate (s t : ℝ) :
      J ((s : ℂ) + ((t + T : ℝ) : ℂ) * I) =
        Goldbach.contourLog χ ((s : ℂ) + (t : ℂ) * I) * K' ((s : ℂ) + (t : ℂ) * I) := by
    dsimp only [J, K']
    rw [hLog, add_sub_cancel_right]
    congr 2
    push_cast
    ring
  have hVert (s : ℝ) :
      (∫ t in a + T..b + T, J ((s : ℂ) + (t : ℂ) * I)) =
        ∫ t in a..b, Goldbach.contourLog χ ((s : ℂ) + (t : ℂ) * I) *
          K' ((s : ℂ) + (t : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro t _
    exact hTranslate _ _
  have hHori (t : ℝ) :
      (∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + ((t + T : ℝ) : ℂ) * I)) =
        ∫ s in (9 / 20 : ℝ)..2, Goldbach.contourLog χ ((s : ℂ) + (t : ℂ) * I) *
          K' ((s : ℂ) + (t : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hTranslate _ _
  change (∫ t in a+T..b+T, J (2+(t:ℂ)*I)) =
      (∫ t in a+T..b+T, J (((9/20:ℝ):ℂ)+(t:ℂ)*I)) +
      2*(Real.pi:ℂ)*(Goldbach.principalFlag χ*K (1+(T:ℂ)*I) -
        ∑ ρ ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ:ℂ)*K (ρ+(T:ℂ)*I)) +
      I*((∫ s in (9/20:ℝ)..2, J ((s:ℂ)+((a+T:ℝ):ℂ)*I)) -
        ∫ s in (9/20:ℝ)..2, J ((s:ℂ)+((b+T:ℝ):ℂ)*I))
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, hVert 2, hVert (9/20), hHori a, hHori b]
  simpa only [Goldbach.contourLog, K', ofReal_ofNat] using Goldbach.right_vertical_integral_of_rect hRect

end BalancedShiftedContour


open Complex Finset MeasureTheory Set DirichletCharacter
open scoped Interval

noncomputable section
namespace BalancedShiftedTail

open ShortWindowContourTail BalancedShiftedContour

private def right (t : ℝ) : ℂ := 2 + (t : ℂ) * I

private theorem right_log_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Goldbach.contourLog χ (right v) = -logDeriv (LFunction χ) (right v) := by
  exact BalancedShiftedContour.right_log χ v

private def mangoldtTerm (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private theorem uniform_right_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Goldbach.contourLog χ (right t)‖ ≤ A := by
  have hU : Summable (fun n => ‖LSeries.term mangoldtTerm (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2:ℂ)) (by norm_num))
  let A := ∑' n, ‖LSeries.term mangoldtTerm (2 : ℂ) n‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨A+1, by linarith, ?_⟩
  intro q _ χ t
  have hre : (right t).re = 2 := by simp [right]
  have hs : 1 < (right t).re := by rw [hre]; norm_num
  have hθ (n : ℕ) : ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ ‖mangoldtTerm n‖ := by
    unfold GoldbachSmoothing.twistedCoefficient
    rw [Pi.mul_apply, norm_mul]
    change ‖χ (n : ZMod q)‖ * ‖mangoldtTerm n‖ ≤ ‖mangoldtTerm n‖
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod q)) (norm_nonneg (mangoldtTerm n))
  have hterm (n : ℕ) :
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ ≤
        ‖LSeries.term mangoldtTerm (2:ℂ) n‖ :=
    (LSeries.norm_term_le (right t) (hθ n)).trans
      (LSeries.norm_term_le_of_re_le_re mangoldtTerm (by rw [hre]; norm_num) n)
  have hSummable := hU.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [right_log_eq χ t, ← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs]
  calc
    _ ≤ ∑' n, ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ :=
      norm_tsum_le_tsum_norm hSummable
    _ ≤ A := hSummable.tsum_le_tsum hterm hU
    _ ≤ _ := by linarith

/-- Quantitative truncation on the absolutely convergent line at real part 2. -/
theorem uniform_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D x h lo hi T : ℝ), 0 < x → 0 < h → 0 < T → lo ≤ -T → T ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ D x h t) -
        ∫ t in lo..hi, rightIntegrand χ D x h t‖ ≤ C*((x+h)^3+x^3)/(h*T) := by
  obtain ⟨A, hA, hright⟩ := uniform_right_bound
  obtain ⟨Ctail, hCtail, htail⟩ := integral_tail_bound
  refine ⟨Ctail*A, mul_pos hCtail hA, ?_⟩
  intro q _ χ D x h lo hi T hx hh hT hlo hhi
  have hf := BalancedShiftedContour.integrable_rightIntegrand χ D hx hh
  let B := (x+h)^3+x^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := A * B / h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (t : ℝ) (ht : T ≤ |t|) : ‖rightIntegrand χ D x h t‖ ≤ M/|t|^2 := by
    have hta : 0 < |t| := hT.trans_le ht
    let s := right t
    have hsr : s.re = 2 := by simp [s, right]
    have hIm : |t| ≤ ‖s‖ := by simpa [s,right] using Complex.abs_im_le_norm s
    have hIm' : |t| ≤ ‖s+1‖ := by simpa [s,right] using Complex.abs_im_le_norm (s+1)
    have hDen : h * |t|^2 ≤ h * ‖s‖ * ‖s+1‖ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hIm hIm' hta.le (norm_nonneg _)) hh.le
    have hK : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*|t|^2) := by
      have hK' : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*‖s‖*‖s+1‖) := by
        convert GoldbachSmoothing.norm_kernel_le_tail hx hh (s := s) using 2
        simp [B, hsr, show (2:ℝ)+1=3 by norm_num]
      exact hK'.trans (div_le_div_of_nonneg_left hB (by positivity) hDen)
    change ‖BalancedShiftedContour.shiftedLog χ D s * GoldbachSmoothing.kernel x h s‖ ≤ _
    rw [norm_mul]
    have he : BalancedShiftedContour.shiftedLog χ D (right t) = Goldbach.contourLog χ (right (t-D)) := by
      unfold BalancedShiftedContour.shiftedLog right
      congr 1
      push_cast
      ring
    rw [show s = right t from rfl, he]
    calc
      _ ≤ A * (B/(h*|t|^2)) := mul_le_mul (hright q χ (t-D)) hK (norm_nonneg _) hA.le
      _ = _ := by dsimp [M]; ring
  refine (htail hf lo hi T M hT hlo hhi hM hnorm).trans_eq ?_
  dsimp [M, B]
  ring

-- These two local bounds come from Conjectures.Goldbach.GrhProgressionError.
private theorem horizontal_log_sq_le {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ |t|) :
    Real.log (2 * q * (2 + |t|)) ^ 2 ≤ 24 * q * |t| := by
  let v : ℝ := 2 * q * (2 + |t|)
  have hq₀ : 0 < q := by linarith only [hq]
  have hv₁ : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith only [hq])
    (by linarith only [ht])
  have hv₀ := zero_le_one.trans hv₁
  have hsqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv₀
  have hlog : Real.log v ≤ 2 * Real.sqrt v := calc
    _ = Real.log ((Real.sqrt v) ^ 2) := by rw [hsqrt]
    _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (Real.sqrt_nonneg _)) (by norm_num)
  change Real.log v ^ 2 ≤ 24 * q * |t|
  calc
    _ ≤ (2 * Real.sqrt v) ^ 2 :=
      (sq_le_sq₀ (Real.log_nonneg hv₁) (by positivity)).mpr hlog
    _ = 4 * v := by nlinarith only [hsqrt]
    _ = (8 * q) * (2 + |t|) := by dsimp [v]; ring
    _ ≤ (8 * q) * (3 * |t|) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ = _ := by ring

private theorem norm_horizontal_kernel_le {x h σ t : ℝ} (hx : 2 ≤ x) (hh : 0 < h)
    (hσ : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2) := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzNextIm : (z + 1).im = t := by simp [hzIm]
  have hAbs₀ : 0 < |t| := zero_lt_one.trans_le ht
  have htZ : |t| ≤ ‖z‖ := by simpa only [hzIm] using Complex.abs_im_le_norm z
  have htZNext : |t| ≤ ‖z + 1‖ := by simpa only [hzNextIm] using Complex.abs_im_le_norm (z + 1)
  have hExp : z.re + 1 ≤ (3 : ℝ) := by linarith only [hzRe, hσ]
  have hXOne : (1 : ℝ) ≤ x := by linarith only [hx]
  have hXHOne : (1 : ℝ) ≤ x + h := by linarith only [hx, hh]
  have hNum : (x + h) ^ (z.re + 1) + x ^ (z.re + 1) ≤ (x + h) ^ 3 + x ^ 3 := by
    have h := add_le_add (Real.rpow_le_rpow_of_exponent_le hXHOne hExp)
      (Real.rpow_le_rpow_of_exponent_le hXOne hExp)
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h
  have hDen : h * |t| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := calc
    _ = h * (|t| * |t|) := by rw [pow_two]
    _ ≤ h * (‖z‖ * ‖z + 1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htZ htZNext (abs_nonneg _) (norm_nonneg _)) hh.le
    _ = _ := by ring
  change ‖GoldbachSmoothing.kernel x h z‖ ≤ ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2)
  calc
    _ ≤ ((x + h) ^ (z.re + 1) + x ^ (z.re + 1)) / (h * ‖z‖ * ‖z + 1‖) :=
      GoldbachSmoothing.norm_kernel_le_tail (by linarith only [hx]) hh
    _ ≤ ((x + h) ^ 3 + x ^ 3) / (h * ‖z‖ * ‖z + 1‖) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

def cubeBudget : ℝ := 9*(3*Real.exp 1)^3

private theorem cubeBudget_nonneg : 0 ≤ cubeBudget := by unfold cubeBudget; positivity

def shape (z h : ℝ) : ℝ := ((z+h)^3+z^3)/h

private theorem relative_shape_bound {X z : ℝ} (hX : 2 ≤ X) (hz : X ≤ z)
    (hzUp : z ≤ (3*Real.exp 1)*X) : shape z (z/X) ≤ cubeBudget*X^3 := by
  have hX0 : 0 < X := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hh0 : 0 ≤ z/X := by positivity
  have hh1 : 1 ≤ z/X := (le_div_iff₀ hX0).2 (by simpa using hz)
  have hh2 : z/X ≤ z := div_le_self hz0 (by linarith)
  unfold shape cubeBudget
  calc
    _ ≤ (z+z/X)^3+z^3 := div_le_self (by positivity) hh1
    _ ≤ (2*z)^3+z^3 := by
      have hbase : z+z/X ≤ 2*z := by linarith
      exact add_le_add (pow_le_pow_left₀ (add_nonneg hz0 hh0) hbase 3) (le_refl (z^3))
    _ = 9*z^3 := by ring
    _ ≤ 9*(((3*Real.exp 1)*X)^3) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz0 hzUp 3) (by norm_num)
    _ = _ := by ring

def horizontalWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    (x h y k t : ℝ) : ℂ :=
  ∫ σ in (9/20 : ℝ)..2,
    BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I) *
      (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
       GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))

set_option maxHeartbeats 800000 in
private theorem horizontalWindow_bound_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {x h y k A t : ℝ}
    (hx : 2 ≤ x) (hh : 0 < h) (hy : 2 ≤ y) (hk : 0 < k) (hA : 0 ≤ A)
    (ht : 1 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ D x h y k t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x h + shape y k))/|t| := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht0 : 0 < |t| := by linarith
  have hS : 0 ≤ shape x h + shape y k := by unfold shape; positivity
  have hb (σ : ℝ) (hσ : σ ∈ uIoc (9/20:ℝ) 2) :
      ‖BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I) *
        (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
         GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))‖ ≤
        A*(24*(q:ℝ))*(shape x h+shape y k)/|t| := by
    rw [uIoc_of_le (by norm_num : (9/20:ℝ) ≤ 2)] at hσ
    let z : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hKx : ‖GoldbachSmoothing.kernel x h z‖ ≤ shape x h / |t|^2 := by
      have hD : shape x h / |t|^2 = ((x+h)^3+x^3)/(h*|t|^2) := by
        unfold shape
        field_simp [hh.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hx hh hσ.2 ht
    have hKy : ‖GoldbachSmoothing.kernel y k z‖ ≤ shape y k / |t|^2 := by
      have hD : shape y k / |t|^2 = ((y+k)^3+y^3)/(k*|t|^2) := by
        unfold shape
        field_simp [hk.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hy hk hσ.2 ht
    have hK : ‖GoldbachSmoothing.kernel y k z - GoldbachSmoothing.kernel x h z‖ ≤
        (shape x h+shape y k)/|t|^2 := by
      calc
        _ ≤ ‖GoldbachSmoothing.kernel y k z‖ + ‖GoldbachSmoothing.kernel x h z‖ := norm_sub_le _ _
        _ ≤ shape y k / |t|^2 + shape x h / |t|^2 := add_le_add hKy hKx
        _ = _ := by ring
    have hL := (hLog σ ⟨hσ.1.le,hσ.2⟩).trans
      (mul_le_mul_of_nonneg_left (horizontal_log_sq_le hq ht) hA)
    change ‖BalancedShiftedContour.shiftedLog χ D z * _‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (A*(24*(q:ℝ)*|t|))*((shape x h+shape y k)/|t|^2) :=
        mul_le_mul hL hK (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ht0.ne']
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  change ‖horizontalWindow χ D x h y k t‖ ≤ _
  refine hI.trans ?_
  rw [show |(2:ℝ) - 9/20| = 2 - 9/20 by norm_num]
  calc
    _ ≤ (A*(24*(q:ℝ))*(shape x h+shape y k)/|t|)*2 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem horizontalWindow_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {X x y A t : ℝ} (hX : 2 ≤ X) (hqx : (q:ℝ) ≤ X)
    (hx : X ≤ x) (hxu : x ≤ (3*Real.exp 1)*X)
    (hy : X ≤ y) (hyu : y ≤ (3*Real.exp 1)*X)
    (hA : 0 ≤ A) (ht : X^4 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ D x (x/X) y (y/X) t‖ ≤ 96*A*cubeBudget := by
  have hX0 : 0 < X := by linarith
  have hX4 : (1:ℝ) ≤ X^4 := one_le_pow₀ (by linarith)
  have ht0 : 0 < |t| := by linarith
  have hxdiv : 0 < x/X := div_pos (by linarith) hX0
  have hydiv : 0 < y/X := div_pos (by linarith) hX0
  have hAux : ‖horizontalWindow χ D x (x/X) y (y/X) t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x (x/X)+shape y (y/X)))/|t| :=
    horizontalWindow_bound_aux χ D (x := x) (h := x/X) (y := y) (k := y/X)
      (hX.trans hx) hxdiv (hX.trans hy) hydiv hA (hX4.trans ht) hLog
  have hShape := add_le_add (relative_shape_bound hX hx hxu) (relative_shape_bound hX hy hyu)
  have hx0 := hX0.trans_le hx
  have hy0 := hX0.trans_le hy
  have hS0 : 0 ≤ shape x (x/X) + shape y (y/X) := by unfold shape; positivity
  have hFactor : 2*A*(24*(q:ℝ)) ≤ 2*A*(24*X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqx (by norm_num)) (by positivity)
  have hNum : (2*A*(24*(q:ℝ)))*(shape x (x/X)+shape y (y/X)) ≤
      (2*A*(24*X))*(cubeBudget*X^3+cubeBudget*X^3) :=
    mul_le_mul hFactor hShape hS0 (by positivity)
  exact hAux.trans ((div_le_iff₀ ht0).2 (calc
    _ ≤ _ := hNum
    _ = 96*A*cubeBudget*X^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity : 0 ≤ 96*A) cubeBudget_nonneg)))

theorem uniform_relative_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X x lo hi : ℝ), 2 ≤ X → X ≤ x → x ≤ (3*Real.exp 1)*X →
      lo ≤ -X^4 → X^4 ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ D x (x/X) t) -
        ∫ t in lo..hi, rightIntegrand χ D x (x/X) t‖ ≤ C := by
  obtain ⟨W,hW,hBound⟩ := uniform_right_tail
  refine ⟨W*cubeBudget, by unfold cubeBudget; positivity, ?_⟩
  intro q _ χ D X x lo hi hX hx hxu hlo hhi
  have hX0 : 0 < X := by linarith
  have hh : 0 < x/X := div_pos (by linarith) hX0
  have h := hBound q χ D x (x/X) lo hi (X^4) (by linarith) hh (by positivity) hlo hhi
  have h3 : X^3 ≤ X^4 := by
    have h1 : 1 ≤ X := by linarith
    nlinarith [mul_nonneg (pow_nonneg hX0.le 3) (sub_nonneg.mpr h1)]
  calc
    _ ≤ _ := h
    _ = W * shape x (x/X) / X^4 := by
      unfold shape
      field_simp [hh.ne',pow_ne_zero 4 hX0.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < X^4)).2
      calc
        _ ≤ W*(cubeBudget*X^3) := mul_le_mul_of_nonneg_left (relative_shape_bound hX hx hxu) hW.le
        _ ≤ W*(cubeBudget*X^4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 cubeBudget_nonneg) hW.le
        _ = _ := by ring



theorem logHeight_mellin_le (q : ℕ) [NeZero q] (D t : ℝ) :
    Goldbach.logHeight q (t-D) ≤ Real.log (2*((q:ℝ)*(2+|D|))*(2+|t|)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Goldbach.logHeight
  apply Real.log_le_log (by positivity)
  have h : 2+|t-D| ≤ (2+|D|)*(2+|t|) := by
    nlinarith [abs_sub t D, abs_nonneg D, abs_nonneg t, mul_nonneg (abs_nonneg D) (abs_nonneg t)]
  exact (mul_le_mul_of_nonneg_left h (show 0≤2*(q:ℝ) by positivity)).trans_eq (by ring)

theorem logHeight_mellin_le_twice (q : ℕ) [NeZero q] {D t : ℝ} (hD : |D| ≤ |t|) :
    Goldbach.logHeight q (t-D) ≤ 2*Goldbach.logHeight q t := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hScale : 2+|t-D| ≤ 2*(2+|t|) := by linarith [abs_sub t D]
  have h := Real.log_le_log (show 0 < 2*(q:ℝ)*(2+|t-D|) by positivity)
    ((mul_le_mul_of_nonneg_left hScale (show 0≤2*(q:ℝ) by positivity)).trans_eq
      (show (2*(q:ℝ))*(2*(2+|t|)) = 2*(2*(q:ℝ)*(2+|t|)) by ring))
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)] at h
  have H : Real.log (2:ℝ) ≤ Goldbach.logHeight q t := by linarith [Real.log_two_lt_d9,Goldbach.logHeight_ge_one q t]
  change Goldbach.logHeight q (t-D) ≤ 2*Goldbach.logHeight q t
  change Goldbach.logHeight q (t-D) ≤ Real.log 2 + Goldbach.logHeight q t at h
  linarith

theorem shifted_left_eq (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (D t : ℝ) :
    BalancedShiftedContour.shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I) =
      Goldbach.contourLog χ (((9/20:ℝ):ℂ)+((t-D:ℝ):ℂ)*I) := by
  unfold BalancedShiftedContour.shiftedLog
  congr 1
  push_cast
  ring

theorem continuous_shifted_left (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    (hGRH : Goldbach.GRH) :
    Continuous (fun t : ℝ => BalancedShiftedContour.shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I)) := by
  have hEq : (fun t : ℝ => BalancedShiftedContour.shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I)) =
      (fun t : ℝ => Goldbach.contourLog χ (((9/20:ℝ):ℂ)+((t-D:ℝ):ℂ)*I)) :=
    funext (shifted_left_eq q χ D)
  have hC : Continuous (fun t : ℝ => Goldbach.contourLog χ (((9/20:ℝ):ℂ)+((t-D:ℝ):ℂ)*I)) :=
    (Goldbach.contourLog_continuous_left χ hGRH).comp (continuous_id.sub continuous_const)
  exact Eq.mp (congrArg (fun f : ℝ → ℂ => Continuous f) hEq.symm) hC

end BalancedShiftedTail

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace BalancedGenericLeft

private def ordinate (t : ℝ) : ℂ := ((9/20 : ℝ) : ℂ) + (t : ℂ) * I

private theorem ordinate_re (t : ℝ) : (ordinate t).re = 9/20 := by simp [ordinate]

private theorem ordinate_im (t : ℝ) : (ordinate t).im = t := by simp [ordinate]

private theorem ordinate_ne (t : ℝ) : ordinate t ≠ 0 := by
  intro hz
  have h := ordinate_re t
  rw [hz] at h
  norm_num at h

private def ratio (ell t : ℝ) : ℂ :=
  (Complex.exp (ordinate t * (ell : ℂ)) - 1) / ordinate t

private theorem ratio_bound {ell : ℝ} (he : 0 ≤ ell) (he1 : ell ≤ 1) (t : ℝ) :
    ‖ratio ell t‖ ≤ (5 * (Real.exp 1+1)) * min ell (1+|t|)⁻¹ := by
  have hExp (u : ℝ) (hu : u ≤ 1) :
      ‖Complex.exp (ordinate t * (u : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, ordinate_re]
    exact Real.exp_le_exp.mpr (by linarith)
  have hShort : ‖ratio ell t‖ ≤ Real.exp 1*ell := by
    have hI : (∫ u in (0:ℝ)..ell, Complex.exp (ordinate t * (u : ℂ))) = ratio ell t := by
      rw [integral_exp_mul_complex (ordinate_ne t)]
      simp [ratio]
    rw [← hI]
    simpa [abs_of_nonneg he] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ell)
        (C := Real.exp 1) (f := fun u => Complex.exp (ordinate t * (u : ℂ)))
        (fun u hu => by rw [uIoc_of_le he] at hu; exact hExp u (hu.2.trans he1)))
  have hRe : (9/20 : ℝ) ≤ ‖ordinate t‖ := by
    simpa [ordinate_re] using Complex.re_le_norm (ordinate t)
  have hIm : |t| ≤ ‖ordinate t‖ := by
    simpa [ordinate_im] using Complex.abs_im_le_norm (ordinate t)
  have hScale : 1+|t| ≤ 5*‖ordinate t‖ := by linarith
  have hLong : ‖ratio ell t‖ ≤ 5 * (Real.exp 1+1) / (1+|t|) := by
    unfold ratio
    rw [norm_div]
    calc
      _ ≤ (Real.exp 1+1) / ‖ordinate t‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by simpa using hExp ell he1)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (norm_pos_iff.mpr (ordinate_ne t)) (by positivity)).2
        calc
          _ ≤ (Real.exp 1+1) * (5*‖ordinate t‖) :=
            mul_le_mul_of_nonneg_left hScale (by positivity)
          _ = _ := by ring
  by_cases hh : ell ≤ (1+|t|)⁻¹
  · rw [min_eq_left hh]
    exact hShort.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_pos 1]) he)
  · rw [min_eq_right (le_of_not_ge hh), ← div_eq_mul_inv]
    exact hLong

private def integrand (G : ℝ → ℂ)
    (τ ell t : ℝ) : ℂ :=
  G t * (ordinate t * GoldbachSmoothing.kernel 1 τ (ordinate t)) *
    ratio ell t

private theorem integrand_continuous (G : ℝ → ℂ)
    (hG : Continuous G) {τ : ℝ} (hτ : 0 < τ) (ell : ℝ) :
    Continuous (integrand G τ ell) := by
  have hz : Continuous ordinate := by unfold ordinate; fun_prop
  have hK : Continuous (fun t => GoldbachSmoothing.kernel 1 τ (ordinate t)) :=
    (GoldbachSmoothing.kernel_analytic zero_lt_one hτ).continuousOn.comp_continuous hz
      (fun t => by change 0 < (ordinate t).re; norm_num [ordinate_re])
  have hRatio : Continuous (ratio ell) := by
    unfold ratio
    apply Continuous.div (g := ordinate) _ hz ordinate_ne
    fun_prop
  unfold integrand
  exact (hG.mul (hz.mul hK)).mul hRatio

private def truncated (G : ℝ → ℂ)
    (lo hi τ ell : ℝ) : ℝ → ℂ :=
  (Ioc lo hi).indicator (integrand G τ ell)

private theorem truncated_integrability (G : ℝ → ℂ)
    (hG : Continuous G) {τ : ℝ} (hτ : 0 < τ) (lo hi ell : ℝ) :
    Integrable (truncated G lo hi τ ell) ∧ MemLp (truncated G lo hi τ ell) 2 := by
  have hcont := integrand_continuous G hG hτ ell
  unfold truncated
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioc).2 hcont.integrableOn_Ioc
  · rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc lo hi)) :=
      ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hcIcc : ContinuousOn (integrand G τ ell) (Icc lo hi) := hcont.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcIcc
    apply MemLp.of_bound hcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)

private theorem truncated_bound (G : ℝ → ℂ)
    {Q : ℝ} (hQ : 1 ≤ Q) {τ ell A lo hi : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (he : 0 ≤ ell) (he1 : ell ≤ 1)
    (hLeft : ∀ t, ‖G t‖ ≤ A * Real.log (2 * Q * (2 + |t|))) (t : ℝ) :
    ‖truncated G lo hi τ ell t‖ ≤ (10*A*(Real.exp 1+1))*ShortWindowLogBound.coefficient Q ell t := by
  have hLog : 0 ≤ Real.log (2 * Q * (2 + |t|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
  unfold truncated
  by_cases ht : t ∈ Ioc lo hi
  · rw [indicator_of_mem ht, integrand, norm_mul, norm_mul]
    have hk := RelativePerronWindow.norm_relative_multiplier_le hτ hτ1
      (s := ordinate t) (by norm_num [ordinate_re]) (by norm_num [ordinate_re])
    calc
      _ ≤ (A*Real.log (2 * Q * (2 + |t|)))*2*((5*(Real.exp 1+1))*min ell (1+|t|)⁻¹) :=
        mul_le_mul (mul_le_mul (hLeft t) hk (norm_nonneg _) (mul_nonneg hA hLog))
          (ratio_bound he he1 t) (norm_nonneg _) (by positivity)
      _ = _ := by unfold ShortWindowLogBound.coefficient; ring
  · rw [indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg
      (le_min he (by positivity)) hLog)

def leftWindow (G : ℝ → ℂ)
    (lo hi τ ell x : ℝ) : ℂ :=
  ∫ t in lo..hi, G t *
    (RelativePerronWindow.relativeKernel τ (x * Real.exp ell) (ordinate t) -
      RelativePerronWindow.relativeKernel τ x (ordinate t))

private theorem cpow_ordinate {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x:ℂ) ^ ordinate t = ((x^(9/20 : ℝ):ℝ):ℂ) *
      Complex.exp (((t * Real.log x : ℝ):ℂ)*I) := by
  have hce : Complex.log (x:ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), hce,
    Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold ordinate
  push_cast
  ring

theorem leftWindow_eq_phase (G : ℝ → ℂ)
    {lo hi τ ell x : ℝ} (hlohi : lo ≤ hi) (hτ : 0 < τ) (hx : 0 < x) :
    leftWindow G lo hi τ ell x = ((x ^ (9/20 : ℝ) : ℝ) : ℂ) *
      ShortWindowVerticalMean.verticalPhase (truncated G lo hi τ ell) (Real.log x) := by
  unfold leftWindow ShortWindowVerticalMean.verticalPhase
  rw [intervalIntegral.integral_of_le hlohi, ← integral_indicator measurableSet_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioc lo hi
  · rw [indicator_of_mem ht, truncated, indicator_of_mem ht, integrand,
      RelativePerronWindow.relativeKernel_difference hx hτ (by norm_num [ordinate_re]),
      cpow_ordinate hx]
    unfold ratio
    ring
  · simp [truncated, ht]

theorem leftWindow_mean_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ (G : ℝ → ℂ),
      Continuous G → ∀ (A lo hi τ ell X : ℝ), 0 ≤ A → lo ≤ hi →
      0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∀ t, ‖G t‖ ≤ A * Real.log (2 * Q * (2 + |t|))) →
      (∫ x in X..3*X, ‖leftWindow G lo hi τ ell x‖ ^ 2) ≤
        C * ((3*X) ^ (19/10 : ℝ) * (2 * Real.pi) *
          ((10*A*(Real.exp 1+1))^2 * ell * Real.log (4*Q/ell)^2)) := by
  obtain ⟨C, hC, hlog⟩ := ShortWindowLogBound.coefficient_integral_le
  refine ⟨C, hC, ?_⟩
  intro Q hQ G hG A lo hi τ ell X hA hlohi hτ hτ1 he he1 hX hLeft
  let f := truncated G lo hi τ ell
  let D := 10*A*(Real.exp 1+1)
  obtain ⟨hf, hf₂⟩ := truncated_integrability G hG hτ lo hi ell
  have hP := ShortWindowVerticalMean.physical_vertical_mean hf hf₂ hX
    (show 0 ≤ (9/20 : ℝ) by norm_num)
  have hEq : (∫ x in X..3*X, ‖leftWindow G lo hi τ ell x‖^2) =
      ∫ x in X..3*X, x ^ (2*(9/20:ℝ)) * ‖ShortWindowVerticalMean.verticalPhase f (Real.log x)‖^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc X (3*X) := by simpa [uIcc_of_le (show X ≤ 3*X by linarith)] using hx
    have hx0 := hX.trans_le hx'.1
    change ‖leftWindow G lo hi τ ell x‖^2 =
      x^(2*(9/20:ℝ))*‖ShortWindowVerticalMean.verticalPhase f (Real.log x)‖^2
    rw [leftWindow_eq_phase G hlohi hτ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), mul_pow, ← Real.rpow_natCast (x^(9/20:ℝ)) 2,
      ← Real.rpow_mul hx0.le, mul_comm (9/20 : ℝ)]
    norm_num [f]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI : (∫ t:ℝ, ‖f t‖^2) ≤ D^2 * (∫ t:ℝ, ShortWindowLogBound.coefficient Q ell t ^ 2) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => sq_nonneg ‖f t‖)
      ((ShortWindowLogBound.coefficient_square_integrable hQ he he1).const_mul _)
    refine Filter.Eventually.of_forall fun t => ?_
    have hb := truncated_bound G hQ (lo := lo) (hi := hi) hA hτ hτ1 he.le he1 hLeft t
    have hLog : 0 ≤ Real.log (2 * Q * (2 + |t|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
    have hPos : 0 ≤ D * ShortWindowLogBound.coefficient Q ell t :=
      mul_nonneg hD (mul_nonneg (le_min he.le (by positivity)) hLog)
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) hPos).2 hb
  rw [hEq]
  calc
    _ ≤ (3*X)^(19/10:ℝ) * (2*Real.pi) * (∫ t:ℝ, ‖f t‖^2) := by
      norm_num at hP ⊢
      exact hP
    _ ≤ (3*X)^(19/10:ℝ) * (2*Real.pi) * (D^2*(C*ell*Real.log (4*Q/ell)^2)) :=
      mul_le_mul_of_nonneg_left
        (hI.trans (mul_le_mul_of_nonneg_left (hlog Q ell hQ he he1) (sq_nonneg D))) (by positivity)
    _ = _ := by dsimp [D]; ring

open FourierTransform
open scoped FourierTransform

theorem leftWindow_continuousOn (G : ℝ → ℂ)
    (hG : Continuous G) {lo hi τ ell : ℝ} (hlohi : lo ≤ hi) (hτ : 0 < τ) :
    ContinuousOn (leftWindow G lo hi τ ell) (Ioi (0:ℝ)) := by
  let f := truncated G lo hi τ ell
  have hf : Integrable f := (truncated_integrability G hG hτ lo hi ell).1
  have hOrd := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hPhase : Continuous (ShortWindowVerticalMean.verticalPhase f) := by
    rw [show ShortWindowVerticalMean.verticalPhase f =
      (fun u : ℝ => (𝓕 f) (u / (-(2 * Real.pi)))) from
        funext (ShortWindowVerticalMean.verticalPhase_eq_fourier f)]
    exact hOrd.comp (by fun_prop)
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0 < x from hx).ne'
  have hRealPow : ContinuousOn (fun x : ℝ => x ^ (9/20:ℝ)) (Ioi (0:ℝ)) :=
    continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (by norm_num)
  have hPow : ContinuousOn (fun x : ℝ => ((x ^ (9/20:ℝ) : ℝ) : ℂ)) (Ioi (0:ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hRealPow
  apply (hPow.mul (hPhase.comp_continuousOn hLog)).congr
  intro x hx
  simpa only [Pi.mul_apply, Function.comp_def, f] using
    leftWindow_eq_phase G hlohi hτ hx

end BalancedGenericLeft


open Complex DirichletCharacter Finset MeasureTheory Set
open scoped Interval Classical

noncomputable section

namespace BalancedShiftedZeros

open ShortWindowDirichletZeros

def translate (T : ℝ) : ℂ ↪ ℂ :=
  ⟨fun z => z + (T : ℂ) * I, fun _ _ h => add_right_cancel h⟩

@[simp] theorem translate_im (T : ℝ) (z : ℂ) : (translate T z).im = z.im + T := by
  change (z + (T : ℂ) * I).im = z.im + T
  simp

@[simp] theorem translate_re (T : ℝ) (z : ℂ) : (translate T z).re = z.re := by
  change (z + (T : ℂ) * I).re = z.re
  simp

def inverseMultiplicity (m : ℂ → ℕ) (T : ℝ) (z : ℂ) : ℕ := m (z - (T : ℂ) * I)

@[simp] theorem inverseMultiplicity_translate (m : ℂ → ℕ) (T : ℝ) (z : ℂ) :
    inverseMultiplicity m T (translate T z) = m z := by
  change m (z + (T : ℂ) * I - (T : ℂ) * I) = m z
  rw [add_sub_cancel_right]

def zeroDifference (Z : Finset ℂ) (m : ℂ → ℕ) (T τ ell x : ℝ) : ℂ :=
  ∑ z ∈ Z, (m z : ℂ) *
    (RelativePerronWindow.relativeKernel τ (x * Real.exp ell) (translate T z) -
     RelativePerronWindow.relativeKernel τ x (translate T z))

theorem zeroDifference_eq_map (Z : Finset ℂ) (m : ℂ → ℕ) (T τ ell x : ℝ) :
    zeroDifference Z m T τ ell x =
      ShortWindowDirichletZeros.zeroDifference (Z.map (translate T)) (inverseMultiplicity m T) τ ell x := by
  unfold zeroDifference ShortWindowDirichletZeros.zeroDifference
  rw [sum_map]
  simp only [inverseMultiplicity_translate]

theorem translated_count (Z : Finset ℂ) (m : ℂ → ℕ) (T t : ℝ) :
    ((tagged (Z.map (translate T)) (inverseMultiplicity m T)).filter
      (fun i => |i.1.im - t| ≤ 1)).card =
    ((tagged Z m).filter (fun i => |i.1.im - (t - T)| ≤ 1)).card := by
  rw [card_tagged_filter _ _ (fun z : ℂ => |z.im - t| ≤ 1),
    card_tagged_filter _ _ (fun z : ℂ => |z.im - (t - T)| ≤ 1)]
  have hMap : (Z.map (translate T)).filter (fun z => |z.im - t| ≤ 1) =
      (Z.filter fun z => |z.im - (t - T)| ≤ 1).map (translate T) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hZ,hB⟩ := mem_filter.mp hp
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hZ
      refine mem_map.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,rfl⟩
      simpa only [translate_im, sub_sub_eq_add_sub] using hB
    · intro hp
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
      refine mem_filter.mpr ⟨mem_map.mpr ⟨z,(mem_filter.mp hz).1,rfl⟩,?_⟩
      simpa only [translate_im, sub_sub_eq_add_sub] using (mem_filter.mp hz).2
  rw [hMap, sum_map]
  simp only [inverseMultiplicity_translate]

theorem zeroDifference_continuousOn (Z : Finset ℂ) (m : ℂ → ℕ) (T : ℝ) {τ ell : ℝ}
    (hτ : 0 < τ) (hline : ∀ z ∈ Z, z.re = 1/2) :
    ContinuousOn (zeroDifference Z m T τ ell) (Ioi (0:ℝ)) := by
  have hOther : ContinuousOn
      (ShortWindowDirichletZeros.zeroDifference (Z.map (translate T)) (inverseMultiplicity m T) τ ell)
      (Ioi (0:ℝ)) := by
    apply ShortWindowDirichletZeros.zeroDifference_continuousOn _ _ hτ
    intro ρ hρ
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hρ
    simpa only [translate_re] using hline z hz
  have hEq := funext (zeroDifference_eq_map Z m T τ ell)
  exact hEq.symm ▸ hOther

theorem uniform_dirichlet_finite_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (W : ℝ), 1 ≤ W → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ W+1) →
      ∀ (T τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..2*X, ‖zeroDifference Z (multiplicity χ) T τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(W+4))^2 := by
  obtain ⟨D, hD, hCount⟩ := uniform_tagged_zero_count hGRH
  let C₀ := 4 * Real.exp 1 * (24*ShortWindowSpectralMean.gaussianMass) *
    (6*(Real.exp (1/2)+1))^2*36*D^2
  have hMass : 0 ≤ ShortWindowSpectralMean.gaussianMass := by
    unfold ShortWindowSpectralMean.gaussianMass
    positivity
  refine ⟨C₀+1, by dsimp [C₀]; positivity, ?_⟩
  intro q _ χ W hW Z hZ T τ ell X hτ hτ1 he he1 hX
  let L := Real.log (2*(q:ℝ)*(W+4))
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  have hline : ∀ ρ ∈ Z.map (translate T), ρ.re = 1/2 := by
    intro ρ hρ
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hρ
    simpa only [translate_re] using (hZ z hz).1
  have hC (t : ℝ) :
      (((tagged (Z.map (translate T)) (inverseMultiplicity (multiplicity χ) T)).filter
        (fun i => |i.1.im-t| ≤ 1)).card : ℝ) ≤ D * L := by
    rw [translated_count]
    exact hCount q χ W hW Z hZ (t-T)
  simp_rw [zeroDifference_eq_map]
  have hh := physical_critical_mean (Z.map (translate T)) (inverseMultiplicity (multiplicity χ) T)
    (B := D*L) (mul_nonneg hD.le hL) hτ hτ1 he he1 hX hline hC
  refine hh.trans ?_
  calc
    _ = C₀*X^2*ell*L^2 := by dsimp only [C₀]; ring
    _ ≤ _ := by gcongr; linarith

theorem uniform_dirichlet_finite_mean_three (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ (D τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..3*X, ‖zeroDifference Z (multiplicity χ) D τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(T+4))^2 := by
  obtain ⟨C, hC, hbound⟩ := uniform_dirichlet_finite_mean hGRH
  refine ⟨5*C, by positivity, ?_⟩
  intro q _ χ T hT Z hZ D τ ell X hτ hτ1 he he1 hX
  let g (x : ℝ) := ‖zeroDifference Z (multiplicity χ) D τ ell x‖^2
  have hg : ContinuousOn g (Ioi (0:ℝ)) :=
    (zeroDifference_continuousOn Z (multiplicity χ) D hτ (fun z hz => (hZ z hz).1)).norm.pow 2
  have hint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (hg.mono (show Icc a b ⊆ Ioi (0 : ℝ) from fun x hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  have h2X : 0 < 2*X := by positivity
  have h12 : X ≤ 2*X := by linarith
  have h23 : 2*X ≤ 3*X := by linarith
  have h24 : 2*X ≤ 2*(2*X) := by linarith
  have h34 : 3*X ≤ 2*(2*X) := by linarith
  have hfirst := hbound q χ T hT Z hZ D τ ell X hτ hτ1 he he1 hX
  have hsecond := hbound q χ T hT Z hZ D τ ell (2*X) hτ hτ1 he he1 h2X
  change (∫ x in X..3*X, g x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hX h12) (hint h2X h23)]
  have hsub : (∫ x in 2*X..3*X, g x) ≤ ∫ x in 2*X..2*(2*X), g x :=
    intervalIntegral.integral_mono_interval le_rfl h23 h34
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hint h2X h24)
  exact (add_le_add hfirst (hsub.trans hsecond)).trans_eq (by ring)

end BalancedShiftedZeros


open Complex Finset MeasureTheory Set
open scoped Interval

noncomputable section

namespace BalancedShiftedSmoothed

open RelativePerronWindow BalancedShiftedContour BalancedShiftedTail
open ShortWindowDirichletZeros (multiplicity)

def pole (D : ℝ) : ℂ := 1 + (D : ℂ) * I

def leftLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ) (t : ℝ) : ℂ :=
  shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I)

def smoothed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D τ x : ℝ) : ℂ :=
  ∑' n, seriesCoefficient χ D n * GoldbachSmoothing.cutoff x (x*τ) n

/-- The smoothed increment with the principal pole removed, multiplied by 2π. -/
def corrected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D τ ell x : ℝ) : ℂ :=
  (2*(Real.pi : ℂ)) *
    (smoothed χ D τ (x*Real.exp ell) - smoothed χ D τ x - Goldbach.principalFlag χ *
      (relativeKernel τ (x*Real.exp ell) (pole D) - relativeKernel τ x (pole D)))

private theorem smoothed_eq_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : ℝ) {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    (2*(Real.pi : ℂ))*smoothed χ D τ x = ∫ t : ℝ, rightIntegrand χ D x (x*τ) t := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2*(Real.pi:ℂ))*((1/(2*Real.pi):ℝ):ℂ) = 1 := by
    push_cast
    field_simp [hπ]
  unfold smoothed
  rw [mellin_shifted_cutoff χ D hx (mul_pos hx hτ),Complex.real_smul,←mul_assoc,hc,one_mul]

private theorem right_interval_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (lo hi : ℝ) :
    IntervalIntegrable (rightIntegrand χ D x h) volume lo hi :=
  (integrable_rightIntegrand χ D hx hh).intervalIntegrable

set_option maxHeartbeats 1400000 in
/-- One common rectangle gives the smoothed increment with a uniformly bounded omitted part. -/
theorem exists_smoothed_decomposition (hGRH : Goldbach.GRH) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 →
      ∃ lo hi : ℝ, ∃ Z : Finset ℂ, lo ≤ hi ∧
        (∀ t : ℝ, ‖leftLog χ D t‖ ≤ A * Goldbach.logHeight q (t-D)) ∧
        (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ 2*X^4+1) ∧
        ∀ ell : ℝ, 0 < ell → ell ≤ 1 → ∀ x ∈ Icc X (3*X),
          ‖corrected χ D (1/X) ell x -
            BalancedGenericLeft.leftWindow (leftLog χ D) lo hi (1/X) ell x +
            (2*(Real.pi : ℂ))*BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D (1/X) ell x‖ ≤ R := by
  obtain ⟨A,B,hA,hB,hCommon⟩ := exists_shifted_rectangle hGRH
  obtain ⟨Tail,hTailPos,hTail⟩ := uniform_relative_right_tail
  let R := 2*Tail + 768*B*cubeBudget
  refine ⟨A,R,hA,by dsimp [R,cubeBudget]; positivity,?_⟩
  intro q _ χ D X hX hq hD
  have hX0 : 0 < X := by linarith
  have hX2 : 4 ≤ X^2 := (show (4:ℝ)=2^2 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hX 2)
  have hX4 : 4*X^2 ≤ X^4 :=
    (mul_le_mul_of_nonneg_right hX2 (sq_nonneg X)).trans_eq (by ring)
  have hW : |D|+2 ≤ X^4 := by linarith
  obtain ⟨hLeft,hTchoose⟩ := hCommon q χ D
  obtain ⟨lo,hlo,hi,hhi,Z,hZ,hL,hH,hRect⟩ := hTchoose (X^4) hW
  have hLH : lo ≤ hi := by linarith [hlo.2,hhi.1]
  have hZactual : ∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ 2*X^4+1 := by
    intro z hz
    obtain ⟨hr,hzero,hlow,hup⟩ := hZ z hz
    exact ⟨hr,hzero,abs_le.mpr ⟨by linarith [hlo.1,le_abs_self D],
      by linarith [hhi.2,neg_abs_le D]⟩⟩
  refine ⟨lo,hi,Z,hLH,hLeft,hZactual,?_⟩
  intro ell he he1 x hx
  let τ := 1/X
  let y := x * Real.exp ell
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hWidth (z : ℝ) : z*τ=z/X := by simp only [τ,div_eq_mul_inv,one_mul]
  have hx0 := hX0.trans_le hx.1
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hyL : X ≤ y := by
    have hexp : 1 ≤ Real.exp ell := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr he.le
    exact hx.1.trans (by simpa only [y,mul_one] using mul_le_mul_of_nonneg_left hexp hx0.le)
  have hxR : x ≤ (3*Real.exp 1)*X := by
    have h1 : 1 ≤ Real.exp 1 := by simpa using Real.exp_le_exp.mpr (by norm_num : (0:ℝ)≤1)
    exact hx.2.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤3*X by positivity)])
  have hyR : y ≤ (3*Real.exp 1)*X := by
    dsimp only [y]
    calc
      _ ≤ (3*X)*Real.exp 1 := mul_le_mul hx.2 (Real.exp_le_exp.mpr he1)
        (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  let K (s : ℂ) := relativeKernel τ y s - relativeKernel τ x s
  have hK : AnalyticOnNhd ℂ K {s : ℂ | 0 < s.re} :=
    (relativeKernel_analytic hy0 hτ).sub (relativeKernel_analytic hx0 hτ)
  let H (t : ℝ) := horizontalWindow χ D x (x*τ) y (y*τ) t
  let tail (z : ℝ) := (∫ t : ℝ, rightIntegrand χ D z (z*τ) t) -
    ∫ t in lo..hi, rightIntegrand χ D z (z*τ) t
  have hCut :
      (∫ t in lo..hi, rightIntegrand χ D y (y*τ) t) -
        (∫ t in lo..hi, rightIntegrand χ D x (x*τ) t) =
      ∫ t in lo..hi, shiftedLog χ D (2+(t:ℂ)*I) * K (2+(t:ℂ)*I) := by
    rw [← intervalIntegral.integral_sub (right_interval_integrable χ D hy0 (mul_pos hy0 hτ) lo hi)
      (right_interval_integrable χ D hx0 (mul_pos hx0 hτ) lo hi)]
    apply intervalIntegral.integral_congr
    intro t _
    change shiftedLog χ D (2+(t:ℂ)*I) * GoldbachSmoothing.kernel y (y*τ) (2+(t:ℂ)*I) -
      shiftedLog χ D (2+(t:ℂ)*I) * GoldbachSmoothing.kernel x (x*τ) (2+(t:ℂ)*I) = _
    unfold K relativeKernel
    simp only [mul_sub]
  have hRect' : (∫ t in lo..hi, shiftedLog χ D (2+(t:ℂ)*I) * K (2+(t:ℂ)*I)) =
      BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell x +
      (2*(Real.pi:ℂ)) * (Goldbach.principalFlag χ * K (pole D) - BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell x) +
      I * (H lo - H hi) := hRect K hK
  have hCorrected : corrected χ D τ ell x =
      (∫ t : ℝ, rightIntegrand χ D y (y*τ) t) -
      (∫ t : ℝ, rightIntegrand χ D x (x*τ) t) -
      (2*(Real.pi:ℂ))*Goldbach.principalFlag χ*K (pole D) := by
    rw [← smoothed_eq_right χ D hy0 hτ, ← smoothed_eq_right χ D hx0 hτ]
    unfold corrected
    change (2*(Real.pi:ℂ)) *
      (smoothed χ D τ y - smoothed χ D τ x - Goldbach.principalFlag χ*K (pole D)) = _
    ring
  have hE : corrected χ D τ ell x - BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell x +
      (2*(Real.pi:ℂ))*BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell x =
      (tail y-tail x) + I*(H lo-H hi) := by
    rw [hCorrected]
    have hsplit :
        (∫ t : ℝ, rightIntegrand χ D y (y*τ) t) - (∫ t : ℝ, rightIntegrand χ D x (x*τ) t) =
          ((∫ t in lo..hi, rightIntegrand χ D y (y*τ) t) -
            ∫ t in lo..hi, rightIntegrand χ D x (x*τ) t) + (tail y-tail x) := by
      unfold tail
      abel
    rw [hsplit,hCut,hRect']
    ring
  have hTailX : ‖tail x‖ ≤ Tail := by
    simpa only [tail,hWidth] using hTail q χ D X x lo hi hX hx.1 hxR hlo.2 hhi.1
  have hTailY : ‖tail y‖ ≤ Tail := by
    simpa only [tail,hWidth] using hTail q χ D X y lo hi hX hyL hyR hlo.2 hhi.1
  have hAbslo : X^4 ≤ |lo| := (show X^4≤ -lo by linarith [hlo.2]).trans (neg_le_abs lo)
  have hAbshi : X^4 ≤ |hi| := hhi.1.trans (le_abs_self hi)
  have hAdjust (t : ℝ) (ht : X^4 ≤ |t|)
      (h : ∀ σ ∈ Icc (9/20:ℝ) 2, ‖shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        B * Goldbach.logHeight q (t-D)^2) :
      ∀ σ ∈ Icc (9/20:ℝ) 2, ‖shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        (4*B) * Goldbach.logHeight q t^2 := by
    intro σ hσ
    have hhD : |D| ≤ |t| := hD.trans ((by linarith : X^2 ≤ X^4).trans ht)
    have hp : 0 ≤ Goldbach.logHeight q (t-D) := (Goldbach.logHeight_ge_one q _).trans' (by norm_num)
    have hsq := pow_le_pow_left₀ hp (logHeight_mellin_le_twice q hhD) 2
    exact (h σ hσ).trans ((mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (by ring))
  have hBot : ‖H lo‖ ≤ 384*B*cubeBudget := by
    simpa only [H,hWidth,show (384*B:ℝ)=96*(4*B) by ring] using
      horizontalWindow_bound χ D hX hq hx.1 hxR hyL hyR
        (show 0≤4*B by positivity) hAbslo (hAdjust lo hAbslo hL)
  have hTop : ‖H hi‖ ≤ 384*B*cubeBudget := by
    simpa only [H,hWidth,show (384*B:ℝ)=96*(4*B) by ring] using
      horizontalWindow_bound χ D hX hq hx.1 hxR hyL hyR
        (show 0≤4*B by positivity) hAbshi (hAdjust hi hAbshi hH)
  change ‖corrected χ D τ ell x - BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell x +
      (2*(Real.pi:ℂ))*BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell x‖ ≤ R
  rw [hE]
  calc
    _ ≤ ‖tail y-tail x‖ + ‖I*(H lo-H hi)‖ := norm_add_le _ _
    _ ≤ (‖tail y‖+‖tail x‖)+(‖H lo‖+‖H hi‖) := by
      rw [norm_mul,norm_I,one_mul]
      exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ _ := by dsimp [R]; linarith

private theorem mean_square_of_parts {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (F U V : ℝ → ℂ)
    (hU : IntervalIntegrable (fun x => ‖U x‖^2) volume a b)
    (hV : IntervalIntegrable (fun x => ‖V x‖^2) volume a b)
    (hE : ∀ x ∈ Icc a b, ‖F x-U x+(2*(Real.pi:ℂ))*V x‖ ≤ R) :
    (∫ x in a..b, ‖F x‖^2) ≤
      3*((∫ x in a..b, ‖U x‖^2)+(2*Real.pi)^2*(∫ x in a..b, ‖V x‖^2)+(b-a)*R^2) := by
  let c := (2*Real.pi : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcNorm : ‖(2*(Real.pi:ℂ))‖ = c := by
    norm_num [c,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  have hdom (x : ℝ) (hx : x ∈ Ioc a b) :
      ‖F x‖^2 ≤ 3*(‖U x‖^2+c^2*‖V x‖^2+R^2) := by
    let E := F x-U x+(2*(Real.pi:ℂ))*V x
    have hFp : F x = (E+U x) - (2*(Real.pi:ℂ))*V x := by dsimp [E]; ring
    have hn : ‖F x‖ ≤ R+‖U x‖+c*‖V x‖ := by
      rw [hFp]
      calc
        _ ≤ ‖E+U x‖+‖(2*(Real.pi:ℂ))*V x‖ := norm_sub_le _ _
        _ ≤ (‖E‖+‖U x‖)+c*‖V x‖ := by
          rw [norm_mul,hcNorm]
          exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by linarith [hE x (Ioc_subset_Icc_self hx)]
    have hsq : ‖F x‖^2 ≤ (R+‖U x‖+c*‖V x‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    have h1 := sq_nonneg (R - ‖U x‖)
    have h2 := sq_nonneg (R - c * ‖V x‖)
    have h3 := sq_nonneg (‖U x‖ - c * ‖V x‖)
    exact hsq.trans (by nlinarith)
  have hIConst : IntervalIntegrable (fun _ : ℝ => R^2) volume a b := intervalIntegrable_const
  have hI := ((hU.add (hV.const_mul (c^2))).add hIConst).const_mul (3:ℝ)
  have hIne : (∫ x in a..b, ‖F x‖^2) ≤ ∫ x in a..b, 3*(‖U x‖^2+c^2*‖V x‖^2+R^2) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hI.1 ((ae_restrict_mem measurableSet_Ioc).mono hdom)
  refine hIne.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hU.add (hV.const_mul (c^2))) hIConst,
    intervalIntegral.integral_add hU (hV.const_mul (c^2)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- The smoothed short-window mean square, uniform in the modulus and the character. -/
theorem uniform_smoothed_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X ell : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 → 0 < ell → 1/(6*X) ≤ ell → ell ≤ 1 →
      (∫ x in X..3*X, ‖corrected χ D (1/X) ell x‖^2) ≤
        C*X^2*ell*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨A,R,hA,hR,hDec⟩ := exists_smoothed_decomposition hGRH
  obtain ⟨CZ,hCZ,hZero⟩ := BalancedShiftedZeros.uniform_dirichlet_finite_mean_three hGRH
  obtain ⟨CL,hCL,hLeft⟩ := BalancedGenericLeft.leftWindow_mean_bound
  let AL := CL*(9*(2*Real.pi)*(10*A*(Real.exp 1+1))^2*16)
  let AZ := (2*Real.pi)^2*(16*CZ)
  let AR := 12*R^2
  refine ⟨3*(AL+AZ+AR),by dsimp [AL,AZ,AR]; positivity,?_⟩
  intro q _ χ D X ell hX hqx hD he heLow he1
  obtain ⟨lo,hi,Z,hLH,hLeftLog,hZ,hE⟩ := hDec q χ D X hX hqx hD
  let L := Real.log (24*(q:ℝ)*X)
  let τ := 1/X
  let U := BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell
  let V := BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell
  have hX0 : 0 < X := by linarith
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := (div_le_iff₀ hX0).2 (by linarith)
  have hX3 : X ≤ 3*X := by linarith
  have hT : (1:ℝ) ≤ 2*X^4 := by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ X by linarith) (n:=4)]
  have hScale : 1 ≤ (6*X)*ell := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ)<6*X)).mp heLow
    simpa only [mul_comm] using h
  have hL1 : 1 ≤ L := by
    have hArg : 2*(q:ℝ)*(2+|X|) ≤ 24*(q:ℝ)*X := by
      rw [abs_of_pos hX0]
      have h : 2+X ≤ 12*X := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(q:ℝ) by positivity)]
    exact (Goldbach.logHeight_ge_one q X).trans (Real.log_le_log (by positivity) hArg)
  have hL0 : 0 ≤ L := by linarith
  let Q : ℝ := (q:ℝ)*(2+|D|)
  have hQ : 1 ≤ Q := by
    change 1 ≤ (q:ℝ)*(2+|D|)
    nlinarith [abs_nonneg D, mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg D)]
  have hF : Continuous (leftLog χ D) := continuous_shifted_left q χ D hGRH
  have hLeftBound (t : ℝ) : ‖leftLog χ D t‖ ≤ A * Real.log (2*Q*(2+|t|)) :=
    (hLeftLog t).trans (mul_le_mul_of_nonneg_left (logHeight_mellin_le q D t) hA.le)
  have hLeftLog0 : 0 ≤ Real.log (4*Q/ell) :=
    Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))
  have hLeftLogL : Real.log (4*Q/ell) ≤ 4*L := by
    have hInv : 1/ell ≤ 6*X := (div_le_iff₀ he).2 (by nlinarith only [hScale])
    have hX2 : (2:ℝ) ≤ X^2 := by nlinarith [sq_nonneg (X-2)]
    have hQcap : Q ≤ 2*(q:ℝ)*X^2 := by
      dsimp only [Q]
      calc
        _ ≤ (q:ℝ)*(2*X^2) := mul_le_mul_of_nonneg_left (by linarith) hq0
        _ = _ := by ring
    have hcap : 4*Q/ell ≤ 48*(q:ℝ)*X^3 := calc
      _ = (4*Q)*(1/ell) := by ring
      _ ≤ (4*(2*(q:ℝ)*X^2))*(6*X) := by gcongr
      _ = _ := by ring
    have hdom : 48*(q:ℝ)*X^3 ≤ (24*(q:ℝ)*X)^4 := by
      have hA0 : 2 ≤ 24*(q:ℝ) := by linarith
      have hA1 : 1 ≤ 24*(q:ℝ)*X := by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hX)]
      calc
        _ ≤ (24*(q:ℝ)*X)^3 := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            _ = 2*(24*(q:ℝ)) := by ring
            _ ≤ (24*(q:ℝ))*(24*(q:ℝ)) :=
              mul_le_mul_of_nonneg_right hA0 (by positivity)
            _ = (24*(q:ℝ))^2 := by ring
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ _ := pow_le_pow_right₀ hA1 (by decide)
    have h := Real.log_le_log (show 0 < 4*Q/ell by positivity) (hcap.trans hdom)
    simpa only [L,Real.log_pow,Nat.cast_ofNat] using h
  have hZeroLog0 : 0 ≤ Real.log (2*(q:ℝ)*(2*X^4+4)) := by
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  have hX4 : 4 ≤ X^4 := by
    exact (show (4:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hX 4)
  have hZeroArg : 2*(q:ℝ)*(2*X^4+4) ≤ (24*(q:ℝ)*X)^4 := by
    calc
      _ ≤ (6*(q:ℝ))*X^4 := by
        have hh := mul_le_mul_of_nonneg_left (add_le_add_left hX4 (X^4)) (show 0 ≤ 2*(q:ℝ) by positivity)
        nlinarith
      _ ≤ (6*(q:ℝ))^4 * X^4 :=
        mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤6*(q:ℝ) by linarith) (by norm_num : 1≤4))
          (by positivity)
      _ = (6*(q:ℝ)*X)^4 := by ring
      _ ≤ _ := by
        have hxq : (6*(q:ℝ)*X) ≤ 24*(q:ℝ)*X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 24) hq0) hX0.le
        exact pow_le_pow_left₀ (by positivity) hxq 4
  have hZeroLogL : Real.log (2*(q:ℝ)*(2*X^4+4)) ≤ 4*L := by
    have h := Real.log_le_log (by positivity : 0 < 2*(q:ℝ)*(2*X^4+4)) hZeroArg
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using h
  have hPow : (3*X) ^ (19/10 : ℝ) ≤ 9*X^2 := by
    calc
      _ ≤ (3*X)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := by
        rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
        ring
  have hLbound : (∫ x in X..3*X, ‖U x‖^2) ≤ AL*X^2*ell*L^2 := by
    refine (hLeft Q hQ (leftLog χ D) hF A lo hi τ ell X hA.le hLH hτ hτ1 he he1 hX0 hLeftBound).trans ?_
    have hS := (sq_le_sq₀ hLeftLog0 (show 0≤4*L by positivity)).2 hLeftLogL
    calc
      _ ≤ CL*((9*X^2)*(2*Real.pi)*((10*A*(Real.exp 1+1))^2*ell*(4*L)^2)) := by
        gcongr
      _ = _ := by dsimp [AL]; ring
  have hZbound : (2*Real.pi)^2*(∫ x in X..3*X, ‖V x‖^2) ≤ AZ*X^2*ell*L^2 := by
    have h := hZero q χ (2*X^4) hT Z hZ D τ ell X hτ hτ1 he he1 hX0
    have hS := (sq_le_sq₀ hZeroLog0 (by positivity : 0≤4*L)).2 hZeroLogL
    calc
      _ ≤ (2*Real.pi)^2*(CZ*X^2*ell*(4*L)^2) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left hS (show 0 ≤ CZ*X^2*ell by positivity))) (sq_nonneg _)
      _ = _ := by dsimp [AZ]; ring
  have hErr : (3*X-X)*R^2 ≤ AR*X^2*ell*L^2 := by
    have hLsq : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
    have hSize : (3*X-X) ≤ 12*X^2*ell := by
      nlinarith [mul_le_mul_of_nonneg_left hScale (show 0≤2*X by positivity)]
    calc
      _ ≤ (12*X^2*ell)*R^2 := mul_le_mul_of_nonneg_right hSize (sq_nonneg _)
      _ = AR*X^2*ell*1 := by dsimp [AR]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLsq (by dsimp [AR]; positivity)
  have hSub : Icc X (3*X) ⊆ Ioi (0:ℝ) := fun x hx => hX0.trans_le hx.1
  have hIU : IntervalIntegrable (fun x => ‖U x‖^2) volume X (3*X) :=
    (((BalancedGenericLeft.leftWindow_continuousOn (leftLog χ D) hF hLH hτ).norm.pow 2).mono hSub)
      |>.intervalIntegrable_of_Icc hX3
  have hIV : IntervalIntegrable (fun x => ‖V x‖^2) volume X (3*X) :=
    (((BalancedShiftedZeros.zeroDifference_continuousOn Z (multiplicity χ) D hτ (fun z hz => (hZ z hz).1)).norm.pow 2).mono hSub)
      |>.intervalIntegrable_of_Icc hX3
  have h := mean_square_of_parts hX3 hR.le (corrected χ D τ ell) U V hIU hIV (hE ell he he1)
  refine h.trans ?_
  calc
    _ ≤ 3*(AL*X^2*ell*L^2 + AZ*X^2*ell*L^2 + AR*X^2*ell*L^2) := by
      nlinarith [hLbound,hZbound,hErr]
    _ = _ := by ring


end BalancedShiftedSmoothed

open Complex MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

namespace BalancedShiftedFixedSmoothed

open BalancedShiftedSmoothed ShortWindowScaleTransfer RelativePerronWindow

theorem smoothed_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : ContinuousOn (smoothed χ D τ) (Ioi (0:ℝ)) := by
  intro x hx
  have hx0 : 0 < x := hx
  let N := ⌊2*x*(1+τ)⌋₊
  let f (y : ℝ) : ℂ := ∑ n ∈ Finset.range (N+1),
    BalancedShiftedContour.seriesCoefficient χ D n * GoldbachSmoothing.cutoff y (y*τ) n
  have hEach (n : ℕ) : ContinuousAt
      (fun y : ℝ => GoldbachSmoothing.cutoff y (y*τ) n) x := by
    unfold GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact Complex.ofReal_ne_zero.mpr (mul_pos hx0 hτ).ne'
  have hf : ContinuousAt f x := by
    unfold f
    fun_prop
  have hEq : f =ᶠ[𝓝 x] smoothed χ D τ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (0:ℝ) (2*x) from ⟨hx0,by linarith⟩)]
      with y hy
    symm
    unfold smoothed f
    apply tsum_eq_sum
    intro n hn
    have hN : (N:ℝ)+1 ≤ (n:ℝ) := by
      have hNat : N+1 ≤ n := by simpa only [Finset.mem_range,not_lt] using hn
      exact_mod_cast hNat
    have hTop : 2*x*(1+τ) < (N:ℝ)+1 := Nat.lt_floor_add_one _
    have hCut : y+y*τ ≤ 2*x*(1+τ) := by
      have h := mul_le_mul_of_nonneg_right hy.2.le (show 0≤1+τ by linarith)
      nlinarith
    rw [GoldbachSmoothing.cutoff_eq_zero (mul_nonneg hy.1.le hτ.le)
      (hCut.trans (hTop.le.trans hN)),mul_zero]
  exact (hf.congr hEq).continuousWithinAt

theorem relativePole_continuousOn (D : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun x : ℝ => relativeKernel τ x (pole D)) (Ioi (0:ℝ)) := by
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0<x from hx).ne'
  have hC : ContinuousOn (fun x : ℝ =>
      Complex.exp (pole D * (Real.log x : ℂ)) * GoldbachSmoothing.kernel 1 τ (pole D))
      (Ioi (0:ℝ)) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLog))).mul continuousOn_const
  refine hC.congr ?_
  intro x hx
  have hx0 : 0 < x := hx
  have hRe : 0 < (pole D).re := by simp [pole]
  change relativeKernel τ x (pole D) =
    Complex.exp (pole D * (Real.log x : ℂ)) * GoldbachSmoothing.kernel 1 τ (pole D)
  rw [relativeKernel_eq hx0 hτ hRe, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
    ← Complex.ofReal_log hx0.le, mul_comm (Real.log x : ℂ) (pole D)]

private def centered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D τ x : ℝ) : ℂ :=
  let y := max x 1
  smoothed χ D τ y - Goldbach.principalFlag χ * relativeKernel τ y (pole D)

private theorem centered_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : Continuous (centered χ D τ) := by
  have hm : Continuous (fun x : ℝ => max x 1) := continuous_id.max continuous_const
  have hY (x : ℝ) : max x 1 ∈ Ioi (0:ℝ) :=
    zero_lt_one.trans_le (le_max_right x 1)
  have hs := (smoothed_continuousOn χ D hτ).comp_continuous hm hY
  unfold centered
  have hc := (relativePole_continuousOn D hτ).comp_continuous hm hY
  exact hs.sub (continuous_const.mul hc)

private theorem corrected_eq_relative_increment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {τ x δ : ℝ} (hτ : 0 < τ) (hx : 1 ≤ x) (hδ : 0 ≤ δ) :
    corrected χ D τ (Real.log (1+δ)) x =
      (2*(Real.pi:ℂ))*(centered χ D τ (x+x*δ)-centered χ D τ x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hP : 0 < 1+δ := by linarith
  have hE : Real.exp (Real.log (1+δ)) = 1+δ := Real.exp_log hP
  have hy : x * (1+δ) = x+x*δ := by ring
  have hy1 : 1 ≤ x+x*δ := by nlinarith [mul_nonneg hx0.le hδ]
  unfold corrected centered
  dsimp only
  rw [hE, hy,max_eq_left hy1,max_eq_left hx]
  ring

private theorem log_bounds_for_transfer {X h δ : ℝ} (hX : 0 < X) (hh : 1 ≤ h)
    (hδLo : h/(3*X) ≤ δ) (hδHi : δ ≤ 1) :
    0 < Real.log (1+δ) ∧ 1/(6*X) ≤ Real.log (1+δ) ∧ Real.log (1+δ) ≤ δ := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hδ : 0 < δ := (div_pos hh0 (by positivity)).trans_le hδLo
  have hP : 0 < 1+δ := by linarith
  have hLog := Real.one_sub_inv_le_log_of_pos hP
  have he : 1-(1+δ)⁻¹ = δ/(1+δ) := by
    field_simp [hP.ne']
    ring
  rw [he] at hLog
  have hl : δ/2 ≤ δ/(1+δ) := div_le_div_of_nonneg_left hδ.le hP (by linarith)
  have hu : 1/(6*X) ≤ δ/2 := by
    calc
      _ = (1/(3*X))/2 := by field_simp [hX.ne]; ring
      _ ≤ (h/(3*X))/2 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hh (by positivity)) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right hδLo (by norm_num)
  exact ⟨Real.log_pos (by linarith),hu.trans (hl.trans hLog),
    by simpa using Real.log_le_sub_one_of_pos hP⟩

set_option maxHeartbeats 1200000 in
/-- Fixed additive windows for the relatively smoothed twisted prime count. -/
theorem fixed_smoothed_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X h : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 → 1 ≤ h → h ≤ X/3 →
      (∫ x in X..2*X, ‖smoothed χ D (1/X) (x+h)-smoothed χ D (1/X) x -
        Goldbach.principalFlag χ * (relativeKernel (1/X) (x+h) (pole D) -
          relativeKernel (1/X) x (pole D))‖^2) ≤
        C*h*X*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨C,hC,hMoment⟩ := uniform_smoothed_mean hGRH
  refine ⟨108*C,by positivity,?_⟩
  intro q _ χ D X h hX hq hD hh hh3
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hX3 : X ≤ 3*X := by linarith
  have hτ : 0 < 1/X := by positivity
  let a := h/(3*X)
  let b := 3*h/X
  let L := Real.log (24*(q:ℝ)*X)
  let F := centered χ D (1/X)
  have hF : Continuous F := centered_continuous χ D hτ
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a,b]
    apply (div_le_div_iff₀ (by positivity) hX0).2
    nlinarith [mul_nonneg hh0.le hX0.le]
  have hb1 : b ≤ 1 := (div_le_iff₀ hX0).2 (by linarith)
  have hπ : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hcNorm : ‖(2*(Real.pi:ℂ))‖ = 2*Real.pi := by
    norm_num [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  have hRel (δ : ℝ) (hδ : δ ∈ Icc a b) : (∫ x in X..3*X, relativeSq F x δ) ≤ C*X^2*b*L^2 := by
    obtain ⟨he,heLow,heHi⟩ := log_bounds_for_transfer hX0 hh hδ.1 (hδ.2.trans hb1)
    have hMean := hMoment q χ D X (Real.log (1+δ)) hX hq hD he heLow (heHi.trans (hδ.2.trans hb1))
    have hEq : (∫ x in X..3*X, ‖corrected χ D (1/X) (Real.log (1+δ)) x‖^2) =
        (2*Real.pi)^2*(∫ x in X..3*X, relativeSq F x δ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Icc X (3*X) := by simpa only [uIcc_of_le hX3] using hx
      change ‖corrected χ D (1/X) (Real.log (1+δ)) x‖^2 =
        (2*Real.pi)^2 * ‖centered χ D (1/X) (x+x*δ)-centered χ D (1/X) x‖^2
      rw [corrected_eq_relative_increment χ D hτ (by linarith [hx'.1]) (ha0.trans hδ.1),norm_mul,
        hcNorm,mul_pow]
    have hNonneg : 0 ≤ ∫ x in X..3*X, relativeSq F x δ :=
      intervalIntegral.integral_nonneg hX3 fun _ _ => sq_nonneg _
    calc
      _ ≤ (2*Real.pi)^2*(∫ x in X..3*X, relativeSq F x δ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hNonneg
      _ ≤ C*X^2*Real.log (1+δ)*L^2 := hEq ▸ hMean
      _ ≤ _ := by gcongr; exact heHi.trans hδ.2
  have hOuter : (∫ δ in a..b, ∫ x in X..3*X, relativeSq F x δ) ≤ 9*C*h^2*L^2 := by
    calc
      _ ≤ ∫ _ in a..b, C*X^2*b*L^2 := by
        rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
        exact integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun δ => intervalIntegral.integral_nonneg hX3 fun _ _ => sq_nonneg _)
          (intervalIntegrable_const (c := C*X^2*b*L^2) (a := a) (b := b)).1
          ((ae_restrict_mem measurableSet_Ioc).mono fun δ hδ => hRel δ (Ioc_subset_Icc_self hδ))
      _ = (b-a)*(C*X^2*b*L^2) := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ b*(C*X^2*b*L^2) := mul_le_mul_of_nonneg_right (by linarith) (by
        have hb : 0 ≤ b := ha0.trans hab
        positivity)
      _ = _ := by dsimp [b]; field_simp [hX0.ne']; ring
  have hScale := fixed_window_le_relative_mean hF hX0 hh0 (by linarith)
  have hBound : (∫ x in X..2*X, incrementSq F x h) ≤ 108*C*h*X*L^2 := by
    apply le_of_mul_le_mul_left _ hh0
    calc
      _ ≤ _ := hScale
      _ ≤ (12*X)*(9*C*h^2*L^2) := mul_le_mul_of_nonneg_left hOuter (by positivity)
      _ = _ := by ring
  refine le_trans ?_ hBound
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc X (2*X) := by
    simpa only [uIcc_of_le (show X≤2*X by linarith)] using hx
  have hx1 : 1 ≤ x := by linarith [hx'.1]
  have hy1 : 1 ≤ x+h := by linarith
  change ‖smoothed χ D (1/X) (x+h)-smoothed χ D (1/X) x -
      Goldbach.principalFlag χ * (relativeKernel (1/X) (x+h) (pole D) -
          relativeKernel (1/X) x (pole D))‖^2 =
    ‖centered χ D (1/X) (x+h)-centered χ D (1/X) x‖^2
  simp only [centered,max_eq_left hx1,max_eq_left hy1]
  congr 2
  push_cast
  ring

end BalancedShiftedFixedSmoothed


open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace BalancedShiftedFixedSharp

open BalancedShiftedSmoothed BalancedShiftedFixedSmoothed RelativePerronWindow
open BalancedShiftedContour

def polePrimitive (D x : ℝ) : ℂ := (x : ℂ)^(pole D) / pole D

theorem integral_phase_eq (D a b : ℝ) :
    (∫ y in a..b, (y : ℂ)^((D:ℂ)*I)) = polePrimitive D b - polePrimitive D a := by
  have hRe : (-1:ℝ) < ((D:ℂ)*I).re := by norm_num
  rw [integral_cpow (Or.inl hRe)]
  simp only [polePrimitive, pole, add_comm (1:ℂ) ((D:ℂ)*I)]
  ring

theorem norm_phase {x : ℝ} (hx : 0 < x) (D : ℝ) : ‖(x:ℂ)^((D:ℂ)*I)‖=1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem pole_average_error (D : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ‖GoldbachSmoothing.kernel x h (pole D) - polePrimitive D x‖ ≤ h := by
  have hRe : (pole D).re = 1 := by simp [pole]
  have hIn : IntervalIntegrable (fun y : ℝ => (y:ℂ)^(pole D)) volume x (x+h) :=
    intervalIntegral.intervalIntegrable_cpow' (by rw [hRe]; norm_num)
  have hEq : GoldbachSmoothing.kernel x h (pole D) - polePrimitive D x =
      (∫ y in x..x+h, (polePrimitive D y - polePrimitive D x)) / (h:ℂ) := by
    unfold polePrimitive
    rw [GoldbachSmoothing.kernel_eq_interval (by rw [hRe]; norm_num),
      intervalIntegral.integral_sub (hIn.div_const _) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const, Complex.real_smul, add_sub_cancel_left]
    have hs0 : pole D ≠ 0 := fun hz => by simp [hz] at hRe
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne', hs0] <;> ring
  have hbound (y : ℝ) (hy : y ∈ uIoc x (x+h)) :
      ‖polePrimitive D y - polePrimitive D x‖ ≤ h := by
    rw [uIoc_of_le (by linarith)] at hy
    rw [← integral_phase_eq]
    have hNorm (v : ℝ) (hv : v ∈ uIoc x y) : ‖(v:ℂ)^((D:ℂ)*I)‖ ≤ 1 := by
      rw [uIoc_of_le hy.1.le] at hv
      exact (norm_phase (hx.trans hv.1) D).le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hNorm).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le),one_mul]
    linarith [hy.2]
  rw [hEq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  refine (div_le_iff₀ hh).2 ((intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_)
  have hlen : |x+h-x|=h := by rw [add_sub_cancel_left,abs_of_pos hh]
  rw [hlen]

def sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), seriesCoefficient χ D n

def sharpWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D x h : ℝ) : ℂ :=
  sharp χ D (x+h) - sharp χ D x - Goldbach.principalFlag χ * (polePrimitive D (x+h)-polePrimitive D x)

private def smoothWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D X x h : ℝ) : ℂ :=
  smoothed χ D (1/X) (x+h) - smoothed χ D (1/X) x -
    Goldbach.principalFlag χ * (relativeKernel (1/X) (x+h) (pole D) - relativeKernel (1/X) x (pole D))

private theorem base_coefficient_le_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hnY : (n:ℝ) ≤ Y) :
    ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ Real.log Y := by
  by_cases hn : n=0
  · rw [hn,GoldbachSmoothing.twistedCoefficient_zero,norm_zero]
    exact Real.log_nonneg hY
  · have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hM := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    unfold GoldbachSmoothing.twistedCoefficient
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
    calc
      _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) hM
      _ ≤ Real.log n := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log (n := n)
      _ ≤ _ := Real.log_le_log hpos hnY

private theorem coefficient_le_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hnY : (n:ℝ) ≤ Y) :
    ‖seriesCoefficient χ D n‖ ≤ Real.log Y := by
  by_cases hn : n=0
  · subst n
    simpa only [seriesCoefficient_zero,norm_zero] using Real.log_nonneg hY
  unfold seriesCoefficient
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnorm : ‖(n:ℂ)^((D:ℂ)*I)‖=1 := by
    simpa only [Complex.ofReal_natCast] using norm_phase hnR D
  rw [norm_mul, hnorm, mul_one]
  exact base_coefficient_le_log χ hY hnY

private theorem smoothed_sub_sharp_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {X x : ℝ} (hX : 2 ≤ X) (hx : x ∈ Icc X (3*X)) :
    ‖smoothed χ D (1/X) x - sharp χ D x‖ ≤ 4*Real.log (6*X) := by
  have hX0 : 0 < X := by linarith
  have hx0 := hX0.trans_le hx.1
  let w := x*(1/X)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw3 : w ≤ 3 := by
    dsimp [w]
    rw [one_div,← div_eq_mul_inv]
    exact (div_le_iff₀ hX0).2 (by linarith [hx.2])
  have hY : 1 ≤ 6*X := by linarith
  have hComp : ∀ n : ℕ, (n:ℝ) ≤ x+w →
      ‖seriesCoefficient χ D n‖ ≤ Real.log (6*X) :=
    fun n hn => coefficient_le_log χ D hY (hn.trans (by linarith [hw3,hx.2]))
  have h := RelativePerronWindow.real_cutoff_sub_sharp (seriesCoefficient χ D)
    hx0.le hw (Real.log_nonneg hY) hComp
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hw3]) (Real.log_nonneg hY))

private theorem norm_flag_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖Goldbach.principalFlag χ‖ ≤ 1 := by
  classical
  unfold Goldbach.principalFlag
  split <;> simp

private theorem error_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {X x h : ℝ} (hX : 2 ≤ X) (hh : 1 ≤ h) (hh3 : h ≤ X/3) (hx : x ∈ Icc X (2*X)) :
    ‖sharpWindow χ D x h - smoothWindow χ D X x h‖ ≤ 14*Real.log (24*(q:ℝ)*X) := by
  have hX0 : 0 < X := by linarith
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLog : Real.log (6*X) ≤ Real.log (24*(q:ℝ)*X) :=
    Real.log_le_log (by positivity) (by
      have hhq : (6:ℝ) ≤ 24*(q:ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right hhq hX0.le)
  have h1 : 1 ≤ Real.log (24*(q:ℝ)*X) := by
    have hArg : 2*(q:ℝ)*(2+|X|) ≤ 24*(q:ℝ)*X := by
      rw [abs_of_pos hX0]
      nlinarith [mul_le_mul_of_nonneg_left (show 2+X ≤ 12*X by linarith)
        (show 0 ≤ 2*(q:ℝ) by positivity)]
    exact (Goldbach.logHeight_ge_one q X).trans (Real.log_le_log (by positivity) hArg)
  have hXat : x ∈ Icc X (3*X) := ⟨hx.1,by linarith [hx.2]⟩
  have hYat : x+h ∈ Icc X (3*X) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hSmX := smoothed_sub_sharp_bound χ D hX hXat
  have hSmY := smoothed_sub_sharp_bound χ D hX hYat
  let E (y : ℝ) := relativeKernel (1/X) y (pole D) - polePrimitive D y
  have hE : sharpWindow χ D x h - smoothWindow χ D X x h =
      (sharp χ D (x+h)-smoothed χ D (1/X) (x+h))-(sharp χ D x-smoothed χ D (1/X) x) +
        Goldbach.principalFlag χ * (E (x+h)-E x) := by
    unfold sharpWindow smoothWindow E
    ring
  have hPole (y : ℝ) (hy : y ∈ Icc X (3*X)) : ‖E y‖ ≤ 3 := by
    have hy0 := hX0.trans_le hy.1
    have hv : ‖E y‖ ≤ y*(1/X) := pole_average_error D hy0 (by positivity)
    apply hv.trans
    rw [one_div,←div_eq_mul_inv,div_le_iff₀ hX0]
    exact hy.2
  have hP : ‖Goldbach.principalFlag χ*(E (x+h)-E x)‖ ≤ 6 := by
    rw [norm_mul]
    exact (mul_le_mul (norm_flag_le_one χ) ((norm_sub_le _ _).trans (add_le_add (hPole _ hYat) (hPole _ hXat)))
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [hE]
  calc
    _ ≤ ‖(sharp χ D (x+h)-smoothed χ D (1/X) (x+h))-(sharp χ D x-smoothed χ D (1/X) x)‖ +
      ‖Goldbach.principalFlag χ * (E (x+h)-E x)‖ := norm_add_le _ _
    _ ≤ (‖sharp χ D (x+h)-smoothed χ D (1/X) (x+h)‖+
      ‖sharp χ D x-smoothed χ D (1/X) x‖)+6 := add_le_add (norm_sub_le _ _) hP
    _ ≤ _ := by rw [norm_sub_rev (sharp χ D (x+h)),norm_sub_rev (sharp χ D x)]
                linarith

set_option maxHeartbeats 750000 in
/-- The sharp fixed-window mean square for a single twisted Mangoldt sum. -/
theorem fixed_mellin_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X h : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 → 1 ≤ h → h ≤ X/3 →
      (∫ x in X..2*X, ‖sharpWindow χ D x h‖^2) ≤ C*h*X*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨C,hC,hMean⟩ := fixed_smoothed_mean hGRH
  refine ⟨2*(C+196),by positivity,?_⟩
  intro q _ χ D X h hX hq hD hh hh3
  let L := Real.log (24*(q:ℝ)*X)
  have hX0 : 0 < X := by linarith
  have hX2 : X ≤ 2*X := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 24*(1:ℝ)*2 := by norm_num
      _ ≤ _ := by gcongr
  have hs := smoothed_continuousOn χ D (show 0<1/X by positivity)
  have hs' : ContinuousOn (fun x => smoothed χ D (1/X) (x+h)) (Ioi (0:ℝ)) :=
    hs.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show (0:ℝ) < x+h from add_pos_of_pos_of_nonneg (show 0<x from hx) hh0)
  have hR := relativePole_continuousOn D (τ:=1/X) (by positivity)
  have hR' : ContinuousOn (fun x => relativeKernel (1/X) (x+h) (pole D)) (Ioi (0:ℝ)) :=
    hR.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show (0:ℝ) < x+h from add_pos_of_pos_of_nonneg (show 0<x from hx) hh0)
  have hSmooth : ContinuousOn (smoothWindow χ D X · h) (Ioi (0:ℝ)) :=
    (hs'.sub hs).sub (continuousOn_const.mul (hR'.sub hR))
  have hInt : IntervalIntegrable (fun x => ‖smoothWindow χ D X x h‖^2) volume X (2*X) :=
    ((hSmooth.norm.pow 2).mono (show Icc X (2*X) ⊆ Ioi (0:ℝ) from
      fun x hx => hX0.trans_le hx.1)).intervalIntegrable_of_Icc hX2
  have hdom (x : ℝ) (hx : x ∈ Ioc X (2*X)) :
      ‖sharpWindow χ D x h‖^2 ≤ 2*(‖smoothWindow χ D X x h‖^2+(14*L)^2) := by
    have hErr := error_bound χ D hX hh hh3 (Ioc_subset_Icc_self hx)
    have hT : ‖sharpWindow χ D x h‖ ≤ ‖smoothWindow χ D X x h‖ + 14*L := by
      calc
        _ = ‖smoothWindow χ D X x h + (sharpWindow χ D x h-smoothWindow χ D X x h)‖ := by abel_nf
        _ ≤ ‖smoothWindow χ D X x h‖ + ‖sharpWindow χ D x h - smoothWindow χ D X x h‖ :=
          norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) hErr
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hT
    exact hsquare.trans (by nlinarith [sq_nonneg (‖smoothWindow χ D X x h‖ - 14*L)])
  have hCInt : IntervalIntegrable (fun _ : ℝ => (14*L)^2) volume X (2*X) :=
    intervalIntegrable_const
  have hBound : (∫ x in X..2*X, ‖sharpWindow χ D x h‖^2) ≤
      ∫ x in X..2*X, 2*(‖smoothWindow χ D X x h‖^2+(14*L)^2) := by
    rw [intervalIntegral.integral_of_le hX2,intervalIntegral.integral_of_le hX2]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      ((hInt.add hCInt).const_mul (2:ℝ)).1 ((ae_restrict_mem measurableSet_Ioc).mono hdom)
  calc
    _ ≤ _ := hBound
    _ = 2*((∫ x in X..2*X, ‖smoothWindow χ D X x h‖^2)+X*(14*L)^2) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hInt hCInt,
        intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ ≤ 2*((C*h*X*L^2)+h*(X*(14*L)^2)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hMean q χ D X h hX hq hD hh hh3)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (by positivity : 0≤X*(14*L)^2)))
        (by norm_num)
    _ = _ := by dsimp [L]; ring

end BalancedShiftedFixedSharp

end
end
end
end
end
end
end
end BalancedMellinMeanCheckSection

section BalancedShiftedResiduesSection

open Complex Finset MeasureTheory Set
open scoped ComplexConjugate Interval

noncomputable section

namespace BalancedShiftedResidues

private theorem conj_eq_inverse_input {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    conj (χ b) = χ b⁻¹ := by
  have hUnit : b * ((hb.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    simpa only [hb.unit_spec] using hb.unit.mul_inv
  have hInv : b⁻¹ = ((hb.unit⁻¹ : (ZMod q)ˣ) : ZMod q) :=
    ZMod.inv_eq_of_mul_eq_one q b _ hUnit
  have hRing : Ring.inverse b = ((hb.unit⁻¹ : (ZMod q)ˣ) : ZMod q) :=
    (congrArg Ring.inverse hb.unit_spec.symm).trans (Ring.inverse_unit _)
  rw [← RCLike.star_def,MulChar.star_apply',MulChar.inv_apply,hRing,← hInv]

private def transform {q : ℕ} [NeZero q] (E : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : ZMod q, χ a * E a

private theorem transform_product {q : ℕ} [NeZero q] (E : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) :
    transform E χ * conj (transform E χ) =
      ∑ a : ZMod q, ∑ b : ZMod q, (E a*conj (E b))*(χ a*conj (χ b)) := by
  rw [transform,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [map_mul]
  ring

theorem residue_parseval {q : ℕ} [NeZero q] (E : ZMod q → ℂ)
    (hSupport : ∀ a : ZMod q, ¬ IsUnit a → E a=0) :
    (∑ χ : DirichletCharacter ℂ q, ‖transform E χ‖^2) =
      (q.totient:ℝ) * ∑ a : ZMod q, ‖E a‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have hSwap : (∑ χ : DirichletCharacter ℂ q, transform E χ*conj (transform E χ)) =
      ∑ a : ZMod q, ∑ b : ZMod q, (E a*conj (E b)) *
        ∑ χ : DirichletCharacter ℂ q, χ a*conj (χ b) := by
    simp_rw [transform_product,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  rw [hSwap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hInner (b : ZMod q) :
      (E a*conj (E b))*(∑ χ : DirichletCharacter ℂ q, χ a*conj (χ b)) =
        if b=a then (q.totient:ℂ)*(E a*conj (E a)) else 0 := by
    by_cases hb : IsUnit b
    · have hχ : (∑ χ : DirichletCharacter ℂ q, χ a*conj (χ b)) =
          if b=a then (q.totient:ℂ) else 0 := by
        calc
          _ = ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * χ a := by
            apply Finset.sum_congr rfl
            intro χ hχ
            rw [conj_eq_inverse_input χ hb, mul_comm]
          _ = _ := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hb a
      rw [hχ]
      by_cases he : b=a
      · subst b
        simp only [ite_true]
        ring
      · simp [he]
    · by_cases he : b=a
      · subst b
        simp [hSupport _ hb]
      · simp [he,hSupport _ hb]
  simp_rw [hInner]
  simp

/-- A prime logarithmic initial sum in one residue class, with a real endpoint. -/
def residuePrefix (q : ℕ) (T x : ℝ) (a : ZMod q) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1),
    if (n : ZMod q)=a then (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I) else 0

def residueWindow (q : ℕ) (T x h : ℝ) (a : ZMod q) : ℂ := by
  classical
  exact if IsUnit a then residuePrefix q T (x+h) a - residuePrefix q T x a -
    (BalancedShiftedFixedSharp.polePrimitive T (x+h)-BalancedShiftedFixedSharp.polePrimitive T x)/(q.totient:ℂ) else 0

private theorem transform_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x : ℝ) :
    (∑ a : ZMod q, χ a * residuePrefix q T x a) = BalancedShiftedFixedSharp.sharp χ T x := by
  unfold residuePrefix BalancedShiftedFixedSharp.sharp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    BalancedShiftedContour.seriesCoefficient, GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,mul_assoc]

private theorem sum_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, χ a) = (q.totient:ℂ)*Goldbach.principalFlag χ := by
  classical
  by_cases hχ : χ=1
  · rw [hχ]
    simp [MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,Goldbach.principalFlag]
  · rw [MulChar.sum_eq_zero_of_ne_one hχ]
    simp [Goldbach.principalFlag,hχ]

private theorem transform_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x h : ℝ) :
    transform (residueWindow q T x h) χ = BalancedShiftedFixedSharp.sharpWindow χ T x h := by
  have ht : transform (residueWindow q T x h) χ =
      ∑ a : ZMod q, χ a * (residuePrefix q T (x+h) a-residuePrefix q T x a -
        (BalancedShiftedFixedSharp.polePrimitive T (x+h)-BalancedShiftedFixedSharp.polePrimitive T x)/(q.totient:ℂ)) := by
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hu : IsUnit a
    · simp [residueWindow,hu]
    · simp [residueWindow,hu,MulChar.map_nonunit χ hu]
  have hp : (q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [ht,BalancedShiftedFixedSharp.sharpWindow]
  simp only [mul_sub,Finset.sum_sub_distrib,transform_prefix]
  rw [← Finset.sum_mul,sum_character]
  push_cast
  field_simp [hp]

theorem window_residue_parseval {q : ℕ} [NeZero q] (T x h : ℝ) :
    (q.totient:ℝ) * (∑ a : ZMod q, ‖residueWindow q T x h a‖^2) =
      ∑ χ : DirichletCharacter ℂ q, ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2 := by
  have h := residue_parseval (residueWindow q T x h)
    (fun a ha => by simp [residueWindow,ha])
  simpa only [transform_window] using h.symm

private def genericPrefix (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), f n

private theorem prefix_increment_integrable_sq (f : ℕ → ℂ) (c : ℝ → ℂ)
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (hc : ContinuousOn c (Icc a b)) :
    IntervalIntegrable (fun x => ‖genericPrefix f (x+h)-genericPrefix f x-c x‖^2) volume a b := by
  let N := ⌊b+h⌋₊
  let R := ∑ n ∈ Finset.range (N+1), ‖f n‖
  have hPrefix : Measurable (genericPrefix f) :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.range (k+1), f n)).comp Nat.measurable_floor
  have hM : Measurable (fun x => genericPrefix f (x+h)-genericPrefix f x) := by fun_prop
  have hC : AEStronglyMeasurable c ((volume : Measure ℝ).restrict (Ioc a b)) :=
    (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hD := ((hM.aestronglyMeasurable.sub hC).norm.pow 2)
  obtain ⟨P,hBound⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hB (y : ℝ) (hy : y ≤ b+h) : ‖genericPrefix f y‖ ≤ R := by
    have hN : ⌊y⌋₊ ≤ N := Nat.floor_mono hy
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => norm_nonneg _))
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
  have hK : Integrable (fun _ : ℝ => (2*R+max P 0)^2) ((volume : Measure ℝ).restrict (Ioc a b)) :=
    integrable_const _
  refine hK.mono' hD ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hXY : x+h ≤ b+h := by linarith [hx.2]
  have hXB : x ≤ b+h := by linarith [hx.2]
  have hN : ‖genericPrefix f (x+h)-genericPrefix f x-c x‖ ≤ 2*R+max P 0 := by
    have hNorm := (norm_sub_le (genericPrefix f (x+h)-genericPrefix f x) (c x)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [hB (x+h) hXY,hB x hXB,(hBound x (Ioc_subset_Icc_self hx)).trans (le_max_left P (0:ℝ))]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hN

private theorem continuous_primitive (T : ℝ) :
    ContinuousOn (BalancedShiftedFixedSharp.polePrimitive T) (Ioi (0:ℝ)) := by
  let s := BalancedShiftedSmoothed.pole T
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0<x from hx).ne'
  have hE : ContinuousOn (fun x : ℝ => Complex.exp (Complex.ofReal (Real.log x) * s) / s)
      (Ioi (0:ℝ)) :=
    (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hLog).mul continuousOn_const)).div_const s
  refine hE.congr ?_
  intro x hx
  have hx0 : 0 < x := hx
  exact congrArg (fun z : ℂ => z/s) (by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),←Complex.ofReal_log hx0.le])

private theorem continuous_primitive_difference (T : ℝ) {a b h : ℝ} (ha : 0<a) (hh : 0≤h) :
    ContinuousOn (fun x => BalancedShiftedFixedSharp.polePrimitive T (x+h) -
      BalancedShiftedFixedSharp.polePrimitive T x) (Icc a b) := by
  have hset : Icc a b ⊆ Ioi (0:ℝ) := fun x hx => ha.trans_le hx.1
  have hT := continuous_primitive T
  exact (hT.comp (continuous_id.add continuous_const).continuousOn
    (fun x hx => show 0 < x+h from add_pos_of_pos_of_nonneg (hset hx) hh)).sub (hT.mono hset)

theorem residue_integrable_sq (q : ℕ) (u : ZMod q) (T : ℝ) {a b h : ℝ}
    (ha : 0<a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun x => ‖residueWindow q T x h u‖^2) volume a b := by
  classical
  by_cases hu : IsUnit u
  · simp only [residueWindow,hu,ite_true]
    exact prefix_increment_integrable_sq (fun n : ℕ =>
      if (n:ZMod q)=u then (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I) else 0)
      _ hab hh ((continuous_primitive_difference T ha hh).div_const _)
  · simp only [residueWindow,hu,ite_false,norm_zero]
    exact intervalIntegrable_const

private theorem twisted_integrable_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {a b h : ℝ} (ha : 0<a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun x => ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2) volume a b :=
  prefix_increment_integrable_sq (BalancedShiftedContour.seriesCoefficient χ T) _ hab hh
    (continuousOn_const.mul (continuous_primitive_difference T ha hh))

/-- Prachar's fixed-window mean square in the range used by the low-convolution reduction. -/
theorem residue_fixed_window_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T X h : ℝ),
      2 ≤ X → (q:ℝ) ≤ X → |T| ≤ X^2 → 1 ≤ h → h ≤ X/3 →
      (∑ a : ZMod q, ∫ x in X..2*X, ‖residueWindow q T x h a‖^2) ≤
        C*h*X*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨C,hC,hBound⟩ := BalancedShiftedFixedSharp.fixed_mellin_mean hGRH
  refine ⟨C,hC,?_⟩
  intro q _ T X h hX hq hT hh hh3
  have hX2 : X ≤ 2*X := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hIp : (q.totient:ℝ) * (∑ a : ZMod q, ∫ x in X..2*X, ‖residueWindow q T x h a‖^2) =
      (∑ χ : DirichletCharacter ℂ q, ∫ x in X..2*X, ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2) := by
    rw [← intervalIntegral.integral_finsetSum (fun a _ => residue_integrable_sq q a T (by linarith : 0<X) hX2 hh0),
      ← intervalIntegral.integral_finsetSum (fun χ _ => twisted_integrable_sq χ T (by linarith : 0<X) hX2 hh0),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact window_residue_parseval T x h
  have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hSum : (∑ χ : DirichletCharacter ℂ q, ∫ x in X..2*X, ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2) ≤
      (q.totient:ℝ)*(C*h*X*Real.log (24*(q:ℝ)*X)^2) := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, C*h*X*Real.log (24*(q:ℝ)*X)^2 :=
        Finset.sum_le_sum fun χ _ => hBound q χ T X h hX hq hT hh hh3
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard]
  have hp : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  exact le_of_mul_le_mul_left (hIp.le.trans hSum) hp


end BalancedShiftedResidues

end
end BalancedShiftedResiduesSection

section BalancedWindowSamplingSection

open Finset MeasureTheory
open scoped Interval Classical

namespace BalancedGoldbach

theorem sample_card_le {ι κ : Type*} (rows : Finset ι) (probes : Finset κ)
    (f : ι → κ → ℂ) {c R : ℝ} (hc : 0 < c)
    (hR : ∑ i ∈ rows, ∑ j ∈ probes, ‖f i j‖^2 ≤ R) :
    ((rows.filter (fun i => ∃ j ∈ probes, c ≤ ‖f i j‖)).card:ℝ) ≤ R/c^2 := by
  let bad := rows.filter (fun i => ∃ j ∈ probes, c ≤ ‖f i j‖)
  apply (le_div_iff₀ (sq_pos_of_pos hc)).2
  change (bad.card:ℝ)*c^2 ≤ R
  calc
    _ = ∑ _i ∈ bad, c^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, ∑ j ∈ probes, ‖f i j‖^2 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,hij⟩ := (mem_filter.mp hi).2
      exact (pow_le_pow_left₀ hc.le hij 2).trans
        (single_le_sum (fun k _ => sq_nonneg ‖f i k‖) hj)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hR

/-- Rounding a initial sum to the preceding point of the sampling grid leaves
strictly fewer than one step's worth of summands. -/
theorem round_prefix_down {h u L : ℕ} (hL : 0 < L) (hu : u ≤ h) :
    ∃ k ∈ range (h/L+1), k*L ≤ u ∧ u < k*L+L := by
  refine ⟨u/L,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu)),Nat.div_mul_le_self _ _,?_⟩
  have h := Nat.mod_add_div u L
  have hm := Nat.mod_lt u hL
  rw [Nat.mul_comm L (u/L)] at h
  omega

/-- Compare integer start values of a initial sum discrepancy to its continuous
short-window mean by integrating the local rounding error. -/
theorem sample_square_sum_le (a : ℝ) (n : ℕ) (f : ℝ → ℂ) {E : ℝ}
    (hE : 0 ≤ E)
    (hInt : IntervalIntegrable (fun x => ‖f x‖^2) volume a (a+n))
    (hRound : ∀ j ∈ range n,
      ∀ᵐ x ∂volume.restrict (Set.Icc (a+(j:ℝ)) (a+((j+1:ℕ):ℝ))), ‖f (a+j)-f x‖ ≤ E) :
    ∑ j ∈ range n, ‖f (a+j)‖^2 ≤
      2*(∫ x in a..a+n, ‖f x‖^2) + 2*(n:ℝ)*E^2 := by
  let u := fun j : ℕ => a+(j:ℝ)
  have hCellBounds (j : ℕ) (hj : j < n) :
      a ≤ u j ∧ u j ≤ u (j+1) ∧ u (j+1) ≤ a+n := by
    have h : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
    dsimp only [u]
    push_cast
    constructor
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact ⟨by linarith,by linarith⟩
  have hCellInt (j : ℕ) (hj : j < n) :
      IntervalIntegrable (fun x => ‖f x‖^2) volume (u j) (u (j+1)) := by
    obtain ⟨h1,h2,h3⟩ := hCellBounds j hj
    apply hInt.mono_set
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le (by linarith : a ≤ a+(n:ℝ))]
    exact Set.Icc_subset_Icc h1 h3
  have hCell (j : ℕ) (hj : j ∈ range n) :
      ‖f (u j)‖^2 ≤ ∫ x in u j..u (j+1), 2*(‖f x‖^2+E^2) := by
    have hv := (hCellBounds j (mem_range.mp hj)).2.1
    have hInt' := ((hCellInt j (mem_range.mp hj)).add (intervalIntegrable_const (c:=E^2))).const_mul (2:ℝ)
    have h := intervalIntegral.integral_mono_ae_restrict hv intervalIntegrable_const hInt' (by
      filter_upwards [hRound j hj] with x hx
      have hg : ‖f (u j)‖ ≤ ‖f x‖+E := by
        simpa only [sub_add_cancel] using
          (norm_add_le (f (u j)-f x) (f x)).trans (by
            rw [add_comm]; exact add_le_add le_rfl hx)
      exact (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans
        (by nlinarith [sq_nonneg (‖f x‖-E)]))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    have hL : u (j+1)-u j=1 := by dsimp [u]; push_cast; ring
    simpa only [hL,one_mul] using h
  calc
    _ ≤ ∑ j ∈ range n, ∫ x in u j..u (j+1), 2*(‖f x‖^2+E^2) := sum_le_sum hCell
    _ = ∫ x in u 0..u n, 2*(‖f x‖^2+E^2) := by
      exact intervalIntegral.sum_integral_adjacent_intervals fun j hj =>
        ((hCellInt j hj).add (intervalIntegrable_const (c:=E^2))).const_mul (2:ℝ)
    _ = _ := by
      simp only [u,Nat.cast_zero,add_zero]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hInt intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

end BalancedGoldbach

end BalancedWindowSamplingSection

section BalancedDiscreteMellinSection

open Complex Finset MeasureTheory Set
open scoped Classical Interval

noncomputable section

namespace BalancedGoldbach

open BalancedShiftedResidues
open BalancedShiftedFixedSharp (polePrimitive integral_phase_eq norm_phase)

theorem pole_step {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (T : ℝ) :
    ‖polePrimitive T v - polePrimitive T u‖ ≤ v-u := by
  rw [← integral_phase_eq]
  have hnorm (t : ℝ) (ht : t ∈ uIoc u v) : ‖(t:ℂ)^((T:ℂ)*I)‖ ≤ 1 := by
    rw [uIoc_of_le huv] at ht
    exact (norm_phase (hu.trans ht.1) T).le
  simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm

private theorem prefix_on_unit {q t : ℕ} (r : ZMod q) (T y Y : ℝ)
    (hy : y ∈ Set.Icc (t:ℝ) ((t:ℝ)+1)) (hY : ((t+1:ℕ):ℝ)≤Y) :
    ‖residuePrefix q T y r - residuePrefix q T t r‖ ≤ Real.log Y := by
  have ht : 0 ≤ y := (Nat.cast_nonneg t).trans hy.1
  have htl : t ≤ ⌊y⌋₊ := Nat.le_floor hy.1
  have htu : ⌊y⌋₊ ≤ t+1 := calc
    _ ≤ ⌊((t+1:ℕ):ℝ)⌋₊ := Nat.floor_le_floor (by simpa only [Nat.cast_add,Nat.cast_one] using hy.2)
    _ = _ := Nat.floor_natCast _
  rcases (le_iff_lt_or_eq).mp htu with h | h
  · have hh : ⌊y⌋₊ = t := by omega
    simp only [residuePrefix,hh,Nat.floor_natCast,sub_self,norm_zero]
    exact Real.log_nonneg ((by exact_mod_cast (show 1≤t+1 by omega) : (1:ℝ)≤(t+1:ℕ)).trans hY)
  · simp only [residuePrefix,h,Nat.floor_natCast,Finset.sum_range_succ,add_sub_cancel_left]
    split_ifs with hv
    · have hn : 0 < ((t+1:ℕ):ℝ) := by positivity
      rw [norm_mul,show ‖((t+1:ℕ):ℂ)^((T:ℂ)*I)‖=1 by
        simpa only [Complex.ofReal_natCast] using norm_phase hn T,mul_one]
      have hp := ArithmeticFunction.vonMangoldt_nonneg (n:=t+1)
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn hY)
    · rw [norm_zero]
      exact Real.log_nonneg ((by exact_mod_cast (show 1≤t+1 by omega) : (1:ℝ)≤(t+1:ℕ)).trans hY)

private theorem residue_unit_error {q t u : ℕ} [NeZero q] (r : ZMod q) (T y Y : ℝ)
    (ht : 0 < t) (hy : y ∈ Set.Icc (t:ℝ) ((t:ℝ)+1))
    (hY : ((t+u+1:ℕ):ℝ) ≤ Y) :
    ‖residueWindow q T t u r - residueWindow q T y u r‖ ≤ 2*Real.log Y+2 := by
  by_cases hr : IsUnit r
  · have hy' : y+(u:ℝ) ∈ Set.Icc ((t+u:ℕ):ℝ) (((t+u:ℕ):ℝ)+1) := by
      constructor <;> push_cast <;> linarith [hy.1,hy.2]
    have hY' : ((t+1:ℕ):ℝ) ≤ Y :=
      (Nat.cast_le.mpr (by omega : t+1 ≤ t+u+1)).trans hY
    have hA := prefix_on_unit (t:=t) r T y Y hy hY'
    have hB := prefix_on_unit (t:=t+u) r T (y+u) Y hy' hY
    have htR : 0 < (t:ℝ) := by exact_mod_cast ht
    have hP₁ := pole_step htR hy.1 T
    have hP₂ := pole_step (show 0 < (t:ℝ)+u by positivity)
      (add_le_add hy.1 (le_rfl (a:=(u:ℝ)))) T
    let A := polePrimitive T (y+u)-polePrimitive T y
    let B := polePrimitive T ((t:ℝ)+u)-polePrimitive T t
    have hMain : ‖A-B‖ ≤ 2 := by
      have hEq : A-B=(polePrimitive T (y+u)-polePrimitive T ((t:ℝ)+u)) -
          (polePrimitive T y-polePrimitive T t) := by dsimp [A,B]; ring
      rw [hEq]
      exact (norm_sub_le _ _).trans (by linarith [hP₁,hP₂,hy.2])
    have hden : (1:ℝ)≤q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hM : ‖(A-B)/(q.totient:ℂ)‖≤2 := by
      rw [norm_div,Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) hden).trans hMain
    simp only [residueWindow,hr,ite_true]
    have hEq : residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T t r-
        B/(q.totient:ℂ) - (residuePrefix q T (y+u) r-residuePrefix q T y r-A/(q.totient:ℂ))
        = ((residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T (y+u) r) -
          (residuePrefix q T t r-residuePrefix q T y r)) +
          (A-B)/(q.totient:ℂ) := by ring
    change ‖residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T t r-
        B/(q.totient:ℂ) - (residuePrefix q T (y+u) r-residuePrefix q T y r-A/(q.totient:ℂ))‖ ≤ _
    rw [hEq]
    have hCmp : ‖(residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T (y+u) r)-
        (residuePrefix q T t r-residuePrefix q T y r)+(A-B)/(q.totient:ℂ)‖ ≤
      ‖residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T (y+u) r‖ +
        ‖residuePrefix q T t r-residuePrefix q T y r‖ + 2 :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hM)
    apply hCmp.trans
    push_cast at hB
    rw [norm_sub_rev (residuePrefix q T (t:ℝ) r),
      norm_sub_rev (residuePrefix q T ((t:ℝ)+u) r)]
    linarith
  · simp [residueWindow,hr]
    have hNat : 1≤t+u+1 := by omega
    have hMin : (1:ℝ)≤((t+u+1:ℕ):ℝ) := by exact_mod_cast hNat
    have hY1 : 1 ≤ Y := hMin.trans hY
    linarith [Real.log_nonneg hY1]

/-- The residue-class short-window mean for integer starts. The extra term
is an explicit cost for moving the real start by at most one. -/
theorem discrete_residue_mellin_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ) (X u : ℕ),
      2≤X → q≤X → |T|≤(X:ℝ)^2 → 1≤u → (u:ℝ)≤(X:ℝ)/3 →
      (∑ a : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u a‖^2) ≤
        2*(C*(u:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 := by
  obtain ⟨C,hC,hMean⟩ := BalancedShiftedResidues.residue_fixed_window_mean hGRH
  refine ⟨C,hC,?_⟩
  intro q _ T X u hX hq hT hu huX
  let R := 2*Real.log (4*(X:ℝ))+2
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hXR : (0:ℝ) < X := by linarith
  have hInt : ∀ r : ZMod q, IntervalIntegrable
      (fun x => ‖residueWindow q T x u r‖^2) volume X (2*(X:ℝ)) :=
    fun r => BalancedShiftedResidues.residue_integrable_sq q r T hXR (by linarith) (by positivity)
  have hR : 0 ≤ R := by dsimp [R]; linarith [Real.log_nonneg (by linarith : (1:ℝ)≤4*(X:ℝ))]
  have hsample (r : ZMod q) :
      (∑ j∈range X,‖residueWindow q T ((X:ℝ)+j) u r‖^2) ≤
        2*(∫ x in (X:ℝ)..2*(X:ℝ),‖residueWindow q T x u r‖^2) + 2*(X:ℝ)*R^2 := by
    have hRound : ∀ j ∈ range X, ∀ᵐ y ∂volume.restrict (Set.Icc ((X:ℝ)+(j:ℝ))
        ((X:ℝ)+((j+1:ℕ):ℝ))),
        ‖residueWindow q T ((X:ℝ)+j) u r-residueWindow q T y u r‖ ≤ R := by
      intro j hj
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with y hy
      let t := X+j
      have ht : 0 < t := by have : X≤t := Nat.le_add_right ..; omega
      have hY : ((t+u+1:ℕ):ℝ)≤4*(X:ℝ) := by
        have hjR : ((j+1:ℕ):ℝ)≤X := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
        dsimp only [t]
        push_cast at hjR ⊢
        linarith
      have hy' : y∈Set.Icc (t:ℝ) (((t:ℕ):ℝ)+1) := by
        dsimp only [t]
        push_cast at hy ⊢
        simpa only [add_assoc] using hy
      simpa only [t,Nat.cast_add,R] using residue_unit_error r T y (4*(X:ℝ)) ht hy' hY
    have hU := sample_square_sum_le (X:ℝ) X (fun x => residueWindow q T x u r) hR
      (by simpa only [two_mul] using hInt r) hRound
    simpa only [←two_mul] using hU
  calc
    _ ≤ ∑ r : ZMod q, (2*(∫ x in (X:ℝ)..2*(X:ℝ),‖residueWindow q T x u r‖^2) + 2*(X:ℝ)*R^2) :=
      sum_le_sum fun r _ => hsample r
    _ = 2*(∑ r : ZMod q,∫ x in (X:ℝ)..2*(X:ℝ),‖residueWindow q T x u r‖^2) +
        (q:ℝ)*(2*(X:ℝ)*R^2) := by
      rw [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    _ ≤ _ := by
      have h := hMean q T X u hX' (by exact_mod_cast hq) hT (by exact_mod_cast hu) huX
      dsimp only [R]
      nlinarith only [h]

end BalancedGoldbach

end
end BalancedDiscreteMellinSection

section BalancedMellinRationalSection

open Complex Finset
open scoped Classical

noncomputable section

namespace BalancedGoldbach

open BalancedShiftedResidues

theorem root_pow_residue {q : ℕ} [NeZero q] {w : ℂ} (hw : w ^ q = 1) (n : ℕ) :
    w ^ n = w ^ (n : ZMod q).val := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div n q]
  rw [pow_add, pow_mul, hw, one_pow, mul_one]

theorem residue_increment (q x h : ℕ) (T : ℝ) (a : ZMod q) :
    residuePrefix q T ((x:ℝ)+h) a - residuePrefix q T x a =
      ∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a),
        ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*(n:ℂ)^((T:ℂ)*I) := by
  classical
  unfold residuePrefix
  rw [←Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,
      ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right (Nat.le_add_right x h) 1),add_sub_cancel_left,Finset.sum_filter]
  congr 1
  ext n
  simp only [mem_Ico,mem_Ioc]
  omega

theorem mellin_rational_prefix_decompose {q : ℕ} [NeZero q] (x h : ℕ) (T : ℝ)
    {w : ℂ} (hw : w^q=1) :
    (∑ n∈(Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)),
      (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I)*w^n) =
    ∑ a ∈ (univ : Finset (ZMod q)).filter IsUnit,
      (residueWindow q T x h a +
      (BalancedShiftedFixedSharp.polePrimitive T ((x:ℝ)+h) -
        BalancedShiftedFixedSharp.polePrimitive T x)/(q.totient:ℂ))*w^a.val := by
  let F : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*(n:ℂ)^((T:ℂ)*I)
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let A := BalancedShiftedFixedSharp.polePrimitive T ((x:ℝ)+h) -
    BalancedShiftedFixedSharp.polePrimitive T x
  change (∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)), F n*w^n) =
    ∑ a ∈ P, (residueWindow q T x h a + A/(q.totient:ℂ))*w^a.val
  have hPer (a : ZMod q) (ha : a ∈ P) :
      residueWindow q T x h a + A/(q.totient:ℂ) =
        ∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a), F n := by
    have hu := (mem_filter.mp ha).2
    simp only [residueWindow,hu,ite_true,A,sub_add_cancel]
    exact residue_increment q x h T a
  calc
    _ = ∑ n ∈ Ioc x (x+h), if IsUnit (n:ZMod q) then F n*w^n else 0 :=
      Finset.sum_filter ..
    _ = ∑ n ∈ Ioc x (x+h), ∑ a ∈ P, if (n:ZMod q)=a then F n*w^a.val else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [sum_ite_eq, root_pow_residue hw n]
      simp [P]
    _ = ∑ a ∈ P, (∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a),F n)*w^a.val := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_filter,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [hPer a ha]

/-- A common logarithmic twist and any root-of-unity phase are controlled by
one maximal residue error and the principal integral. -/
theorem mellin_rational_prefix_bound {q : ℕ} [NeZero q] (x h : ℕ) (T : ℝ)
    {w : ℂ} (hw : w^q=1) (hw1 : ‖w‖=1) {E M : ℝ} (hE : 0 ≤ E)
    (hErr : ∀ a : ZMod q, IsUnit a → ‖residueWindow q T x h a‖ ≤ E)
    (hMain : ‖BalancedShiftedFixedSharp.polePrimitive T ((x:ℝ)+h) -
      BalancedShiftedFixedSharp.polePrimitive T x‖ ≤ M) :
    ‖∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)),
        ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*(n:ℂ)^((T:ℂ)*I)*w^n‖ ≤
      (q:ℝ)*(E+M) := by
  classical
  let F : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*(n:ℂ)^((T:ℂ)*I)
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let A := BalancedShiftedFixedSharp.polePrimitive T ((x:ℝ)+h) -
    BalancedShiftedFixedSharp.polePrimitive T x
  have hCard : P.card ≤ q :=
    ((card_filter_le _ _ : P.card ≤ (univ : Finset (ZMod q)).card)).trans_eq
      (by simp [ZMod.card])
  have hTot : 1 ≤ (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hM : 0 ≤ M := (norm_nonneg _).trans hMain
  have hsplit :
      (∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)), F n*w^n) =
        ∑ a ∈ P, (residueWindow q T x h a + A/(q.totient:ℂ))*w^a.val := by
    have hPer (a : ZMod q) (ha : a ∈ P) :
        residueWindow q T x h a + A/(q.totient:ℂ) =
          ∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a), F n := by
      have hu := (mem_filter.mp ha).2
      simp only [residueWindow,hu,ite_true,A,sub_add_cancel]
      exact residue_increment q x h T a
    calc
      _ = ∑ n ∈ Ioc x (x+h), if IsUnit (n:ZMod q) then F n*w^n else 0 :=
        Finset.sum_filter ..
      _ = ∑ n ∈ Ioc x (x+h), ∑ a ∈ P, if (n:ZMod q)=a then F n*w^a.val else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [sum_ite_eq, root_pow_residue hw n]
        simp [P]
      _ = ∑ a ∈ P, (∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a),F n)*w^a.val := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a ha
        rw [sum_filter,sum_mul]
        simp only [ite_mul,zero_mul]
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        rw [hPer a ha]
  change ‖∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)),F n*w^n‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ a ∈ P, ‖(residueWindow q T x h a + A/(q.totient:ℂ))*w^a.val‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ P, (E+M) := by
      apply sum_le_sum
      intro a ha
      have hu := (mem_filter.mp ha).2
      rw [norm_mul,norm_pow,hw1,one_pow,mul_one]
      apply (norm_add_le _ _).trans
      apply add_le_add (hErr a hu)
      rw [norm_div]
      have hCast : ‖(q.totient:ℂ)‖ = (q.totient:ℝ) := Complex.norm_natCast _
      rw [hCast]
      exact (div_le_self (norm_nonneg _) hTot).trans hMain
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

end BalancedGoldbach

end
end BalancedMellinRationalSection

section BalancedSampledResiduesSection

open Finset Complex
open scoped Classical Interval

noncomputable section
namespace BalancedGoldbach

open BalancedShiftedResidues BalancedShiftedFixedSharp

theorem residueWindow_zero (q x : ℕ) (T : ℝ) (a : ZMod q) :
    residueWindow q T x 0 a = 0 := by
  simp [residueWindow, sub_self]

private theorem residue_window_grow {q X x u v : ℕ} [NeZero q] (T : ℝ) (a : ZMod q)
    (hx : 0<x) (hv : v≤u) (hX : x+u≤4*X) :
    ‖residueWindow q T x u a-residueWindow q T x v a‖ ≤
      ((u-v:ℕ):ℝ)*(Real.log (4*(X:ℝ))+1) := by
  let d := u-v
  let y := x+v
  have h1 : (y:ℝ)+(d:ℝ)=(x:ℝ)+(u:ℝ) := by
    dsimp only [y,d]
    rw [Nat.cast_add,Nat.cast_sub hv]
    ring
  have h2 : (y:ℝ)=(x:ℝ)+(v:ℝ) := by simp [y]
  have hsum := residue_increment q y d T a
  have hsum' : ‖residuePrefix q T ((y:ℝ)+d) a-residuePrefix q T y a‖ ≤ (d:ℝ)*Real.log (4*(X:ℝ)) := by
    rw [hsum]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _n ∈ (Ioc y (y+d)).filter (fun n : ℕ => (n:ZMod q)=a), Real.log (4*(X:ℝ)) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hI,_⟩ := mem_filter.mp hn
        have hn' := mem_Ioc.mp hI
        have hnp : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le y).trans_lt hn'.1
        have hnX : (n:ℝ) ≤ 4*(X:ℝ) := by
          have hu : y+d=x+u := by dsimp only [y,d]; omega
          exact_mod_cast (hn'.2.trans (hu.le.trans hX))
        rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have he : ‖(n:ℂ)^((T:ℂ)*I)‖=1 := by
          simpa only [Complex.ofReal_natCast] using norm_phase hnp T
        rw [he,mul_one]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnp hnX)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) ?_
        · exact (card_filter_le _ _).trans_eq (by rw [Nat.card_Ioc,Nat.add_sub_cancel_left])
        · have hpos : (1:ℝ)≤4*(X:ℝ) := by
            exact_mod_cast (show 1≤4*X by omega)
          exact Real.log_nonneg hpos
  have hyp : 0 < (y:ℝ) := by exact_mod_cast (hx.trans_le (Nat.le_add_right ..))
  have hP := pole_step hyp (show (y:ℝ)≤(y:ℝ)+d from le_add_of_nonneg_right (Nat.cast_nonneg d)) T
  have hPT : ‖(polePrimitive T ((y:ℝ)+d)-polePrimitive T y)/(q.totient:ℂ)‖ ≤ d := by
    rw [norm_div, Complex.norm_natCast]
    have ht : 1≤(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one ht).trans
      (by simpa only [div_one, add_sub_cancel_left] using hP)
  by_cases hu : IsUnit a
  · have hR : residueWindow q T x u a-residueWindow q T x v a =
        (residuePrefix q T ((y:ℝ)+d) a-residuePrefix q T y a) -
          (polePrimitive T ((y:ℝ)+d)-polePrimitive T y)/(q.totient:ℂ) := by
      simp only [residueWindow,hu, ite_true]
      rw [h1,h2]
      ring
    rw [hR]
    exact (norm_sub_le ..).trans ((add_le_add hsum' hPT).trans_eq (by dsimp only [d]; ring))
  · have hlog : 0≤Real.log (4*(X:ℝ))+1 := by
      have hp : (1:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast (show 1≤4*X by omega)
      exact add_nonneg (Real.log_nonneg hp) (by norm_num)
    simp only [residueWindow,hu,if_false,sub_zero,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hlog

set_option maxHeartbeats 800000 in
/-- Mark off starts with a large residue discrepancy on a coarsely sampled
set of prefixes, then propagate all remaining bounds to every initial sum. -/
theorem sampled_residue_windows (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ) (X H L : ℕ) (K : ℝ),
      2≤X → q≤X → |T|≤(X:ℝ)^2 → (H:ℝ)≤(X:ℝ)/3 → 0<L → 0<K →
      ∃ B ⊆ Ico X (2*X), (B.card:ℝ) ≤
        ((H/L+1:ℕ):ℝ)*(2*C*H*X*Real.log (24*(q:ℝ)*(X:ℝ))^2+
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2)/K^2 ∧
      ∀ x∈Ico X (2*X),x∉B → ∀ u≤H,∀ a : ZMod q,
        ‖residueWindow q T x u a‖ ≤ K+(L:ℝ)*(Real.log (4*(X:ℝ))+1) := by
  obtain ⟨C,hC,hmean⟩ := discrete_residue_mellin_mean hGRH
  refine ⟨C,hC,?_⟩
  intro q _ T X H L K hX hq hT hH hL hK
  let I := Ico X (2*X)
  let J := range (H/L+1)
  let P := J ×ˢ (univ : Finset (ZMod q))
  let f := fun (x : ℕ) (p : ℕ×ZMod q) => residueWindow q T x ((p.1*L:ℕ):ℝ) p.2
  let B := I.filter (fun x => ∃ p ∈ P, K≤‖f x p‖)
  let M := 2*C*H*X*Real.log (24*(q:ℝ)*(X:ℝ))^2+
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2
  have hRow (j : ℕ) (hj : j∈J) : (∑ a : ZMod q, ∑ x∈I,‖f x (j,a)‖^2) ≤ M := by
    have hj' : j≤H/L := by have := mem_range.mp hj; omega
    have hcap : j*L≤H := (Nat.mul_le_mul_right L hj').trans (Nat.div_mul_le_self H L)
    have hcapR : ((j*L:ℕ):ℝ)≤(X:ℝ)/3 := (Nat.cast_le.mpr hcap).trans hH
    rcases Nat.eq_zero_or_pos (j*L) with he | hp
    · simp only [f,he,Nat.cast_zero,residueWindow_zero,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero]
      dsimp only [M]
      positivity
    · have hh := hmean q T X (j*L) hX hq hT hp hcapR
      have hreindex (a : ZMod q) :
          (∑ x∈I,‖f x (j,a)‖^2)=∑ k∈range X,‖residueWindow q T ((X:ℝ)+k) (j*L:ℕ) a‖^2 := by
        dsimp only [I,f]
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [two_mul,Nat.add_sub_cancel_left,Nat.cast_add]
      simp only [hreindex]
      apply hh.trans
      dsimp only [M]
      have hcmp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap : (↑(j*L):ℝ)≤H)
        (show 0≤2*C*X*Real.log (24*(q:ℝ)*(X:ℝ))^2 by positivity)
      linarith only [hcmp]
  have hall : (∑ x∈I,∑ p∈P,‖f x p‖^2) ≤ ((H/L+1:ℕ):ℝ)*M := by
    calc
      _ = ∑ j∈J,∑ a : ZMod q, ∑ x∈I,‖f x (j,a)‖^2 := by
        simp only [P,sum_product]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        exact sum_comm
      _ ≤ ∑ _j ∈ J,M := sum_le_sum hRow
      _ = _ := by rw [sum_const,nsmul_eq_mul]; simp only [J,card_range]
  refine ⟨B,filter_subset ..,sample_card_le I P f hK hall,?_⟩
  intro x hx hxB u hu a
  obtain ⟨j,hj,hju,huL⟩ := round_prefix_down hL hu
  have hgood : ‖f x (j,a)‖≤K := le_of_lt <| lt_of_not_ge (fun h =>
    hxB (mem_filter.mpr ⟨hx,(j,a),mem_product.mpr ⟨hj,mem_univ a⟩,h⟩))
  have hx4 : x+u≤4*X := by
    have hXlu : u≤X := by exact_mod_cast (Nat.cast_le.mpr hu).trans (hH.trans (div_le_self (Nat.cast_nonneg X) (by norm_num)))
    have h := (mem_Ico.mp hx).2
    omega
  have hxp : 0<x := (by omega : 0<X).trans_le (mem_Ico.mp hx).1
  have herr := residue_window_grow T a hxp hju hx4
  have hl : (↑(u-j*L):ℝ)≤L := by exact_mod_cast (show u-j*L≤L by omega)
  have hlog : 0≤Real.log (4*(X:ℝ))+1 := by
    have h : (1:ℝ)≤4*(X:ℝ) := by exact_mod_cast (by omega : 1≤4*X)
    exact add_nonneg (Real.log_nonneg h) (by norm_num)
  exact (norm_le_norm_sub_add _ _).trans
    (by
      change ‖residueWindow q T x u a-residueWindow q T x (j*L:ℕ) a‖+‖f x (j,a)‖≤_
      linarith only [herr,mul_le_mul_of_nonneg_right hl hlog,hgood])

end BalancedGoldbach

end
end BalancedSampledResiduesSection

section BalancedResiduePowerSection

open Finset Filter
open scoped Classical Topology

noncomputable section
namespace BalancedGoldbach

open BalancedShiftedResidues

/-- Polynomial bad-start bound for every fixed modulus and common twist. -/
theorem sampled_power (hGRH : Goldbach.GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ)^(17/36:ℝ)≤H → (H:ℝ)≤(X:ℝ)^(51/100:ℝ) →
    ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(X:ℝ)^(1/32:ℝ) → ∀ T : ℝ, |T|≤(X:ℝ)^2 →
    ∃ B ⊆ Ico X (2*X), (B.card:ℝ)≤(X:ℝ)^(23/25:ℝ) ∧
      ∀ x∈Ico X (2*X),x∉B → ∀ u≤2*H,∀ a : ZMod q,
        ‖residueWindow q T x u a‖≤(H:ℝ)/(X:ℝ)^(1/9:ℝ) := by
  obtain ⟨C,hC,hMean⟩ := sampled_residue_windows hGRH
  let R := 64*C+72
  have hR : 0<R := by dsimp only [R]; positivity
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp hn
  filter_upwards [eventually_ge_atTop (24:ℕ), hlog.eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (show (0:ℝ)<49/100 by norm_num)).comp hn).eventually_ge_atTop 6,
    ((tendsto_rpow_atTop (show (0:ℝ)<25/72 by norm_num)).comp hn).eventually_ge_atTop 2,
    hn.eventually (ThinBoundary.eventual_log_power 1 (1/72) 4 (by norm_num)),
    hn.eventually (ThinBoundary.eventual_log_power 2 (23/25-65/72) (5*R) (by norm_num))]
    with X hX hlogX hX6 hX2 hsmall hpow
  intro H hlo hhi q _ hq T hT
  change (2:ℝ)≤Real.log (X:ℝ) at hlogX
  change (6:ℝ)≤(X:ℝ)^(49/100:ℝ) at hX6
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (by omega : 1≤X)
  have hx : 0<(X:ℝ) := zero_lt_one.trans_le hx1
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 := zero_lt_one.trans_le hq1
  have hqH : (q:ℝ)≤H := hq.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/32:ℝ)≤17/36)).trans hlo)
  have hqX' : (q:ℝ)≤X := hq.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/32:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hqX : q≤X := Nat.cast_le.mp hqX'
  have hHpos : 0<(H:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hHH : ((2*H:ℕ):ℝ)≤(X:ℝ)/3 := by
    have h := mul_le_mul hhi hX6 (by norm_num : (0:ℝ)≤6) (Real.rpow_nonneg hx.le _)
    have he : (X:ℝ)^(51/100:ℝ)*(X:ℝ)^(49/100:ℝ)=X := by rw [←Real.rpow_add hx]; norm_num
    rw [he] at h
    push_cast
    linarith only [h]
  let A := (X:ℝ)^(1/8:ℝ)
  let K := (H:ℝ)/A
  let L := ⌊K⌋₊
  have hA1 : 1≤A := Real.one_le_rpow hx1 (by norm_num)
  have hAp : 0<A := zero_lt_one.trans_le hA1
  have hK2 : 2≤K := by
    apply (le_div_iff₀ hAp).mpr
    change 2≤(X:ℝ)^(25/72:ℝ) at hX2
    have h := mul_le_mul_of_nonneg_right hX2 hAp.le
    change _≤(X:ℝ)^(25/72:ℝ)*(X:ℝ)^(1/8:ℝ) at h
    rw [←Real.rpow_add hx,show (25/72:ℝ)+1/8=17/36 by norm_num] at h
    exact h.trans hlo
  have hK : 0<K := by linarith only [hK2]
  have hL : 0<L := Nat.le_floor (show (1:ℝ)≤K by linarith only [hK2])
  have hhalf : K/2≤(L:ℝ) := by
    have h := Nat.lt_floor_add_one K
    linarith only [h,hK2]
  obtain ⟨B,hB,hcard,hgood⟩ := hMean q T X (2*H) L K (by omega) hqX hT hHH hL hK
  refine ⟨B,hB,hcard.trans ?_,?_⟩
  · have hqLog : Real.log (24*(q:ℝ)*(X:ℝ))≤4*Real.log X := by
      rw [Real.log_mul (by positivity) hx.ne',Real.log_mul (by norm_num) hq0.ne']
      have h24 := Real.log_le_log (by norm_num : (0:ℝ)<24) (by exact_mod_cast hX : (24:ℝ)≤X)
      have hq' := Real.log_le_log hq0 hqX'
      linarith only [h24,hq',hlogX]
    have hLog4 : 2*Real.log (4*(X:ℝ))+2≤6*Real.log X := by
      rw [Real.log_mul (by norm_num) hx.ne']
      have h4 := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤X by exact_mod_cast (show 4≤X by omega))
      linarith only [h4,hlogX]
    have harg : (1:ℝ)≤24*(q:ℝ)*X :=
      (show (1:ℝ)≤24 from by norm_num).trans
        ((le_mul_of_one_le_right (by norm_num : (0:ℝ)≤24) hq1).trans
          (le_mul_of_one_le_right (by positivity) hx1))
    have hqSq := pow_le_pow_left₀ (Real.log_nonneg harg) hqLog 2
    have h4Sq := pow_le_pow_left₀ (show 0≤2*Real.log (4*(X:ℝ))+2 by linarith only [Real.log_nonneg (show (1:ℝ)≤4*(X:ℝ) by linarith only [hx1])]) hLog4 2
    have hNum :
        2*C*((2*H:ℕ):ℝ)*X*Real.log (24*(q:ℝ)*X)^2+2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2≤
        R*(H:ℝ)*X*(Real.log X)^2 := by
      push_cast
      calc
        _ ≤ 2*C*(2*(H:ℝ))*X*(4*Real.log X)^2+2*(H:ℝ)*X*(6*Real.log X)^2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hqSq (by positivity)
          · refine mul_le_mul ?_ h4Sq (by positivity) (by positivity)
            linarith only [mul_le_mul_of_nonneg_right hqH (show 0≤2*(X:ℝ) by positivity)]
        _ = _ := by dsimp only [R]; ring
    have hProbes : (((2*H)/L+1:ℕ):ℝ)≤5*A := calc
      _ ≤ 2*(H:ℝ)/(L:ℝ)+1 := by
        push_cast
        exact add_le_add (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using
          (Nat.cast_div_le : (((2*H)/L:ℕ):ℝ)≤((2*H:ℕ):ℝ)/(L:ℝ))) le_rfl
      _ ≤ 2*(H:ℝ)/(K/2)+1 := add_le_add (div_le_div_of_nonneg_left
        (by positivity : 0≤2*(H:ℝ)) (by positivity : 0<K/2) hhalf) le_rfl
      _ = 4*A+1 := by dsimp only [K]; field_simp <;> ring
      _ ≤ _ := by linarith only [hA1]
    have hN0 : 0≤2*C*((2*H:ℕ):ℝ)*X*Real.log (24*(q:ℝ)*X)^2+
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 := by positivity
    calc
      _ ≤ (5*A)*(R*(H:ℝ)*X*(Real.log X)^2)/K^2 :=
        div_le_div_of_nonneg_right (mul_le_mul hProbes hNum hN0 (by positivity)) (sq_nonneg _)
      _ = (5*R*(Real.log X)^2)*(X:ℝ)*A^3/(H:ℝ) := by dsimp only [K]; field_simp <;> ring
      _ = (5*R*(Real.log X)^2)*((X:ℝ)^(11/8:ℝ)/(H:ℝ)) := by
        have h : (X:ℝ)*A^3=(X:ℝ)^(11/8:ℝ) := by
          dsimp only [A]
          rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
          conv_lhs => lhs; rw [←Real.rpow_one (X:ℝ)]
          rw [←Real.rpow_add hx]
          norm_num
        rw [←h]
        ring
      _ ≤ (5*R*(Real.log X)^2)*(X:ℝ)^(65/72:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hlo).trans_eq ?_
        rw [←Real.rpow_sub hx]
        norm_num
      _ ≤ (X:ℝ)^(23/25:ℝ) := by
        have hp := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le (65/72))
        rw [←Real.rpow_add hx,show (23/25-65/72:ℝ)+65/72=23/25 by ring] at hp
        exact hp
  · intro x hxI hxB u hu a
    refine (hgood x hxI hxB u hu a).trans ?_
    have hL' : (L:ℝ)≤K := Nat.floor_le hK.le
    have hlog4 : Real.log (4*(X:ℝ))+1 ≤ 3*Real.log X := by
      rw [Real.log_mul (by norm_num) hx.ne']
      linarith only [Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤X by exact_mod_cast (show 4≤X by omega)),hlogX]
    calc
      _ ≤ K+K*(3*Real.log X) := by
        refine add_le_add le_rfl (mul_le_mul hL' hlog4 ?_ hK.le)
        exact add_nonneg (Real.log_nonneg (by linarith only [hx1] : (1:ℝ)≤4*(X:ℝ))) (by norm_num)
      _ ≤ K*(4*Real.log X) := by nlinarith only [hlogX,hK.le,mul_nonneg hK.le (show 0≤Real.log X-1 by linarith only [hlogX])]
      _ ≤ K*(X:ℝ)^(1/72:ℝ) := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hsmall) hK.le
      _ = _ := by
        dsimp only [K,A]
        rw [div_mul_eq_mul_div,mul_div_assoc,←Real.rpow_sub hx,show (1/72-1/8:ℝ)= -(1/9) by norm_num,
          Real.rpow_neg hx.le]
        rfl

end BalancedGoldbach

end
end BalancedResiduePowerSection

section BalancedTwistTransferSection

open Complex Finset
open scoped Classical Interval

noncomputable section
namespace BalancedTwistTransfer

open GoldbachBalancedLinear
open MinorArcs.Spectrum (Separated)

private theorem separated_local_prefix_exceptions {X H : ℕ} (F bad : Finset ℕ) (hF : F ⊆ Ico X (2*X)) (hs : Separated H F)
    (f : ℕ→ℕ→ℂ) {B : ℝ} (hlarge : ∀ x∈F, ∃ t ≤ H, 2*B < ‖∑ n∈Ioc x (x+t),f x n‖)
    (hgood : ∀ x∈F, ∀ y∈Ico X (2*X), y∈Ioc (x-H) x → y∉bad → ∀ j ≤ 2*H, ‖∑ n∈Ioc y (y+j),f x n‖ ≤ B) :
    H*(F.card-1) ≤ bad.card := by
  let G := F.filter (fun x => X+H ≤ x)
  let cell := fun x : ℕ => Ioc (x-H) x
  have hsmall : (F \ G).card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    obtain ⟨hxf,hxg⟩ := mem_sdiff.mp hx
    obtain ⟨hyf,hyg⟩ := mem_sdiff.mp hy
    have hxl := (mem_Ico.mp (hF hxf)).1
    have hyl := (mem_Ico.mp (hF hyf)).1
    have hxu : x < X+H := lt_of_not_ge (fun h => hxg (mem_filter.mpr ⟨hxf,h⟩))
    have hyu : y < X+H := lt_of_not_ge (fun h => hyg (mem_filter.mpr ⟨hyf,h⟩))
    rcases lt_trichotomy x y with h | h | h
    · have he := hs x hxf y hyf h; omega
    · exact h
    · have he := hs y hyf x hxf h; omega)
  have hcnt : F.card-1 ≤ G.card := by
    have h := card_sdiff_add_card_eq_card (show G ⊆ F from filter_subset ..)
    omega
  have hsub : G.biUnion cell ⊆ bad := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨hxf,hfloor⟩ := mem_filter.mp hx
    obtain ⟨hyl,hyu⟩ := mem_Ioc.mp hy
    have hx2 := (mem_Ico.mp (hF hxf)).2
    have hyI : y∈Ico X (2*X) := mem_Ico.mpr ⟨by omega,by omega⟩
    by_contra hnot
    obtain ⟨t,ht,hbig⟩ := hlarge x hxf
    have hb (a : ℕ) (ha : x ≤ a) (ha' : a ≤ x+H) : ‖∑ n∈Ioc y a,f x n‖ ≤ B := by
      have he := hgood x hxf y hyI hy hnot (a-y) (by omega)
      simpa only [Nat.add_sub_of_le (hyu.trans ha)] using he
    have he : (∑ n∈Ioc x (x+t),f x n)=(∑ n∈Ioc y (x+t),f x n)-(∑ n∈Ioc y x,f x n) := by
      rw [←sum_Ioc_consecutive (f x) hyu (Nat.le_add_right x t)]; abel
    rw [he] at hbig
    have hh := (norm_sub_le ..).trans (add_le_add (hb (x+t) (Nat.le_add_right ..) (Nat.add_le_add_left ht _))
      (hb x le_rfl (Nat.le_add_right ..)))
    linarith only [hh,hbig]
  have hdis : (↑G : Set ℕ).PairwiseDisjoint cell := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
    obtain ⟨hl',hu'⟩ := mem_Ioc.mp hz'
    rcases lt_or_gt_of_ne hne with h | h
    · have he := hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h; omega
    · have he := hs y (mem_filter.mp hy).1 x (mem_filter.mp hx).1 h; omega
  have hcells : (G.biUnion cell).card=G.card*H := by
    rw [card_biUnion hdis]
    calc _ = ∑ _x∈G,H := sum_congr rfl (fun x hx => by
            change (Ioc (x-H) x).card=H
            rw [Nat.card_Ioc]; have := (mem_filter.mp hx).2; omega)
         _ = _ := by simp
  calc _ ≤ H*G.card := Nat.mul_le_mul_left _ hcnt
       _ = (G.biUnion cell).card := by rw [hcells,Nat.mul_comm]
       _ ≤ _ := card_le_card hsub


private def twist (T x : ℝ) : ℂ := Complex.exp (Complex.I*((T/x:ℝ):ℂ))

set_option maxHeartbeats 800000 in
private theorem norm_twist_diff (T : ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    ‖twist T y-twist T x‖ ≤ |T| * |x-y|/(x*y) := by
  have he : twist T y-twist T x =
      twist T x*(Complex.exp (Complex.I*((T/y-T/x:ℝ):ℂ))-1) := by
    unfold twist
    rw [mul_sub,←Complex.exp_add,mul_one]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,show ‖twist T x‖=1 by
    unfold twist
    rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I],one_mul]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=T/y-T/x)
  have hid : T/y-T/x=T*(x-y)/(x*y) := by field_simp <;> ring
  rw [Real.norm_eq_abs,hid,abs_div,abs_mul,abs_of_pos (mul_pos hx hy)] at hb
  simpa only [←hid] using hb

theorem weight_eq_cpow {n : ℕ} (hn : 0<n) (T : ℝ) :
    LogTwist.weight T n = (n:ℂ)^((T:ℂ)*I) := by
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn0]
  change Complex.exp (I*↑(T*Real.log n))=Complex.exp (Complex.log (n:ℂ)*((T:ℂ)*I))
  rw [←Complex.ofReal_natCast,←Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1
  push_cast
  ring

/-- A common inverse from the bilinear problem forces a large set of nearby
bad starts for one fixed Mellin height, even though their additive phases differ. -/
theorem common_twist_bad_starts {X H q : ℕ} (hX : 0<X) (hH : 0<H) (hq : 0<q)
    {D T B : ℝ} (hD : 1≤D) (hB : 0≤B) (hT : |T|≤((X:ℝ)/H)^2*D)
    (F bad : Finset ℕ) (hF : F ⊆ Ico X (2*X)) (hs : Separated H F)
    (z : ℕ→ℂ) (hz : ∀ x∈F,‖z x‖=1) (f : ℕ→ℂ)
    (hNear : ∀ x∈F,‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖≤D/H)
    (hLarge : ∀ x∈F,∃ t≤H,32*D*B<‖∑ n∈Ioc x (x+t),f n*(z x)^n‖)
    (hUniform : ∀ y∈Ico X (2*X),y∉bad → ∀ j≤2*H,∀ (w : ℂ),
      ‖w‖=1 → w^q=1 → ‖∑ n∈Ioc y (y+j), f n*w^n*LogTwist.weight (T/q) n‖ ≤ B) :
    H*(F.card-1) ≤ bad.card := by
  have hXp := (Nat.cast_pos.mpr hX : (0:ℝ)<X)
  have hHp := (Nat.cast_pos.mpr hH : (0:ℝ)<H)
  have hH1 : 1≤(H:ℝ) := by exact_mod_cast hH
  have hqp := (Nat.cast_pos.mpr hq : (0:ℝ)<q)
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hD0 : 0≤D := zero_le_one.trans hD
  have hscaled : |T/q|≤((X:ℝ)/H)^2*D := by
    rw [abs_div,abs_of_pos hqp]
    exact (div_le_self (abs_nonneg _) hq1).trans hT
  refine separated_local_prefix_exceptions F bad hF hs (fun x n => f n*(z x)^n)
    (B:=16*D*B) (fun x hx => ?_) ?_
  · obtain ⟨t,ht,htw⟩ := hLarge x hx
    refine ⟨t,ht,?_⟩
    linarith only [htw]
  intro x hx y hy hyx hyBad j hj
  have hx0 := (mem_Ico.mp (hF hx)).1
  have hy0 := (mem_Ico.mp hy).1
  have hxR : (X:ℝ)≤x := Nat.cast_le.mpr hx0
  have hyR : (X:ℝ)≤y := Nat.cast_le.mpr hy0
  have hxr := hXp.trans_le hxR
  have hyr := hXp.trans_le hyR
  have hxy : y≤x := (mem_Ioc.mp hyx).2
  have hdist : |(x:ℝ)-y|≤H := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hxy))]
    have h : x≤y+H := by have hh := (mem_Ioc.mp hyx).1; omega
    linarith only [show (x:ℝ)≤y+H by exact_mod_cast h]
  have hmove : ‖twist T y-twist T x‖≤D/H := calc
    _ ≤ |T| * |(x:ℝ)-y|/(x*y) := norm_twist_diff T hxr hyr
    _ ≤ (((X:ℝ)/H)^2*D)*(H:ℝ)/((X:ℝ)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul hT hdist (abs_nonneg _) (by positivity)) (by positivity)
      |>.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hXp)
        (by rw [sq]; exact mul_le_mul hxR hyR hXp.le hxr.le))
    _ = D/H := by field_simp
  have hclose : ‖(z x)^q-twist T y‖≤2*D/H := calc
    _ ≤ ‖(z x)^q-twist T x‖+‖twist T y-twist T x‖ := by
      rw [norm_sub_rev (twist T y) (twist T x)]
      exact norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ D/H+D/H := add_le_add (hNear x hx) hmove
    _ = _ := by ring
  have htransfer := LogTwist.transfer_to_log_twist (x:=y) (H:=2*H) (t:=j) (q:=q)
    (hX.trans_le hy0) hj hq f (hz x hx) (T:=T) (ρ:=2*D/H) (B:=B)
    (by positivity) hB hclose (by
      intro w hw hwq u hu
      exact hUniform y hy hyBad u (hu.trans hj) w hw hwq)
  apply htransfer.trans
  have hlead : (2*(H:ℝ))*(2*(2*D/H)/q)≤8*D := calc
    _ ≤ (2*(H:ℝ))*(2*(2*D/H)) :=
      mul_le_mul_of_nonneg_left (div_le_self (by positivity) hq1) (by positivity)
    _ = _ := by field_simp <;> ring
  have hheight : (2*(H:ℝ))*(|T/q| * (((2*(H:ℝ))+1)/(y:ℝ)^2))≤6*D := calc
    _ ≤ (2*(H:ℝ))*((((X:ℝ)/H)^2*D)*((3*(H:ℝ))/(X:ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul hscaled _ (by positivity) (by positivity)
      refine (div_le_div_of_nonneg_right (show 2*(H:ℝ)+1≤3*H by linarith only [hH1]) (by positivity : 0≤(y:ℝ)^2)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hXp)
        (pow_le_pow_left₀ hXp.le hyR 2)
    _ = _ := by field_simp <;> ring
  push_cast
  have hfac : 1+2*(H:ℝ)*(2*(2*D/H)/q+|T/q| * ((2*(H:ℝ)+1)/(y:ℝ)^2))≤16*D := by
    rw [mul_add]
    linarith only [hlead,hheight,hD]
  exact (mul_le_mul_of_nonneg_left hfac hB).trans_eq (by ring)

end BalancedTwistTransfer

end
end BalancedTwistTransferSection

section BalancedTwistedPrimePrefixesSection

open Finset Complex
open scoped Classical Interval

noncomputable section
namespace BalancedGoldbach

open GoldbachBalancedLinear (primeWeight)
open BalancedShiftedResidues
open BalancedShiftedFixedSharp (polePrimitive integral_phase_eq norm_phase)

private theorem prime_residue_unit {q y n : ℕ} [NeZero q] (hq : q≤y) (hn : y<n)
    (hp : n.Prime) : IsUnit (n:ZMod q) := by
  rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp]
  exact fun hd => (not_le.mpr (hq.trans_lt hn)) (Nat.le_of_dvd (NeZero.pos q) hd)

/-- Every root-of-unity phase in a fixed Mellin twist is controlled by the
same set of residue-class discrepancies, with an elementary prime-power term. -/
theorem prime_mellin_prefix_le {q y u : ℕ} [NeZero q] (hq : q≤y) (hu : u^2≤16*y) (T : ℝ)
    {w : ℂ} (hw : ‖w‖=1) (hwq : w^q=1) {E M : ℝ} (hE : 0≤E)
    (hErr : ∀ a : ZMod q, IsUnit a → ‖residueWindow q T y u a‖≤E)
    (hPole : ‖polePrimitive T ((y:ℝ)+u)-polePrimitive T y‖≤M) :
    ‖∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*w^n*GoldbachBalancedLinear.LogTwist.weight T n‖≤
      (q:ℝ)*(E+M)+((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
  let g := fun n : ℕ => if IsUnit (n:ZMod q) then w^n*(n:ℂ)^((T:ℂ)*I) else 0
  have hg (n : ℕ) (hn : n∈Ioc y (y+u)) : ‖g n‖≤1 := by
    have hnp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_le y).trans_lt (mem_Ioc.mp hn).1
    unfold g
    split
    · rw [norm_mul,norm_pow,hw,one_pow,one_mul,
        show ‖(n:ℂ)^((T:ℂ)*I)‖=1 by simpa only [Complex.ofReal_natCast] using norm_phase hnp T]
    · simp
  have hpEq :
      (∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*w^n*GoldbachBalancedLinear.LogTwist.weight T n)=
        ∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*g n := by
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hc := prime_residue_unit hq (mem_Ioc.mp hn).1 hp
      rw [BalancedTwistTransfer.weight_eq_cpow ((Nat.zero_le y).trans_lt (mem_Ioc.mp hn).1),show g n=w^n*(n:ℂ)^((T:ℂ)*I) by simp only [g,hc,ite_true],mul_assoc]
    · simp only [primeWeight,hp,ite_false,Complex.ofReal_zero,zero_mul]
  have hΛ :
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*g n)=
       ∑ n∈(Ioc y (y+u)).filter (fun n : ℕ => IsUnit (n:ZMod q)),
        (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I)*w^n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hu : IsUnit (n:ZMod q)
    · simp only [g,hu,ite_true]; ring
    · simp only [g,hu,ite_false,mul_zero]
  have hR := mellin_rational_prefix_bound y u T hwq hw hE hErr hPole
  have hpw := BalancedLocalPowers.prime_weight_error y u hu g hg
  rw [hpEq]
  apply (norm_le_norm_sub_add _ (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*g n)).trans
  rw [norm_sub_rev]
  exact (add_le_add hpw (hΛ ▸ hR)).trans_eq (add_comm ..)

theorem log_power_cost (X v : ℕ) (hX : 3≤X) (hv : v≤3*X) :
    ((5*(Nat.log 2 v+1):ℕ):ℝ)*Real.log v≤ 70*(Real.log X)^2 := by
  have hx : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hlg : 1≤Real.log X := (Real.le_log_iff_exp_le hx).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have hm : Real.log v≤2*Real.log X := by
    rcases Nat.eq_zero_or_pos v with rfl | hvp
    · simp only [Nat.cast_zero,Real.log_zero]; linarith only [hlg]
    · apply (Real.log_le_log (Nat.cast_pos.mpr hvp)
        (by exact_mod_cast hv : (v:ℝ)≤(3*X:ℕ))).trans
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
      have h3 := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)
      linarith only [h3]
  have hd : (Nat.log 2 v:ℝ)≤4*Real.log X := by
    rw [←Real.natFloor_logb_natCast]
    have h2 : (1:ℝ)/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (by linarith : 0≤Real.log 2))).trans
    apply (div_le_iff₀ (by linarith : 0<Real.log 2)).mpr
    have h := mul_le_mul_of_nonneg_right h2 (show 0≤4*Real.log X by linarith)
    linarith only [hm,h]
  have hc : ((5*(Nat.log 2 v+1):ℕ):ℝ)≤35*Real.log X := by
    push_cast
    linarith only [hd,hlg]
  exact (mul_le_mul hc hm (Real.log_natCast_nonneg _) (by positivity [Real.log_natCast_nonneg X])).trans_eq (by ring)

end BalancedGoldbach

end
end BalancedTwistedPrimePrefixesSection

section BalancedMellinPhaseSection

open Complex Finset

namespace BalancedGoldbach

/-- The imaginary shift in the log derivative multiplies the Dirichlet coefficient
at v by the Mellin phase v^(iT). -/
theorem shifted_perron_power {v : ℝ} (hv : 0 < v) (s : ℂ) (T : ℝ) :
    (v : ℂ) ^ (-(s - (T : ℂ) * I)) = (v : ℂ) ^ (-s) * (v : ℂ) ^ ((T : ℂ) * I) := by
  rw [show -(s - (T : ℂ) * I) = -s + (T : ℂ) * I by ring]
  exact cpow_add _ _ (ofReal_ne_zero.mpr hv.ne')

/-- Moving the ordinates changes only the center of each counting slice. -/
theorem translated_ordinate_slice {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    (ordinate : ι → ℝ) (T center : ℝ) :
    (Z.filter (fun i => |ordinate i + T - center| ≤ 1)).card =
      (Z.filter (fun i => |ordinate i - (center - T)| ≤ 1)).card := by
  simp only [sub_sub_eq_add_sub]

/-- A large common Mellin twist has a small principal-character integral. -/
theorem norm_mellin_pole_integral_le {a b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T ≠ 0) :
    ‖∫ v in a..b, (v : ℂ) ^ ((T : ℂ) * I)‖ ≤ (a + b) / |T| := by
  let z : ℂ := (T : ℂ) * I
  change ‖∫ v in a..b, (v : ℂ) ^ z‖ ≤ _
  have hzRe : z.re = 0 := by simp [z]
  have hnorm (v : ℝ) (hv : 0 < v) : ‖(v : ℂ) ^ (z + 1)‖ = v := by
    rw [norm_cpow_eq_rpow_re_of_pos hv, add_re, hzRe, one_re, zero_add, Real.rpow_one]
  have hden : |T| ≤ ‖z + 1‖ := by simpa [z] using abs_im_le_norm (z + 1)
  rw [integral_cpow (Or.inl (by rw [hzRe]; norm_num)), norm_div]
  calc
    _ ≤ (a + b) / ‖z + 1‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans_eq (by rw [hnorm b hb, hnorm a ha, add_comm])
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hT) hden

/-- The remaining frequency region forces the common Mellin height to be large. -/
theorem mellin_height_from_frequency {X H P q K T : ℝ}
    (hX : 0 < X) (hH : 0 < H) (hq : 0 < q)
    (hvariation : q * K ≤ P / 2)
    (hphase : P / H ≤ q * K / H + |T| * q / X) :
    X * P / (2 * q * H) ≤ |T| := by
  have hp : P / (2 * H) ≤ |T| * q / X := calc
    P / (2 * H) = P / H - (P / 2) / H := by ring
    _ ≤ P / H - q * K / H := by
      exact sub_le_sub_left (div_le_div_of_nonneg_right hvariation hH.le) _
    _ ≤ _ := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 2 * q * H)).2
  have hs := (div_le_div_iff₀ (by positivity : 0 < 2 * H) hX).1 hp
  convert hs using 1 <;> ring

end BalancedGoldbach

end BalancedMellinPhaseSection

section BalancedMinorTwistExclusionSection

open Complex Finset Filter
open scoped Classical Topology

noncomputable section
namespace BalancedGoldbach

open GoldbachBalancedLinear (primeWeight)
open GoldbachBalancedLinear.MinorArcs.Spectrum (Separated)
open BalancedShortMinor (phase onMajor)
open BalancedShiftedFixedSharp (polePrimitive integral_phase_eq)

theorem const_mul_rpow_eventual (a b C : ℝ) (hab : a<b) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^a ≤ (X:ℝ)^b := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := (tendsto_rpow_atTop (show 0<b-a by linarith)).comp hn
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop (1:ℕ)] with X hC hX
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  change C≤(X:ℝ)^(b-a) at hC
  refine (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le _)).trans_eq ?_
  rw [←Real.rpow_add hx]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
/-- The inverse with a common logarithmic height is incompatible with a dense
family of large prime prefixes off the power-size major arcs. -/
theorem no_outer_common_inverse (hGRH : Goldbach.GRH) :
    ∀ᶠ X : ℕ in atTop, let D := (X:ℝ)^(1/1000:ℝ)
    ∀ H : ℕ,(X:ℝ)^(17/36:ℝ)≤H → H^2≤X → 2*H≤X →
    ∀ Q : ℕ,(X:ℝ)^(1/40:ℝ)≤Q → (Q:ℝ)≤(X:ℝ)^(1/32:ℝ) →
    ∀ l : ℝ,0<l → l≤D → ∀ (F : Finset ℕ),F⊆Ico X (2*X) →
    Separated H F → (X:ℝ)/H≤D*F.card →
    ∀ θ : ℕ→ℝ,(∀ x∈F,¬onMajor H Q (θ x)) →
    (∀ x∈F,∃ t≤H,(H:ℝ)/l≤‖∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*(phase (θ x))^n‖) →
    ∀ (q : ℕ),0<q → (q:ℝ)≤D → ∀ T : ℝ, |T|≤((X:ℝ)/H)^2*D →
    (∀ x∈F,‖(phase (θ x))^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖≤D/H) → False := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [sampled_power hGRH,eventually_ge_atTop (3:ℕ),
    const_mul_rpow_eventual (3/1000) (1/9) 120 (by norm_num),
    const_mul_rpow_eventual (4/1000) (1/40) 600 (by norm_num),
    const_mul_rpow_eventual (23/25) (999/1000) 3 (by norm_num),
    hn.eventually (ThinBoundary.eventual_log_power 2 (17/36-1/500) 8400 (by norm_num))]
    with X hSample hX hEscale hPscale hCount hLP
  intro D H hlo hHs hHX Q hQlo hQhi l hl hlD F hFI hSep hF θ hOff hLarge q hq hqD T hT hNear
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hH : 0<(H:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hHp : 0<H := Nat.cast_pos.mp hH
  have hH1 : 1≤(H:ℝ) := by exact_mod_cast hHp
  have hD : 1≤D := Real.one_le_rpow hx1 (by norm_num)
  have hDp : 0<D := zero_lt_one.trans_le hD
  have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hDH : D≤(H:ℝ) := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/1000:ℝ)≤17/36)).trans hlo
  have hDQ : D≤(Q:ℝ) := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/1000:ℝ)≤1/40)).trans hQlo
  have hQp := hDp.trans_le hDQ
  have hF' : F.Nonempty := by
    apply card_pos.mp
    have h := (div_pos hx hH).trans_le hF
    by_contra! hf
    have he : F.card=0 := by omega
    simp only [he,Nat.cast_zero,mul_zero] at h
    exact h.false.elim
  obtain ⟨x,hxF⟩ := hF'
  have hXx : (X:ℝ)≤x := Nat.cast_le.mpr (mem_Ico.mp (hFI hxF)).1
  have hxx := hx.trans_le hXx
  let τ := T/(q:ℝ)
  have hTau : (X:ℝ)*Q/(H*q)≤|τ| := by
    have hFar (a : ℤ) : (q:ℝ)*((Q:ℝ)/q)/H≤|(q:ℝ)*(θ x)-(a:ℝ)| := by
      rw [show (q:ℝ)*((Q:ℝ)/q)=Q by field_simp]
      exact (lt_of_not_ge (fun he => hOff x hxF ⟨a,q,hq,hqD.trans hDQ,he⟩)).le
    have hBudget : (D/(H:ℝ))/4≤((q:ℝ)*((Q:ℝ)/q)/H)/2 := by
      rw [show (q:ℝ)*((Q:ℝ)/q)=Q by field_simp]
      linarith only [div_le_div_of_nonneg_right hDQ hH.le,div_nonneg hDp.le hH.le]
    have hLarge := BalancedOuterFrequency.large_height_of_minor_inverse (q:=q) (α:=θ x)
      (T:=T) (x:=(x:ℝ)) (H:=(H:ℝ)) (Q:=((Q:ℝ)/q)) hxx hH (hNear x hxF) hFar hBudget
    rw [show (q:ℝ)*((Q:ℝ)/q)=Q by field_simp] at hLarge
    have h := (le_div_iff₀ (by positivity : 0<2*Real.pi*(x:ℝ))).mp hLarge
    have hP : 1≤Real.pi := by linarith [Real.pi_gt_three]
    have hXπ : (X:ℝ)≤Real.pi*(x:ℝ) := hXx.trans (le_mul_of_one_le_left hxx.le hP)
    have hXt : (X:ℝ)*Q/H≤|T| := calc
      _ ≤ (Real.pi*(x:ℝ))*Q/H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hXπ hQp.le) hH.le
      _ = ((Q:ℝ)/H/2)*(2*Real.pi*(x:ℝ)) := by ring
      _ ≤ _ := h
    dsimp only [τ]
    rw [abs_div,abs_of_pos hqp,←div_div]
    exact div_le_div_of_nonneg_right hXt hqp.le
  have hTauP : 0 < |τ| := (by positivity : 0<(X:ℝ)*Q/(H*q)).trans_le hTau
  have hTauX : |τ|≤(X:ℝ)^2 := by
    calc
      _ ≤ |T| := by dsimp only [τ]; rw [abs_div,abs_of_pos hqp]; exact div_le_self (abs_nonneg _) hq1
      _ ≤ ((X:ℝ)/H)^2*D := hT
      _ ≤ ((X:ℝ)/H)^2*((H:ℝ)^2) := mul_le_mul_of_nonneg_left
        (hDH.trans (by rw [sq]; exact le_mul_of_one_le_right hH.le hH1)) (sq_nonneg _)
      _ = _ := by field_simp
  have hHH : (H:ℝ)≤(X:ℝ)^(51/100:ℝ) := by
    refine ((Real.le_sqrt hH.le hx.le).mpr (by exact_mod_cast hHs)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨B,hBI,hB,hGood⟩ := hSample H hlo hHH q (hqD.trans (hDQ.trans hQhi)) τ hTauX
  let L := (H:ℝ)/(40*D^2)
  let W := (H:ℝ)/(120*D^2)
  have hW : 0<W := by positivity
  have hL : 0<L := by positivity
  have hThree : W+W+W=L := by dsimp only [W,L]; ring
  have hd3 : D^3=(X:ℝ)^(3/1000:ℝ) := by
    change ((X:ℝ)^(1/1000:ℝ))^3=_
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]; norm_num
  have hd4 : D^4=(X:ℝ)^(4/1000:ℝ) := by
    change ((X:ℝ)^(1/1000:ℝ))^4=_
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]; norm_num
  have hUniform (y : ℕ) (hy : y∈Ico X (2*X)) (hb : y∉B) (u : ℕ) (hu : u≤2*H)
      (w : ℂ) (hw : ‖w‖=1) (hwq : w^q=1) :
      ‖∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*w^n*GoldbachBalancedLinear.LogTwist.weight (T/q) n‖≤L := by
    have hylo := (mem_Ico.mp hy).1
    have hyhi := (mem_Ico.mp hy).2
    have hy0 : (0:ℝ)<y := hx.trans_le (Nat.cast_le.mpr hylo)
    have hu3 : y+u≤3*X := by omega
    have hqY : q≤y := Nat.cast_le.mp (hqD.trans (hDH.trans (by exact_mod_cast (show H≤y by omega))))
    have huS : u^2≤16*y := calc
      _ ≤ (2*H)^2 := Nat.pow_le_pow_left hu 2
      _ = 4*(H^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hHs |>.trans (by omega)
    let A := (H:ℝ)/(X:ℝ)^(1/9:ℝ)
    let M := 5*(H:ℝ)*q/Q
    have hPole : ‖polePrimitive τ ((y:ℝ)+u)-polePrimitive τ y‖≤M := by
      rw [←integral_phase_eq]
      have hτ0 : τ≠0 := abs_pos.mp hTauP
      refine (norm_mellin_pole_integral_le hy0 (by positivity) hτ0).trans ?_
      have hycap : (y:ℝ)+((y:ℝ)+u)≤5*X := by
        have h := (mem_Ico.mp hy).2
        have hR : (y:ℝ)≤2*X := by exact_mod_cast h.le
        have h₃ : (y:ℝ)+u≤3*X := by exact_mod_cast hu3
        linarith only [h₃,hR]
      calc
        _ ≤ (5*(X:ℝ))/|τ| := div_le_div_of_nonneg_right hycap hTauP.le
        _ ≤ (5*(X:ℝ))/((X:ℝ)*Q/(H*q)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hTau
        _ = M := by dsimp only [M]; field_simp
    have hAp : (q:ℝ)*A≤W := by
      have hPow := hEscale
      rw [←hd3] at hPow
      dsimp only [A,W]
      rw [←mul_div_assoc,div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqD (sq_nonneg D))
        (show 0≤120*(H:ℝ) by positivity)
      have h' := mul_le_mul_of_nonneg_right hPow hH.le
      nlinarith only [h,h']
    have hMp : (q:ℝ)*M≤W := by
      have hPow : 600*D^4≤(Q:ℝ) := (show 600*D^4≤(X:ℝ)^(1/40:ℝ) by rw [hd4]; exact hPscale).trans hQlo
      dsimp only [M,W]
      rw [←mul_div_assoc,div_le_div_iff₀ hQp (show 0<120*D^2 by positivity)]
      have h := pow_le_pow_left₀ hqp.le hqD 2
      have h' := mul_le_mul_of_nonneg_right h (show 0≤600*(H:ℝ)*D^2 by positivity)
      have h'' := mul_le_mul_of_nonneg_right hPow hH.le
      nlinarith only [h',h'']
    have hLog : ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u)≤W := by
      refine (by simpa only [Nat.cast_add] using log_power_cost X (y+u) hX hu3 :
        ((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u)≤70*(Real.log X)^2).trans ?_
      have hd2 : D^2=(X:ℝ)^(1/500:ℝ) := by
        change ((X:ℝ)^(1/1000:ℝ))^2=_
        rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]; norm_num
      dsimp only [W]
      apply (le_div_iff₀ (show 0<120*D^2 by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hLP (sq_nonneg D)
      rw [hd2,←Real.rpow_add hx,show (17/36-1/500:ℝ)+1/500=17/36 by ring,←hd2] at h
      nlinarith only [h,hlo]
    have hh := prime_mellin_prefix_le hqY huS τ hw hwq (by positivity : 0≤A)
      (fun a _ => hGood y hy hb u hu a) hPole
    have hsum : (q:ℝ)*(A+M)+((5*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u)≤L := by
      rw [mul_add,←hThree]
      exact add_le_add (add_le_add hAp hMp) hLog
    exact hh.trans hsum
  have hu := BalancedTwistTransfer.common_twist_bad_starts (show 0<X by omega) hHp hq hD hL.le hT
    F B hFI hSep (fun x => phase (θ x)) (fun x _ => Complex.norm_exp_ofReal_mul_I _)
    (fun n => (primeWeight n:ℂ)) hNear (fun x hx => ?_) hUniform
  · have hr : H≤(X:ℝ)^(23/25:ℝ) := hHH.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (51/100:ℝ)≤23/25))
    have hf1 : 1≤F.card := card_pos.mpr ⟨x,hxF⟩
    have hU := (Nat.cast_le.mpr hu : ((H*(F.card-1):ℕ):ℝ)≤B.card).trans hB
    rw [Nat.cast_mul,Nat.cast_sub hf1,Nat.cast_one] at hU
    have hcountR : (X:ℝ)/D≤(H:ℝ)*F.card := by
      apply (div_le_iff₀ hDp).mpr
      have ht := (div_le_iff₀ hH).mp hF
      linarith only [ht]
    have he : (X:ℝ)/D=(X:ℝ)^(999/1000:ℝ) := by
      change (X:ℝ)/(X:ℝ)^(1/1000:ℝ)=_
      conv_lhs => lhs; rw [←Real.rpow_one (X:ℝ)]
      rw [←Real.rpow_sub hx]; norm_num
    rw [he] at hcountR
    linarith only [hU,hr,hcountR,hCount,Real.rpow_pos_of_pos hx (23/25:ℝ)]
  · obtain ⟨t,ht,hg⟩ := hLarge x hx
    refine ⟨t,ht,lt_of_lt_of_le ?_ hg⟩
    have hld := div_le_div_of_nonneg_left hH.le hl hlD
    have he : 32*D*L=(4/5:ℝ)*((H:ℝ)/D) := by dsimp only [L]; field_simp <;> ring
    rw [he]
    exact (mul_lt_of_lt_one_left (div_pos hH hDp) (by norm_num)).trans_le hld

end BalancedGoldbach

end
end BalancedMinorTwistExclusionSection

section BalancedFullMinorPowerSection

open Finset Complex Filter
open scoped Interval Classical Topology

noncomputable section
namespace BalancedMinorAssembly

open GoldbachBalancedLinear ShortPrimeWindows ShortAPBoxedHB
open ShortAPHeathBrown (rangeCutoff)
open BalancedShortMinor (phase onMajor)
open BalancedGoldbach (const_mul_rpow_eventual)

set_option maxHeartbeats 1000000 in
theorem power_minor (hGRH : Goldbach.GRH) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1/1000 ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ,(X:ℝ)^(17/36:ℝ)≤H → H^2≤X → 2*H≤X →
    ∀ Q : ℕ,(X:ℝ)^(1/40:ℝ)≤Q → (Q:ℝ)≤(X:ℝ)^(1/32:ℝ) →
    ∃ B : Finset ℕ,(B.card:ℝ)≤(X:ℝ)/(X:ℝ)^ρ ∧
      ∀ x∈Ico X (2*X),x∉B → ∀ t≤H,∀ θ : ℝ, ¬onMajor H Q θ →
        ‖∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*(phase θ)^n‖≤(H:ℝ)/(X:ℝ)^ρ := by
  let k : ℕ := 200
  let A := 2*k+4
  let e := 4*k+8
  obtain ⟨σ,hσ,hMid⟩ := BalancedTypeIIBox.intermediate_box_inverse A k (κ:=1/1000) (by norm_num)
  obtain ⟨K,J,hTwo⟩ := BalancedTwoSmoothBox.ordered_pair_at e k
  let N := max (e+3) (max K J)
  let ρ := min σ (min (1/1000:ℝ) (1/(400*((N:ℝ)+1))))
  have hρ : 0<ρ := lt_min hσ (lt_min (by norm_num) (by positivity))
  have hρ' : ρ≤1/1000 := (min_le_right ..).trans (min_le_left ..)
  have hρσ : ρ≤σ := min_le_left ..
  have hρN : ρ≤1/(400*((N:ℝ)+1)) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ρ,hρ,hρ',?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht (a : ℝ) (ha : 0<a) := (tendsto_rpow_atTop ha).comp hn
  have hLg := Real.tendsto_log_atTop.comp hn
  have hδ : 0<17/36-ρ := by linarith only [hρ']
  filter_upwards [hMid,BalancedGoldbach.no_outer_common_inverse hGRH,box_regimes k (by decide),
    familyCap_log k,BalancedGroupPower.coefficient_power k hρ,eventually_ge_atTop (4:ℕ),
    hLg.eventually_ge_atTop 2,
    (ht ρ hρ).eventually_ge_atTop (max 100000 ((BalancedTwoSmoothBox.pairConstant k:ℝ)+1)),
    (ht (1/100) (by norm_num)).eventually_ge_atTop 128,
    (ht (5/12) (by norm_num)).eventually_ge_atTop (12*(2:ℝ)^(2*k)),
    const_mul_rpow_eventual (1/400) (1/100) 16 (by norm_num),
    const_mul_rpow_eventual (1/400) (1/4) 2 (by norm_num),
    const_mul_rpow_eventual (1/400) (1/40) 576 (by norm_num),
    hn.eventually (ThinBoundary.eventual_log_power 1 ρ 1 hρ),
    hn.eventually (ThinBoundary.eventual_log_power 2 (17/36-ρ) 140 hδ)]
    with X hMidX hNoX hShapeX hFam hC hX hlog hLarge hSmall hBig h16 h2 h576 hLog hErr
  intro H hlo hHs h2H Q hQlo hQhi
  let l := (X:ℝ)^ρ
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hlp : 0<l := Real.rpow_pos_of_pos hx _
  have hH : 0<H := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx _).trans_le hlo)
  have hHR : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hHX : H≤X := by omega
  have hLarge' : max 100000 ((BalancedTwoSmoothBox.pairConstant k:ℝ)+1)≤l := hLarge
  have hL8 : 8≤l := (by norm_num : (8:ℝ)≤100000).trans (le_of_max_le_left hLarge')
  have hLogL : Real.log X≤l := by simpa only [pow_one,one_mul] using hLog
  have hHhi : (H:ℝ)≤(X:ℝ)^(51/100:ℝ) :=
    ((Real.le_sqrt hHR.le hx.le).mpr (by exact_mod_cast hHs)).trans
      (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hQ1 : 1≤(Q:ℝ) := (Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤1/40)).trans hQlo
  have hQp := zero_lt_one.trans_le hQ1
  have HQ : Q≤H := Nat.cast_le.mp (hQhi.trans (Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1/32:ℝ)≤17/36)) |>.trans hlo)
  have hPower (u : ℕ) (hu : u≤N) : l^u≤(X:ℝ)^(1/400:ℝ) := by
    have hp : ρ*(u:ℝ)≤1/400 := by
      have h := mul_le_mul_of_nonneg_right hρN (Nat.cast_nonneg u)
      have huR : (u:ℝ)≤(N:ℝ)+1 := by exact_mod_cast hu.trans (Nat.le_succ N)
      have hD : 0<(400:ℝ)*((N:ℝ)+1) := by positivity
      exact h.trans (by rw [one_div_mul_eq_div]; apply (div_le_iff₀ hD).mpr; linarith only [huR])
    dsimp only [l]
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hp
  have hK : l^K≤(X:ℝ)^(1/400:ℝ) := hPower K ((le_max_left K J).trans (le_max_right _ _))
  have hJ : l^J≤(X:ℝ)^(1/400:ℝ) := hPower J ((le_max_right K J).trans (le_max_right _ _))
  have hKQ : l^K≤(Q:ℝ) := hK.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/400:ℝ)≤1/40)).trans hQlo)
  have hBound : 576*l^(e+3)≤(Q:ℝ) :=
    (mul_le_mul_of_nonneg_left (hPower (e+3) (le_max_left _ _)) (by norm_num)).trans (h576.trans hQlo)
  have hD : ((⌊(X:ℝ)^(1/40:ℝ)⌋₊:ℕ):ℝ)≤H/(Q:ℝ) := by
    apply (le_div_iff₀ hQp).mpr
    calc
      _ ≤ (X:ℝ)^(1/40:ℝ)*(X:ℝ)^(1/32:ℝ) :=
        mul_le_mul (Nat.floor_le (Real.rpow_nonneg hx.le _)) hQhi hQp.le (Real.rpow_nonneg hx.le _)
      _ ≤ (X:ℝ)^(17/36:ℝ) := by
        rw [←Real.rpow_add hx]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ _ := hlo
  have hBoxes := outside_boxes_at (J:=J) (Q:=Q) hX hH hlog hlo hHX hHhi hQ1 HQ hD hLarge' hLogL
    hKQ hBound hC (fun d hd => by
      rcases hShapeX d.1 d.2 (mem_sigma.mp hd).2 with ⟨S,hS,hlo,hhi,hsupp⟩ | ⟨F,hF,hc₁,hc₂,hslot,hlength,hsupp⟩
      · exact Or.inl ⟨S,hsupp⟩
      · exact Or.inr ⟨F,hc₁,hc₂,hslot,hsupp⟩)
    (hTwo X (by omega) l hLarge' hLogL hSmall
      ((mul_le_mul_of_nonneg_left hK (by norm_num)).trans h2)
      ((mul_le_mul_of_nonneg_left hJ (by norm_num)).trans h16) hBig H hlo hHX hHhi hC)
  have hErr' : 70*(Real.log X)^2≤(H:ℝ)/(2*l) := by
    apply (le_div_iff₀ (by positivity : 0<2*l)).mpr
    have hp := mul_le_mul_of_nonneg_right hErr hlp.le
    change _≤(X:ℝ)^(17/36-ρ)*(X:ℝ)^ρ at hp
    rw [←Real.rpow_add hx,sub_add_cancel] at hp
    nlinarith only [hp,hlo]
  refine minor_count_at (k:=k) (l:=l) (by omega) hH hHX (by decide) hL8
    (hFam.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLogL _))
    (fun x hx t ht => by
      have hx' := (mem_Ico.mp hx).2
      have h := BalancedGoldbach.log_power_cost X (x+t) (by omega) (by omega)
      exact (by simpa only [Nat.cast_add] using h : _≤70*(Real.log X)^2).trans hErr')
    hHs hBoxes ?_
  intro F hF hSep hCount θ hOff hLarge' t ht d hd hmid hBoxes'
  obtain ⟨S,hsupp⟩ := hmid
  let z := fun x => phase (θ x)
  have hln : l≤(X:ℝ)^σ := Real.rpow_le_rpow_of_exponent_le hx1 hρσ
  have hsPow : l^A≤((X:ℝ)^σ)^A := pow_le_pow_left₀ hlp.le hln A
  have htCount : ((X:ℝ)/H)/((X:ℝ)^σ)^A≤F.card :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) hsPow).trans hCount
  have hBox : ∀ x∈F,(H:ℝ)/((X:ℝ)^σ)^A≤
      ‖∑ n∈Ioc x (x+t x),(boxProduct (rangeCutoff ((3*X:ℕ):ℝ) k) d.1.val d.2 n:ℂ)*(z x)^n‖ := by
    intro x hx
    refine (div_le_div_of_nonneg_left hHR.le (pow_pos hlp _) hsPow).trans ?_
    exact hBoxes' x hx
  obtain ⟨q,hq,hqD,T,hT,F',hF',hFcnt,hnear⟩ := hMidX H hlo hHX F hF hSep htCount z
    (fun _ => Complex.norm_exp_ofReal_mul_I _) t ht _ d.1 d.2 S hsupp hBox
  have hsep' : GoldbachBalancedLinear.MinorArcs.Spectrum.Separated H F' := by
    intro x hx y hy hxy
    have h := hSep x (hF' hx) y (hF' hy) hxy
    omega
  have hLD : l≤(X:ℝ)^(1/1000:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hρ'
  exact hNoX H hlo hHs h2H Q hQlo hQhi l hlp hLD F' (hF'.trans hF) hsep' hFcnt θ
    (fun x hx => hOff x (hF' hx)) (fun x hx => hLarge' x (hF' hx)) q hq hqD T hT hnear

end BalancedMinorAssembly

end
end BalancedFullMinorPowerSection

section BalancedMajorKernelSection

open Complex Finset MeasureTheory
open scoped Interval

noncomputable section

namespace BalancedGoldbach.MajorKernel

def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

theorem norm_phase (t:ℝ) : ‖phase t‖=1 := Complex.norm_exp_ofReal_mul_I _

/-- The unweighted sum over a consecutive integer window. -/
def window (lo hi : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ range (hi+1-lo), (phase β)^(lo+j)

theorem norm_window_le_length (lo hi : ℕ) (β : ℝ) :
    ‖window lo hi β‖ ≤ ((hi+1-lo:ℕ):ℝ) := by
  unfold window
  refine (norm_sum_le ..).trans_eq ?_
  simp [norm_phase,norm_pow]

theorem four_abs_le_chord {β : ℝ} (hβ : |β| ≤ 1/2) : 4*|β| ≤ ‖phase β-1‖ := by
  have hAngle : |Real.pi*β| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    calc
      _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hβ Real.pi_pos.le
      _ = _ := by ring
  have hSin : 2*|β|≤|Real.sin (Real.pi*β)| := calc
    _ = 2/Real.pi*|Real.pi*β| := by rw [abs_mul,abs_of_pos Real.pi_pos]; field_simp
    _ ≤ _ := Real.mul_abs_le_abs_sin hAngle
  rw [phase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*β/2=Real.pi*β by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem norm_window_reciprocal (lo hi : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1/2) :
    ‖window lo hi β‖ ≤ 1/(2*|β|) := by
  have hAbs : 0 < |β| := abs_pos.mpr hβ0
  have hChord := four_abs_le_chord hβ
  let z := phase β
  have hz : z≠1 := by
    intro he
    change 4*|β|≤‖z-1‖ at hChord
    rw [he,sub_self,norm_zero] at hChord
    linarith
  have hz1 : ‖z‖=1 := norm_phase _
  unfold window
  change ‖∑ j ∈ range (hi+1-lo), z^(lo+j)‖ ≤ _
  simp only [pow_add,←Finset.mul_sum]
  rw [geom_sum_eq hz,norm_mul,norm_pow,hz1,one_pow,one_mul,norm_div]
  have hNum : ‖z^(hi+1-lo)-1‖≤2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow,hz1,one_pow,norm_one]; norm_num)
  calc
    _ ≤ 2/‖z-1‖ := div_le_div_of_nonneg_right hNum (norm_nonneg _)
    _ ≤ 2/(4*|β|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hChord
    _ = _ := by ring

theorem positive_tail_square (lo hi : ℕ) {a : ℝ} (ha : 0<a) (ha1 : a≤1/2) :
    (∫ β in a..(1/2:ℝ), ‖window lo hi β‖^2) ≤ 1/(4*a) := by
  have hC : Continuous (window lo hi) := by unfold window phase; fun_prop
  have hR : IntervalIntegrable (fun β : ℝ => β ^ (-2:ℤ)) volume a (1/2:ℝ) :=
    intervalIntegral.intervalIntegrable_zpow (by
      right
      rw [Set.uIcc_of_le ha1]
      exact fun h => (not_le.mpr ha) h.1)
  have hUpper :
      (∫ β in a..(1/2:ℝ), ‖window lo hi β‖^2)≤
        ∫ β in a..(1/2:ℝ), (1/4:ℝ)*(β ^ (-2:ℤ)) := by
    apply intervalIntegral.integral_mono_on ha1 ((hC.norm.pow 2).intervalIntegrable _ _)
      (hR.const_mul _)
    intro β hβ
    have hβ' : β∈Set.Icc a (1/2:ℝ) := by simpa only [Set.uIcc_of_le ha1] using hβ
    have hb := ha.trans_le hβ'.1
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_window_reciprocal lo hi hb.ne'
      (by simpa only [abs_of_pos hb] using hβ'.2)) 2
    rw [abs_of_pos hb] at h
    refine h.trans_eq ?_
    rw [zpow_neg, zpow_ofNat]
    ring
  apply hUpper.trans
  rw [intervalIntegral.integral_const_mul]
  rw [integral_zpow (Or.inr ⟨by norm_num,?_⟩)]
  · norm_num
    field_simp [ha.ne']
    linarith
  · rw [Set.uIcc_of_le ha1]
    exact fun h => (not_le.mpr ha) h.1

end BalancedGoldbach.MajorKernel

end
end BalancedMajorKernelSection

section BalancedFourierBridgeSection

/-- The frequency-one additive character `t ↦ exp (2 π i t)`. -/
noncomputable def gbPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

namespace BalancedGoldbach

theorem circle_coefficient :
    ∀ (n : ℕ) (w : ℕ → ℝ), let phase : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * phase ((k : ℝ) * t)); let f : ℝ → ℂ := fun t => (S t) ^ 2 * phase (-(n : ℝ) * t); intervalIntegral f (0 : ℝ) 1 MeasureTheory.volume = ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ) := by
  intro n w
  dsimp only
  change intervalIntegral (fun t : ℝ => (Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * gbPhase ((k : ℝ) * t))) ^ 2 * gbPhase (-(n : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume = ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ)
  have hphase_mul : ∀ x y : ℝ, gbPhase (x + y) = gbPhase x * gbPhase y := by
    intro x y
    unfold gbPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous gbPhase := by
    unfold gbPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, gbPhase (m : ℝ) = 1 := by
    intro m
    unfold gbPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have horth : ∀ m : ℤ, (∫ t in (0 : ℝ)..1, gbPhase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : (∫ t in (0 : ℝ)..1, gbPhase ((m : ℝ) * t)) = ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold gbPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [gbPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ), IntervalIntegrable (fun t : ℝ => c * gbPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hint : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t))) MeasureTheory.volume (0 : ℝ) 1 := by
    intro k
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * gbPhase ((k : ℝ) * t))) ^ 2 * gbPhase (-(n : ℝ) * t) = Finset.sum (Finset.range (n + 1)) (fun k => Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t))) := by
    intro t
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : gbPhase ((k : ℝ) * t) * gbPhase ((j : ℝ) * t) = gbPhase (((k : ℝ) + (j : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    have h2 : gbPhase (((k : ℝ) + (j : ℝ)) * t) * gbPhase (-(n : ℝ) * t) = gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc ((w k : ℂ) * gbPhase ((k : ℝ) * t)) * ((w j : ℂ) * gbPhase ((j : ℝ) * t)) * gbPhase (-(n : ℝ) * t)
        = ((w k : ℂ) * (w j : ℂ)) * (gbPhase ((k : ℝ) * t) * gbPhase ((j : ℝ) * t)) * gbPhase (-(n : ℝ) * t) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * (gbPhase (((k : ℝ) + (j : ℝ)) * t) * gbPhase (-(n : ℝ) * t)) := by
        rw [h1]; ring
      _ = ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t) := by
        rw [h2]
  have hcollapse : (Finset.sum (Finset.range (n + 1)) (fun k => Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * (if ((k : ℤ) + (j : ℤ) - (n : ℤ)) = 0 then 1 else 0)))) = ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ) := by
    have hcast : (Finset.sum (Finset.range (n + 1)) (fun p => (w p : ℂ) * (w (n - p) : ℂ))) = ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum (Finset.range (n + 1)) (fun p => w p * w (n - p)), Complex.ofReal_mul]
    rw [← hcast]
    have hinner : ∀ k ∈ Finset.range (n + 1), (Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * (if ((k : ℤ) + (j : ℤ) - (n : ℤ)) = 0 then 1 else 0))) = (w k : ℂ) * (w (n - k) : ℂ) := by
      intro k hk
      have hle : k ≤ n := by
        have := Finset.mem_range.mp hk
        omega
      have hmem : n - k ∈ Finset.range (n + 1) := by
        simp only [Finset.mem_range]
        omega
      have hzero : ∀ j ∈ Finset.range (n + 1), j ≠ n - k → ((w k : ℂ) * (w j : ℂ)) * (if ((k : ℤ) + (j : ℤ) - (n : ℤ)) = 0 then 1 else 0) = 0 := by
        intro j hj hne
        have hjle : j ≤ n := by
          have := Finset.mem_range.mp hj
          omega
        have h2 : ((k : ℤ) + (j : ℤ) - (n : ℤ)) ≠ 0 := by
          intro hz
          have hsum : k + j = n := by omega
          exact hne (by omega)
        simp [h2]
      have hval : ((w k : ℂ) * (w (n - k) : ℂ)) * (if ((k : ℤ) + ((n - k : ℕ) : ℤ) - (n : ℤ)) = 0 then 1 else 0) = (w k : ℂ) * (w (n - k) : ℂ) := by
        have h1 : ((k : ℤ) + ((n - k : ℕ) : ℤ) - (n : ℤ)) = 0 := by omega
        simp [h1]
      calc (Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * (if ((k : ℤ) + (j : ℤ) - (n : ℤ)) = 0 then 1 else 0)))
          = ((w k : ℂ) * (w (n - k) : ℂ)) * (if ((k : ℤ) + ((n - k : ℕ) : ℤ) - (n : ℤ)) = 0 then 1 else 0) := Finset.sum_eq_single_of_mem (n - k) hmem hzero
        _ = (w k : ℂ) * (w (n - k) : ℂ) := hval
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact hinner k hk
  have hmain : (∫ t in (0 : ℝ)..1, Finset.sum (Finset.range (n + 1)) (fun k => Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t)))) = ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint k)]
    have hstep : ∀ k ∈ Finset.range (n + 1), (∫ t in (0 : ℝ)..1, Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t))) = Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * (if ((k : ℤ) + (j : ℤ) - (n : ℤ)) = 0 then 1 else 0)) := by
      intro k _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hint_single ((w k : ℂ) * (w j : ℂ)) (((k : ℝ) + (j : ℝ) - (n : ℝ))))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((k : ℝ) + (j : ℝ) - (n : ℝ)) = ((((k : ℤ) + (j : ℤ) - (n : ℤ)) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hm, horth]
    calc Finset.sum (Finset.range (n + 1)) (fun k => (∫ t in (0 : ℝ)..1, Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t))))
        = Finset.sum (Finset.range (n + 1)) (fun k => Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * (if ((k : ℤ) + (j : ℤ) - (n : ℤ)) = 0 then 1 else 0))) := Finset.sum_congr rfl hstep
      _ = ((Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) : ℝ) : ℂ) := hcollapse
  rw [show (∫ t in (0 : ℝ)..1, (Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * gbPhase ((k : ℝ) * t))) ^ 2 * gbPhase (-(n : ℝ) * t)) = (∫ t in (0 : ℝ)..1, Finset.sum (Finset.range (n + 1)) (fun k => Finset.sum (Finset.range (n + 1)) (fun j => ((w k : ℂ) * (w j : ℂ)) * gbPhase (((k : ℝ) + (j : ℝ) - (n : ℝ)) * t)))) from intervalIntegral.integral_congr (fun t _ => hpoint t)]
  exact hmain

end BalancedGoldbach


open MeasureTheory Filter

open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.MinorSupFourthMoment_aux

noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem finiteParseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

private theorem maskedBessel :
    let E (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I); let S (X : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.range (X+1), (u k : ℂ) * E ((k : ℝ)*t); ∀ (X M : ℕ) (u : ℕ → ℝ) (A : Set ℝ), MeasurableSet A → (∑ m ∈ Finset.range M, ‖intervalIntegral (A.indicator (fun t => (S X u t)^2 * E (-(m : ℝ)*t))) (0 : ℝ) 1 MeasureTheory.volume‖^2) ≤ intervalIntegral (A.indicator (fun t => ‖S X u t‖^4)) (0 : ℝ) 1 MeasureTheory.volume := by
  intro E S X M u A hA
  let f := A.indicator (fun t => (S X u t)^2)
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hc : Continuous (fun t => (S X u t)^2) := by dsimp [S,E]; fun_prop
  have hmem : MemLp f 2 μ := by
    apply MemLp.indicator hA.nullMeasurableSet
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    exact ((hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hcoeff (m : ℕ) : fourierCoeffOn zero_lt_one f (m:ℤ) =
      ∫ t in (0:ℝ)..1, A.indicator (fun t => (S X u t)^2 * E (-(m:ℝ)*t)) t := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases h : t ∈ A
    · simp only [f, Set.indicator_of_mem h, smul_eq_mul, fourier_coe_apply]
      rw [mul_comm]
      congr 2
      dsimp [E]
      push_cast
      ring
    · simp [f,h]
  let s : Finset ℤ := (Finset.range M).map ⟨Int.ofNat, fun _ _ h => Int.ofNat_inj.mp h⟩
  have hParse := hasSum_sq_fourierCoeffOn zero_lt_one hmem
  have hbound := sum_le_hasSum s (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖) hParse
  have hpoint (t : ℝ) : ‖f t‖^2 = A.indicator (fun t => ‖S X u t‖ ^ 4) t := by
    by_cases ht : t ∈ A
    · simp only [f,Set.indicator_of_mem ht,norm_pow]; ring
    · simp [f, ht]
  simp only [s, Finset.sum_map, sub_zero, inv_one, one_smul, hpoint] at hbound
  change (∑ m ∈ Finset.range M, ‖fourierCoeffOn zero_lt_one f (m : ℤ)‖^2) ≤ _ at hbound
  simp_rw [hcoeff] at hbound
  exact hbound

end Conjectures.Goldbach.MinorSupFourthMoment_aux

open Conjectures.Goldbach.MinorSupFourthMoment_aux

theorem Conjectures.Goldbach.MinorSupFourthMoment :
    let E (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I); let S (X : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.range (X+1), (u k : ℂ) * E ((k : ℝ)*t); ∀ (X M : ℕ) (u : ℕ → ℝ) (A : Set ℝ) (U : ℝ), MeasurableSet A → 0 ≤ U → (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A → ‖S X u t‖ ≤ U) → (∑ m ∈ Finset.range M, ‖intervalIntegral (Aᶜ.indicator (fun t => (S X u t)^2 * E (-(m : ℝ)*t))) (0 : ℝ) 1 MeasureTheory.volume‖^2) ≤ U^2 * ∑ k ∈ Finset.range (X+1), (u k)^2 := by
  intro E S X M u A U hA hU hsup
  have hc : Continuous (S X u) := by dsimp [S,E]; fun_prop
  have hfour : IntervalIntegrable (Aᶜ.indicator (fun t => ‖S X u t‖^4)) volume 0 1 :=
    ⟨((hc.norm.pow 4).intervalIntegrable _ _).1.indicator hA.compl,
      ((hc.norm.pow 4).intervalIntegrable _ _).2.indicator hA.compl⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..1, Aᶜ.indicator (fun t => ‖S X u t‖^4) t :=
      maskedBessel X M u Aᶜ hA.compl
    _ ≤ ∫ t in (0:ℝ)..1, U^2 * ‖S X u t‖^2 := by
      apply intervalIntegral.integral_mono_on zero_le_one hfour
        ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable _ _)
      intro t ht
      by_cases h : t ∈ Aᶜ
      · rw [Set.indicator_of_mem h]
        calc
          ‖S X u t‖ ^ 4 = ‖S X u t‖ ^ 2 * ‖S X u t‖ ^ 2 := by ring
          _ ≤ U^2 * ‖S X u t‖^2 := by gcongr; exact hsup t ht h
      · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (sq_nonneg U) (sq_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, finiteParseval X u]


open Finset MeasureTheory
open scoped Interval Classical

namespace BalancedGoldbach

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

noncomputable def exponentSum (U : ℕ) (w : ℕ→ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (U+1), (w k:ℂ)*phase ((k:ℝ)*t)

def isNearPrimeSum (n : ℕ) : Prop :=
    ∃ p ∈ range (n+1), p.Prime ∧ (n-p).Prime ∧
      (p-(n-p))^2 ≤ n ∧ (n-p-p)^2 ≤ n

noncomputable def weightedWindow (lo hi p : ℕ) : ℝ :=
  if p∈Icc lo hi ∧ p.Prime then Real.log p else 0

private theorem weight_conv_zero {lo hi n : ℕ} (hwidth : (hi-lo)^2≤n)
    (hbad : ¬isNearPrimeSum n) :
    (∑ p ∈ range (n+1), weightedWindow lo hi p * weightedWindow lo hi (n-p))=0 := by
  apply sum_eq_zero
  intro p hp
  by_cases h₁ : p∈Icc lo hi ∧ p.Prime
  · by_cases h₂ : n-p∈Icc lo hi ∧ (n-p).Prime
    · have h1 := mem_Icc.mp h₁.1
      have h2 := mem_Icc.mp h₂.1
      exact (hbad ⟨p,hp,h₁.2,h₂.2,
        (Nat.pow_le_pow_left (by omega) 2).trans hwidth,
        (Nat.pow_le_pow_left (by omega) 2).trans hwidth⟩).elim
    · have hh : weightedWindow lo hi (n-p)=0 := by unfold weightedWindow; rw [if_neg h₂]
      rw [hh,mul_zero]
  · rw [weightedWindow,if_neg h₁,zero_mul]

private theorem exponentSum_pad {lo hi n : ℕ} (h : hi≤n) (t : ℝ) :
    exponentSum hi (weightedWindow lo hi) t = exponentSum n (weightedWindow lo hi) t := by
  unfold exponentSum
  apply sum_subset (range_subset_range.mpr (Nat.add_le_add_right h 1))
  intro k hk hnot
  have hk' : hi < k := by simpa [mem_range,not_lt,Nat.succ_le_iff] using hnot
  have hNo : k ∉ Icc lo hi := fun hh => (not_le.mpr hk') (mem_Icc.mp hh).2
  simp [weightedWindow,hNo]

noncomputable def arcCoeff (A : Set ℝ) (w : ℕ→ℝ) (U n : ℕ) : ℂ :=
    ∫ t in (0:ℝ)..1, A.indicator (fun t => (exponentSum U w t)^2*phase (-(n:ℝ)*t)) t

set_option maxHeartbeats 450000 in
/-- A positive major coefficient and a uniform minor bound control the number
of missed targets in this fixed window. -/
theorem window_exception_bound {lo hi M : ℕ} (F : Finset ℕ)
    (hFn : ∀ n ∈ F, hi ≤ n ∧ (hi-lo)^2 ≤ n ∧ n<M)
    (A : Set ℝ) (hA : MeasurableSet A) {d U : ℝ} (hd : 0<d) (hU:0≤U)
    (hMajor : ∀ n ∈ F, d ≤ (arcCoeff A (weightedWindow lo hi) hi n).re)
    (hMinor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖exponentSum hi (weightedWindow lo hi) t‖≤U) :
    ((F.filter (fun n => ¬isNearPrimeSum n)).card:ℝ) ≤
      U^2*(∑ p ∈ range (hi+1), (weightedWindow lo hi p)^2)/d^2 := by
  classical
  let bad := F.filter (fun n => ¬ isNearPrimeSum n)
  let w := weightedWindow lo hi
  let minor := arcCoeff Aᶜ w hi
  have hFourier :
      ∑ n∈range M, ‖minor n‖^2 ≤ U^2*(∑ p ∈ range (hi+1), (w p)^2) := by
    exact Conjectures.Goldbach.MinorSupFourthMoment hi M w A U hA hU hMinor
  have hErr (n : ℕ) (hn : n∈bad) : d≤‖minor n‖ := by
    obtain ⟨hF,hnBad⟩ := mem_filter.mp hn
    obtain ⟨hhi,hwidth,_⟩ := hFn n hF
    have hConv := weight_conv_zero (lo:=lo) hwidth hnBad
    have hEq : arcCoeff A w hi n + minor n = 0 := by
      let f := fun t => (exponentSum hi w t)^2 * phase (-(n:ℝ)*t)
      have hf : Continuous f := by
        unfold f exponentSum phase
        fun_prop
      have h₁ : IntervalIntegrable (A.indicator f) volume 0 1 :=
        ⟨(hf.intervalIntegrable _ _).1.indicator hA,(hf.intervalIntegrable _ _).2.indicator hA⟩
      have h₂ : IntervalIntegrable (Aᶜ.indicator f) volume 0 1 :=
        ⟨(hf.intervalIntegrable _ _).1.indicator hA.compl,(hf.intervalIntegrable _ _).2.indicator hA.compl⟩
      have hsplit : A.indicator f + Aᶜ.indicator f = f := by
        funext t
        by_cases ht : t∈A <;> simp [ht,Pi.add_apply]
      change (∫ t in (0:ℝ)..1, A.indicator f t)+(∫ t in (0:ℝ)..1,Aᶜ.indicator f t)=0
      rw [←intervalIntegral.integral_add h₁ h₂]
      have he : (fun t => A.indicator f t + Aᶜ.indicator f t) = f := hsplit
      rw [he]
      have hPad (t : ℝ) := exponentSum_pad (lo:=lo) hhi t
      have hF : f = fun t => (exponentSum n w t)^2*phase (-(n:ℝ)*t) := by
        funext t; dsimp only [f,w]; rw [hPad t]
      rw [hF]
      exact (circle_coefficient n w).trans (by exact_mod_cast hConv)
    have he := congrArg Complex.re hEq
    simp only [Complex.add_re,Complex.zero_re] at he
    have hr : d ≤ -(minor n).re := by linarith [hMajor n hF]
    exact hr.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  change (bad.card:ℝ)*d^2 ≤ U^2*(∑ p ∈ range (hi+1),(w p)^2)
  calc
    _ = ∑ _n∈bad,d^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ n∈bad,‖minor n‖^2 := sum_le_sum fun n hn =>
      pow_le_pow_left₀ hd.le (hErr n hn) 2
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_range.mpr (hFn n (mem_filter.mp hn).1).2.2)
      (fun _ _ _ => sq_nonneg _)).trans hFourier

end BalancedGoldbach

end BalancedFourierBridgeSection

section BalancedMajorCircleModelSection

open Finset Complex MeasureTheory AddCircle GoldbachDensity GoldbachDensityCircle
open ArithmeticFunction
open scoped Classical Interval Topology ComplexConjugate

noncomputable section
namespace BalancedShortMajor

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open BalancedGoldbach.MajorKernel

def kernel (x H : ℕ) (β : ℝ) : ℂ := window (x+1) (x+H) β

private theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kernel_eq_sum (x H : ℕ) (β : ℝ) :
    kernel x H β=∑ j∈Ioc x (x+H), (phase β)^j := by
  unfold kernel window
  rw [show x+H+1-(x+1)=H by omega]
  rw [show Ioc x (x+H)=Ico (x+1) (x+H+1) by
    ext j
    simp only [mem_Ioc, mem_Ico]
    omega,Finset.sum_Ico_eq_sum_range]
  simp only [show x+H+1-(x+1)=H by omega,add_comm]

def kernelCount (x H n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), ((if p∈Ioc x (x+H) ∧ n-p∈Ioc x (x+H) then (1:ℝ) else 0))

theorem kernelCount_center (x h n : ℕ) (hlo : 2*x+4*h+1≤n) (hhi : n≤2*x+12*h+1) :
    (4*(h:ℝ))≤ kernelCount x (8*h) n := by
  let a := if n≤2*x+8*h+1 then x+1 else x+4*h+1
  let B := Ico a (a+4*h)
  have hB : ∀ p∈B, p∈Ioc x (x+8*h) ∧ n-p∈Ioc x (x+8*h) := by
    intro p hp
    obtain ⟨hh,hh'⟩ := mem_Ico.mp hp
    dsimp only [a] at hh hh'
    by_cases ng : n≤2*x+8*h+1
    · simp only [ng,ite_true] at hh hh'
      exact ⟨mem_Ioc.mpr (by omega),mem_Ioc.mpr (by omega)⟩
    · simp only [ng,ite_false] at hh hh'
      exact ⟨mem_Ioc.mpr (by omega),mem_Ioc.mpr (by omega)⟩
  have hsub : B ⊆ range (n+1) := fun p hp => mem_range.mpr (by
    have hcap := (mem_Ioc.mp (hB p hp).1).2
    by_cases ng : n≤2*x+8*h+1
    · have he := (mem_Ico.mp hp).2
      dsimp only [a] at he
      simp only [ng,ite_true] at he
      omega
    · omega)
  calc
    _ = ∑ _p ∈ B,(1:ℝ) := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]; push_cast; ring
    _ = ∑ p ∈ B,(if p∈Ioc x (x+8*h) ∧ n-p∈Ioc x (x+8*h) then (1:ℝ) else 0) :=
      sum_congr rfl fun p hp => (ite_eq_left (hB p hp)).symm
    _ ≤ kernelCount x (8*h) n := sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; split_ifs <;> norm_num)

private theorem phase_fourier (n : ℕ) (β : ℝ) :
    fourier (-(n:ℤ)) (β : AddCircle (1:ℝ)) = phase (-(n:ℝ)*β) := by
  rw [fourier_coe_apply,phase]
  push_cast
  congr 1
  ring

private theorem phase_p1 (β : ℝ) : phase (β+1)=phase β := by
  rw [phase_add]
  have h : phase 1=1 := by
    unfold phase
    push_cast
    simpa using Complex.exp_int_mul_two_pi_mul_I 1
  rw [h,mul_one]

private theorem full_kernel (x H n : ℕ) (hn : x+H≤n) :
    (∫ b : ℝ in (-1/2:ℝ)..(1/2:ℝ), fourier (-(n:ℤ)) (b:AddCircle (1:ℝ))*kernel x H b^2) =
      (kernelCount x H n:ℂ) := by
  let f := fun b : ℝ => fourier (-(n:ℤ)) (b:AddCircle (1:ℝ))*kernel x H b^2
  have hP : Function.Periodic f 1 := by
    intro b
    have hc : (((b+1):ℝ):AddCircle (1:ℝ))=(b:AddCircle (1:ℝ)) := by
      rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    have hw : kernel x H (b+1)=kernel x H b := by simp only [kernel_eq_sum,phase_p1]
    exact congrArg₂ (· * ·) (congrArg (fourier (-(n:ℤ))) hc) (congrArg (·^2) hw)
  have ht := hP.intervalIntegral_add_eq (-1/2) 0
  norm_num at ht
  change (∫ b : ℝ in (-1/2:ℝ)..(1/2:ℝ), f b) = _
  rw [show (-1:ℝ)/2=-(1/2) by norm_num,ht]
  let w : ℕ→ℝ := fun j => if j∈Ioc x (x+H) then 1 else 0
  have hk (b : ℝ) : kernel x H b = ∑ j ∈ range (n+1), (w j:ℂ)*phase ((j:ℝ)*b) := by
    have hs : Ioc x (x+H) ⊆ range (n+1) := fun j hj => mem_range.mpr
      (Nat.lt_succ_of_le ((mem_Ioc.mp hj).2.trans hn))
    rw [kernel_eq_sum]
    symm
    calc
      _ = ∑ j∈range (n+1) with j∈Ioc x (x+H),phase ((j:ℝ)*b) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hj : j∈Ioc x (x+H) <;>
          simp only [w,hj,ite_true,ite_false,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul]
      _ = _ := by
        have hI : (range (n+1)).filter (fun j => j∈Ioc x (x+H)) = Ioc x (x+H) := by
          ext j
          simp only [mem_filter]
          exact ⟨And.right,fun hj => ⟨hs hj,hj⟩⟩
        rw [hI]
        exact sum_congr rfl fun j _ => BalancedOuterFrequency.phase_nat_mul j b
  have he : f = fun b => (∑ j ∈ range (n+1), (w j:ℂ)*phase ((j:ℝ)*b))^2*phase (-(n:ℝ)*b) := by
    funext b
    rw [←hk,←phase_fourier]
    exact mul_comm .. 
  rw [he]
  refine (BalancedGoldbach.circle_coefficient n w).trans ?_
  unfold kernelCount
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases h₁ : p∈Ioc x (x+H) <;> by_cases h₂ : n-p∈Ioc x (x+H) <;>
    simp only [w,h₁,h₂,and_true,and_false,false_and,ite_true,ite_false,mul_zero,zero_mul,one_mul]

private theorem phase_neg (β : ℝ) : phase (-β) = star (phase β) := by
  unfold phase
  change Complex.exp _ = conj (Complex.exp _)
  rw [←Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring

private theorem norm_kernel_neg (x H : ℕ) (β : ℝ) :
    ‖kernel x H (-β)‖=‖kernel x H β‖ := by
  simp only [kernel_eq_sum,phase_neg]
  change ‖∑ j∈Ioc x (x+H),((starRingEnd ℂ) (phase β))^j‖=_
  simp only [←map_pow,←map_sum,Complex.norm_conj]

private def archCoeff (x H n : ℕ) (r : ℝ) : ℂ :=
  ∫ b : ℝ in -r..r, fourier (-(n:ℤ)) (b:AddCircle (1:ℝ))*kernel x H b^2

private theorem arch_error (x H n : ℕ) (hn : x+H≤n) {r : ℝ} (hr : 0<r) (hr1 : r≤1/2) :
    ‖archCoeff x H n r-(kernelCount x H n:ℂ)‖≤1/r := by
  let f := fun b : ℝ => fourier (-(n:ℤ)) (b:AddCircle (1:ℝ))*kernel x H b^2
  have hf : Continuous f := by dsimp [f]; unfold kernel window phase; fun_prop
  have hb (b : ℝ) : ‖f b‖=‖kernel x H b‖^2 := by
    simp only [f,norm_mul,norm_pow,phase_fourier,norm_phase,one_mul]
  have hpos : (∫ b in r..(1/2:ℝ),‖f b‖)≤1/(4*r) := by
    simpa only [hb,kernel] using positive_tail_square (x+1) (x+H) hr hr1
  have hneg : (∫ b in (-1/2:ℝ)..-r,‖f b‖)≤1/(4*r) := by
    rw [show (-1:ℝ)/2=-(1/2) by norm_num,←intervalIntegral.integral_comp_neg (f:=fun b => ‖f b‖) (a:=r) (b:=1/2)]
    simpa only [hb,norm_kernel_neg] using hpos
  have hsplit : (∫ b in (-1/2:ℝ)..(1/2:ℝ),f b)=
      (∫ b in (-1/2:ℝ)..-r,f b)+(∫ b in -r..r,f b)+(∫ b in r..(1/2:ℝ),f b) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  have he : archCoeff x H n r-(kernelCount x H n:ℂ)=
      -((∫ b in (-1/2:ℝ)..-r,f b)+(∫ b in r..(1/2:ℝ),f b)) := by
    rw [←full_kernel x H n hn]
    change (∫ b in -r..r,f b)-(∫ b in (-1/2:ℝ)..(1/2:ℝ),f b)=_
    rw [hsplit]
    ring
  rw [he,norm_neg]
  refine (norm_add_le ..).trans (le_trans (add_le_add
    ((intervalIntegral.norm_integral_le_integral_norm (by linarith : -1/2≤-r)).trans hneg)
    ((intervalIntegral.norm_integral_le_integral_norm hr1).trans hpos)) ?_)
  field_simp
  norm_num

noncomputable def arithmeticAmplitude (q : ℕ) : ℂ :=
  ((moebius q : ℤ):ℂ)/(q.totient:ℂ)

private noncomputable def ramanujanMass (n q : ℕ) : ℂ :=
  arithmeticAmplitude q ^ 2 *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a

private theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private theorem ramanujanMass_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    ramanujanMass n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((moebius q:ℤ):ℂ))^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℂ) = ∏ p∈S, ((p:ℂ)-1) := by
    rw [show q.totient = ∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  have hR : (∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a) =
      ∏ p∈S, ((if p∣n then (p:ℂ) else 0)-1) := squarefree_ramanujan_sum S hS n
  change arithmeticAmplitude q ^ 2 * _ = _
  rw [arithmeticAmplitude,div_pow,hμ,hR,hφ,← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [localTerm,h,field]
  · simp [localTerm,h]

private theorem ramanujanMass_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬Squarefree q) :
    ramanujanMass n q = 0 := by
  simp [ramanujanMass,arithmeticAmplitude,moebius_eq_zero_of_not_squarefree h]

private theorem sum_moduli_by_support (n P : ℕ) (I : ℕ → ℂ) :
    (∑ q ∈ Icc 1 P, ramanujanMass n q * I q) =
      ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
        (localProduct n s : ℂ)*I (modulusOf s) else 0 := by
  classical
  let T := (Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p∈s,Nat.Prime p :=
    fun p hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      obtain ⟨hql,hqu⟩ := mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos (fun p hp => (hprime hs p hp).pos),
        (mem_filter.mp hs).2⟩,hsqp⟩
  have hinj : Set.InjOn modulusOf (U:Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, ramanujanMass n q * I q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hs : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      simp [ramanujanMass_nonSquarefree n hs]
    _ = ∑ s ∈ U, ramanujanMass n (modulusOf s) * I (modulusOf s) := by
      rw [heq,sum_image hinj]
    _ = ∑ s ∈ U, (localProduct n s:ℂ)*I (modulusOf s) :=
      sum_congr rfl (fun s hs => by rw [ramanujanMass_support n (hprime hs)])
    _ = _ := sum_filter ..

private theorem fourier_rationalPhase (q a n : ℕ) :
    fourier (-(n:ℤ)) (arcCenter (q,a) : AddCircle (1:ℝ)) = rationalPhase n q a := by
  rw [fourier_coe_apply,rationalPhase,arcCenter]
  push_cast
  congr 1
  ring


def profile (x H q : ℕ) (b : ℝ) : ℂ := arithmeticAmplitude q*kernel x H b

private theorem profile_continuous (x H q : ℕ) : Continuous (profile x H q) := by
  unfold profile kernel window phase
  fun_prop

def model (x H P : ℕ) := arcModel (H:ℝ) (P:ℝ) P (profile x H)

/-- The short-window model has its full singular-series main term, with a
uniform power-saving tail from the finite arcs. -/
theorem model_coeff_error {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {x H n P : ℕ}, 0<H → 0<P → 0<n → x+H≤n → 2*(P:ℝ)^2<H →
      ‖fourierCoeff (fun t => model x H P t^2) (n:ℤ) -
        ((truncatedSingular n P * kernelCount x H n:ℝ):ℂ)‖ ≤
        (H:ℝ)/Real.sqrt P*(C*(n:ℝ)^ε) := by
  obtain ⟨C,hC,hweight⟩ := weighted_euler_bound hε
  refine ⟨C,hC,?_⟩
  intro x H n P hH hP hn hnx hsmall
  have hhp : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hpp : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have hsmall' : 2*(P:ℝ)*P<H := by linarith only [hsmall,show 2*(P:ℝ)*P=2*(P:ℝ)^2 by ring]
  let I := fun q => archCoeff x H n (arcWidth (H:ℝ) (P:ℝ) q)
  have hcoeff : fourierCoeff (fun t => model x H P t^2) (n:ℤ) =
      ∑ s∈(primesThrough P).powerset, if modulusOf s≤P then (localProduct n s:ℂ)*I (modulusOf s) else 0 := by
    rw [model,arcModel_square_coeff _ _ _ _ (profile_continuous x H) hhp hpp.le hsmall',sum_arcIndices]
    apply Eq.trans _ (sum_moduli_by_support n P I)
    apply sum_congr rfl
    intro q hq
    have hLocal : (∫ t : ℝ in -(arcWidth (H:ℝ) (P:ℝ) q)..arcWidth (H:ℝ) (P:ℝ) q,
        fourier (-(n:ℤ)) (t:AddCircle (1:ℝ))*profile x H q t^2) = arithmeticAmplitude q^2*I q := by
      change _ = arithmeticAmplitude q^2*archCoeff x H n (arcWidth (H:ℝ) (P:ℝ) q)
      rw [archCoeff,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [profile]
      ring
    simp_rw [fourier_rationalPhase,hLocal]
    rw [←sum_mul,ramanujanMass]
    ring
  let g := fun s => if modulusOf s≤P then (localProduct n s:ℂ)*(I (modulusOf s)-kernelCount x H n) else 0
  rw [hcoeff]
  have he : (∑ s∈(primesThrough P).powerset, if modulusOf s≤P then (localProduct n s:ℂ)*I (modulusOf s) else 0) -
      ((truncatedSingular n P*kernelCount x H n:ℝ):ℂ) = ∑ s∈(primesThrough P).powerset,g s := by
    unfold truncatedSingular
    push_cast
    rw [sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hs : modulusOf s≤P <;> simp [g,hs,mul_sub]
  rw [he]
  refine (norm_sum_le ..).trans ?_
  have hbound (s : Finset ℕ) (hs : s∈(primesThrough P).powerset) :
      ‖g s‖≤(H:ℝ)/Real.sqrt P*(Real.sqrt (modulusOf s)*|localProduct n s|) := by
    by_cases h : modulusOf s≤P
    · let q := modulusOf s
      have hq : 0<q := Finset.prod_pos fun p hp =>
        (mem_filter.mp ((mem_powerset.mp hs) hp)).2.pos
      have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
      have hr : 0<arcWidth (H:ℝ) (P:ℝ) q := div_pos hpp (mul_pos hqR hhp)
      have hr1 : arcWidth (H:ℝ) (P:ℝ) q≤1/2 := by
        apply (div_le_iff₀ (mul_pos hqR hhp)).mpr
        have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
        have hp1 : 1≤(P:ℝ) := by exact_mod_cast hP
        nlinarith only [hsmall,mul_le_mul_of_nonneg_left hp1 hpp.le,
          mul_le_mul_of_nonneg_right hq1 hhp.le]
      have herr := arch_error x H n hnx hr hr1
      have hq' : (q:ℝ)≤P := by exact_mod_cast h
      have hs' := Real.sqrt_le_sqrt hq'
      have hh : 1/arcWidth (H:ℝ) (P:ℝ) q ≤ (H:ℝ)/Real.sqrt P*Real.sqrt q := by
        unfold arcWidth
        rw [one_div_div,div_mul_eq_mul_div,div_le_div_iff₀ hpp (Real.sqrt_pos.mpr hpp)]
        have hsq := Real.mul_self_sqrt hqR.le
        have hsp := Real.mul_self_sqrt hpp.le
        calc
          _ = ((H:ℝ)*Real.sqrt P)*(Real.sqrt q*Real.sqrt q) := by rw [hsq]; ring
          _ ≤ ((H:ℝ)*Real.sqrt P)*(Real.sqrt P*Real.sqrt q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _)) (by positivity)
          _ = _ := by linear_combination ((H:ℝ)*Real.sqrt q)*hsp
      simp only [g,h,ite_true,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left (herr.trans hh) (abs_nonneg _)).trans_eq
      ring
    · simp only [g,h,ite_false,norm_zero]
      positivity
  refine (sum_le_sum hbound).trans ?_
  rw [←mul_sum,weighted_singular_sum]
  exact mul_le_mul_of_nonneg_left (hweight n P hn) (by positivity)

end BalancedShortMajor

end
end BalancedMajorCircleModelSection

section BalancedPrimeMajorPrefixSection

open Finset Complex
open scoped Classical Interval ComplexConjugate

noncomputable section
namespace BalancedShortMajor

open BalancedGoldbach (mellin_rational_prefix_decompose)
open BalancedGoldbach.MajorKernel (phase norm_phase)
open BalancedShiftedResidues
open BalancedShiftedFixedSharp (polePrimitive)
open BalancedShiftedSmoothed (pole)
open GoldbachBalancedLinear (primeWeight)

theorem phase_additive (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_nat (n : ℕ) (a : ℝ) : phase ((n:ℝ)*a)=(phase a)^n :=
  BalancedOuterFrequency.phase_nat_mul n a

theorem phase_integer (a : ℤ) : phase (a:ℝ)=1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

private theorem root_at_rat {q : ℕ} (hq : 0<q) (a : ℕ) :
    (phase ((a:ℝ)/q))^q=1 := by
  have h : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  rw [←phase_nat,show (q:ℝ)*((a:ℝ)/q)=(a:ℝ) by field_simp]
  simpa only [Int.cast_natCast] using phase_integer (a:ℤ)

private theorem ramanujan_positive {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) :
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
      (phase ((a:ℝ)/q))^v=conj (GoldbachDensity.rationalPhase a q v) := by
    have he : (starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)=
        Complex.exp (2*Real.pi*I*a*v/q) := by
      rw [GoldbachDensity.rationalPhase,←Complex.exp_conj]
      simp only [map_div₀,map_mul,map_neg,map_ofNat,map_natCast,Complex.conj_I,Complex.conj_ofReal]
      congr 1
      ring
    rw [←phase_nat]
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

theorem norm_amplitude_le_one {q : ℕ} [NeZero q] : ‖arithmeticAmplitude q‖≤1 := by
  unfold arithmeticAmplitude
  rw [norm_div,Complex.norm_natCast,div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))]
  exact (GoldbachDensity.norm_moebius_le q).trans (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

theorem prime_prefix_at_rational {q x u a : ℕ} [NeZero q] (hqx : q≤x) (ha : a.Coprime q)
    (hu : u^2≤16*x) {E : ℝ} (hE : 0≤E)
    (herr : ∀ v : ZMod q, IsUnit v → ‖residueWindow q 0 x u v‖≤E) :
    ‖(∑ n∈Ioc x (x+u),(primeWeight n:ℂ)*(phase ((a:ℝ)/q))^n)-
      (u:ℂ)*arithmeticAmplitude q‖≤
      (q:ℝ)*E+((5*(Nat.log 2 (x+u)+1):ℕ):ℝ)*Real.log (x+u) := by
  let w := phase ((a:ℝ)/q)
  have hw : ‖w‖=1 := norm_phase _
  have hwq := root_at_rat (NeZero.pos q) a
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let f := fun n : ℕ => if IsUnit (n:ZMod q) then w^n else 0
  have hf (n : ℕ) (_ : n∈Ioc x (x+u)) : ‖f n‖≤1 := by
    unfold f
    split <;> simp only [norm_pow,hw,one_pow,le_refl,norm_zero,zero_le_one]
  have hθ : (∑ n∈Ioc x (x+u),(primeWeight n:ℂ)*w^n) =
      ∑ n∈Ioc x (x+u),(primeWeight n:ℂ)*f n := by
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hUnit : IsUnit (n:ZMod q) := by
        rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp]
        intro hDiv
        exact (not_le.mpr (hqx.trans_lt (mem_Ioc.mp hn).1))
          (Nat.le_of_dvd (NeZero.pos q) hDiv)
      simp only [f,hUnit,ite_true]
    · simp only [primeWeight,hp,ite_false,Complex.ofReal_zero,zero_mul]
  have hΛ : (∑ n∈Ioc x (x+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) =
      ∑ v∈P,(residueWindow q 0 x u v+(u:ℂ)/(q.totient:ℂ))*w^v.val := by
    have hPole (t : ℝ) : polePrimitive 0 t = (t:ℂ) := by
      simp [polePrimitive,pole,Complex.cpow_one]
    have h := mellin_rational_prefix_decompose x u 0 hwq
    simp only [Complex.ofReal_zero,zero_mul,Complex.cpow_zero,mul_one,hPole,
      Complex.ofReal_add,Complex.ofReal_natCast,add_sub_cancel_left] at h
    change _ = ∑ v∈P,_
    rw [←h,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hu : IsUnit (n:ZMod q) <;> simp only [f,hu,ite_true,ite_false,mul_zero,w]
  let e := fun v : ZMod q => residueWindow q 0 x u v*w^v.val
  have hc : (∑ n∈Ioc x (x+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)-(u:ℂ)*arithmeticAmplitude q =
      ∑ v∈P,e v := by
    rw [hΛ]
    simp only [add_mul,sum_add_distrib,←mul_sum]
    rw [ramanujan_positive ha]
    unfold arithmeticAmplitude
    dsimp only [e]
    ring
  have hC : ‖∑ v∈P,e v‖≤(q:ℝ)*E := calc
    _ ≤ ∑ v∈P,‖e v‖ := norm_sum_le ..
    _ ≤ ∑ _v∈P,E := sum_le_sum fun v hv => by
      dsimp only [e]
      rw [norm_mul,norm_pow,hw,one_pow,mul_one]
      exact herr _ (mem_filter.mp hv).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (ZMod.card q))) hE
  have hPow := BalancedLocalPowers.prime_weight_error x u hu f hf
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (∑ n∈Ioc x (x+u),(primeWeight n:ℂ)*f n)
    (∑ n∈Ioc x (x+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)
    ((u:ℂ)*arithmeticAmplitude q)
  rw [hc] at hh
  have hPow' :
      ‖(∑ n∈Ioc x (x+u),(primeWeight n:ℂ)*f n)-
        ∑ n∈Ioc x (x+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n‖≤
        ((5*(Nat.log 2 (x+u)+1):ℕ):ℝ)*Real.log (x+u) := by
    rw [norm_sub_rev]
    exact hPow
  rw [hθ]
  exact hh.trans ((add_le_add hPow' hC).trans_eq (add_comm ..))

private theorem sum_window_range (x t : ℕ) (f : ℕ→ℂ) :
    (∑ n∈Ioc x (x+t),f n)=∑ i∈range t,f (x+1+i) := by
  rw [show Ioc x (x+t)=Ico (x+1) (x+t+1) by ext j; simp only [mem_Ioc,mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [show x+t+1-(x+1)=t by omega,add_comm]

private theorem abel_translated {f : ℕ→ℂ} (x t : ℕ) (β : ℝ) {B : ℝ} (hB : 0≤B)
    (hb : ∀ u≤t, ‖∑ n∈Ioc x (x+u),f n‖≤B) :
    ‖∑ n∈Ioc x (x+t),f n*(phase β)^n‖≤B*(1+2*Real.pi*t*|β|) := by
  let a := fun i : ℕ => f (x+1+i)
  let v := fun i : ℕ => (phase β)^(x+1+i)
  let b := fun u => ∑ j∈range u,a j
  have hb' (u : ℕ) (hu : u≤t) : ‖b u‖≤B := by
    dsimp only [b,a]; rw [←sum_window_range]; exact hb u hu
  have hId (u : ℕ) : (∑ j∈range u,a j*v j)=b u*v u+∑ j∈range u,b (j+1)*(v j-v (j+1)) := by
    induction u with
    | zero => simp [b]
    | succ u ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      have h : b (u+1)=b u+a u := sum_range_succ _ _
      rw [h]
      ring
  have hNorm (u : ℕ) : ‖v u‖=1 := by simp only [v,norm_pow,norm_phase,one_pow]
  have hStep (u : ℕ) : ‖v u-v (u+1)‖≤2*Real.pi*|β| := by
    have he : v u-v (u+1)=v u*(1-phase β) := by
      unfold v
      rw [show x+1+(u+1)=x+1+u+1 by omega,pow_succ,mul_sub,mul_one]
    rw [he,norm_mul,hNorm,one_mul,norm_sub_rev]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*β)
    simpa only [phase,mul_comm I,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos] using h
  rw [sum_window_range]
  change ‖∑ j∈range t,a j*v j‖≤_
  rw [hId]
  have hFirst : ‖b t*v t‖≤B := by
    rw [norm_mul,hNorm,mul_one]
    exact hb' _ le_rfl
  have hSecond : ‖∑ j∈range t,b (j+1)*(v j-v (j+1))‖≤(t:ℝ)*(B*(2*Real.pi*|β|)) := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _j∈range t,B*(2*Real.pi*|β|) := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul (hb' _ (Nat.succ_le_of_lt (mem_range.mp hj))) (hStep j) (norm_nonneg _) hB
      _ = (t:ℝ)*(B*(2*Real.pi*|β|)) := by simp [nsmul_eq_mul]
  exact ((norm_add_le ..).trans (add_le_add hFirst hSecond)).trans_eq (by ring)

def primeExp (x H : ℕ) (θ : ℝ) : ℂ :=
  ∑ n∈Ioc x (x+H),(primeWeight n:ℂ)*(phase θ)^n

/-- Translate all the rational initial sum discrepancies to the local arc. -/
theorem prime_exp_approx {x H q a : ℕ} {B : ℝ} (hB : 0≤B) (β : ℝ)
    (hPrefix : ∀ u≤H, ‖primeExp x u ((a:ℝ)/q)-(u:ℂ)*arithmeticAmplitude q‖≤B) :
    ‖primeExp x H (β+(a:ℝ)/q)-profile x H q β‖≤B*(1+2*Real.pi*H*|β|) := by
  let f := fun n => (primeWeight n:ℂ)*(phase ((a:ℝ)/q))^n - arithmeticAmplitude q
  have hPrefix' (u : ℕ) (hu : u≤H) : ‖∑ n∈Ioc x (x+u),f n‖≤B := by
    simpa only [primeExp,f,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.add_sub_cancel_left]
      using hPrefix u hu
  have he : primeExp x H (β+(a:ℝ)/q)-profile x H q β =
      ∑ n∈Ioc x (x+H),f n*(phase β)^n := by
    rw [primeExp,profile,kernel_eq_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    rw [phase_additive,mul_pow]
    dsimp only [f]
    ring
  rw [he]
  exact abel_translated x H β hB hPrefix'

end BalancedShortMajor

end
end BalancedPrimeMajorPrefixSection

section BalancedShortMajorArcsSection

open Finset Complex MeasureTheory AddCircle GoldbachDensityCircle
open scoped Classical Interval Topology

noncomputable section
namespace BalancedShortMajor

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open BalancedGoldbach.MajorKernel (phase norm_phase norm_window_le_length)

def majorSet (H Q : ℕ) : Set ℝ :=
  {t | ∃ i∈majorArcIndices Q, |arcCoordinate i (t:AddCircle (1:ℝ))|≤arcWidth (H:ℝ) (Q:ℝ) i.1}

private theorem measurable_coe_circle : Measurable (fun t : ℝ => (t:AddCircle (1:ℝ))) :=
  (AddCircle.continuous_mk' (p:= (1:ℝ))).measurable

theorem majorSet_measurable (H Q : ℕ) : MeasurableSet (majorSet H Q) := by
  rw [show majorSet H Q = ⋃ i ∈ majorArcIndices Q,
    {t : ℝ | |arcCoordinate i (t:AddCircle (1:ℝ))|≤arcWidth (H:ℝ) (Q:ℝ) i.1} by
      ext t
      simp only [majorSet,Set.mem_setOf_eq,Set.mem_iUnion,exists_prop] ]
  exact MeasurableSet.biUnion (majorArcIndices Q).finite_toSet.countable (fun i _ =>
    measurableSet_le (measurable_arcCoordinate i |>.comp measurable_coe_circle).abs measurable_const)

private theorem int_cast_circle_zero (a : ℤ) : ((a:ℝ):AddCircle (1:ℝ))=0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨a,by simp only [zsmul_eq_mul,mul_one]⟩

/-- Reducing the fraction and adjusting its numerator modulo the denominator
puts every real major-arc approximation in the corresponding circle arc. -/
theorem onMajor_subset {H Q : ℕ} {t : ℝ} (hH : 0<H) (hQ : 0<Q) (hsmall : 2*(Q:ℝ)*Q<H) :
    BalancedShortMinor.onMajor H Q t → t∈majorSet H Q := by
  rintro ⟨a,q,hq,hqQ,hnear⟩
  have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hHP : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hQP : 0<(Q:ℝ) := Nat.cast_pos.mpr hQ
  let r : ℚ := Rat.divInt a (q:ℤ)
  let d := r.den
  have hd : 0<d := r.den_pos
  have hdp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hdq : d≤q := by
    apply Nat.le_of_dvd hq
    dsimp only [d,r]
    exact_mod_cast Rat.den_dvd a (q:ℤ)
  let bI := r.num % (d:ℤ)
  let b := bI.toNat
  let k := r.num / (d:ℤ)
  have hdI : 0<(d:ℤ) := by exact_mod_cast hd
  have hbI : 0≤bI := Int.emod_nonneg _ hdI.ne'
  have hbd : bI<(d:ℤ) := Int.emod_lt_of_pos _ hdI
  have hb : (b:ℤ)=bI := Int.toNat_of_nonneg hbI
  have hbr : b<d := by exact_mod_cast (hb ▸ hbd)
  have hC : b.Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    change (b:ℤ).gcd (d:ℤ)=1
    rw [hb,show bI=r.num % (d:ℤ) from rfl,Int.gcd_emod]
    exact r.reduced
  have hnum : (r.num:ℝ)=(b:ℝ)+(d:ℝ)*(k:ℝ) := by
    have h := (Int.emod_add_mul_ediv r.num (d:ℤ)).symm
    change r.num=bI+(d:ℤ)*k at h
    rw [←hb] at h
    exact_mod_cast h
  let i := (d,b)
  have hI : i∈majorArcIndices Q := mem_majorArcIndices.mpr ⟨hd,
    Nat.cast_le.mp ((Nat.cast_le.mpr hdq).trans hqQ),hbr,hC⟩
  have hReal : (r:ℝ)=arcCenter i+(k:ℝ) := by
    rw [Rat.cast_def,hnum]
    unfold arcCenter i
    change ((b:ℝ)+(d:ℝ)*(k:ℝ))/(d:ℝ)=_
    field_simp
  let β := t-(r:ℝ)
  have hBound : |β|≤arcWidth (H:ℝ) (Q:ℝ) d := by
    have he : (q:ℝ)*β=(q:ℝ)*t-(a:ℝ) := by
      dsimp only [β,r]
      rw [Rat.cast_divInt,Int.cast_natCast]
      field_simp
    rw [←he,abs_mul,abs_of_pos hqp] at hnear
    unfold arcWidth
    have h : |β|≤((Q:ℝ)/H)/(q:ℝ) := (le_div_iff₀ hqp).mpr (by rw [mul_comm]; exact hnear)
    refine h.trans ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left hQP.le (mul_pos hdp hHP)
    rw [mul_comm (H:ℝ) (q:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdq) hHP.le
  have hSmall : arcWidth (H:ℝ) (Q:ℝ) d < 1/2 := by
    unfold arcWidth
    apply (div_lt_iff₀ (mul_pos hdp hHP)).mpr
    have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
    have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
    nlinarith only [hsmall,mul_le_mul_of_nonneg_left hQ1 (show 0≤2*(Q:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hd1 hHP.le]
  have hcell : β∈Set.Ioc (-1/2:ℝ) (-1/2+1) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (hBound.trans_lt hSmall)
    exact ⟨by linarith,by linarith⟩
  have ht : t=β+arcCenter i+(k:ℝ) := by dsimp only [β]; linarith only [hReal]
  have hLift : ((β:ℝ):AddCircle (1:ℝ))=(t:AddCircle (1:ℝ))-(arcCenter i:AddCircle (1:ℝ)) := by
    rw [ht,AddCircle.coe_add,AddCircle.coe_add,int_cast_circle_zero,add_zero,add_sub_cancel_right]
  refine ⟨i,hI,?_⟩
  unfold arcCoordinate
  rw [←hLift,AddCircle.equivIoc_coe_eq hcell]
  exact hBound

private theorem modelCover_indicator {H Q : ℕ} (hH : 0<H) (hsmall : 2*(Q:ℝ)*Q<H) (t : ℝ) :
    GoldbachDensityCircle.arcModel (H:ℝ) (Q:ℝ) Q (fun _ _ => (1:ℂ)) (t:AddCircle (1:ℝ)) =
       ((majorSet H Q).indicator (fun _ => (1:ℝ)) t:ℂ) := by
  by_cases h : t∈majorSet H Q
  · rw [Set.indicator_of_mem h]
    obtain ⟨i,hi,hθ⟩ := h
    rw [arcModel_eq_of_mem _ (Nat.cast_pos.mpr hH) (Nat.cast_nonneg _) hsmall _ hi hθ]
    simp only [Complex.ofReal_one]
  · have hOff (i : ℕ×ℕ) (hi : i∈majorArcIndices Q) :
        arcWidth (H:ℝ) (Q:ℝ) i.1 < |arcCoordinate i (t:AddCircle (1:ℝ))| :=
      lt_of_not_ge (fun hθ => h ⟨i,hi,hθ⟩)
    rw [arcModel_eq_zero_of_not_mem _ _ hOff,Set.indicator_of_notMem h]

theorem majorSet_measure {H Q : ℕ} (hH : 0<H) (hsmall : 2*(Q:ℝ)*Q<H) :
    (∫ t in (0:ℝ)..1,(majorSet H Q).indicator (fun _ => (1:ℝ)) t)≤2*(Q:ℝ)^2/H := by
  have hHP : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hc := arcModel_square_coeff (H:ℝ) (Q:ℝ) Q (fun _ _ => (1:ℂ)) (fun _ => continuous_const)
    hHP (Nat.cast_nonneg _) hsmall 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at hc
  simp only [one_div_one,one_smul,zero_add,neg_zero,fourier_zero,smul_eq_mul,one_mul,one_pow] at hc
  simp_rw [modelCover_indicator hH hsmall] at hc
  have he (t : ℝ) :
      (((majorSet H Q).indicator (fun _ => (1:ℝ)) t:ℂ))^2 =
        ((majorSet H Q).indicator (fun _ => (1:ℝ)) t:ℂ) := by
    by_cases h : t∈majorSet H Q <;> simp [Set.indicator,h]
  have hInt := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (fun t _ => he t)
  rw [hInt] at hc
  have hCast (t : ℝ) : (majorSet H Q).indicator (fun _ => (1:ℂ)) t =
      Complex.ofReal ((majorSet H Q).indicator (fun _ => (1:ℝ)) t) := by
    by_cases ht : t∈majorSet H Q
    · simp only [Set.indicator_of_mem ht,Complex.ofReal_one]
    · simp only [Set.indicator_of_notMem ht,Complex.ofReal_zero]
  have hCastInt :
      Complex.ofReal (∫ t in (0:ℝ)..1,(majorSet H Q).indicator (fun _ => (1:ℝ)) t) =
        ∫ t in (0:ℝ)..1,(majorSet H Q).indicator (fun _ => (1:ℂ)) t := by
    rw [←intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun t _ => (hCast t).symm)
  have hc' := hc
  simp only [Complex.ofReal_one] at hc'
  have h := congrArg Complex.re (hCastInt.trans hc')
  simp only [Complex.ofReal_re] at h
  rw [h]
  rw [Complex.re_sum,sum_arcIndices]
  calc
    _ ≤ ∑ _q∈Icc 1 Q, 2*(Q:ℝ)/H := by
      apply sum_le_sum
      intro q hq
      have hp : 0<(q:ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le (mem_Icc.mp hq).1)
      have hval :
          (∫ t : ℝ in -arcWidth (H:ℝ) (Q:ℝ) q..arcWidth (H:ℝ) (Q:ℝ) q,(1:ℂ)).re =
            2*(Q:ℝ)/(q*H) := by
        rw [intervalIntegral.integral_const,Complex.real_smul,mul_one,Complex.ofReal_re]
        unfold arcWidth
        ring
      simp only [hval]
      rw [sum_const,nsmul_eq_mul]
      have hc : ((range q).filter (fun a => a.Coprime q)).card≤q :=
        (card_filter_le ..).trans_eq (card_range _)
      calc
        _ ≤ (q:ℝ)*(2*(Q:ℝ)/((q:ℝ)*H)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        _ = _ := by field_simp
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      ring


theorem primeExp_compat (x H : ℕ) (t : ℝ) :
    BalancedGoldbach.exponentSum (x+H) (BalancedGoldbach.weightedWindow (x+1) (x+H)) t=primeExp x H t := by
  unfold BalancedGoldbach.exponentSum BalancedGoldbach.weightedWindow primeExp
  let A := Ioc x (x+H)
  have hsub : A ⊆ range (x+H+1) := fun n hn => by exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  symm
  apply sum_subset_zero_on_sdiff hsub
  · intro n hn
    have hnot : n∉Icc (x+1) (x+H) := fun h => (mem_sdiff.mp hn).2 (mem_Ioc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2⟩)
    simp only [hnot,false_and,ite_false,Complex.ofReal_zero,zero_mul]
  · intro n hn
    have hi : n∈Icc (x+1) (x+H) := mem_Icc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
    simp only [hi,true_and,GoldbachBalancedLinear.primeWeight]
    rw [←phase_nat]
    rfl

end BalancedShortMajor

end
end BalancedShortMajorArcsSection

section BalancedMajorCoefficientBoundSection

open Finset Complex MeasureTheory AddCircle GoldbachDensityCircle
open scoped Classical Interval Topology

noncomputable section
namespace BalancedShortMajor

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open BalancedGoldbach.MajorKernel (phase norm_phase norm_window_le_length window)

private theorem phase_fourier' (n : ℕ) (t : ℝ) :
    fourier (-(n:ℤ)) (t:AddCircle (1:ℝ)) = phase (-(n:ℝ)*t) := by
  rw [fourier_coe_apply,phase]
  push_cast
  congr 1
  ring

private theorem profile_norm {x H q : ℕ} (hq : 0<q) (β : ℝ) :
    ‖profile x H q β‖≤(H:ℝ) := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [profile,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) norm_amplitude_le_one).trans
  unfold kernel
  exact (norm_window_le_length (x+1) (x+H) β).trans_eq (by congr 1; omega)

private theorem model_on_arc {x H Q : ℕ} (hH : 0<H) (hsmall : 2*(Q:ℝ)*Q<H)
    {t : ℝ} {i : ℕ×ℕ} (hi : i∈majorArcIndices Q)
    (hθ : |arcCoordinate i (t:AddCircle (1:ℝ))|≤arcWidth (H:ℝ) (Q:ℝ) i.1) :
    model x H Q (t:AddCircle (1:ℝ))=profile x H i.1 (arcCoordinate i (t:AddCircle (1:ℝ))) := by
  exact arcModel_eq_of_mem _ (Nat.cast_pos.mpr hH) (Nat.cast_nonneg _) hsmall _ hi hθ

private theorem model_off_arc {x H Q : ℕ} {t : ℝ} (ht : t∉majorSet H Q) :
    model x H Q (t:AddCircle (1:ℝ))=0 := by
  apply arcModel_eq_zero_of_not_mem
  intro i hi
  exact lt_of_not_ge (fun h => ht ⟨i,hi,h⟩)

private theorem primeExp_circle_lift (x H : ℕ) (i : ℕ×ℕ) (t : ℝ) :
    primeExp x H t=primeExp x H (arcCoordinate i (t:AddCircle (1:ℝ))+arcCenter i) := by
  let s := arcCoordinate i (t:AddCircle (1:ℝ))+arcCenter i
  have hs : (s:AddCircle (1:ℝ))=(t:AddCircle (1:ℝ)) := lift_arcCoordinate i _
  have he : ((t-s:ℝ):AddCircle (1:ℝ))=0 := by rw [AddCircle.coe_sub,hs,sub_self]
  rw [AddCircle.coe_eq_zero_iff] at he
  obtain ⟨k,hk⟩ := he
  simp only [zsmul_eq_mul,mul_one] at hk
  have ht : t=s+(k:ℝ) := by linarith only [hk]
  have hp : phase t=phase s := by rw [ht,phase_additive,phase_integer,mul_one]
  unfold primeExp
  rw [hp]

private theorem real_model_measurable (x H Q : ℕ) :
    Measurable (fun t : ℝ => model x H Q (t:AddCircle (1:ℝ))) := by
  unfold model arcModel
  apply Finset.measurable_sum
  intro i hi
  let g := fun t : ℝ => arcCoordinate i (t:AddCircle (1:ℝ))
  have hg : Measurable g := (measurable_arcCoordinate i).comp
    ((AddCircle.continuous_mk' (p:= (1:ℝ))).measurable)
  have hProfile : Measurable (profile x H i.1) := by
    unfold profile kernel window phase
    exact (by fun_prop : Continuous _).measurable
  apply Measurable.ite (measurableSet_le hg.abs measurable_const) (hProfile.comp hg) measurable_const

private theorem interval_integrable_of_bound (f : ℝ→ℂ) (hf : Measurable f) (C : ℝ)
    (h : ∀ t,‖f t‖≤C) : IntervalIntegrable f volume 0 1 := by
  have hC : IntervalIntegrable (fun _ : ℝ => C) volume 0 1 :=
    continuous_const.intervalIntegrable ..
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hC.1.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall h))

set_option maxHeartbeats 900000 in
/-- The error between the true major coefficient and the circle model
costs only the measure of the major arcs. -/
theorem major_coeff_approx {x H Q n : ℕ} (hH : 0<H) (hsmall : 2*(Q:ℝ)*Q<H) {E : ℝ} (hE : 0≤E)
    (hAp : ∀ i∈majorArcIndices Q, ∀ β : ℝ, |β|≤arcWidth (H:ℝ) (Q:ℝ) i.1 →
      ‖primeExp x H (β+arcCenter i)-profile x H i.1 β‖≤E) :
    ‖BalancedGoldbach.arcCoeff (majorSet H Q) (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n -
      fourierCoeff (fun t => model x H Q t^2) (n:ℤ)‖ ≤
        (E*(2*(H:ℝ)+E))*(2*(Q:ℝ)^2/H) := by
  let A := majorSet H Q
  let M := fun t : ℝ => model x H Q (t:AddCircle (1:ℝ))
  let g := fun t : ℝ => phase (-(n:ℝ)*t)
  let f := fun t : ℝ => A.indicator (fun t => primeExp x H t ^2) t * g t
  let u := fun t : ℝ => M t ^2 * g t
  have hM (t : ℝ) : ‖M t‖≤H := by
    by_cases ht : t∈A
    · obtain ⟨i,hi,hArc⟩ := ht
      have h := model_on_arc (x:=x) hH hsmall hi hArc
      unfold M
      rw [h]
      exact profile_norm (mem_majorArcIndices.mp hi).1 _
    · change t∉majorSet H Q at ht
      simp only [M,model_off_arc ht,norm_zero,Nat.cast_nonneg]
  have hAp' (t : ℝ) (ht : t∈A) : ‖primeExp x H t-M t‖≤E := by
    obtain ⟨i,hi,hArc⟩ := ht
    have h := hAp i hi _ hArc
    unfold M
    rw [model_on_arc hH hsmall hi hArc,primeExp_circle_lift x H i t]
    exact h
  have hS (t : ℝ) (ht : t∈A) : ‖primeExp x H t‖≤H+E := by
    have h := (norm_le_norm_sub_add (primeExp x H t) (M t)).trans (add_le_add (hAp' t ht) (hM t))
    exact h.trans_eq (add_comm ..)
  have hmA := majorSet_measurable H Q
  have hgm : Measurable g := by unfold g phase; exact (by fun_prop : Continuous _).measurable
  have hsm : Measurable (fun t => primeExp x H t) := by
    unfold primeExp phase
    exact (by fun_prop : Continuous _).measurable
  have hf : IntervalIntegrable f volume 0 1 := by
    refine interval_integrable_of_bound f ((hsm.pow_const 2).indicator hmA |>.mul hgm) ((H+E)^2) (fun t => ?_)
    by_cases ht : t∈A
    · simp only [f,Set.indicator_of_mem ht,norm_mul,norm_pow,g,norm_phase,mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS t ht) 2
    · simp only [f,Set.indicator_of_notMem ht,zero_mul,norm_zero,sq_nonneg]
  have hu : IntervalIntegrable u volume 0 1 := by
    refine interval_integrable_of_bound u ((real_model_measurable x H Q).pow_const 2 |>.mul hgm) ((H:ℝ)^2) (fun t => ?_)
    simp only [u,norm_mul,norm_pow,g,norm_phase,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM t) 2
  have hfEq : BalancedGoldbach.arcCoeff A (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n =
      ∫ t in (0:ℝ)..1,f t := by
    unfold BalancedGoldbach.arcCoeff
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t∈A
    · rw [Set.indicator_of_mem ht,primeExp_compat]
      simp only [f,Set.indicator_of_mem ht]
      rfl
    · simp only [f,Set.indicator_of_notMem ht,zero_mul]
  have hMEq : fourierCoeff (fun t => model x H Q t^2) (n:ℤ) =
      ∫ t in (0:ℝ)..1,u t := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [one_div_one,one_smul,zero_add,smul_eq_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [u,g,M,phase_fourier']
    exact mul_comm ..
  rw [hfEq,hMEq,←intervalIntegral.integral_sub hf hu]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  let Z := E*(2*(H:ℝ)+E)
  have hZ : 0≤Z := by dsimp only [Z]; positivity
  have hI : IntervalIntegrable (A.indicator (fun _ => Z)) volume 0 1 := by
    exact ⟨(continuous_const.intervalIntegrable _ _).1.indicator hmA,
      (continuous_const.intervalIntegrable _ _).2.indicator hmA⟩
  have hpt : ∀ t,‖f t-u t‖≤A.indicator (fun _ => Z) t := by
    intro t
    by_cases ht : t∈A
    · have he : f t-u t=(primeExp x H t-M t)*(primeExp x H t+M t)*g t := by
        simp only [f,u,Set.indicator_of_mem ht]
        ring
      rw [he,norm_mul,norm_mul,show ‖g t‖=1 from norm_phase _,mul_one,Set.indicator_of_mem ht]
      apply mul_le_mul (hAp' t ht) _ (norm_nonneg _) hE
      exact (norm_add_le ..).trans ((add_le_add (hS t ht) (hM t)).trans_eq (by ring))
    · have h0 : M t=0 := model_off_arc ht
      simp only [f,u,h0,Set.indicator_of_notMem ht,zero_mul,zero_pow (by decide : 2≠0),sub_zero,norm_zero,le_refl]
  have hIntegral : (∫ t in (0:ℝ)..1,‖f t-u t‖)≤∫ t in (0:ℝ)..1,A.indicator (fun _ => Z) t :=
    intervalIntegral.integral_mono_on zero_le_one (hf.sub hu).norm hI (fun t _ => hpt t)
  refine hIntegral.trans ?_
  have hMeasure := majorSet_measure hH hsmall
  have he : A.indicator (fun _ => Z) = fun t => Z*(A.indicator (fun _ => (1:ℝ)) t) := by
    funext t
    by_cases ht : t∈A <;> simp [ht,Set.indicator]
  rw [he,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hMeasure hZ

end BalancedShortMajor

end
end BalancedMajorCoefficientBoundSection

section BalancedMajorSingularSection

open Filter GoldbachDensity

namespace BalancedGoldbach

theorem truncated_singular_positive_wide :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → ∀ n : ℕ, 0 < n → n ≤ P^64 → Even n →
      1/2 ≤ truncatedSingular n P := by
  obtain ⟨C,hC,herr⟩ := truncated_singular_error (by norm_num : (0:ℝ)<1/256)
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (2*C))
  refine ⟨max 2 K,?_⟩
  intro P hP n hn hsize heven
  obtain ⟨hp,hk⟩ := max_le_iff.mp hP
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hsp := Real.sqrt_pos.mpr hp₀
  have hu : (n:ℝ)^(1/256:ℝ) ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n:ℝ) ≤ (P:ℝ)^64) (by norm_num : 0 ≤ (1/256:ℝ))).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) 64,← Real.rpow_mul hp₀.le]
    norm_num
  have hv : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hp₀,Real.sqrt_eq_rpow]; norm_num
  have hB : C*(n:ℝ)^(1/256:ℝ)/Real.sqrt P ≤ 1/2 := by
    apply (div_le_iff₀ hsp).2
    have hh := hK P hk
    change 2*C ≤ (P:ℝ)^(1/4:ℝ) at hh
    nlinarith only [mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp₀.le (1/4)),hv]
  have hh := (abs_le.mp ((herr n P hn (by omega)).trans hB)).2
  have hl := singular_product_lower heven P hp
  have hp₂ : 2 ≤ (P:ℝ) := by exact_mod_cast hp
  have hg : 1 ≤ (P:ℝ)/((P:ℝ)-1) := (le_div_iff₀ (by linarith)).2 (by linarith)
  linarith

end BalancedGoldbach

end BalancedMajorSingularSection

section BalancedFullMajorPowerSection

open Finset Complex Filter AddCircle GoldbachDensityCircle
open scoped Classical Interval Topology

noncomputable section
namespace BalancedShortMajor

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open BalancedGoldbach (const_mul_rpow_eventual)
open BalancedShiftedResidues (residueWindow)

set_option maxHeartbeats 1000000 in
theorem power_major (hGRH : Goldbach.GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, let H := 8*h;
    (X:ℝ)^(17/36:ℝ)≤H → H^2≤X → 2*H≤X →
    ∀ Q : ℕ,(X:ℝ)^(1/40:ℝ)≤Q → (Q:ℝ)≤(X:ℝ)^(1/32:ℝ) →
    ∃ B : Finset ℕ,(B.card:ℝ)≤(X:ℝ)^(24/25:ℝ) ∧
      ∀ x∈Ico X (2*X),x∉B → ∀ n : ℕ, Even n → n≤4*X →
        2*x+4*h+1≤n → n≤2*x+12*h+1 →
        (H:ℝ)/8≤(BalancedGoldbach.arcCoeff (majorSet H Q)
         (BalancedGoldbach.weightedWindow (x+1) (x+H)) (x+H) n).re := by
  let ε : ℝ := 1/512
  have heps : 0<ε := by norm_num [ε]
  obtain ⟨C,hC,hModel⟩ := model_coeff_error heps
  obtain ⟨Q₀,hPos⟩ := BalancedGoldbach.truncated_singular_positive_wide
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [BalancedGoldbach.sampled_power hGRH,eventually_ge_atTop (4:ℕ),
    ((tendsto_rpow_atTop (show (0:ℝ)<1/40 by norm_num)).comp hn).eventually_ge_atTop (Q₀:ℝ),
    const_mul_rpow_eventual 1 (64/40) 4 (by norm_num),
    const_mul_rpow_eventual (1/16) (17/36) 4 (by norm_num),
    const_mul_rpow_eventual (3/32) (1/9) 1920 (by norm_num),
    const_mul_rpow_eventual ε (1/80) (16*C*(4:ℝ)^ε) (by norm_num [ε]),
    hn.eventually (ThinBoundary.eventual_log_power 2 (17/36-1/9) 70 (by norm_num))]
    with X hSample hX hQ0 hnMax hDisj hEscale hTail hErr
  intro h H hlo hHs h2H Q hQlo hQhi
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hHP : 0<(H:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hH := Nat.cast_pos.mp hHP
  have hHX : H≤X := by omega
  have hHH : (H:ℝ)≤(X:ℝ)^(51/100:ℝ) :=
    ((Real.le_sqrt hHP.le hx.le).mpr (by exact_mod_cast hHs)).trans
      (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hQ1 : 1≤(Q:ℝ) := (Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤1/40)).trans hQlo
  have hQP := zero_lt_one.trans_le hQ1
  have hQ : 0<Q := Nat.cast_pos.mp hQP
  have hQX : Q≤X := Nat.cast_le.mp (hQhi.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/32:ℝ)≤1)).trans_eq (Real.rpow_one _)))
  have hDisj' : 2*(Q:ℝ)*Q<H := by
    have h := pow_le_pow_left₀ hQP.le hQhi 2
    rw [←Real.rpow_natCast ((X:ℝ)^(1/32:ℝ)) 2,←Real.rpow_mul hx.le,
      show (1/32:ℝ)*(↑(2:ℕ):ℝ)=1/16 by norm_num] at h
    nlinarith only [h,hDisj,hlo,hHP]
  let A := (H:ℝ)/(X:ℝ)^(1/9:ℝ)
  have hA : 0<A := by positivity
  let D := Icc 1 Q
  have per (q : ↥D) : ∃ B : Finset ℕ,(B.card:ℝ)≤(X:ℝ)^(23/25:ℝ) ∧
      ∀ x∈Ico X (2*X), x∉B → ∀ u≤2*H,∀ a : ZMod q.val, ‖residueWindow q 0 x u a‖≤A := by
    obtain ⟨hq,hqQ⟩ := mem_Icc.mp q.property
    letI : NeZero q.val := ⟨(by omega : q.val≠0)⟩
    obtain ⟨B,_,hB,hgood⟩ := hSample H hlo hHH q.val ((Nat.cast_le.mpr hqQ).trans hQhi) 0 (by simp)
    exact ⟨B,hB,hgood⟩
  choose B hCard hGood using per
  let E := D.attach.biUnion B
  refine ⟨E,?_,?_⟩
  · calc
      _ ≤ ∑ q∈D.attach,((B q).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=D.attach) (t:=B)
      _ ≤ ∑ _q∈D.attach,(X:ℝ)^(23/25:ℝ) := sum_le_sum (fun q _ => hCard q)
      _ = (Q:ℝ)*(X:ℝ)^(23/25:ℝ) := by
        rw [sum_const,nsmul_eq_mul,card_attach,Nat.card_Icc,Nat.add_sub_cancel]
      _ ≤ (X:ℝ)^(24/25:ℝ) := by
        refine (mul_le_mul_of_nonneg_right hQhi (Real.rpow_nonneg hx.le _)).trans ?_
        rw [←Real.rpow_add hx]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  intro x hxI hxE n hn hn4 hnlo hnhi
  have hxl := (mem_Ico.mp hxI).1
  have hxu := (mem_Ico.mp hxI).2
  have hnx : x+H≤n := by have : x≥H := hHX.trans hxl; omega
  have hnp : 0<n := by omega
  have hErr' : 70*(Real.log X)^2≤A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
    have h := mul_le_mul_of_nonneg_right hErr (Real.rpow_nonneg hx.le (1/9))
    rw [←Real.rpow_add hx,sub_add_cancel] at h
    exact h.trans hlo
  let W := 20*(Q:ℝ)*A
  have hW : 0≤W := by positivity
  have hPoint : ∀ i∈majorArcIndices Q,∀ β : ℝ, |β|≤arcWidth (H:ℝ) (Q:ℝ) i.1 →
      ‖primeExp x H (β+arcCenter i)-profile x H i.1 β‖≤W := by
    intro i hi β hβ
    obtain ⟨hqi,hqQ,ha,hcop⟩ := mem_majorArcIndices.mp hi
    let q := i.1
    let a := i.2
    letI : NeZero q := ⟨hqi.ne'⟩
    have hq : q≤x := hqQ.trans (hQX.trans hxl)
    have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr hqi
    have hq1 : 1≤(q:ℝ) := by exact_mod_cast hqi
    let p : ↥D := ⟨q,mem_Icc.mpr ⟨hqi,hqQ⟩⟩
    have hnot : x∉B p := fun hxB => hxE (mem_biUnion.mpr ⟨p,mem_attach ..,hxB⟩)
    have hPfx (u : ℕ) (hu : u≤H) :
        ‖primeExp x u ((a:ℝ)/q)-(u:ℂ)*arithmeticAmplitude q‖≤2*(q:ℝ)*A := by
      have hsq := (Nat.pow_le_pow_left hu 2).trans (hHs.trans (hxl.trans (show x≤16*x by omega)))
      have hc := prime_prefix_at_rational hq hcop hsq hA.le
        (fun r _ => hGood p x hxI hnot u (hu.trans (by omega)) r)
      refine hc.trans ?_
      have hlog := BalancedGoldbach.log_power_cost X (x+u) (by omega) (by omega)
      have hlog' : ((5*(Nat.log 2 (x+u)+1):ℕ):ℝ)*Real.log (x+u)≤A :=
        (by simpa only [Nat.cast_add] using hlog : _≤70*(Real.log X)^2).trans hErr'
      nlinarith only [hlog',mul_le_mul_of_nonneg_right hq1 hA.le]
    have hApprox := prime_exp_approx (q:=q) (a:=a) (B:=2*(q:ℝ)*A) (by positivity) β hPfx
    refine hApprox.trans ?_
    have hβ' : (H:ℝ)*|β|≤(Q:ℝ)/q := calc
      _ ≤ (H:ℝ)*((Q:ℝ)/((q:ℝ)*H)) := mul_le_mul_of_nonneg_left hβ hHP.le
      _ = _ := by field_simp
    have hR1 : (1:ℝ)≤(Q:ℝ)/q := (one_le_div hqp).mpr (Nat.cast_le.mpr hqQ)
    have hR : 1+2*Real.pi*H*|β|≤9*((Q:ℝ)/q) := by
      have h := mul_le_mul_of_nonneg_left hβ' (show 0≤2*Real.pi by positivity)
      have h' := mul_le_mul_of_nonneg_right (show 2*Real.pi≤8 by linarith [Real.pi_lt_four])
        (div_nonneg hQP.le hqp.le)
      nlinarith only [h,h',hR1]
    calc
      _ ≤ (2*(q:ℝ)*A)*(9*((Q:ℝ)/q)) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 18*(Q:ℝ)*A := by field_simp; ring
      _ ≤ _ := by dsimp only [W]; nlinarith only [mul_nonneg hQP.le hA.le]
  have hQ3 : (Q:ℝ)^3≤(X:ℝ)^(3/32:ℝ) := by
    refine (pow_le_pow_left₀ hQP.le hQhi 3).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    norm_num
  have hE : 1920*(Q:ℝ)^3≤(X:ℝ)^(1/9:ℝ) :=
    (mul_le_mul_of_nonneg_left hQ3 (by norm_num)).trans hEscale
  have hWsmall : W≤H := by
    dsimp only [W,A]
    rw [←mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
    have h := (show (Q:ℝ)≤(Q:ℝ)^3 from le_self_pow₀ hQ1 (by decide : 3≠0))
    have h' : 20*(Q:ℝ)≤1920*(Q:ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_left h (show 0≤(20:ℝ) by norm_num),pow_nonneg hQP.le 3]
    nlinarith only [mul_le_mul_of_nonneg_right (h'.trans hE) hHP.le]
  have hDiff := major_coeff_approx (x:=x) (n:=n) hH hDisj' hW hPoint
  have hErrA : (W*(2*(H:ℝ)+W))*(2*(Q:ℝ)^2/H)≤H/16 := calc
    _ ≤ (W*(3*(H:ℝ)))*(2*(Q:ℝ)^2/H) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hWsmall]) hW) (by positivity)
    _ = 120*(Q:ℝ)^3*(H:ℝ)/(X:ℝ)^(1/9:ℝ) := by dsimp only [W,A]; field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hE hHP.le]
  have hSqrt : (X:ℝ)^(1/80:ℝ)≤Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx.le (1/40)) hQlo (by norm_num : (0:ℝ)≤1/2)
    rw [←Real.rpow_mul hx.le,show (1/40:ℝ)*(1/2)=1/80 by norm_num] at h
    exact h
  have hTail' : (H:ℝ)/Real.sqrt Q*(C*(n:ℝ)^ε)≤H/16 := by
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn4 : (n:ℝ)≤4*X) heps.le
    rw [Real.mul_rpow (by norm_num) hx.le] at hh
    have h := mul_le_mul_of_nonneg_left hh (show 0≤16*C by positivity)
    have Ht : 16*C*(n:ℝ)^ε≤Real.sqrt Q := calc
      _ ≤ (16*C)*((4:ℝ)^ε*(X:ℝ)^ε) := h
      _ = (16*C*(4:ℝ)^ε)*(X:ℝ)^ε := by ring
      _ ≤ (X:ℝ)^(1/80:ℝ) := hTail
      _ ≤ _ := hSqrt
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hQP)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left Ht hHP.le]
  have hN : n≤Q^64 := by
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg hx.le (1/40)) hQlo 64
    rw [←Real.rpow_natCast ((X:ℝ)^(1/40:ℝ)) 64,←Real.rpow_mul hx.le,
      show (1/40:ℝ)*(↑(64:ℕ):ℝ)=64/40 by norm_num] at ht
    have hN' : (n:ℝ)≤4*(X:ℝ) := by exact_mod_cast hn4
    exact_mod_cast (hN'.trans (by simpa only [Real.rpow_one] using hnMax) |>.trans ht)
  have hQ0' : Q₀≤Q := Nat.cast_le.mp (hQ0.trans hQlo)
  have hPos' := hPos Q hQ0' n hnp hN hn
  have hKernel := kernelCount_center x h n hnlo hnhi
  have hMain : (H:ℝ)/4≤GoldbachDensity.truncatedSingular n Q*kernelCount x H n := by
    have he := mul_le_mul hPos' hKernel (by positivity) (by linarith only [hPos'])
    simpa only [H,Nat.cast_mul,Nat.cast_ofNat,show (8:ℝ)*↑h/4=(1/2:ℝ)*(4*↑h) by ring] using he
  have hAnal := (hModel hH hQ hnp hnx (by nlinarith only [hDisj'])).trans hTail'
  have h1 := (Complex.abs_re_le_norm _).trans hAnal
  have h2 := (Complex.abs_re_le_norm _).trans (hDiff.trans hErrA)
  simp only [Complex.sub_re,Complex.ofReal_re] at h1 h2
  linarith only [hMain,(abs_le.mp h1).1,(abs_le.mp h2).1]

end BalancedShortMajor

end
end BalancedFullMajorPowerSection

section BalancedDyadicAssemblySection

open Finset Filter
open scoped BigOperators Topology Classical

namespace BalancedGoldbach

private theorem geometric_scale (q : ℝ) (J : ℕ) :
    (∑ j ∈ range J, q ^ j) * (q - 1) = q ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- A power bound on doubling blocks gives the coefficient and exponent
of the cumulative frozen statement after a smaller exponent is selected. -/
theorem cumulative_of_dyadic (bad : ℕ → Prop) {σ C : ℝ} (hs : 0 < σ) (hs1 : σ < 1)
    (hC : 0 < C) (K : ℕ)
    (hblock : ∀ j ≥ K,
      (((Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter bad).card : ℝ) ≤
        C * ((2 ^ j : ℕ) : ℝ) ^ σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc 4 (X / 2)).filter bad).card : ℝ) ≤ (1/4 : ℝ) * (X:ℝ) ^ (1-δ) := by
  classical
  let q := (2:ℝ)^σ
  let C₁ := ((2^K:ℕ):ℝ) + C * q / (q-1)
  let δ := (1-σ)/2
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hs
  have hq0 : 0 ≤ q := hq.le.trans' zero_le_one
  have hden : 0 < q-1 := sub_pos.mpr hq
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd1 : δ < 1 := by dsimp [δ]; linarith
  have hEventually : ∀ᶠ X : ℕ in atTop, 4*C₁ ≤ (X:ℝ)^δ :=
    ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEventually
  refine ⟨δ,hd,hd1,max N 1,?_⟩
  intro X hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXR : 1 ≤ (X:ℝ) := by exact_mod_cast hX1
  have hX0 : 0 < (X:ℝ) := by linarith
  let J := Nat.log 2 X + 1
  let B (j : ℕ) := (Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter bad
  let S := (Icc 4 (X / 2)).filter bad
  have hsub : S ⊆ range (2^K) ∪ (Ico K J).biUnion B := by
    intro n hn
    have hnData := mem_filter.mp hn
    have hn4 := (mem_Icc.mp hnData.1).1
    have hnX : n ≤ X := (mem_Icc.mp hnData.1).2.trans (Nat.div_le_self _ _)
    by_cases hsmall : n < (2:ℕ)^K
    · exact mem_union.mpr (Or.inl (mem_range.mpr hsmall))
    have hn0 : n ≠ 0 := by omega
    let j := Nat.log 2 n
    have hjK : K ≤ j := (Nat.le_log_iff_pow_le (by decide : 1<2) hn0).2 (le_of_not_gt hsmall)
    have hjJ : j < J := Nat.lt_succ_of_le (Nat.log_mono_right hnX)
    have hnlo : 2^j ≤ n := Nat.pow_log_le_self 2 hn0
    have hnhi : n < (2:ℕ)^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hjK,hjJ⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hnlo,hnhi⟩,hnData.2⟩⟩))
  have hS : (S.card:ℝ) ≤ ((2^K:ℕ):ℝ) + ∑ j ∈ Ico K J, ((B j).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      (card_union_le _ _ |>.trans (by
        rw [card_range]
        exact Nat.add_le_add_left card_biUnion_le _))
  have hp (j : ℕ) : ((2^j:ℕ):ℝ)^σ = q^j := by
    dsimp only [q]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    calc
      ((2:ℝ)^j)^σ = (2:ℝ)^((j:ℝ)*σ) := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
      _ = _ := by rw [mul_comm (j:ℝ) σ, Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
  have hPowJ : (2:ℕ)^J ≤ 2*X := by
    have h := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    dsimp only [J]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ h
  have hqJ : q^J ≤ q*(X:ℝ)^σ := by
    rw [← hp, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hX0.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hPowJ) hs.le
  have hGeom : ∑ j ∈ range J, q^j ≤ q*(X:ℝ)^σ/(q-1) :=
    (le_div_iff₀ hden).2 (by rw [geometric_scale]; linarith)
  have hsum : ∑ j ∈ Ico K J, ((B j).card:ℝ) ≤ C * (q*(X:ℝ)^σ/(q-1)) := by
    calc
      _ ≤ ∑ j ∈ Ico K J, C*q^j :=
        sum_le_sum (fun j hj => by simpa only [B, hp] using hblock j (mem_Ico.mp hj).1)
      _ ≤ ∑ j ∈ range J, C*q^j :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
          (fun _ _ _ => by positivity)
      _ ≤ _ := by simpa only [← mul_sum] using mul_le_mul_of_nonneg_left hGeom hC.le
  have hcumulative : (S.card:ℝ) ≤ C₁*(X:ℝ)^σ := calc
    _ ≤ ((2^K:ℕ):ℝ) + C*(q*(X:ℝ)^σ/(q-1)) := hS.trans (add_le_add le_rfl hsum)
    _ ≤ ((2^K:ℕ):ℝ)*(X:ℝ)^σ + C*(q*(X:ℝ)^σ/(q-1)) := by
      exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hXR hs.le)) le_rfl
    _ = _ := by dsimp only [C₁]; ring
  have hcut := hN X ((le_max_left _ _).trans hX)
  calc
    (S.card:ℝ) ≤ C₁*(X:ℝ)^σ := hcumulative
    _ ≤ (1/4)*(X:ℝ)^δ*(X:ℝ)^σ := mul_le_mul_of_nonneg_right (by linarith only [hcut]) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hX0]
      congr 2
      dsimp [δ]
      ring

end BalancedGoldbach

end BalancedDyadicAssemblySection

section BalancedFreezeBridgeSection

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace BalancedGoldbach

/-- Union bound for the actual exceptional targets, using the Fourier
bound on each good window. -/
theorem dyadic_exception_count_from_windows (Y M : ℕ) (badStarts cells : Finset ℕ)
    (targets : ℕ → Finset ℕ) (lo hi : ℕ → ℕ) (major : ℕ → Set ℝ) (d c : ℕ → ℝ)
    (hCover : ∀ n ∈ Ico Y (2*Y), Nat.mod n 6=4 → n∉badStarts → ∃ j∈cells,n∈targets j)
    (hGeom : ∀ j∈cells, ∀ n∈targets j, hi j≤n ∧ (hi j-lo j)^2≤n ∧ n<M)
    (hMeas : ∀ j∈cells, MeasurableSet (major j))
    (hd : ∀ j∈cells, 0<d j) (hc : ∀ j∈cells, 0≤c j)
    (hMajor : ∀ j∈cells, ∀ n∈targets j,
      d j ≤ (arcCoeff (major j) (weightedWindow (lo j) (hi j)) (hi j) n).re)
    (hMinor : ∀ j∈cells, ∀ t∈Set.Icc (0:ℝ) 1, t∉major j →
      ‖exponentSum (hi j) (weightedWindow (lo j) (hi j)) t‖≤c j) :
    (((Ico Y (2*Y)).filter (fun n => Nat.mod n 6=4 ∧ ¬isNearPrimeSum n)).card:ℝ) ≤
      (badStarts.card:ℝ)+ ∑ j ∈ cells, (c j)^2*
        (∑ p ∈ range (hi j+1), (weightedWindow (lo j) (hi j) p)^2)/(d j)^2 := by
  let missedTargets (j : ℕ) := (targets j).filter (fun n => ¬isNearPrimeSum n)
  have hsub : ((Ico Y (2*Y)).filter (fun n => Nat.mod n 6=4 ∧ ¬isNearPrimeSum n)) ⊆
      badStarts ∪ cells.biUnion missedTargets := by
    intro n hn
    obtain ⟨hnY,hmod,hbad⟩ := mem_filter.mp hn
    by_cases hsb : n∈badStarts
    · exact mem_union.mpr (Or.inl hsb)
    · obtain ⟨j,hj,hn⟩ := hCover n hnY hmod hsb
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hn,hbad⟩⟩))
  have hC :
      (((Ico Y (2*Y)).filter (fun n => Nat.mod n 6=4 ∧ ¬isNearPrimeSum n)).card:ℝ) ≤
        (badStarts.card:ℝ)+∑ j∈cells, ((missedTargets j).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  exact hC.trans (add_le_add le_rfl (sum_le_sum fun j hj =>
    window_exception_bound (targets j) (hGeom j hj) (major j) (hMeas j hj)
      (hd j hj) (hc j hj) (hMajor j hj) (hMinor j hj)))

/-- The exact frozen statement follows once the centered window route gives
a power bound on every sufficiently large doubling block. -/
theorem frozen_from_block_count
    {σ C : ℝ} (hs : 0<σ) (hs1 : σ<1) (hC : 0<C) (K : ℕ)
    (hBlock : ∀ j≥K, (((Ico (2^j:ℕ) (2^(j+1))).filter
      (fun n => Nat.mod n 6=4 ∧ ¬isNearPrimeSum n)).card:ℝ) ≤ C*((2^j:ℕ):ℝ)^σ) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 →
      ↑{x5 ∈ Finset.Icc (4 : ℕ) (x3 / (2 : ℕ)) | Nat.mod x5 (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)),
        Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧
          (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x5 - x6 - x6) ^ (2 : ℕ) ≤ x5}.card ≤
      (1 / 4 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1) := by
  classical
  let bad := fun n => Nat.mod n 6=4 ∧ ¬isNearPrimeSum n
  have hInput : ∀ j≥K,
      ((@Finset.filter ℕ bad (Classical.decPred bad) (Ico (2^j:ℕ) (2^(j+1)))).card:ℝ) ≤
        C*((2^j:ℕ):ℝ)^σ := by
    intro j hj
    convert hBlock j hj using 2 <;> try rfl
    congr 1
    ext n
    simp [bad]
  obtain ⟨δ,hδ,hδ1,X₀,hFinal⟩ := cumulative_of_dyadic bad hs hs1 hC K hInput
  refine ⟨δ,hδ,hδ1,X₀,?_⟩
  intro X hX
  convert hFinal X hX using 2 <;> try rfl
  congr 1
  ext n
  simp [bad, isNearPrimeSum]

end BalancedGoldbach

end
end BalancedFreezeBridgeSection

section BalancedCenteredCountSection

open Finset Complex
open scoped Classical

noncomputable section
namespace BalancedGoldbach

def centred (x h n : ℕ) : Prop := 2*x+4*h+1≤n ∧ n≤2*x+12*h+1

def blockBad (X : ℕ) : Finset ℕ :=
  (Ico (2*X) (4*X)).filter (fun n => Nat.mod n 6=4 ∧ ¬isNearPrimeSum n)

theorem even_of_mod_six_four {n : ℕ} (h : Nat.mod n 6 = 4) : Even n := by
  have hs := Nat.mod_add_div n 6
  change Nat.mod n 6 + 6*(n/6)=n at hs
  rw [h] at hs
  exact ⟨2+3*(n/6),by omega⟩

set_option maxHeartbeats 850000 in
/-- Double counting across all valid centered windows. -/
theorem centered_exception_count (X h : ℕ) (hh : 0<h) (B : Finset ℕ) {U : ℝ} (hU : 0≤U)
    (hWindow : ∀ x∈Ico X (2*X),x∉B → (((blockBad X).filter (centred x h)).card:ℝ)≤U) :
    ((blockBad X).card:ℝ) ≤ 12*(h:ℝ)+2+3*B.card+(X:ℝ)*U/(4*(h:ℝ)) := by
  let I := Ico X (2*X)
  let F := (blockBad X).filter (fun n => 2*X+12*h+2≤n)
  have hl (n : ℕ) (hn : n∈F) : 4*h≤(I.filter (fun x => centred x h n)).card := by
    let m := n/2
    let J := Ico (m-6*h) (m-2*h)
    have ht := (mem_filter.mp hn).2
    obtain ⟨hnrange,hmod,_⟩ := mem_filter.mp (mem_filter.mp hn).1
    have hnhi := (mem_Ico.mp hnrange).2
    obtain ⟨k,hk⟩ := even_of_mod_six_four hmod
    have hm : 2*m=n := by dsimp only [m]; omega
    have hmL : X+6*h+1≤ m := by omega
    have hmU : m<2*X := by omega
    have hs : J ⊆ I.filter (fun x => centred x h n) := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by unfold centred; omega⟩
    have hcard : J.card = 4*h := by
      rw [Nat.card_Ico]
      omega
    exact hcard ▸ card_le_card hs
  have hmiss : ((blockBad X) \ F).card≤12*h+2 := by
    have hs : (blockBad X) \ F ⊆ Ico (2*X) (2*X+12*h+2) := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hn
      have hnlo := (mem_Ico.mp (mem_filter.mp h₁).1).1
      exact mem_Ico.mpr ⟨hnlo,lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))⟩
    exact (card_le_card hs).trans_eq (by rw [Nat.card_Ico]; omega)
  have hs (x : ℕ) (hx : x∈I) :
      ((F.filter (centred x h)).card:ℝ)≤U+(if x∈B then 9*(h:ℝ) else 0) := by
    by_cases hxB : x∈B
    · have hC : (F.filter (centred x h)).card≤9*h := by
        have hsub : F.filter (centred x h) ⊆ Icc (2*x+4*h+1) (2*x+12*h+1) := fun n hn =>
          mem_Icc.mpr (mem_filter.mp hn).2
        apply (card_le_card hsub).trans
        rw [Nat.card_Icc]
        omega
      have hR : ((F.filter (centred x h)).card:ℝ)≤9*(h:ℝ) := by exact_mod_cast hC
      simp only [hxB,ite_true]
      linarith only [hR,hU]
    · have hF' : F.filter (centred x h) ⊆ (blockBad X).filter (centred x h) :=
        filter_subset_filter _ (filter_subset ..)
      simp only [hxB,ite_false,add_zero]
      exact (Nat.cast_le.mpr (card_le_card hF')).trans (hWindow x hx hxB)
  have hPairs :
      (((4*h)*F.card:ℕ):ℝ)≤∑ x∈I,((F.filter (centred x h)).card:ℝ) := by
    have hNat : (4*h)*F.card≤∑ x∈I,(F.filter (centred x h)).card := calc
      _ = ∑ _n∈F,4*h := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ∑ n∈F,(I.filter (fun x => centred x h n)).card := sum_le_sum hl
      _ = _ := by
        have hs₁ (n : ℕ) : (I.filter (fun x => centred x h n)).card =
            ∑ x∈I,if centred x h n then (1:ℕ) else 0 := by
          simp only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
        have hs₂ (x : ℕ) : (F.filter (centred x h)).card =
            ∑ n∈F,if centred x h n then (1:ℕ) else 0 := by
          simp only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
        simp only [hs₁,hs₂]
        exact sum_comm
    exact_mod_cast hNat
  have hSum : (∑ x∈I,((F.filter (centred x h)).card:ℝ)) ≤ (X:ℝ)*U+9*(h:ℝ)*B.card := calc
    _ ≤ ∑ x∈I,(U+(if x∈B then 9*(h:ℝ) else 0)) := sum_le_sum hs
    _ = (X:ℝ)*U+((I.filter (fun x => x∈B)).card:ℝ)*(9*(h:ℝ)) := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      simp only [I,Nat.card_Ico,two_mul,Nat.add_sub_cancel_left]
    _ ≤ (X:ℝ)*U+(B.card:ℝ)*(9*(h:ℝ)) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun x hx => (mem_filter.mp hx).2))) (by positivity)
    _ = _ := by ring
  have hh' : 0<(h:ℝ) := Nat.cast_pos.mpr hh
  have hFcount : (F.card:ℝ)≤(X:ℝ)*U/(4*(h:ℝ))+3*B.card := by
    apply le_of_mul_le_mul_right _ (show 0<4*(h:ℝ) by positivity)
    have he := hPairs.trans hSum
    push_cast at he
    rw [mul_comm (F.card:ℝ),add_mul,div_mul_cancel₀ _ (by positivity : (4*(h:ℝ))≠0)]
    linarith only [he,mul_nonneg hh'.le (Nat.cast_nonneg B.card : (0:ℝ)≤B.card)]
  have hCard := card_sdiff_add_card_eq_card (show F⊆blockBad X from filter_subset ..)
  have hC : ((blockBad X).card:ℝ) = ((blockBad X) \ F).card + (F.card:ℝ) := by exact_mod_cast hCard.symm
  have hB : (((blockBad X) \ F).card:ℝ)≤12*(h:ℝ)+2 := by exact_mod_cast hmiss
  linarith only [hC,hB,hFcount]

end BalancedGoldbach

end
end BalancedCenteredCountSection

section BalancedRootBlockSection

open Finset Filter
open scoped Classical Interval Topology

noncomputable section
namespace BalancedGoldbach

open BalancedShortMajor (majorSet majorSet_measurable onMajor_subset primeExp_compat)

private theorem window_mass_sq {X x H : ℕ} (hX : 3≤X) (hHx : x+H≤3*X) :
    (∑ p∈range (x+H+1),(weightedWindow (x+1) (x+H) p)^2) ≤
      (H:ℝ)*(2*Real.log X)^2 := by
  let A := (range (x+H+1)).filter (fun p => p∈Icc (x+1) (x+H) ∧ p.Prime)
  have hA : A.card≤H := by
    have hs : A ⊆ Icc (x+1) (x+H) := fun p hp => (mem_filter.mp hp).2.1
    exact (card_le_card hs).trans_eq (by rw [Nat.card_Icc]; omega)
  have hLog : Real.log ((3*X:ℕ):ℝ)≤2*Real.log X := by
    have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)]
  have he : (∑ p∈range (x+H+1),(weightedWindow (x+1) (x+H) p)^2)=
      ∑ p∈A,(Real.log p)^2 := by
    simp only [A,sum_filter,weightedWindow]
    apply sum_congr rfl
    intro p _
    split_ifs <;> simp
  rw [he]
  calc
    _ ≤ ∑ _p∈A,(2*Real.log X)^2 := by
      apply sum_le_sum
      intro p hp
      have hP := (mem_Icc.mp (mem_filter.mp hp).2.1).2
      have hPos := (mem_filter.mp hp).2.2.pos
      exact pow_le_pow_left₀ (Real.log_natCast_nonneg _)
        ((Real.log_le_log (Nat.cast_pos.mpr hPos) (Nat.cast_le.mpr (hP.trans hHx))).trans hLog) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
theorem centered_block_power (hGRH : Goldbach.GRH) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1/1000 ∧ ∀ᶠ X : ℕ in atTop,
      ((blockBad X).card:ℝ)≤600*(X:ℝ)^(1-ρ) := by
  obtain ⟨ρ,hρ,hρ',hMinor⟩ := BalancedMinorAssembly.power_minor hGRH
  refine ⟨ρ,hρ,hρ',?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hMinor,BalancedShortMajor.power_major hGRH,eventually_ge_atTop (4:ℕ),
    const_mul_rpow_eventual (17/36) (1/2) 2 (by norm_num),
    const_mul_rpow_eventual (1/40) (1/32) 2 (by norm_num),
    const_mul_rpow_eventual (1/16) (17/36) 4 (by norm_num),
    ((tendsto_rpow_atTop (show (0:ℝ)<17/36 by norm_num)).comp hn).eventually_ge_atTop 8,
    hn.eventually (ThinBoundary.eventual_log_power 2 ρ 1 hρ)]
    with X hMinorX hMajorX hX hSqrtPower hQPower hDisj hH8 hLog
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  let h := Nat.sqrt X / 8
  let H := 8*h
  let Q := ⌊(X:ℝ)^(1/32:ℝ)⌋₊
  let l := (X:ℝ)^ρ
  have hl : 0<l := Real.rpow_pos_of_pos hx _
  have hHS : H≤Nat.sqrt X := by dsimp only [H,h]; omega
  have hHs : H^2≤X := (Nat.pow_le_pow_left hHS 2).trans (by simpa only [sq] using Nat.sqrt_le X)
  have hH8' : Real.sqrt (X:ℝ) < (H:ℝ)+8 := by
    have hs : Nat.sqrt X + 1 ≤ H+8 := by dsimp only [H,h]; omega
    exact (Real.real_sqrt_lt_nat_sqrt_succ (a:=X)).trans_le (by exact_mod_cast hs)
  have hlo : (X:ℝ)^(17/36:ℝ)≤H := by
    rw [←Real.sqrt_eq_rpow] at hSqrtPower
    have h := hSqrtPower.trans_lt hH8'
    change 8≤(X:ℝ)^(17/36:ℝ) at hH8
    linarith only [h,hH8]
  have hHP : 0<(H:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hH : 0<H := Nat.cast_pos.mp hHP
  have hh : 0<h := by dsimp only [H] at hH; omega
  have h2H : 2*H≤X := by
    have hHge : 2≤H := by dsimp only [H]; omega
    exact (Nat.mul_le_mul_right H hHge).trans (by simpa only [sq] using hHs)
  have hQhi : (Q:ℝ)≤(X:ℝ)^(1/32:ℝ) := Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hQlo : (X:ℝ)^(1/40:ℝ)≤Q := by
    have h := hQPower.trans_lt (Nat.lt_floor_add_one ((X:ℝ)^(1/32:ℝ)))
    have h1 : 1≤(X:ℝ)^(1/40:ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith only [h,h1]
  have hQ : 0<Q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx _).trans_le hQlo)
  have hDisj' : 2*(Q:ℝ)*Q<H := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQhi 2
    rw [←Real.rpow_natCast ((X:ℝ)^(1/32:ℝ)) 2,←Real.rpow_mul hx.le,
      show (1/32:ℝ)*(↑(2:ℕ):ℝ)=1/16 by norm_num] at h
    nlinarith only [h,hDisj,hlo,hHP]
  obtain ⟨B₁,hB₁,hminor⟩ := hMinorX H hlo hHs h2H Q hQlo hQhi
  obtain ⟨B₂,hB₂,hmajor⟩ := hMajorX h hlo hHs h2H Q hQlo hQhi
  let B := B₁ ∪ B₂
  let U := 256*(H:ℝ)*(Real.log X)^2/l^2
  have hU : 0≤U := by positivity
  have hWindow (x : ℕ) (hxI : x∈Ico X (2*X)) (hxB : x∉B) :
      (((blockBad X).filter (centred x h)).card:ℝ)≤U := by
    let F := (Ico (2*X) (4*X)).filter (fun n => Nat.mod n 6=4 ∧ centred x h n)
    have hF (n : ℕ) (hn : n∈F) : x+H≤n ∧ ((x+H)-(x+1))^2≤n ∧ n<4*X := by
      obtain ⟨hnI,_,hCtr⟩ := mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hnI
      have hxl := (mem_Ico.mp hxI).1
      have hHL : H≤x := (by omega : H≤X).trans hxl
      have hc := hCtr.1
      have hCap : ((x+H)-(x+1))≤H := by omega
      have hSq := (Nat.pow_le_pow_left hCap 2).trans (hHs.trans (by omega : X≤n))
      exact ⟨by omega,hSq,h₂⟩
    have hMajor (n : ℕ) (hn : n∈F) : (H:ℝ)/8≤
        (arcCoeff (majorSet H Q) (weightedWindow (x+1) (x+H)) (x+H) n).re := by
      obtain ⟨hnI,hnmod,hnCtr⟩ := mem_filter.mp hn
      have hnEven : Even n := even_of_mod_six_four hnmod
      exact hmajor x hxI (fun h => hxB (mem_union_right _ h)) n hnEven
        (mem_Ico.mp hnI).2.le hnCtr.1 hnCtr.2
    have hMinor (t : ℝ) (_ht : t∈Set.Icc (0:ℝ) 1) (hOff : t∉majorSet H Q) :
        ‖exponentSum (x+H) (weightedWindow (x+1) (x+H)) t‖≤(H:ℝ)/l := by
      rw [primeExp_compat]
      exact hminor x hxI (fun h => hxB (mem_union_left _ h)) H le_rfl t (fun he => hOff (onMajor_subset hH hQ hDisj' he))
    have hBound := window_exception_bound F hF (majorSet H Q) (majorSet_measurable H Q)
      (show 0<(H:ℝ)/8 by positivity) (show 0≤(H:ℝ)/l by positivity) hMajor hMinor
    have hSame : F.filter (fun n => ¬isNearPrimeSum n)=(blockBad X).filter (centred x h) := by
      ext n
      simp only [F,blockBad,mem_filter]
      tauto
    rw [hSame] at hBound
    have hX3 : x+H≤3*X := by have := (mem_Ico.mp hxI).2; omega
    refine hBound.trans ?_
    calc
      _ ≤ ((H:ℝ)/l)^2*((H:ℝ)*(2*Real.log X)^2)/((H:ℝ)/8)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (window_mass_sq (by omega) hX3) (sq_nonneg _)) (sq_nonneg _)
      _ = U := by dsimp only [U]; field_simp; ring
  have hCount := centered_exception_count X h hh B hU hWindow
  have hXL : (X:ℝ)/l=(X:ℝ)^(1-ρ) := by
    dsimp only [l]
    conv_lhs => lhs; rw [←Real.rpow_one (X:ℝ)]
    rw [←Real.rpow_sub hx]
  have hExpo : (24/25:ℝ)≤1-ρ := by linarith only [hρ']
  have hB : (B.card:ℝ)≤2*((X:ℝ)/l) := by
    have hn := (Nat.cast_le.mpr (card_union_le B₁ B₂) :
      (↑(B₁ ∪ B₂).card:ℝ)≤((B₁.card+B₂.card:ℕ):ℝ))
    rw [Nat.cast_add] at hn
    refine (hn.trans (add_le_add hB₁ (hB₂.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hExpo).trans_eq hXL.symm)))).trans_eq ?_
    ring
  have hTail : 12*(h:ℝ)+2≤2*((X:ℝ)/l) := by
    have hReal : (H:ℝ)≤(X:ℝ)/l := by
      rw [hXL]
      have hs : (H:ℝ)≤Real.sqrt (X:ℝ) := (Real.le_sqrt hHP.le hx.le).mpr (by exact_mod_cast hHs)
      rw [Real.sqrt_eq_rpow] at hs
      exact hs.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hρ']))
    have h := (show 12*(h:ℝ)+2≤2*(H:ℝ) by exact_mod_cast (show 12*h+2≤2*H by dsimp only [H]; omega))
    exact h.trans (mul_le_mul_of_nonneg_left hReal (by norm_num))
  have hBulk : (X:ℝ)*U/(4*(h:ℝ))≤512*((X:ℝ)/l) := by
    calc
      _ = (512*(X:ℝ)/l)*((Real.log X)^2/l) := by
        dsimp only [U,H]
        push_cast
        field_simp
        ring
      _ ≤ _ := by
        have h : (Real.log X)^2≤l := by simpa only [one_mul] using hLog
        exact (mul_le_of_le_one_right (by positivity) ((div_le_one hl).mpr h)).trans_eq (by ring)
  rw [←hXL]
  linarith only [hCount,hTail,hB,hBulk,div_nonneg hx.le hl.le]

end BalancedGoldbach

end
end BalancedRootBlockSection

section BalancedFrozenProofSection

open Finset Filter
open scoped Classical

noncomputable section

theorem Conjectures.Cuts.Task880472fb0b5daadb04b588fa :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 →
      ↑{x5 ∈ Finset.Icc (4 : ℕ) (x3 / (2 : ℕ)) | Nat.mod x5 (6 : ℕ) = (4 : ℕ) ∧
        ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧
          (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x5 - x6 - x6) ^ (2 : ℕ) ≤ x5}.card ≤
        (1 / 4 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1) := by
  have hGRH : Goldbach.GRH := LFunction_eq_zero_re
  obtain ⟨ρ,hρ,hρsmall,h⟩ := BalancedGoldbach.centered_block_power hGRH
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine BalancedGoldbach.frozen_from_block_count (σ:=1-ρ) (C:=600)
    (by linarith only [hρsmall]) (by linarith only [hρ]) (by norm_num) (N+1) ?_
  intro j hj
  let k := j-1
  let X := (2:ℕ)^k
  have hk : k+1=j := by dsimp only [k]; omega
  have hN' : N≤X := by
    have hnk : N≤k := by dsimp only [k]; omega
    exact hnk.trans (Nat.lt_two_pow_self (n:=k)).le
  have hX₁ : 2*X=2^j := by
    rw [←hk,pow_succ]
    dsimp only [X]
    ring
  have hX₂ : 4*X=2^(j+1) := by
    rw [pow_succ,←hX₁]
    ring
  have hc := hN X hN'
  rw [BalancedGoldbach.blockBad,hX₁,hX₂] at hc
  have hcmp : (X:ℝ)≤((2^j:ℕ):ℝ) :=
    Nat.cast_le.mpr (hX₁ ▸ (by omega : X≤2*X))
  exact hc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hcmp (by linarith only [hρsmall])) (by norm_num))

end
end BalancedFrozenProofSection
