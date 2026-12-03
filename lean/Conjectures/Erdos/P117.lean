import Mathlib

namespace Erdos117

section UpperBound

def NonCommBound (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ S : Finset G, n < S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x * y = y * x

def PairwiseNonComm {G : Type} [Group G] (S : Finset G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x

def DistinctCosets {G : Type} [Group G] (H : Subgroup G) (S : Finset G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y⁻¹ ∉ H

def IsAbelianSubgroup {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x * y = y * x

def AbelianCentralIndexBound (G : Type) [Group G] (a : ℕ) : Prop :=
  ∀ (A : Subgroup G), IsAbelianSubgroup A →
    ∀ T : Finset G, (∀ t ∈ T, t ∈ A) → DistinctCosets (Subgroup.center G) T → T.card ≤ a

lemma card_le_of_pairwiseNonComm {G : Type} [Group G] {n : ℕ}
    (hG : NonCommBound G n) {S : Finset G} (hS : PairwiseNonComm S) :
    S.card ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, hne, hcomm⟩ := hG S h
  exact hS x hx y hy hne hcomm

lemma exists_max_card_finset {α : Type*} {P : Finset α → Prop} {B : ℕ}
    (h0 : P ∅) (hB : ∀ S, P S → S.card ≤ B) :
    ∃ S : Finset α, P S ∧ ∀ T : Finset α, P T → T.card ≤ S.card := by
  classical
  let M : Finset ℕ := (Finset.range (B + 1)).filter (fun k => ∃ S : Finset α, P S ∧ S.card = k)
  have h0M : 0 ∈ M := by
    simp only [M, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos B, ∅, h0, Finset.card_empty⟩
  have hne : M.Nonempty := ⟨0, h0M⟩
  let k := M.max' hne
  have hkM : k ∈ M := Finset.max'_mem M hne
  simp only [M, Finset.mem_filter, Finset.mem_range] at hkM
  obtain ⟨_, S, hPS, hScard⟩ := hkM
  refine ⟨S, hPS, fun T hPT => ?_⟩
  have hTM : T.card ∈ M := by
    simp only [M, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hB T hPT), T, hPT, rfl⟩
  rw [hScard]
  exact Finset.le_max' M T.card hTM

lemma comm_inv_right {G : Type} [Group G] {x y : G} (h : x * y = y * x) :
    x * y⁻¹ = y⁻¹ * x := by
  calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
    _ = y⁻¹ * (x * y) * y⁻¹ := by rw [← h]
    _ = y⁻¹ * x := by group

lemma comm_inv_left {G : Type} [Group G] {x y : G} (h : x * y = y * x) :
    x⁻¹ * y = y * x⁻¹ := by
  calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
    _ = x⁻¹ * (x * y) * x⁻¹ := by rw [← h]
    _ = y * x⁻¹ := by group

lemma closure_isAbelian {G : Type} [Group G] {s : Set G}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) :
    IsAbelianSubgroup (Subgroup.closure s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Subgroup.closure s, x * y = y * x := by
    intro x hx y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz => exact hs x hx z hz
    | one => simp
    | mul a b _ _ iha ihb =>
      calc x * (a * b) = (x * a) * b := by rw [mul_assoc]
        _ = (a * x) * b := by rw [iha]
        _ = a * (x * b) := by rw [mul_assoc]
        _ = a * (b * x) := by rw [ihb]
        _ = (a * b) * x := by rw [← mul_assoc]
    | inv a _ iha => exact comm_inv_right iha
  intro x hx y hy
  induction hx using Subgroup.closure_induction with
  | mem z hz => exact h1 z hz y hy
  | one => simp
  | mul a b _ _ iha ihb =>
    calc (a * b) * y = a * (b * y) := by rw [mul_assoc]
      _ = a * (y * b) := by rw [ihb]
      _ = (a * y) * b := by rw [← mul_assoc]
      _ = (y * a) * b := by rw [iha]
      _ = y * (a * b) := by rw [mul_assoc]
  | inv a _ iha => exact comm_inv_left iha

lemma mul_comm_iff_quot_centralizer {G : Type} [Group G] {A : Subgroup G}
    (hA : IsAbelianSubgroup A) {g r₁ r₂ : G} (hr₁ : r₁ ∈ A) (hr₂ : r₂ ∈ A) :
    (g * r₁) * (g * r₂) = (g * r₂) * (g * r₁) ↔ r₁ * r₂⁻¹ ∈ Subgroup.centralizer {g} := by
  rw [Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  have hcomm : r₁ * r₂⁻¹ = r₂⁻¹ * r₁ := hA r₁ hr₁ r₂⁻¹ (A.inv_mem hr₂)
  constructor
  · intro h
    have h1 : r₁ * (g * r₂) = r₂ * (g * r₁) := by
      have h' : g * (r₁ * (g * r₂)) = g * (r₂ * (g * r₁)) := by
        simpa [mul_assoc] using h
      exact mul_left_cancel h'
    calc g * (r₁ * r₂⁻¹)
        = r₂⁻¹ * (r₂ * (g * r₁)) * r₂⁻¹ := by group
      _ = r₂⁻¹ * (r₁ * (g * r₂)) * r₂⁻¹ := by rw [← h1]
      _ = (r₂⁻¹ * r₁) * g := by group
      _ = (r₁ * r₂⁻¹) * g := by rw [← hcomm]
  · intro h
    have h2 : g * r₁ * r₂⁻¹ = r₂⁻¹ * r₁ * g := by
      calc g * r₁ * r₂⁻¹ = g * (r₁ * r₂⁻¹) := by rw [mul_assoc]
        _ = (r₁ * r₂⁻¹) * g := h
        _ = r₂⁻¹ * r₁ * g := by rw [hcomm]
    have h3 : r₂ * (g * r₁) = r₁ * (g * r₂) := by
      calc r₂ * (g * r₁) = r₂ * (g * r₁ * r₂⁻¹) * r₂ := by group
        _ = r₂ * (r₂⁻¹ * r₁ * g) * r₂ := by rw [h2]
        _ = r₁ * (g * r₂) := by group
    calc (g * r₁) * (g * r₂) = g * (r₁ * (g * r₂)) := by rw [mul_assoc]
      _ = g * (r₂ * (g * r₁)) := by rw [← h3]
      _ = (g * r₂) * (g * r₁) := by rw [← mul_assoc]

lemma distinctCosets_centralizer_card_le {G : Type} [Group G] {n : ℕ}
    (hG : NonCommBound G n) {A : Subgroup G} (hA : IsAbelianSubgroup A) (g : G)
    {R : Finset G} (hRA : ∀ r ∈ R, r ∈ A)
    (hR : DistinctCosets (Subgroup.centralizer {g}) R) :
    R.card ≤ n := by
  classical
  let S : Finset G := R.image (fun r => g * r)
  have hcard : S.card = R.card := Finset.card_image_of_injective R (mul_right_injective g)
  rw [← hcard]
  apply card_le_of_pairwiseNonComm hG
  intro x hx y hy hne hcomm
  rcases Finset.mem_image.mp hx with ⟨r₁, hr₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨r₂, hr₂, rfl⟩
  have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
  have hmem := (mul_comm_iff_quot_centralizer hA (hRA r₁ hr₁) (hRA r₂ hr₂)).mp hcomm
  exact hR r₁ hr₁ r₂ hr₂ hrne hmem

def chainSubgroup {G : Type} [Group G] (A : Subgroup G) {d : ℕ} (gs : Fin d → G) :
    ℕ → Subgroup G
  | 0 => A
  | k + 1 =>
    if h : k < d then
      chainSubgroup A gs k ⊓ Subgroup.centralizer {gs ⟨k, h⟩}
    else
      chainSubgroup A gs k

lemma chainSubgroup_succ_of_lt {G : Type} [Group G] (A : Subgroup G) {d : ℕ} (gs : Fin d → G)
    {k : ℕ} (hk : k < d) :
    chainSubgroup A gs (k + 1) = chainSubgroup A gs k ⊓ Subgroup.centralizer {gs ⟨k, hk⟩} := by
  simp [chainSubgroup, hk]

lemma chainSubgroup_antitone {G : Type} [Group G] (A : Subgroup G) {d : ℕ} (gs : Fin d → G)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    chainSubgroup A gs k₂ ≤ chainSubgroup A gs k₁ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ?_ ih
    dsimp [chainSubgroup]
    split_ifs
    · exact inf_le_left
    · exact le_rfl

lemma chainSubgroup_le_base {G : Type} [Group G] (A : Subgroup G) {d : ℕ} (gs : Fin d → G)
    (k : ℕ) : chainSubgroup A gs k ≤ A :=
  chainSubgroup_antitone A gs (Nat.zero_le k)

lemma chainSubgroup_le_centralizer {G : Type} [Group G] (A : Subgroup G) {d : ℕ} (gs : Fin d → G)
    {i : Fin d} {k : ℕ} (hk : i.1 + 1 ≤ k) :
    chainSubgroup A gs k ≤ Subgroup.centralizer {gs i} := by
  calc chainSubgroup A gs k ≤ chainSubgroup A gs (i.1 + 1) := chainSubgroup_antitone A gs hk
    _ = chainSubgroup A gs i.1 ⊓ Subgroup.centralizer {gs i} := chainSubgroup_succ_of_lt A gs i.2
    _ ≤ Subgroup.centralizer {gs i} := inf_le_right

lemma exists_correction {G : Type} [Group G] {A : Subgroup G} {d : ℕ}
    (gs bs : Fin d → G)
    (hb_mem : ∀ j : Fin d, bs j ∈ chainSubgroup A gs j.1)
    (hb_ncomm : ∀ j : Fin d, gs j * bs j ≠ bs j * gs j)
    (i : Fin d) (u : G) :
    ∀ m : ℕ, i.1 + 1 ≤ m → m ≤ d →
      ∃ c ∈ chainSubgroup A gs (i.1 + 1),
        ∀ j : Fin d, i.1 < j.1 → j.1 < m → (u * c) * gs j ≠ gs j * (u * c) := by
  intro m hm1 hm2
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hbase : i.1 + 1 = m + 1
    · refine ⟨1, (chainSubgroup A gs (i.1 + 1)).one_mem, ?_⟩
      intro j hj1 hj2
      omega
    · have hm1' : i.1 + 1 ≤ m := by omega
      have hmd : m < d := by omega
      obtain ⟨c, hc_mem, hc_ncomm⟩ := ih hm1' (le_of_lt hmd)
      let j0 : Fin d := ⟨m, hmd⟩
      by_cases hcomm0 : (u * c) * gs j0 = gs j0 * (u * c)
      · refine ⟨c * bs j0, ?_, ?_⟩
        · exact (chainSubgroup A gs (i.1 + 1)).mul_mem hc_mem
            (chainSubgroup_antitone A gs hm1' (hb_mem j0))
        · intro j hj1 hj2
          by_cases hjm : j.1 = m
          · have hjeq : j = j0 := Fin.ext hjm
            rw [hjeq]
            intro hbad
            have h1 : (u * c) * (bs j0 * gs j0) = (u * c) * (gs j0 * bs j0) := by
              calc (u * c) * (bs j0 * gs j0)
                  = (u * (c * bs j0)) * gs j0 := by group
                _ = gs j0 * (u * (c * bs j0)) := hbad
                _ = (gs j0 * (u * c)) * bs j0 := by group
                _ = ((u * c) * gs j0) * bs j0 := by rw [← hcomm0]
                _ = (u * c) * (gs j0 * bs j0) := by group
            exact hb_ncomm j0 (mul_left_cancel h1).symm
          · have hjlt : j.1 < m := by omega
            have hbj_comm : gs j * bs j0 = bs j0 * gs j := by
              have hmem : bs j0 ∈ Subgroup.centralizer {gs j} :=
                chainSubgroup_le_centralizer A gs (by omega : j.1 + 1 ≤ m) (hb_mem j0)
              rw [Subgroup.mem_centralizer_iff] at hmem
              exact hmem (gs j) (Set.mem_singleton (gs j))
            intro hbad
            have h1 : ((u * c) * gs j) * bs j0 = (gs j * (u * c)) * bs j0 := by
              calc ((u * c) * gs j) * bs j0
                  = (u * c) * (gs j * bs j0) := by group
                _ = (u * c) * (bs j0 * gs j) := by rw [hbj_comm]
                _ = (u * (c * bs j0)) * gs j := by group
                _ = gs j * (u * (c * bs j0)) := hbad
                _ = (gs j * (u * c)) * bs j0 := by group
            exact hc_ncomm j hj1 hjlt (mul_right_cancel h1)
      · refine ⟨c, hc_mem, ?_⟩
        intro j hj1 hj2
        by_cases hjm : j.1 = m
        · have hjeq : j = j0 := Fin.ext hjm
          rw [hjeq]
          exact hcomm0
        · exact hc_ncomm j hj1 (by omega)

lemma super_chain_sum_le {G : Type} [Group G] {n : ℕ}
    (hG : NonCommBound G n) {A : Subgroup G} (hA : IsAbelianSubgroup A)
    {d : ℕ} (gs bs : Fin d → G)
    (hb_mem : ∀ j : Fin d, bs j ∈ chainSubgroup A gs j.1)
    (hb_ncomm : ∀ j : Fin d, gs j * bs j ≠ bs j * gs j)
    (Rs : Fin d → Finset G)
    (hRA : ∀ i : Fin d, ∀ r ∈ Rs i, r ∈ chainSubgroup A gs i.1)
    (hRdist : ∀ i : Fin d, DistinctCosets (chainSubgroup A gs (i.1 + 1)) (Rs i)) :
    ∑ i : Fin d, (Rs i).card ≤ n := by
  classical
  have hcorr : ∀ (i : Fin d) (r : G),
      ∃ c ∈ chainSubgroup A gs (i.1 + 1),
        ∀ j : Fin d, i.1 < j.1 → ((gs i * r) * c) * gs j ≠ gs j * ((gs i * r) * c) := by
    intro i r
    obtain ⟨c, hc1, hc2⟩ := exists_correction gs bs hb_mem hb_ncomm i (gs i * r) d i.2 le_rfl
    exact ⟨c, hc1, fun j hj => hc2 j hj j.2⟩
  let c : Fin d → G → G := fun i r => Classical.choose (hcorr i r)
  have hc_mem : ∀ i r, c i r ∈ chainSubgroup A gs (i.1 + 1) :=
    fun i r => (Classical.choose_spec (hcorr i r)).1
  have hc_ncomm : ∀ i r (j : Fin d), i.1 < j.1 →
      ((gs i * r) * c i r) * gs j ≠ gs j * ((gs i * r) * c i r) :=
    fun i r => (Classical.choose_spec (hcorr i r)).2
  let x : (Σ _ : Fin d, G) → G := fun p => (gs p.1 * p.2) * c p.1 p.2
  let dom : Finset (Σ _ : Fin d, G) := Finset.univ.sigma Rs
  have hpair_lt : ∀ {p₁ p₂ : Σ _ : Fin d, G}, p₁ ∈ dom → p₂ ∈ dom → p₁.1.1 < p₂.1.1 →
      x p₁ * x p₂ ≠ x p₂ * x p₁ := by
    intro p₁ p₂ hp₁ hp₂ hlt hcomm
    rcases p₁ with ⟨i₁, r₁⟩
    rcases p₂ with ⟨i₂, r₂⟩
    dsimp only at hlt
    simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and] at hp₁ hp₂
    simp only [x] at hcomm
    let w := r₂ * c i₂ r₂
    have hw_mem : w ∈ chainSubgroup A gs (i₁.1 + 1) := by
      have hr₂_mem : r₂ ∈ chainSubgroup A gs (i₁.1 + 1) :=
        chainSubgroup_antitone A gs (by omega : i₁.1 + 1 ≤ i₂.1) (hRA i₂ r₂ hp₂)
      have hc₂_mem : c i₂ r₂ ∈ chainSubgroup A gs (i₁.1 + 1) :=
        chainSubgroup_antitone A gs (by omega : i₁.1 + 1 ≤ i₂.1 + 1) (hc_mem i₂ r₂)
      exact (chainSubgroup A gs (i₁.1 + 1)).mul_mem hr₂_mem hc₂_mem
    have hw_g₁ : gs i₁ * w = w * gs i₁ := by
      have hmem : w ∈ Subgroup.centralizer {gs i₁} :=
        chainSubgroup_le_centralizer A gs le_rfl hw_mem
      rw [Subgroup.mem_centralizer_iff] at hmem
      exact hmem (gs i₁) (Set.mem_singleton (gs i₁))
    have hrc₁_A : r₁ * c i₁ r₁ ∈ A := by
      have hr₁_A : r₁ ∈ A := chainSubgroup_le_base A gs i₁.1 (hRA i₁ r₁ hp₁)
      have hc₁_A : c i₁ r₁ ∈ A := chainSubgroup_le_base A gs (i₁.1 + 1) (hc_mem i₁ r₁)
      exact A.mul_mem hr₁_A hc₁_A
    have hw_A : w ∈ A := chainSubgroup_le_base A gs (i₁.1 + 1) hw_mem
    have hw_rc₁ : (r₁ * c i₁ r₁) * w = w * (r₁ * c i₁ r₁) := hA _ hrc₁_A _ hw_A
    have hx₁_w : ((gs i₁ * r₁) * c i₁ r₁) * w = w * ((gs i₁ * r₁) * c i₁ r₁) := by
      calc ((gs i₁ * r₁) * c i₁ r₁) * w
          = gs i₁ * ((r₁ * c i₁ r₁) * w) := by group
        _ = gs i₁ * (w * (r₁ * c i₁ r₁)) := by rw [hw_rc₁]
        _ = (gs i₁ * w) * (r₁ * c i₁ r₁) := by group
        _ = (w * gs i₁) * (r₁ * c i₁ r₁) := by rw [hw_g₁]
        _ = w * ((gs i₁ * r₁) * c i₁ r₁) := by group
    have hcancel : (((gs i₁ * r₁) * c i₁ r₁) * gs i₂) * w =
        (gs i₂ * ((gs i₁ * r₁) * c i₁ r₁)) * w := by
      calc (((gs i₁ * r₁) * c i₁ r₁) * gs i₂) * w
          = ((gs i₁ * r₁) * c i₁ r₁) * ((gs i₂ * r₂) * c i₂ r₂) := by
            dsimp only [w]; group
        _ = ((gs i₂ * r₂) * c i₂ r₂) * ((gs i₁ * r₁) * c i₁ r₁) := hcomm
        _ = gs i₂ * (w * ((gs i₁ * r₁) * c i₁ r₁)) := by dsimp only [w]; group
        _ = gs i₂ * (((gs i₁ * r₁) * c i₁ r₁) * w) := by rw [← hx₁_w]
        _ = (gs i₂ * ((gs i₁ * r₁) * c i₁ r₁)) * w := by group
    exact hc_ncomm i₁ r₁ i₂ hlt (mul_right_cancel hcancel)
  have hpair : ∀ p₁ ∈ dom, ∀ p₂ ∈ dom, p₁ ≠ p₂ → x p₁ * x p₂ ≠ x p₂ * x p₁ := by
    intro p₁ hp₁ p₂ hp₂ hne
    by_cases hlt : p₁.1.1 < p₂.1.1
    · exact hpair_lt hp₁ hp₂ hlt
    · by_cases hgt : p₂.1.1 < p₁.1.1
      · exact Ne.symm (hpair_lt hp₂ hp₁ hgt)
      · rcases p₁ with ⟨i₁, r₁⟩
        rcases p₂ with ⟨i₂, r₂⟩
        dsimp only at hlt hgt
        have hieq : i₁ = i₂ := Fin.ext (by omega)
        subst hieq
        have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
        simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and] at hp₁ hp₂
        intro hcomm
        simp only [x] at hcomm
        let a₁ := r₁ * c i₁ r₁
        let a₂ := r₂ * c i₁ r₂
        have ha₁_sub : a₁ ∈ chainSubgroup A gs i₁.1 :=
          (chainSubgroup A gs i₁.1).mul_mem (hRA i₁ r₁ hp₁)
            (chainSubgroup_antitone A gs (Nat.le_succ i₁.1) (hc_mem i₁ r₁))
        have ha₂_sub : a₂ ∈ chainSubgroup A gs i₁.1 :=
          (chainSubgroup A gs i₁.1).mul_mem (hRA i₁ r₂ hp₂)
            (chainSubgroup_antitone A gs (Nat.le_succ i₁.1) (hc_mem i₁ r₂))
        have ha₁_A : a₁ ∈ A := chainSubgroup_le_base A gs i₁.1 ha₁_sub
        have ha₂_A : a₂ ∈ A := chainSubgroup_le_base A gs i₁.1 ha₂_sub
        have hcomm' : (gs i₁ * a₁) * (gs i₁ * a₂) = (gs i₁ * a₂) * (gs i₁ * a₁) := by
          simpa only [a₁, a₂, mul_assoc] using hcomm
        have hcent : a₁ * a₂⁻¹ ∈ Subgroup.centralizer {gs i₁} :=
          (mul_comm_iff_quot_centralizer hA ha₁_A ha₂_A).mp hcomm'
        have haq : a₁ * a₂⁻¹ ∈ chainSubgroup A gs (i₁.1 + 1) := by
          rw [chainSubgroup_succ_of_lt A gs i₁.2]
          exact ⟨(chainSubgroup A gs i₁.1).mul_mem ha₁_sub
            ((chainSubgroup A gs i₁.1).inv_mem ha₂_sub), hcent⟩
        have hrq_eq : r₁ * r₂⁻¹ = (a₁ * a₂⁻¹) * (c i₁ r₂ * (c i₁ r₁)⁻¹) := by
          have hr₁_A : r₁ ∈ A := chainSubgroup_le_base A gs i₁.1 (hRA i₁ r₁ hp₁)
          have hr₂_A : r₂ ∈ A := chainSubgroup_le_base A gs i₁.1 (hRA i₁ r₂ hp₂)
          have hc₁_A : c i₁ r₁ ∈ A := chainSubgroup_le_base A gs (i₁.1 + 1) (hc_mem i₁ r₁)
          have hc₂_A : c i₁ r₂ ∈ A := chainSubgroup_le_base A gs (i₁.1 + 1) (hc_mem i₁ r₂)
          have h1 : r₂⁻¹ * c i₁ r₁ = c i₁ r₁ * r₂⁻¹ :=
            hA _ (A.inv_mem hr₂_A) _ hc₁_A
          have h2 : (c i₁ r₂)⁻¹ * c i₁ r₂ = 1 := inv_mul_cancel _
          have h3 : r₂⁻¹ * (c i₁ r₂)⁻¹ = (c i₁ r₂)⁻¹ * r₂⁻¹ :=
            hA _ (A.inv_mem hr₂_A) _ (A.inv_mem hc₂_A)
          have h4 : c i₁ r₁ * (c i₁ r₁)⁻¹ = 1 := mul_inv_cancel _
          have h5 : (c i₁ r₂)⁻¹ * (c i₁ r₂ * (c i₁ r₁)⁻¹) = (c i₁ r₁)⁻¹ := by group
          have h6 : r₂⁻¹ * (c i₁ r₁)⁻¹ = (c i₁ r₁)⁻¹ * r₂⁻¹ :=
            hA _ (A.inv_mem hr₂_A) _ (A.inv_mem hc₁_A)
          have h7 : c i₁ r₁ * r₂⁻¹ * (c i₁ r₁)⁻¹ = r₂⁻¹ := by
            calc c i₁ r₁ * r₂⁻¹ * (c i₁ r₁)⁻¹ = r₂⁻¹ * c i₁ r₁ * (c i₁ r₁)⁻¹ := by rw [← h1]
              _ = r₂⁻¹ := by group
          symm
          calc (a₁ * a₂⁻¹) * (c i₁ r₂ * (c i₁ r₁)⁻¹)
              = (r₁ * c i₁ r₁ * ((c i₁ r₂)⁻¹ * r₂⁻¹)) * (c i₁ r₂ * (c i₁ r₁)⁻¹) := by
                simp only [a₁, a₂, mul_inv_rev]
            _ = (r₁ * c i₁ r₁ * (r₂⁻¹ * (c i₁ r₂)⁻¹)) * (c i₁ r₂ * (c i₁ r₁)⁻¹) := by rw [← h3]
            _ = r₁ * (c i₁ r₁ * r₂⁻¹ * ((c i₁ r₂)⁻¹ * (c i₁ r₂ * (c i₁ r₁)⁻¹))) := by group
            _ = r₁ * (c i₁ r₁ * r₂⁻¹ * (c i₁ r₁)⁻¹) := by rw [h5]
            _ = r₁ * r₂⁻¹ := by rw [h7]
        have hrq : r₁ * r₂⁻¹ ∈ chainSubgroup A gs (i₁.1 + 1) := by
          rw [hrq_eq]
          exact (chainSubgroup A gs (i₁.1 + 1)).mul_mem haq
            ((chainSubgroup A gs (i₁.1 + 1)).mul_mem (hc_mem i₁ r₂)
              ((chainSubgroup A gs (i₁.1 + 1)).inv_mem (hc_mem i₁ r₁)))
        exact hRdist i₁ r₁ hp₁ r₂ hp₂ hrne hrq
  have hinj : Set.InjOn x (dom : Set (Σ _ : Fin d, G)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hnc := hpair p₁ hp₁ p₂ hp₂ hne
    rw [heq] at hnc
    exact hnc rfl
  let S : Finset G := dom.image x
  have hScard : S.card = ∑ i : Fin d, (Rs i).card := by
    rw [Finset.card_image_of_injOn hinj]
    simp [dom, Finset.card_sigma]
  rw [← hScard]
  apply card_le_of_pairwiseNonComm hG
  intro u hu v hv hne
  rcases Finset.mem_image.mp hu with ⟨p₁, hp₁, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨p₂, hp₂, rfl⟩
  have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
  exact hpair p₁ hp₁ p₂ hp₂ hpne

def ValidChain {G : Type} [Group G] (A : Subgroup G) (d : ℕ) : Prop :=
  ∃ (gs bs : Fin d → G),
    (∀ j : Fin d, bs j ∈ chainSubgroup A gs j.1) ∧
    (∀ j : Fin d, gs j * bs j ≠ bs j * gs j)

lemma validChain_length_le {G : Type} [Group G] {n : ℕ}
    (hG : NonCommBound G n) {A : Subgroup G} (hA : IsAbelianSubgroup A)
    {d : ℕ} (hV : ValidChain A d) : d ≤ n := by
  classical
  obtain ⟨gs, bs, hb_mem, hb_ncomm⟩ := hV
  let Rs : Fin d → Finset G := fun i => {1, bs i}
  have hRA : ∀ i : Fin d, ∀ r ∈ Rs i, r ∈ chainSubgroup A gs i.1 := by
    intro i r hr
    simp only [Rs, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (chainSubgroup A gs i.1).one_mem
    · exact hb_mem i
  have hRdist : ∀ i : Fin d, DistinctCosets (chainSubgroup A gs (i.1 + 1)) (Rs i) := by
    intro i r₁ hr₁ r₂ hr₂ hne hmem
    have hcent : r₁ * r₂⁻¹ ∈ Subgroup.centralizer {gs i} :=
      chainSubgroup_le_centralizer A gs le_rfl hmem
    rw [Subgroup.mem_centralizer_iff] at hcent
    have hcomm := hcent (gs i) (Set.mem_singleton (gs i))
    simp only [Rs, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact hne rfl
    · simp only [one_mul] at hcomm
      have hcomm' : gs i * bs i = bs i * gs i := by
        have := comm_inv_right hcomm
        simpa using this
      exact hb_ncomm i hcomm'
    · simp only [inv_one, mul_one] at hcomm
      exact hb_ncomm i hcomm
    · exact hne rfl
  have hsum := super_chain_sum_le hG hA gs bs hb_mem hb_ncomm Rs hRA hRdist
  have hcard : ∀ i : Fin d, (Rs i).card = 2 := by
    intro i
    have hne : (1 : G) ≠ bs i := by
      intro heq
      have := hb_ncomm i
      rw [← heq] at this
      simp at this
    exact Finset.card_pair hne
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

lemma chainSubgroup_snoc_eq {G : Type} [Group G] (A : Subgroup G) {d : ℕ}
    (gs : Fin d → G) (g : G) :
    ∀ k : ℕ, k ≤ d → chainSubgroup A (Fin.snoc gs g) k = chainSubgroup A gs k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkd : k < d := by omega
    have hkd1 : k < d + 1 := by omega
    rw [chainSubgroup_succ_of_lt A (Fin.snoc gs g) hkd1,
      chainSubgroup_succ_of_lt A gs hkd, ih (le_of_lt hkd)]
    have hcast : (⟨k, hkd1⟩ : Fin (d + 1)) = Fin.castSucc ⟨k, hkd⟩ := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]

lemma tower_card_bound {G : Type} [Group G] {A : Subgroup G} {d : ℕ}
    (gs : Fin d → G) (Rs : Fin d → Finset G)
    (hcover : ∀ i : Fin d, ∀ a ∈ chainSubgroup A gs i.1,
      ∃ r ∈ Rs i, a * r⁻¹ ∈ chainSubgroup A gs (i.1 + 1)) :
    ∀ m : ℕ, m ≤ d →
      ∀ T : Finset G,
        (∀ t ∈ T, t ∈ chainSubgroup A gs (d - m)) →
        DistinctCosets (chainSubgroup A gs d) T →
        T.card ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin d => d - m ≤ i.1), (Rs i).card := by
  classical
  intro m hm
  induction m with
  | zero =>
    intro T hT hTdist
    simp only [Nat.sub_zero] at hT ⊢
    have hfilt : (Finset.univ.filter (fun i : Fin d => d ≤ i.1)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_le.mpr i.2
    rw [hfilt, Finset.prod_empty]
    by_contra hgt
    push Not at hgt
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hgt
    exact hTdist t₁ ht₁ t₂ ht₂ hne
      ((chainSubgroup A gs d).mul_mem (hT t₁ ht₁) ((chainSubgroup A gs d).inv_mem (hT t₂ ht₂)))
  | succ m ih =>
    intro T hT hTdist
    have hklt : d - (m + 1) < d := by omega
    have hsucc : d - (m + 1) + 1 = d - m := by omega
    let i0 : Fin d := ⟨d - (m + 1), hklt⟩
    have hex : ∀ t : G, ∃ r : G, t ∈ T → r ∈ Rs i0 ∧ t * r⁻¹ ∈ chainSubgroup A gs (d - m) := by
      intro t
      by_cases ht : t ∈ T
      · obtain ⟨r, hr, hmem⟩ := hcover i0 t (hT t ht)
        rw [hsucc] at hmem
        exact ⟨r, fun _ => ⟨hr, hmem⟩⟩
      · exact ⟨1, fun h => False.elim (ht h)⟩
    let φ : G → G := fun t => Classical.choose (hex t)
    have hφ_mem : ∀ t ∈ T, φ t ∈ Rs i0 := fun t ht => (Classical.choose_spec (hex t) ht).1
    have hφ_sub : ∀ t ∈ T, t * (φ t)⁻¹ ∈ chainSubgroup A gs (d - m) :=
      fun t ht => (Classical.choose_spec (hex t) ht).2
    have hcard_eq : T.card = ∑ r ∈ Rs i0, (T.filter (fun t => φ t = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ht => ⟨φ t, hφ_mem t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter] at ht₁ ht₂
        exact hne (ht₁.2.symm.trans ht₂.2)
    have hfiber : ∀ r ∈ Rs i0,
        (T.filter (fun t => φ t = r)).card ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin d => d - m ≤ i.1), (Rs i).card := by
      intro r _
      let F := T.filter (fun t => φ t = r)
      let F' := F.image (fun t => t * r⁻¹)
      have hFcard : F'.card = F.card :=
        Finset.card_image_of_injective F (mul_left_injective r⁻¹)
      rw [← hFcard]
      apply ih (by omega) F'
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
        simp only [F, Finset.mem_filter] at ht
        rw [← ht.2]
        exact hφ_sub t ht.1
      · intro u₁ hu₁ u₂ hu₂ hne
        rcases Finset.mem_image.mp hu₁ with ⟨t₁, ht₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨t₂, ht₂, rfl⟩
        simp only [F, Finset.mem_filter] at ht₁ ht₂
        have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
        have hquot : (t₁ * r⁻¹) * (t₂ * r⁻¹)⁻¹ = t₁ * t₂⁻¹ := by group
        rw [hquot]
        exact hTdist t₁ ht₁.1 t₂ ht₂.1 htne
    have hsplit : Finset.univ.filter (fun i : Fin d => d - (m + 1) ≤ i.1) =
        insert i0 (Finset.univ.filter (fun i : Fin d => d - m ≤ i.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i0, Fin.ext_iff]
      omega
    have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin d => d - m ≤ i.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i0]
      omega
    rw [hcard_eq, hsplit, Finset.prod_insert hi0_not]
    calc ∑ r ∈ Rs i0, (T.filter (fun t => φ t = r)).card
        ≤ ∑ _r ∈ Rs i0, ∏ i ∈ Finset.univ.filter (fun i : Fin d => d - m ≤ i.1), (Rs i).card :=
          Finset.sum_le_sum hfiber
      _ = (Rs i0).card * ∏ i ∈ Finset.univ.filter (fun i : Fin d => d - m ≤ i.1), (Rs i).card := by
          rw [Finset.sum_const, smul_eq_mul]

lemma abelianCentralIndexBound_two_pow {G : Type} [Group G] {n : ℕ}
    (hG : NonCommBound G n) : AbelianCentralIndexBound G (2 ^ n) := by
  classical
  intro A hA T hTA hTdist
  let M : Finset ℕ := (Finset.range (n + 1)).filter (ValidChain A)
  have h0M : 0 ∈ M := by
    simp only [M, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos n, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  have hMne : M.Nonempty := ⟨0, h0M⟩
  let d := M.max' hMne
  have hdM : d ∈ M := Finset.max'_mem M hMne
  simp only [M, Finset.mem_filter, Finset.mem_range] at hdM
  obtain ⟨_, gs, bs, hb_mem, hb_ncomm⟩ := hdM
  have hAd_center : chainSubgroup A gs d ≤ Subgroup.center G := by
    intro a ha
    rw [Subgroup.mem_center_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨g, hga⟩ := hnot
    have hV1 : ValidChain A (d + 1) := by
      refine ⟨Fin.snoc gs g, Fin.snoc bs a, ?_, ?_⟩
      · intro j
        by_cases hjd : j.1 < d
        · rw [chainSubgroup_snoc_eq A gs g j.1 (le_of_lt hjd)]
          have hjeq : j = Fin.castSucc ⟨j.1, hjd⟩ := Fin.ext rfl
          rw [hjeq, Fin.snoc_castSucc]
          exact hb_mem ⟨j.1, hjd⟩
        · have hjeq : j = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hjeq, Fin.snoc_last, Fin.val_last, chainSubgroup_snoc_eq A gs g d le_rfl]
          exact ha
      · intro j
        by_cases hjd : j.1 < d
        · have hjeq : j = Fin.castSucc ⟨j.1, hjd⟩ := Fin.ext rfl
          rw [hjeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hb_ncomm ⟨j.1, hjd⟩
        · have hjeq : j = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hjeq, Fin.snoc_last, Fin.snoc_last]
          exact hga
    have hd1_le : d + 1 ≤ n := validChain_length_le hG hA hV1
    have hd1M : d + 1 ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hd1_le, hV1⟩
    have := Finset.le_max' M (d + 1) hd1M
    omega
  have hmaxR : ∀ i : Fin d, ∃ R : Finset G,
      ((∀ r ∈ R, r ∈ chainSubgroup A gs i.1) ∧
        DistinctCosets (chainSubgroup A gs (i.1 + 1)) R) ∧
      ∀ R' : Finset G,
        ((∀ r ∈ R', r ∈ chainSubgroup A gs i.1) ∧
          DistinctCosets (chainSubgroup A gs (i.1 + 1)) R') → R'.card ≤ R.card := by
    intro i
    apply exists_max_card_finset (B := n)
    · exact ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    · intro R ⟨hRsub, hRdist⟩
      apply distinctCosets_centralizer_card_le hG hA (gs i)
      · exact fun r hr => chainSubgroup_le_base A gs i.1 (hRsub r hr)
      · intro r₁ hr₁ r₂ hr₂ hne hcent
        have hmem : r₁ * r₂⁻¹ ∈ chainSubgroup A gs (i.1 + 1) := by
          rw [chainSubgroup_succ_of_lt A gs i.2]
          exact ⟨(chainSubgroup A gs i.1).mul_mem (hRsub r₁ hr₁)
            ((chainSubgroup A gs i.1).inv_mem (hRsub r₂ hr₂)), hcent⟩
        exact hRdist r₁ hr₁ r₂ hr₂ hne hmem
  let Rs : Fin d → Finset G := fun i => Classical.choose (hmaxR i)
  have hRA : ∀ i : Fin d, ∀ r ∈ Rs i, r ∈ chainSubgroup A gs i.1 :=
    fun i => (Classical.choose_spec (hmaxR i)).1.1
  have hRdist : ∀ i : Fin d, DistinctCosets (chainSubgroup A gs (i.1 + 1)) (Rs i) :=
    fun i => (Classical.choose_spec (hmaxR i)).1.2
  have hRmax : ∀ i : Fin d, ∀ R' : Finset G,
      ((∀ r ∈ R', r ∈ chainSubgroup A gs i.1) ∧
        DistinctCosets (chainSubgroup A gs (i.1 + 1)) R') → R'.card ≤ (Rs i).card :=
    fun i => (Classical.choose_spec (hmaxR i)).2
  have hcover : ∀ i : Fin d, ∀ a ∈ chainSubgroup A gs i.1,
      ∃ r ∈ Rs i, a * r⁻¹ ∈ chainSubgroup A gs (i.1 + 1) := by
    intro i a ha
    by_contra hnot
    push Not at hnot
    have ha_not : a ∉ Rs i := by
      intro hmem
      have := hnot a hmem
      simp only [mul_inv_cancel] at this
      exact this (chainSubgroup A gs (i.1 + 1)).one_mem
    have hsub' : ∀ r ∈ insert a (Rs i), r ∈ chainSubgroup A gs i.1 := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact ha
      · exact hRA i r hr'
    have hdist' : DistinctCosets (chainSubgroup A gs (i.1 + 1)) (insert a (Rs i)) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rcases Finset.mem_insert.mp hr₁ with rfl | hr₁' <;>
        rcases Finset.mem_insert.mp hr₂ with rfl | hr₂'
      · exact False.elim (hne rfl)
      · exact hnot r₂ hr₂'
      · intro hmem
        have hinv := (chainSubgroup A gs (i.1 + 1)).inv_mem hmem
        simp only [mul_inv_rev, inv_inv] at hinv
        exact hnot r₁ hr₁' hinv
      · exact hRdist i r₁ hr₁' r₂ hr₂' hne
    have hle := hRmax i (insert a (Rs i)) ⟨hsub', hdist'⟩
    rw [Finset.card_insert_of_notMem ha_not] at hle
    omega
  have hTdist' : DistinctCosets (chainSubgroup A gs d) T :=
    fun t₁ ht₁ t₂ ht₂ hne hmem => hTdist t₁ ht₁ t₂ ht₂ hne (hAd_center hmem)
  have hT_le := tower_card_bound gs Rs hcover d le_rfl T (by simpa [chainSubgroup] using hTA) hTdist'
  have hfilt : Finset.univ.filter (fun i : Fin d => d - d ≤ i.1) = Finset.univ := by
    ext i
    simp
  rw [hfilt] at hT_le
  have hsum : ∑ i : Fin d, (Rs i).card ≤ n :=
    super_chain_sum_le hG hA gs bs hb_mem hb_ncomm Rs hRA hRdist
  calc T.card ≤ ∏ i : Fin d, (Rs i).card := hT_le
    _ ≤ ∏ i : Fin d, 2 ^ (Rs i).card :=
        Finset.prod_le_prod (fun i _ => Nat.lt_two_pow_self.le)
    _ = 2 ^ (∑ i : Fin d, (Rs i).card) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hsum

lemma nat_log_div_add_one_le {a d : ℕ} (hd : 2 ≤ d) (hda : d ≤ a) :
    Nat.log 2 (a / d) + 1 ≤ Nat.log 2 a := by
  have ha_pos : 0 < a / d := Nat.div_pos hda (by omega)
  have hpow : 2 ^ Nat.log 2 (a / d) ≤ a / d := Nat.pow_log_le_self 2 (Nat.ne_of_gt ha_pos)
  have hpow1 : 2 ^ (Nat.log 2 (a / d) + 1) ≤ a := by
    calc 2 ^ (Nat.log 2 (a / d) + 1)
        = 2 ^ Nat.log 2 (a / d) * 2 := by rw [pow_succ]
      _ ≤ (a / d) * d := Nat.mul_le_mul hpow hd
      _ ≤ a := Nat.div_mul_le_self a d
  exact Nat.le_log_of_pow_le (by norm_num) hpow1

lemma main_counting_bound :
    ∀ s : ℕ, ∀ (a r : ℕ), a + r ≤ s → 1 ≤ a →
      ∀ (G : Type) [Group G],
        AbelianCentralIndexBound G a →
        ∀ S : Finset G,
          DistinctCosets (Subgroup.center G) S →
          (∀ T ⊆ S, r < T.card → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x * y = y * x) →
          S.card ≤ a * Nat.choose (Nat.log 2 a + r) r := by
  intro s
  induction s with
  | zero =>
    intro a r har ha
    omega
  | succ s ih =>
    intro a r har ha G _ hAb S hSdist hSnc
    classical
    by_cases hr0 : r = 0
    · subst hr0
      have hSempty : S = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hsub : ({x} : Finset G) ⊆ S := Finset.singleton_subset_iff.mpr hx
        obtain ⟨u, hu, v, hv, huv, _⟩ := hSnc {x} hsub (by simp)
        simp only [Finset.mem_singleton] at hu hv
        exact huv (hu.trans hv.symm)
      rw [hSempty, Finset.card_empty]
      exact Nat.zero_le _
    by_cases hr1 : r = 1
    · subst hr1
      have hcommS : ∀ x ∈ (S : Set G), ∀ y ∈ (S : Set G), x * y = y * x := by
        intro x hx y hy
        by_cases hxy : x = y
        · rw [hxy]
        · have hsub : ({x, y} : Finset G) ⊆ S := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard : 1 < ({x, y} : Finset G).card := by
            rw [Finset.card_pair hxy]
            omega
          obtain ⟨u, hu, v, hv, huv, huc⟩ := hSnc {x, y} hsub hcard
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact False.elim (huv rfl)
          · exact huc
          · exact huc.symm
          · exact False.elim (huv rfl)
      let A : Subgroup G := Subgroup.closure (S : Set G)
      have hA_ab : IsAbelianSubgroup A := closure_isAbelian hcommS
      have hSA : ∀ t ∈ S, t ∈ A := fun t ht => Subgroup.subset_closure ht
      have hle : S.card ≤ a := hAb A hA_ab S hSA hSdist
      have hch : 1 ≤ Nat.choose (Nat.log 2 a + 1) 1 := by
        rw [Nat.choose_one_right]
        omega
      calc S.card ≤ a := hle
        _ = a * 1 := (mul_one a).symm
        _ ≤ a * Nat.choose (Nat.log 2 a + 1) 1 := Nat.mul_le_mul_left a hch
    by_cases ha1 : a = 1
    · subst ha1
      have hall : ∀ x : G, x ∈ Subgroup.center G := by
        intro x
        by_contra hx
        let A : Subgroup G := Subgroup.zpowers x
        have hA_ab : IsAbelianSubgroup A := by
          intro u hu v hv
          rcases Subgroup.mem_zpowers_iff.mp hu with ⟨i, rfl⟩
          rcases Subgroup.mem_zpowers_iff.mp hv with ⟨j, rfl⟩
          rw [← zpow_add, add_comm, zpow_add]
        have hx1 : (1 : G) ≠ x := by
          intro h
          rw [← h] at hx
          exact hx (Subgroup.center G).one_mem
        have hTdist : DistinctCosets (Subgroup.center G) ({1, x} : Finset G) := by
          intro u hu v hv huv hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv rfl
          · simp only [one_mul] at hmem
            exact hx (by simpa using (Subgroup.center G).inv_mem hmem)
          · simp only [inv_one, mul_one] at hmem
            exact hx hmem
          · exact huv rfl
        have hTA : ∀ t ∈ ({1, x} : Finset G), t ∈ A := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact A.one_mem
          · exact Subgroup.mem_zpowers t
        have hle := hAb A hA_ab {1, x} hTA hTdist
        rw [Finset.card_pair hx1] at hle
        omega
      have hScard : S.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
        exact hSdist x hx y hy hne (hall (x * y⁻¹))
      calc S.card ≤ 1 := hScard
        _ ≤ 1 * Nat.choose (Nat.log 2 1 + r) r := by simp
    have ha2 : 2 ≤ a := by omega
    have hr2 : 2 ≤ r := by omega
    by_cases hScent : ∀ x ∈ S, x ∈ Subgroup.center G
    · have hScard : S.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
        exact hSdist x hx y hy hne
          ((Subgroup.center G).mul_mem (hScent x hx) ((Subgroup.center G).inv_mem (hScent y hy)))
      have hch : 1 ≤ Nat.choose (Nat.log 2 a + r) r :=
        Nat.choose_pos (Nat.le_add_left r (Nat.log 2 a))
      calc S.card ≤ 1 := hScard
        _ ≤ a * 1 := by omega
        _ ≤ a * Nat.choose (Nat.log 2 a + r) r := Nat.mul_le_mul_left a hch
    push Not at hScent
    obtain ⟨x, hxS, hx_nc⟩ := hScent
    let S₁ : Finset G := S.filter (fun y => x * y = y * x)
    let S₂ : Finset G := S.filter (fun y => x * y ≠ y * x)
    have hsplit : S₁.card + S₂.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun y => x * y = y * x)
    have hS₂_bound : S₂.card ≤ a * Nat.choose (Nat.log 2 a + (r - 1)) (r - 1) := by
      apply ih a (r - 1) (by omega) ha G hAb S₂
      · intro u hu v hv
        exact hSdist u (Finset.mem_of_mem_filter u hu) v (Finset.mem_of_mem_filter v hv)
      · intro T hTsub hTcard
        have hx_not_T : x ∉ T := by
          intro hxT
          have hxS₂ := hTsub hxT
          simp only [S₂, Finset.mem_filter] at hxS₂
          exact hxS₂.2 rfl
        have hins_sub : insert x T ⊆ S := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact hxS
          · exact Finset.mem_of_mem_filter y (hTsub hyT)
        have hins_card : r < (insert x T).card := by
          rw [Finset.card_insert_of_notMem hx_not_T]
          omega
        obtain ⟨u, hu, v, hv, huv, hcomm⟩ := hSnc (insert x T) hins_sub hins_card
        rcases Finset.mem_insert.mp hu with rfl | huT <;>
          rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact False.elim (huv rfl)
        · have hvS₂ := hTsub hvT
          simp only [S₂, Finset.mem_filter] at hvS₂
          exact False.elim (hvS₂.2 hcomm)
        · have huS₂ := hTsub huT
          simp only [S₂, Finset.mem_filter] at huS₂
          exact False.elim (huS₂.2 hcomm.symm)
        · exact ⟨u, huT, v, hvT, huv, hcomm⟩
    -- Now bound S₁ via H = centralizer {x}
    let H : Subgroup G := Subgroup.centralizer {x}
    let ZH : Subgroup G := (Subgroup.center H).map H.subtype
    have hZH_le_H : ZH ≤ H := by
      intro z hz
      rcases Subgroup.mem_map.mp hz with ⟨⟨w, hw⟩, _, rfl⟩
      exact hw
    have hZH_comm_H : ∀ z ∈ ZH, ∀ y ∈ H, y * z = z * y := by
      intro z hz y hy
      rcases Subgroup.mem_map.mp hz with ⟨⟨w, hw⟩, hwC, rfl⟩
      rw [Subgroup.mem_center_iff] at hwC
      have h := hwC ⟨y, hy⟩
      exact congrArg Subtype.val h
    have hZH_ab : IsAbelianSubgroup ZH :=
      fun u hu v hv => hZH_comm_H v hv u (hZH_le_H hu)
    have hZG_le_ZH : Subgroup.center G ≤ ZH := by
      intro z hz
      have hzH : z ∈ H := by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff] at hm
        rw [hm]
        exact (Subgroup.mem_center_iff.mp hz) x
      refine Subgroup.mem_map.mpr ⟨⟨z, hzH⟩, ?_, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro y
      ext
      exact (Subgroup.mem_center_iff.mp hz) y.1
    have hx_in_H : x ∈ H := by
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff] at hm
      rw [hm]
    have hx_in_ZH : x ∈ ZH := by
      refine Subgroup.mem_map.mpr ⟨⟨x, hx_in_H⟩, ?_, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro y
      ext
      have hy := (Subgroup.mem_centralizer_iff.mp y.2) x (Set.mem_singleton x)
      exact hy.symm
    obtain ⟨D0, ⟨hD0_sub, hD0_dist⟩, hD0_max⟩ :=
      exists_max_card_finset (B := a)
        (P := fun D : Finset G => (∀ u ∈ D, u ∈ ZH) ∧ DistinctCosets (Subgroup.center G) D)
        ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        (fun D ⟨hD1, hD2⟩ => hAb ZH hZH_ab D hD1 hD2)
    let d := D0.card
    have hd_le_a : d ≤ a := hAb ZH hZH_ab D0 hD0_sub hD0_dist
    have hd_ge_2 : 2 ≤ d := by
      have hx1 : (1 : G) ≠ x := by
        intro h
        rw [← h] at hx_nc
        exact hx_nc (Subgroup.center G).one_mem
      have hpair_sub : ∀ u ∈ ({1, x} : Finset G), u ∈ ZH := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ZH.one_mem
        · exact hx_in_ZH
      have hpair_dist : DistinctCosets (Subgroup.center G) ({1, x} : Finset G) := by
        intro u hu v hv huv hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · simp only [one_mul] at hmem
          exact hx_nc (by simpa using (Subgroup.center G).inv_mem hmem)
        · simp only [inv_one, mul_one] at hmem
          exact hx_nc hmem
        · exact huv rfl
      have hle := hD0_max {1, x} ⟨hpair_sub, hpair_dist⟩
      rw [Finset.card_pair hx1] at hle
      exact hle
    let a' := a / d
    have ha'_ge_1 : 1 ≤ a' := Nat.div_pos hd_le_a (by omega)
    have ha'_lt_a : a' < a := Nat.div_lt_self (by omega) (by omega)
    have hAbH : AbelianCentralIndexBound H a' := by
      intro B hB T hTB hTdist
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
      let A : Subgroup G := Subgroup.closure ((B.map H.subtype : Set G) ∪ (ZH : Set G))
      have hA_ab : IsAbelianSubgroup A := by
        apply closure_isAbelian
        intro u hu v hv
        rcases hu with huB | huZ <;> rcases hv with hvB | hvZ
        · rcases Subgroup.mem_map.mp huB with ⟨b₁, hb₁, rfl⟩
          rcases Subgroup.mem_map.mp hvB with ⟨b₂, hb₂, rfl⟩
          exact congrArg Subtype.val (hB b₁ hb₁ b₂ hb₂)
        · rcases Subgroup.mem_map.mp huB with ⟨b₁, _, rfl⟩
          exact hZH_comm_H v hvZ b₁.1 b₁.2
        · rcases Subgroup.mem_map.mp hvB with ⟨b₂, _, rfl⟩
          exact (hZH_comm_H u huZ b₂.1 b₂.2).symm
        · exact hZH_ab u huZ v hvZ
      let f : H × G → G := fun p => p.1.1 * p.2
      have hprod_dist : ∀ p₁ ∈ T ×ˢ D0, ∀ p₂ ∈ T ×ˢ D0, p₁ ≠ p₂ →
          f p₁ * (f p₂)⁻¹ ∉ Subgroup.center G := by
        intro p₁ hp₁ p₂ hp₂ hpne hmem
        rcases p₁ with ⟨b₁, u₁⟩
        rcases p₂ with ⟨b₂, u₂⟩
        simp only [Finset.mem_product] at hp₁ hp₂
        simp only [f] at hmem
        have hu₁Z : u₁ ∈ ZH := hD0_sub u₁ hp₁.2
        have hu₂Z : u₂ ∈ ZH := hD0_sub u₂ hp₂.2
        have hu₂invZ : u₂⁻¹ ∈ ZH := ZH.inv_mem hu₂Z
        have hcomm_b₂ : b₂.1⁻¹ * u₂⁻¹ = u₂⁻¹ * b₂.1⁻¹ :=
          hZH_comm_H u₂⁻¹ hu₂invZ b₂.1⁻¹ (H.inv_mem b₂.2)
        have hcomm_u₁ : b₂.1⁻¹ * u₁ = u₁ * b₂.1⁻¹ :=
          hZH_comm_H u₁ hu₁Z b₂.1⁻¹ (H.inv_mem b₂.2)
        have hrew : (b₁.1 * u₁) * (b₂.1 * u₂)⁻¹ = (b₁.1 * b₂.1⁻¹) * (u₁ * u₂⁻¹) := by
          calc (b₁.1 * u₁) * (b₂.1 * u₂)⁻¹
              = b₁.1 * (u₁ * (u₂⁻¹ * b₂.1⁻¹)) := by group
            _ = b₁.1 * (u₁ * (b₂.1⁻¹ * u₂⁻¹)) := by rw [← hcomm_b₂]
            _ = b₁.1 * ((u₁ * b₂.1⁻¹) * u₂⁻¹) := by group
            _ = b₁.1 * ((b₂.1⁻¹ * u₁) * u₂⁻¹) := by rw [← hcomm_u₁]
            _ = (b₁.1 * b₂.1⁻¹) * (u₁ * u₂⁻¹) := by group
        rw [hrew] at hmem
        have hmem_ZH : (b₁.1 * b₂.1⁻¹) * (u₁ * u₂⁻¹) ∈ ZH := hZG_le_ZH hmem
        have huq_ZH : u₁ * u₂⁻¹ ∈ ZH := ZH.mul_mem hu₁Z hu₂invZ
        have hbq_ZH : b₁.1 * b₂.1⁻¹ ∈ ZH := by
          have := ZH.mul_mem hmem_ZH (ZH.inv_mem huq_ZH)
          simpa [mul_assoc] using this
        have hbq_CH : b₁ * b₂⁻¹ ∈ Subgroup.center H := by
          rcases Subgroup.mem_map.mp hbq_ZH with ⟨w, hwC, hweq⟩
          have hw : w = b₁ * b₂⁻¹ := Subtype.ext hweq
          rw [← hw]
          exact hwC
        have hb_eq : b₁ = b₂ := by
          by_contra hbne
          exact hTdist b₁ hp₁.1 b₂ hp₂.1 hbne hbq_CH
        subst hb_eq
        simp only [mul_inv_cancel, one_mul] at hmem
        have hu_eq : u₁ = u₂ := by
          by_contra hune
          exact hD0_dist u₁ hp₁.2 u₂ hp₂.2 hune hmem
        subst hu_eq
        exact hpne rfl
      have hfinj : Set.InjOn f ((T ×ˢ D0 : Finset (H × G)) : Set (H × G)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        by_contra hne
        have hnd := hprod_dist p₁ hp₁ p₂ hp₂ hne
        rw [heq, mul_inv_cancel] at hnd
        exact hnd (Subgroup.center G).one_mem
      let P : Finset G := (T ×ˢ D0).image f
      have hPcard : P.card = T.card * d := by
        rw [Finset.card_image_of_injOn hfinj, Finset.card_product]
      have hPA : ∀ p ∈ P, p ∈ A := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨b, u⟩, hbu, rfl⟩
        simp only [Finset.mem_product] at hbu
        have hbA : b.1 ∈ A := Subgroup.subset_closure
          (Or.inl (Subgroup.mem_map.mpr ⟨b, hTB b hbu.1, rfl⟩))
        have huA : u ∈ A := Subgroup.subset_closure (Or.inr (hD0_sub u hbu.2))
        exact A.mul_mem hbA huA
      have hPdist : DistinctCosets (Subgroup.center G) P := by
        intro p₁ hp₁ p₂ hp₂ hne
        rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
        exact hprod_dist q₁ hq₁ q₂ hq₂ (fun h => hne (by rw [h]))
      rw [← hPcard]
      exact hAb A hA_ab P hPA hPdist
    obtain ⟨S₁', ⟨hS₁'_sub, hS₁'_dist⟩, hS₁'_max⟩ :=
      exists_max_card_finset (B := S₁.card)
        (P := fun T : Finset G => T ⊆ S₁ ∧ DistinctCosets ZH T)
        ⟨Finset.empty_subset S₁, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        (fun T ⟨hsub, _⟩ => Finset.card_le_card hsub)
    have hS₁_cover : ∀ y ∈ S₁, ∃ y' ∈ S₁', y * y'⁻¹ ∈ ZH := by
      intro y hy
      by_contra hnot
      push Not at hnot
      have hy_not : y ∉ S₁' := by
        intro hmem
        have := hnot y hmem
        simp only [mul_inv_cancel] at this
        exact this ZH.one_mem
      have hsub' : insert y S₁' ⊆ S₁ := Finset.insert_subset_iff.mpr ⟨hy, hS₁'_sub⟩
      have hdist' : DistinctCosets ZH (insert y S₁') := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact False.elim (huv rfl)
        · exact hnot v hv'
        · intro hmem
          have hinv := ZH.inv_mem hmem
          simp only [mul_inv_rev, inv_inv] at hinv
          exact hnot u hu' hinv
        · exact hS₁'_dist u hu' v hv' huv
      have hle := hS₁'_max (insert y S₁') ⟨hsub', hdist'⟩
      rw [Finset.card_insert_of_notMem hy_not] at hle
      omega
    have hexφ : ∀ y : G, ∃ y' : G, y ∈ S₁ → y' ∈ S₁' ∧ y * y'⁻¹ ∈ ZH := by
      intro y
      by_cases hy : y ∈ S₁
      · obtain ⟨y', hy', hmem⟩ := hS₁_cover y hy
        exact ⟨y', fun _ => ⟨hy', hmem⟩⟩
      · exact ⟨1, fun h => False.elim (hy h)⟩
    let φ : G → G := fun y => Classical.choose (hexφ y)
    have hφ_mem : ∀ y ∈ S₁, φ y ∈ S₁' := fun y hy => (Classical.choose_spec (hexφ y) hy).1
    have hφ_ZH : ∀ y ∈ S₁, y * (φ y)⁻¹ ∈ ZH := fun y hy => (Classical.choose_spec (hexφ y) hy).2
    have hS₁_card_eq : S₁.card = ∑ y' ∈ S₁', (S₁.filter (fun y => φ y = y')).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hy => ⟨φ y, hφ_mem y hy, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_filter] at hy₁ hy₂
        exact hne (hy₁.2.symm.trans hy₂.2)
    have hfiber_le : ∀ y' ∈ S₁', (S₁.filter (fun y => φ y = y')).card ≤ d := by
      intro y' _
      let F := S₁.filter (fun y => φ y = y')
      let F' := F.image (fun y => y * y'⁻¹)
      have hFcard : F'.card = F.card :=
        Finset.card_image_of_injective F (mul_left_injective y'⁻¹)
      rw [← hFcard]
      apply hD0_max F'
      refine ⟨?_, ?_⟩
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
        simp only [F, Finset.mem_filter] at hy
        rw [← hy.2]
        exact hφ_ZH y hy.1
      · intro u₁ hu₁ u₂ hu₂ hne
        rcases Finset.mem_image.mp hu₁ with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨y₂, hy₂, rfl⟩
        simp only [F, Finset.mem_filter] at hy₁ hy₂
        have hyne : y₁ ≠ y₂ := fun h => hne (by rw [h])
        have hquot : (y₁ * y'⁻¹) * (y₂ * y'⁻¹)⁻¹ = y₁ * y₂⁻¹ := by group
        rw [hquot]
        exact hSdist y₁ (Finset.mem_of_mem_filter y₁ hy₁.1)
          y₂ (Finset.mem_of_mem_filter y₂ hy₂.1) hyne
    have hS₁_le_mul : S₁.card ≤ d * S₁'.card := by
      rw [hS₁_card_eq, mul_comm]
      calc ∑ y' ∈ S₁', (S₁.filter (fun y => φ y = y')).card
          ≤ ∑ _y' ∈ S₁', d := Finset.sum_le_sum hfiber_le
        _ = S₁'.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hS₁'_in_H : ∀ y ∈ S₁', y ∈ H := by
      intro y hy
      have hyS₁ := hS₁'_sub hy
      simp only [S₁, Finset.mem_filter] at hyS₁
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff] at hm
      rw [hm]
      exact hyS₁.2
    let S₁H : Finset H := S₁'.attach.image (fun y => ⟨y.1, hS₁'_in_H y.1 y.2⟩)
    have hS₁H_card : S₁H.card = S₁'.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨u, hu⟩ ⟨v, hv⟩ heq
        exact Subtype.ext (Subtype.mk.inj heq)
    have hS₁H_bound : S₁H.card ≤ a' * Nat.choose (Nat.log 2 a' + r) r := by
      apply ih a' r (by omega) ha'_ge_1 H hAbH S₁H
      · intro u hu v hv hne hmem
        rcases Finset.mem_image.mp hu with ⟨⟨y₁, hy₁⟩, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨⟨y₂, hy₂⟩, _, rfl⟩
        have hyne : y₁ ≠ y₂ := fun h => hne (Subtype.ext h)
        have hmemZH : y₁ * y₂⁻¹ ∈ ZH :=
          Subgroup.mem_map.mpr ⟨⟨y₁, hS₁'_in_H y₁ hy₁⟩ * ⟨y₂, hS₁'_in_H y₂ hy₂⟩⁻¹, hmem, rfl⟩
        exact hS₁'_dist y₁ hy₁ y₂ hy₂ hyne hmemZH
      · intro T hTsub hTcard
        let TG : Finset G := T.image Subtype.val
        have hTG_card : TG.card = T.card :=
          Finset.card_image_of_injective T Subtype.val_injective
        have hTG_sub : TG ⊆ S := by
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨u, huT, rfl⟩
          have huS₁H := hTsub huT
          rcases Finset.mem_image.mp huS₁H with ⟨⟨y, hy⟩, _, heq⟩
          have : u.1 = y := congrArg Subtype.val heq.symm
          rw [this]
          exact Finset.mem_of_mem_filter y (hS₁'_sub hy)
        obtain ⟨u, hu, v, hv, huv, hcomm⟩ := hSnc TG hTG_sub (by omega)
        rcases Finset.mem_image.mp hu with ⟨uH, huH, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨vH, hvH, rfl⟩
        exact ⟨uH, huH, vH, hvH, fun h => huv (congrArg Subtype.val h), Subtype.ext hcomm⟩
    have hlog_dec : Nat.log 2 a' + 1 ≤ Nat.log 2 a := nat_log_div_add_one_le hd_ge_2 hd_le_a
    have hlog_ge_1 : 1 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) (by simpa using ha2)
    have hS₁_bound : S₁.card ≤ a * Nat.choose (Nat.log 2 a - 1 + r) r := by
      have h1 : S₁.card ≤ (d * a') * Nat.choose (Nat.log 2 a' + r) r := by
        calc S₁.card ≤ d * S₁'.card := hS₁_le_mul
          _ = d * S₁H.card := by rw [hS₁H_card]
          _ ≤ d * (a' * Nat.choose (Nat.log 2 a' + r) r) := Nat.mul_le_mul_left d hS₁H_bound
          _ = (d * a') * Nat.choose (Nat.log 2 a' + r) r := by rw [mul_assoc]
      have h2 : d * a' ≤ a := Nat.mul_div_le a d
      have h3 : Nat.choose (Nat.log 2 a' + r) r ≤ Nat.choose (Nat.log 2 a - 1 + r) r :=
        Nat.choose_le_choose r (by omega)
      exact le_trans h1 (Nat.mul_le_mul h2 h3)
    have hpascal :
        Nat.choose (Nat.log 2 a - 1 + r) r + Nat.choose (Nat.log 2 a + (r - 1)) (r - 1) =
          Nat.choose (Nat.log 2 a + r) r := by
      have hm : Nat.log 2 a - 1 + r = Nat.log 2 a + (r - 1) := by omega
      have hsucc1 : Nat.log 2 a + (r - 1) + 1 = Nat.log 2 a + r := by omega
      have hsucc2 : (r - 1) + 1 = r := by omega
      rw [hm, add_comm]
      calc Nat.choose (Nat.log 2 a + (r - 1)) (r - 1) + Nat.choose (Nat.log 2 a + (r - 1)) r
          = Nat.choose (Nat.log 2 a + (r - 1)) (r - 1) +
              Nat.choose (Nat.log 2 a + (r - 1)) ((r - 1) + 1) := by rw [hsucc2]
        _ = Nat.choose (Nat.log 2 a + (r - 1) + 1) ((r - 1) + 1) :=
            (Nat.choose_succ_succ _ _).symm
        _ = Nat.choose (Nat.log 2 a + r) r := by rw [hsucc1, hsucc2]
    calc S.card = S₁.card + S₂.card := hsplit.symm
      _ ≤ a * Nat.choose (Nat.log 2 a - 1 + r) r +
            a * Nat.choose (Nat.log 2 a + (r - 1)) (r - 1) :=
          Nat.add_le_add hS₁_bound hS₂_bound
      _ = a * (Nat.choose (Nat.log 2 a - 1 + r) r +
            Nat.choose (Nat.log 2 a + (r - 1)) (r - 1)) := (Nat.mul_add _ _ _).symm
      _ = a * Nat.choose (Nat.log 2 a + r) r := by rw [hpascal]

lemma covers_eight_pow (n : ℕ) (G : Type) [Group G] (hG : NonCommBound G n) :
    ∃ H : Fin (8 ^ n) → Subgroup G,
      (∀ i, ∀ x ∈ H i, ∀ y ∈ H i, x * y = y * x) ∧ ∀ x : G, ∃ i, x ∈ H i := by
  classical
  have hAb : AbelianCentralIndexBound G (2 ^ n) := abelianCentralIndexBound_two_pow hG
  have hbound : ∀ S : Finset G, DistinctCosets (Subgroup.center G) S → S.card ≤ 8 ^ n := by
    intro S hSdist
    have h1 := main_counting_bound (2 ^ n + n) (2 ^ n) n le_rfl
      (Nat.one_le_two_pow) G hAb S hSdist (fun T _ hcard => hG T hcard)
    have hlog : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [hlog] at h1
    have hch : Nat.choose (n + n) n ≤ 2 ^ (n + n) := by
      calc Nat.choose (n + n) n ≤ ∑ k ∈ Finset.range (n + n + 1), Nat.choose (n + n) k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (n + n) := Nat.sum_range_choose (n + n)
    calc S.card ≤ 2 ^ n * Nat.choose (n + n) n := h1
      _ ≤ 2 ^ n * 2 ^ (n + n) := Nat.mul_le_mul_left _ hch
      _ = 2 ^ (n + (n + n)) := (pow_add 2 n (n + n)).symm
      _ = (2 ^ 3) ^ n := by
          rw [← pow_mul]
          congr 1
          omega
      _ = 8 ^ n := by norm_num
  obtain ⟨S0, hS0_dist, hS0_max⟩ :=
    exists_max_card_finset (B := 8 ^ n)
      (P := DistinctCosets (Subgroup.center G))
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      hbound
  have hS0_le : S0.card ≤ 8 ^ n := hbound S0 hS0_dist
  have hS0_pos : 1 ≤ S0.card := by
    have h1 : DistinctCosets (Subgroup.center G) ({1} : Finset G) := by
      intro x hx y hy hne
      simp only [Finset.mem_singleton] at hx hy
      exact False.elim (hne (hx.trans hy.symm))
    simpa using hS0_max {1} h1
  have hS0_ne : S0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g0, hg0⟩ := hS0_ne
  have hS0_cover : ∀ x : G, ∃ u ∈ S0, x * u⁻¹ ∈ Subgroup.center G := by
    intro x
    by_contra hnot
    push Not at hnot
    have hx_not : x ∉ S0 := by
      intro hx
      have := hnot x hx
      simp only [mul_inv_cancel] at this
      exact this (Subgroup.center G).one_mem
    have hdist' : DistinctCosets (Subgroup.center G) (insert x S0) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact False.elim (huv rfl)
      · exact hnot v hv'
      · intro hmem
        have hinv := (Subgroup.center G).inv_mem hmem
        simp only [mul_inv_rev, inv_inv] at hinv
        exact hnot u hu' hinv
      · exact hS0_dist u hu' v hv' huv
    have hle := hS0_max (insert x S0) hdist'
    rw [Finset.card_insert_of_notMem hx_not] at hle
    omega
  let e : S0 ≃ Fin S0.card := S0.equivFin
  let g : Fin (8 ^ n) → G := fun i =>
    if h : i.1 < S0.card then (e.symm ⟨i.1, h⟩).1 else g0
  let H : Fin (8 ^ n) → Subgroup G := fun i =>
    Subgroup.closure ({g i} ∪ (Subgroup.center G : Set G))
  refine ⟨H, ?_, ?_⟩
  · intro i
    apply closure_isAbelian
    intro x hx y hy
    rcases hx with hx1 | hxZ <;> rcases hy with hy1 | hyZ
    · rw [Set.mem_singleton_iff] at hx1 hy1
      rw [hx1, hy1]
    · exact (Subgroup.mem_center_iff.mp hyZ) x
    · exact ((Subgroup.mem_center_iff.mp hxZ) y).symm
    · exact ((Subgroup.mem_center_iff.mp hxZ) y).symm
  · intro x
    obtain ⟨u, huS0, hxuZ⟩ := hS0_cover x
    let j : Fin S0.card := e ⟨u, huS0⟩
    let i : Fin (8 ^ n) := ⟨j.1, lt_of_lt_of_le j.2 hS0_le⟩
    refine ⟨i, ?_⟩
    have hgi : g i = u := by
      simp only [g, i, j.2, ↓reduceDIte]
      have : (⟨j.1, j.2⟩ : Fin S0.card) = j := rfl
      rw [this, Equiv.symm_apply_apply]
    have huH : u ∈ H i := by
      apply Subgroup.subset_closure
      left
      rw [hgi]
      rfl
    have hxuH : x * u⁻¹ ∈ H i := Subgroup.subset_closure (Or.inr hxuZ)
    have hx_eq : x = (x * u⁻¹) * u := by group
    rw [hx_eq]
    exact (H i).mul_mem hxuH huH

end UpperBound

section LowerBound

abbrev SymVec (k : ℕ) : Type := (Fin k → ZMod 2) × (Fin k → ZMod 2)

structure ExtraSpecial (k : ℕ) : Type where
  z : ZMod 2
  v : SymVec k

lemma ExtraSpecial.ext {k : ℕ} {a b : ExtraSpecial k} (hz : a.z = b.z) (hv : a.v = b.v) :
    a = b := by
  cases a
  cases b
  congr

def esEquiv (k : ℕ) : ExtraSpecial k ≃ ZMod 2 × SymVec k where
  toFun a := (a.z, a.v)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeExtraSpecial (k : ℕ) : Fintype (ExtraSpecial k) :=
  Fintype.ofEquiv (ZMod 2 × SymVec k) (esEquiv k).symm

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = (x + y) + y := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = 0 + y := by rw [h]
      _ = y := zero_add y
  · intro h
    rw [h, zmod2_add_self]

def esMul {k : ℕ} (a b : ExtraSpecial k) : ExtraSpecial k :=
  ⟨a.z + b.z + ∑ i : Fin k, a.v.1 i * b.v.2 i, a.v + b.v⟩

def esOne {k : ℕ} : ExtraSpecial k := ⟨0, 0⟩

def esInv {k : ℕ} (a : ExtraSpecial k) : ExtraSpecial k :=
  ⟨a.z + ∑ i : Fin k, a.v.1 i * a.v.2 i, a.v⟩

instance instGroupExtraSpecial (k : ℕ) : Group (ExtraSpecial k) where
  mul := esMul
  one := esOne
  inv := esInv
  mul_assoc := by
    intro a b c
    apply ExtraSpecial.ext
    · change (a.z + b.z + ∑ i : Fin k, a.v.1 i * b.v.2 i) + c.z +
          ∑ i : Fin k, (a.v.1 i + b.v.1 i) * c.v.2 i =
          a.z + (b.z + c.z + ∑ i : Fin k, b.v.1 i * c.v.2 i) +
          ∑ i : Fin k, a.v.1 i * (b.v.2 i + c.v.2 i)
      have h1 : ∑ i : Fin k, (a.v.1 i + b.v.1 i) * c.v.2 i =
          (∑ i : Fin k, a.v.1 i * c.v.2 i) + ∑ i : Fin k, b.v.1 i * c.v.2 i := by
        simp only [add_mul, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin k, a.v.1 i * (b.v.2 i + c.v.2 i) =
          (∑ i : Fin k, a.v.1 i * b.v.2 i) + ∑ i : Fin k, a.v.1 i * c.v.2 i := by
        simp only [mul_add, Finset.sum_add_distrib]
      rw [h1, h2]
      ring
    · exact add_assoc a.v b.v c.v
  one_mul := by
    intro a
    apply ExtraSpecial.ext
    · change 0 + a.z + ∑ i : Fin k, (0 : ZMod 2) * a.v.2 i = a.z
      simp
    · exact zero_add a.v
  mul_one := by
    intro a
    apply ExtraSpecial.ext
    · change a.z + 0 + ∑ i : Fin k, a.v.1 i * (0 : ZMod 2) = a.z
      simp
    · exact add_zero a.v
  inv_mul_cancel := by
    intro a
    apply ExtraSpecial.ext
    · change (a.z + ∑ i : Fin k, a.v.1 i * a.v.2 i) + a.z +
          ∑ i : Fin k, a.v.1 i * a.v.2 i = 0
      have h1 : a.z + (∑ i : Fin k, a.v.1 i * a.v.2 i) + a.z +
          (∑ i : Fin k, a.v.1 i * a.v.2 i) =
          (a.z + a.z) + ((∑ i : Fin k, a.v.1 i * a.v.2 i) +
            (∑ i : Fin k, a.v.1 i * a.v.2 i)) := by ring
      rw [h1, zmod2_add_self, zmod2_add_self, add_zero]
    · change a.v + a.v = 0
      refine Prod.ext ?_ ?_ <;> (ext i; exact zmod2_add_self _)

def symp {k : ℕ} (u v : SymVec k) : ZMod 2 :=
  ∑ i : Fin k, (u.1 i * v.2 i + v.1 i * u.2 i)

lemma symp_self {k : ℕ} (u : SymVec k) : symp u u = 0 := by
  simp only [symp]
  apply Finset.sum_eq_zero
  intro i _
  exact zmod2_add_self (u.1 i * u.2 i)

lemma symp_comm {k : ℕ} (u v : SymVec k) : symp u v = symp v u := by
  simp only [symp]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symp_add_left {k : ℕ} (u₁ u₂ v : SymVec k) :
    symp (u₁ + u₂) v = symp u₁ v + symp u₂ v := by
  simp only [symp, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symp_add_right {k : ℕ} (u v₁ v₂ : SymVec k) :
    symp u (v₁ + v₂) = symp u v₁ + symp u v₂ := by
  rw [symp_comm, symp_add_left, symp_comm, symp_comm v₂ u]

lemma symp_zero_right {k : ℕ} (u : SymVec k) : symp u 0 = 0 := by
  simp [symp]

lemma symp_zero_left {k : ℕ} (v : SymVec k) : symp 0 v = 0 := by
  simp [symp]

lemma symp_smul_right {k : ℕ} (c : ZMod 2) (u v : SymVec k) :
    symp u (c • v) = c * symp u v := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symp_sum_right {k : ℕ} {ι : Type*} (s : Finset ι) (u : SymVec k) (f : ι → SymVec k) :
    symp u (∑ j ∈ s, f j) = ∑ j ∈ s, symp u (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, symp_add_right, ih, Finset.sum_insert ha]

lemma symp_nondeg {k : ℕ} {u : SymVec k} (hu : u ≠ 0) : ∃ w : SymVec k, symp u w = 1 := by
  have hor : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Prod.ext h.1 h.2)
  rcases hor with h1 | h2
  · have hex : ∃ i : Fin k, u.1 i ≠ 0 := Function.ne_iff.mp h1
    obtain ⟨i0, hi0⟩ := hex
    have hval : u.1 i0 = 1 := by
      rcases zmod2_eq_zero_or_one (u.1 i0) with h | h
      · exact False.elim (hi0 h)
      · exact h
    refine ⟨(0, fun j => if j = i0 then 1 else 0), ?_⟩
    simp only [symp, Pi.zero_apply, zero_mul, add_zero]
    rw [Finset.sum_eq_single i0]
    · simp [hval]
    · intro j _ hne
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ i0))
  · have hex : ∃ i : Fin k, u.2 i ≠ 0 := Function.ne_iff.mp h2
    obtain ⟨i0, hi0⟩ := hex
    have hval : u.2 i0 = 1 := by
      rcases zmod2_eq_zero_or_one (u.2 i0) with h | h
      · exact False.elim (hi0 h)
      · exact h
    refine ⟨(fun j => if j = i0 then 1 else 0, 0), ?_⟩
    simp only [symp, Pi.zero_apply, mul_zero, zero_add]
    rw [Finset.sum_eq_single i0]
    · simp [hval]
    · intro j _ hne
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ i0))

lemma es_comm_iff {k : ℕ} (a b : ExtraSpecial k) :
    a * b = b * a ↔ symp a.v b.v = 0 := by
  change esMul a b = esMul b a ↔ symp a.v b.v = 0
  constructor
  · intro h
    have hz : a.z + b.z + ∑ i : Fin k, a.v.1 i * b.v.2 i =
        b.z + a.z + ∑ i : Fin k, b.v.1 i * a.v.2 i := congrArg ExtraSpecial.z h
    rw [add_comm a.z b.z, add_right_inj] at hz
    rw [← zmod2_add_eq_zero_iff] at hz
    simpa only [symp, Finset.sum_add_distrib] using hz
  · intro h
    apply ExtraSpecial.ext
    · change a.z + b.z + ∑ i : Fin k, a.v.1 i * b.v.2 i =
        b.z + a.z + ∑ i : Fin k, b.v.1 i * a.v.2 i
      rw [add_comm a.z b.z, add_right_inj, ← zmod2_add_eq_zero_iff]
      simpa only [symp, Finset.sum_add_distrib] using h
    · exact add_comm a.v b.v

lemma extraSpecial_nonCommBound (k : ℕ) :
    NonCommBound (ExtraSpecial k) (2 * k + 1) := by
  classical
  intro S hcard
  by_contra hnot
  push Not at hnot
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 2 * k + 2 ≤ S.card)
  let e' : Fin (2 * k + 2) ≃ T := (Fin.castOrderIso hTcard.symm).toEquiv.trans T.equivFin.symm
  let v : Fin (2 * k + 2) → SymVec k := fun j => (e' j).1.v
  have hv_symp : ∀ i j : Fin (2 * k + 2), symp (v i) (v j) = if j = i then 0 else 1 := by
    intro i j
    split_ifs with hij
    · rw [hij, symp_self]
    · have hne : (e' i).1 ≠ (e' j).1 := fun h => hij (e'.injective (Subtype.ext h)).symm
      have hnc := hnot (e' i).1 (hTS (e' i).2) (e' j).1 (hTS (e' j).2) hne
      rw [ne_eq, es_comm_iff] at hnc
      rcases zmod2_eq_zero_or_one (symp (v i) (v j)) with h | h
      · exact False.elim (hnc h)
      · exact h
  let lin : (Fin (2 * k + 2) → ZMod 2) → SymVec k := fun c => ∑ j : Fin (2 * k + 2), c j • v j
  have hlin_ker : ∀ c : Fin (2 * k + 2) → ZMod 2, lin c = 0 → c = 0 := by
    intro c hc
    let s : ZMod 2 := ∑ j : Fin (2 * k + 2), c j
    have hci : ∀ i : Fin (2 * k + 2), c i = s := by
      intro i
      have h0 : symp (v i) (lin c) = 0 := by rw [hc, symp_zero_right]
      have h1 : symp (v i) (lin c) = s + c i := by
        dsimp only [lin]
        rw [symp_sum_right]
        have hstep : ∑ j : Fin (2 * k + 2), symp (v i) (c j • v j) =
            ∑ j : Fin (2 * k + 2), (if j = i then 0 else c j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [symp_smul_right, hv_symp i j]
          split_ifs <;> simp
        rw [hstep]
        have hsplit : ∑ j : Fin (2 * k + 2), (if j = i then 0 else c j) + c i = s := by
          dsimp only [s]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [add_comm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hne]
        calc ∑ j : Fin (2 * k + 2), (if j = i then 0 else c j)
            = (∑ j : Fin (2 * k + 2), (if j = i then 0 else c j) + c i) + c i := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = s + c i := by rw [hsplit]
      rw [h1] at h0
      exact ((zmod2_add_eq_zero_iff s (c i)).mp h0).symm
    have hs0 : s = 0 := by
      have hsum : s = ∑ _i : Fin (2 * k + 2), s := by
        dsimp only [s]
        apply Finset.sum_congr rfl
        intro i _
        exact hci i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have heven : ((2 * k + 2 : ℕ) : ZMod 2) = 0 := by
        have : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [this, Nat.cast_mul, Nat.cast_ofNat]
        have : (2 : ZMod 2) = 0 := by decide
        rw [this, zero_mul]
      rw [heven, zero_mul] at hsum
      exact hsum
    ext i
    rw [hci i, hs0]
    rfl
  have hlin_inj : Function.Injective lin := by
    intro c₁ c₂ heq
    have hdiff : lin (c₁ + c₂) = 0 := by
      dsimp only [lin] at heq ⊢
      have : ∀ j, (c₁ + c₂) j • v j = c₁ j • v j + c₂ j • v j := fun j => add_smul (c₁ j) (c₂ j) (v j)
      simp only [this, Finset.sum_add_distrib]
      rw [← heq]
      refine Prod.ext ?_ ?_ <;> (ext i; exact zmod2_add_self _)
    have h0 := hlin_ker (c₁ + c₂) hdiff
    ext i
    have hi : c₁ i + c₂ i = 0 := congrFun h0 i
    exact (zmod2_add_eq_zero_iff (c₁ i) (c₂ i)).mp hi
  have hcard_le := Fintype.card_le_of_injective lin hlin_inj
  have hcard_dom : Fintype.card (Fin (2 * k + 2) → ZMod 2) = 2 ^ (2 * k + 2) := by
    simp [ZMod.card]
  have hcard_cod : Fintype.card (SymVec k) = 2 ^ (2 * k) := by
    simp only [SymVec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_add]
    congr 1
    omega
  rw [hcard_dom, hcard_cod] at hcard_le
  have hlt : 2 ^ (2 * k) < 2 ^ (2 * k + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

def chi2 (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma chi2_add (x y : ZMod 2) : chi2 (x + y) = chi2 x * chi2 y := by
  fin_cases x <;> fin_cases y <;> decide

lemma extraSpecial_abelian_card_le (k : ℕ) (H : Subgroup (ExtraSpecial k))
    [DecidablePred (· ∈ H)] (hH : IsAbelianSubgroup H) :
    (Finset.univ.filter (fun a : ExtraSpecial k => a ∈ H)).card ≤ 2 ^ (k + 1) := by
  classical
  let U : Finset (SymVec k) := Finset.univ.filter (fun u => ∃ z : ZMod 2, (⟨z, u⟩ : ExtraSpecial k) ∈ H)
  let Uperp : Finset (SymVec k) := Finset.univ.filter (fun v => ∀ u ∈ U, symp u v = 0)
  have hU_zero : (0 : SymVec k) ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, H.one_mem⟩
  have hU_add : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ + u₂ ∈ U := by
    intro u₁ hu₁ u₂ hu₂
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ ⊢
    obtain ⟨z₁, hz₁⟩ := hu₁
    obtain ⟨z₂, hz₂⟩ := hu₂
    exact ⟨z₁ + z₂ + ∑ i : Fin k, u₁.1 i * u₂.2 i, H.mul_mem hz₁ hz₂⟩
  have hU_sub : U ⊆ Uperp := by
    intro u hu
    simp only [Uperp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    obtain ⟨z₁, hz₁⟩ := hu
    obtain ⟨z₂, hz₂⟩ := hv
    have hcomm := hH ⟨z₂, v⟩ hz₂ ⟨z₁, u⟩ hz₁
    exact (es_comm_iff ⟨z₂, v⟩ ⟨z₁, u⟩).mp hcomm
  have hsum_v : ∀ u : SymVec k,
      ∑ v : SymVec k, chi2 (symp u v) = if u = 0 then (2 ^ (2 * k) : ℤ) else 0 := by
    intro u
    split_ifs with hu0
    · subst hu0
      simp only [symp_zero_left, chi2, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      have hcard : Fintype.card (SymVec k) = 2 ^ (2 * k) := by
        simp only [SymVec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [← pow_add]
        congr 1
        omega
      rw [hcard]
      push_cast
      rfl
    · obtain ⟨w, hw⟩ := symp_nondeg hu0
      have hshift : ∑ v : SymVec k, chi2 (symp u (v + w)) = ∑ v : SymVec k, chi2 (symp u v) :=
        Fintype.sum_equiv (Equiv.addRight w) _ _ (fun _ => rfl)
      have hneg : ∑ v : SymVec k, chi2 (symp u (v + w)) = -∑ v : SymVec k, chi2 (symp u v) := by
        calc ∑ v : SymVec k, chi2 (symp u (v + w))
            = ∑ v : SymVec k, (chi2 (symp u v) * chi2 (symp u w)) := by
              apply Finset.sum_congr rfl
              intro v _
              rw [symp_add_right, chi2_add]
          _ = ∑ v : SymVec k, (-chi2 (symp u v)) := by
              apply Finset.sum_congr rfl
              intro v _
              rw [hw]
              have : chi2 1 = -1 := by decide
              rw [this]
              ring
          _ = -∑ v : SymVec k, chi2 (symp u v) := Finset.sum_neg_distrib _
      linarith
  have hsum_u : ∀ v : SymVec k,
      ∑ u ∈ U, chi2 (symp u v) = if v ∈ Uperp then (U.card : ℤ) else 0 := by
    intro v
    split_ifs with hv
    · simp only [Uperp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      calc ∑ u ∈ U, chi2 (symp u v) = ∑ _u ∈ U, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [hv u hu]
            decide
        _ = (U.card : ℤ) := by simp
    · simp only [Uperp, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hv
      obtain ⟨u0, hu0, hne0⟩ := hv
      have hval : symp u0 v = 1 := by
        rcases zmod2_eq_zero_or_one (symp u0 v) with h | h
        · exact False.elim (hne0 h)
        · exact h
      have hshift : ∑ u ∈ U, chi2 (symp (u + u0) v) = ∑ u ∈ U, chi2 (symp u v) := by
        refine Finset.sum_bij (fun u _ => u + u0) ?_ ?_ ?_ ?_
        · intro u hu
          exact hU_add u hu u0 hu0
        · intro u₁ _ u₂ _ heq
          exact add_right_cancel heq
        · intro u hu
          refine ⟨u + u0, hU_add u hu u0 hu0, ?_⟩
          refine Prod.ext ?_ ?_ <;> (ext i; dsimp; rw [add_assoc, zmod2_add_self, add_zero])
        · intro _ _
          rfl
      have hneg : ∑ u ∈ U, chi2 (symp (u + u0) v) = -∑ u ∈ U, chi2 (symp u v) := by
        calc ∑ u ∈ U, chi2 (symp (u + u0) v)
            = ∑ u ∈ U, (chi2 (symp u v) * chi2 (symp u0 v)) := by
              apply Finset.sum_congr rfl
              intro u _
              rw [symp_add_left, chi2_add]
          _ = ∑ u ∈ U, (-chi2 (symp u v)) := by
              apply Finset.sum_congr rfl
              intro u _
              rw [hval]
              have : chi2 1 = -1 := by decide
              rw [this]
              ring
          _ = -∑ u ∈ U, chi2 (symp u v) := Finset.sum_neg_distrib _
      linarith
  have hdouble : (U.card : ℤ) * (Uperp.card : ℤ) = (2 ^ (2 * k) : ℤ) := by
    have hL : ∑ u ∈ U, ∑ v : SymVec k, chi2 (symp u v) = (2 ^ (2 * k) : ℤ) := by
      simp_rw [hsum_v]
      rw [Finset.sum_ite_eq' U 0]
      simp [hU_zero]
    have hR : ∑ v : SymVec k, ∑ u ∈ U, chi2 (symp u v) = (U.card : ℤ) * (Uperp.card : ℤ) := by
      simp_rw [hsum_u]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : Finset.univ.filter (fun v : SymVec k => v ∈ Uperp) = Uperp := by
        ext v
        simp
      rw [hfilt, mul_comm]
    rw [← hR, ← hL, Finset.sum_comm]
  have hprod_nat : U.card * Uperp.card = 2 ^ (2 * k) := by
    have : ((U.card * Uperp.card : ℕ) : ℤ) = ((2 ^ (2 * k) : ℕ) : ℤ) := by
      push_cast
      exact hdouble
    exact Int.ofNat.inj this
  have hU_le_perp : U.card ≤ Uperp.card := Finset.card_le_card hU_sub
  have hU_le : U.card ≤ 2 ^ k := by
    have hsq : U.card * U.card ≤ 2 ^ k * 2 ^ k := by
      calc U.card * U.card ≤ U.card * Uperp.card := Nat.mul_le_mul_left _ hU_le_perp
        _ = 2 ^ (2 * k) := hprod_nat
        _ = 2 ^ (k + k) := by congr 1; omega
        _ = 2 ^ k * 2 ^ k := pow_add 2 k k
    by_contra hgt
    push Not at hgt
    have := Nat.mul_lt_mul'' hgt hgt
    omega
  let S_H : Finset (ExtraSpecial k) := Finset.univ.filter (fun a : ExtraSpecial k => a ∈ H)
  let S_H_img : Finset (ZMod 2 × SymVec k) := S_H.image (esEquiv k)
  have himg_card : S_H_img.card = S_H.card :=
    Finset.card_image_of_injective S_H (esEquiv k).injective
  have hH_sub : S_H_img ⊆ (Finset.univ : Finset (ZMod 2)) ×ˢ U := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    simp only [S_H, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_product, Finset.mem_univ, true_and, U, Finset.mem_filter, esEquiv,
      Equiv.coe_fn_mk]
    exact ⟨a.z, ha⟩
  calc S_H.card = S_H_img.card := himg_card.symm
    _ ≤ ((Finset.univ : Finset (ZMod 2)) ×ˢ U).card := Finset.card_le_card hH_sub
    _ = 2 * U.card := by simp [Finset.card_product, ZMod.card]
    _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hU_le
    _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

lemma extraSpecial_cover_lower (k m : ℕ)
    (H : Fin m → Subgroup (ExtraSpecial k))
    (hAb : ∀ i, IsAbelianSubgroup (H i))
    (hCov : ∀ x : ExtraSpecial k, ∃ i, x ∈ H i) :
    2 ^ k ≤ m := by
  classical
  have htot : Fintype.card (ExtraSpecial k) = 2 ^ (2 * k + 1) := by
    rw [Fintype.card_congr (esEquiv k)]
    simp only [SymVec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hunion : (Finset.univ : Finset (ExtraSpecial k)) ⊆
      Finset.univ.biUnion (fun i : Fin m => Finset.univ.filter (fun a => a ∈ H i)) := by
    intro a _
    obtain ⟨i, hi⟩ := hCov a
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi⟩⟩
  have hle : 2 ^ (2 * k + 1) ≤ m * 2 ^ (k + 1) := by
    calc 2 ^ (2 * k + 1) = (Finset.univ : Finset (ExtraSpecial k)).card := htot.symm
      _ ≤ (Finset.univ.biUnion (fun i : Fin m => Finset.univ.filter (fun a => a ∈ H i))).card :=
          Finset.card_le_card hunion
      _ ≤ ∑ i : Fin m, (Finset.univ.filter (fun a => a ∈ H i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 2 ^ (k + 1) :=
          Finset.sum_le_sum (fun i _ => extraSpecial_abelian_card_le k (H i) (hAb i))
      _ = m * 2 ^ (k + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : 2 ^ (2 * k + 1) = 2 ^ k * 2 ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.pos_of_ne_zero (by positivity))

lemma four_mul_25_pow_lt_32_pow (n : ℕ) (hn : 10 ≤ n) : 4 * 25 ^ n < 32 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ t _ ih =>
    calc 4 * 25 ^ (t + 1) = (4 * 25 ^ t) * 25 := by ring
      _ < 32 ^ t * 25 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
      _ ≤ 32 ^ t * 32 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 32 ^ (t + 1) := by ring

end LowerBound

end Erdos117

theorem Conjectures.Erdos.P117 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let covers (n m : ℕ) := ∀ (G : Type) [Group G],
  (∀ S : Finset G, n < S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x*y=y*x) →
  ∃ H : Fin m → Subgroup G, (∀ i, ∀ x ∈ H i, ∀ y ∈ H i, x*y=y*x) ∧ ∀ x : G, ∃ i, x ∈ H i;
∃ a b : ℝ, 1 < a ∧ a < b ∧ ∀ᶠ n : ℕ in atTop,
  ∃ m : ℕ, IsLeast {k : ℕ | covers n k} m ∧ a^n < m ∧ (m : ℝ) < b^n
) := by
  classical
  refine ⟨(5 : ℝ) / 4, 9, by norm_num, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨10, fun n hn => ?_⟩
  let covers (n m : ℕ) := ∀ (G : Type) [Group G],
    (∀ S : Finset G, n < S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x * y = y * x) →
    ∃ H : Fin m → Subgroup G, (∀ i, ∀ x ∈ H i, ∀ y ∈ H i, x * y = y * x) ∧ ∀ x : G, ∃ i, x ∈ H i
  have hcov8 : covers n (8 ^ n) := fun G _ hG => Erdos117.covers_eight_pow n G hG
  have hex : ∃ k : ℕ, covers n k := ⟨8 ^ n, hcov8⟩
  let m : ℕ := Nat.find hex
  have hm_spec : covers n m := Nat.find_spec hex
  have hm_min : ∀ k : ℕ, covers n k → m ≤ k := fun k hk => Nat.find_min' hex hk
  have hm_least : IsLeast {k : ℕ | covers n k} m := ⟨hm_spec, fun k hk => hm_min k hk⟩
  refine ⟨m, hm_least, ?_, ?_⟩
  · -- Lower bound: (5/4)^n < m
    let k : ℕ := (n - 1) / 2
    have h2k : 2 * k + 1 ≤ n := by omega
    have h2k_ge : n ≤ 2 * k + 2 := by omega
    have hG_nc : ∀ S : Finset (Erdos117.ExtraSpecial k),
        n < S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x * y = y * x := by
      intro S hS
      exact Erdos117.extraSpecial_nonCommBound k S (by omega)
    obtain ⟨H, hHab, hHcov⟩ := hm_spec (Erdos117.ExtraSpecial k) hG_nc
    have hm_ge : 2 ^ k ≤ m := Erdos117.extraSpecial_cover_lower k m H hHab hHcov
    have hnat : 5 ^ n < 4 ^ n * 2 ^ k := by
      -- Compare squares: 25^n < 16^n * 4^k = 16^n * 2^(2k), using 4 * 25^n < 32^n for n ≥ 10
      have hsq : (5 ^ n) ^ 2 < (4 ^ n * 2 ^ k) ^ 2 := by
        have h1 : (5 ^ n) ^ 2 = 25 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2a : (4 ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2b : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
        have h2 : (4 ^ n * 2 ^ k) ^ 2 = 16 ^ n * 2 ^ (2 * k) := by rw [mul_pow, h2a, h2b]
        rw [h1, h2]
        have h3 : 4 * 25 ^ n < 32 ^ n := Erdos117.four_mul_25_pow_lt_32_pow n hn
        have h4 : 32 ^ n = 16 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        have h5 : 2 ^ n ≤ 4 * 2 ^ (2 * k) := by
          calc 2 ^ n ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) h2k_ge
            _ = 4 * 2 ^ (2 * k) := by rw [pow_add]; ring
        have h6 : 4 * 25 ^ n < 4 * (16 ^ n * 2 ^ (2 * k)) := by
          calc 4 * 25 ^ n < 32 ^ n := h3
            _ = 16 ^ n * 2 ^ n := h4
            _ ≤ 16 ^ n * (4 * 2 ^ (2 * k)) := Nat.mul_le_mul_left _ h5
            _ = 4 * (16 ^ n * 2 ^ (2 * k)) := by ring
        omega
      by_contra hle
      push Not at hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have hreal : ((5 : ℝ) / 4) ^ n < (2 ^ k : ℕ) := by
      rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 ^ n)]
      exact_mod_cast (by simpa [mul_comm] using hnat : 5 ^ n < 2 ^ k * 4 ^ n)
    have hm_real : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  · -- Upper bound: m < 9^n
    have hm_le : m ≤ 8 ^ n := hm_min (8 ^ n) hcov8
    have hlt : 8 ^ n < 9 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hmlt : m < 9 ^ n := lt_of_le_of_lt hm_le hlt
    exact_mod_cast hmlt
