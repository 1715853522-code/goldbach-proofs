import GRHCompact.Lib.Weil.MixedModel.HyperbolicSpace
import GRHCompact.Lib.Weil.MixedModel.NameWeilAction

noncomputable section
section
attribute [-simp] map_add map_mul Set.compl_union
open MeasureTheory Matrix stdLattice Prod Finset IsIntMatrix RingHom Complex MatMul
open scoped Pointwise
variable {E n n₀ p : Type _} [Field E] [CMType E] [WeilData E] [Fintype n] {s : n → ℤˣ} [Fintype n₀]
  [Fintype p] {s₀ : n₀ → ℤˣ} (S : Set (FinPlace E))

example (x : p → 𝔸f E) (hx : ∀ i, idem (Sᶜ ∩ (star S)ᶜ) * x i = x i - idem S.conjClosure * x i) :
    idem (Sᶜ ∩ (star S)ᶜ) • x = x - idem S.conjClosure • x := by
  funext i; simpa using hx i

example (x : p → 𝔸f E) (hx : ∀ i, idem (Sᶜ ∩ (star S)ᶜ) * x i = x i - idem S.conjClosure * x i) :
    True := by
  have hx3 : idem (Sᶜ ∩ (star S)ᶜ) • x = x - idem S.conjClosure • x := by
    funext i; simpa using hx i
  trivial
end
