import Mathlib
import Conjectures.Goldbach.LinnikTenHighRangeReduction
import Conjectures.Goldbach.LinnikShortIntervalBridgeWide
import Conjectures.Goldbach.ShortIntervalFourFifthsGrh
import Conjectures.Goldbach.LinnikTenSlabRangeGrh
import Conjectures.Goldbach.LinnikTenTailRangeGrh

-- The high range is the case split LinnikTenHighRangeReduction applied to the doubled-window bridge,
-- the four-fifths short-interval result, the slab range and the tail range, all modules of this repository:
-- Conjectures.Goldbach.LinnikTenHighRangeReduction (yanze6767, commit 6004e5d1c1694d004457f96010a1f65d6a396806)
-- Conjectures.Goldbach.LinnikShortIntervalBridgeWide (kewang0622, commit 7f545f1fea6408d40ab246af5c3c7e2701b49e72)
-- Conjectures.Goldbach.ShortIntervalFourFifthsGrh (helpmeeadice, commit 48577304ff1f88c7183472f6021d6930dec1fe8f)
-- Conjectures.Goldbach.LinnikTenSlabRangeGrh (kyndexx, commit 32893cc96b6dcadcd07e81c03c7ed1d5bc00caac)
-- Conjectures.Goldbach.LinnikTenTailRangeGrh (infinityedge01, commit 5434804ef9bec40816ca6d4a1642182a5bdf5615)
-- Nothing else is new here.

theorem Conjectures.Goldbach.LinnikTenHighRangeGrh :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 11 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 10 → ℕ, N = p + q + ∑ i : Fin 10, 2 ^ (a i + 1))) :=
  Conjectures.Goldbach.LinnikTenHighRangeReduction Conjectures.Goldbach.LinnikShortIntervalBridgeWide
    Conjectures.Goldbach.ShortIntervalFourFifthsGrh Conjectures.Goldbach.LinnikTenSlabRangeGrh
    Conjectures.Goldbach.LinnikTenTailRangeGrh
