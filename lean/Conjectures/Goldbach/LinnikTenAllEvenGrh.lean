import Mathlib
import Conjectures.Goldbach.LinnikTenAllRangeReduction
import Conjectures.Goldbach.LinnikTenBinaryBridge
import Conjectures.Goldbach.LinnikTenHighRangeReduction
import Conjectures.Goldbach.LinnikShortIntervalBridgeWide
import Conjectures.Goldbach.ShortIntervalFourFifthsGrh
import Conjectures.Goldbach.LinnikTenSlabRangeGrh
import Conjectures.Goldbach.LinnikTenTailRangeGrh

-- All even numbers from 24: the case split LinnikTenAllRangeReduction applied to the binary bridge and to the
-- high range (LinnikTenHighRangeReduction with the bridge, the short-interval result, the slab and the tail),
-- all modules of this repository:
-- Conjectures.Goldbach.LinnikTenAllRangeReduction (accors, commit 299b081a15b9e4d90da7f7ba0aa81abbdbb179c8)
-- Conjectures.Goldbach.LinnikTenBinaryBridge (kewang0622, commit 19387d92d5957d34220ba8de4506b37d251b0949)
-- Conjectures.Goldbach.LinnikTenHighRangeReduction (yanze6767, commit 6004e5d1c1694d004457f96010a1f65d6a396806)
-- Conjectures.Goldbach.LinnikShortIntervalBridgeWide (kewang0622, commit 7f545f1fea6408d40ab246af5c3c7e2701b49e72)
-- Conjectures.Goldbach.ShortIntervalFourFifthsGrh (helpmeeadice, commit 48577304ff1f88c7183472f6021d6930dec1fe8f)
-- Conjectures.Goldbach.LinnikTenSlabRangeGrh (kyndexx, commit 32893cc96b6dcadcd07e81c03c7ed1d5bc00caac)
-- Conjectures.Goldbach.LinnikTenTailRangeGrh (infinityedge01, commit 5434804ef9bec40816ca6d4a1642182a5bdf5615)
-- Nothing else is new here.

theorem Conjectures.Goldbach.LinnikTenAllEvenGrh :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 24 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 10 → ℕ, N = p + q + ∑ i : Fin 10, 2 ^ (a i + 1))) :=
  Conjectures.Goldbach.LinnikTenAllRangeReduction Conjectures.Goldbach.LinnikTenBinaryBridge
    (Conjectures.Goldbach.LinnikTenHighRangeReduction Conjectures.Goldbach.LinnikShortIntervalBridgeWide
    Conjectures.Goldbach.ShortIntervalFourFifthsGrh Conjectures.Goldbach.LinnikTenSlabRangeGrh
    Conjectures.Goldbach.LinnikTenTailRangeGrh)
