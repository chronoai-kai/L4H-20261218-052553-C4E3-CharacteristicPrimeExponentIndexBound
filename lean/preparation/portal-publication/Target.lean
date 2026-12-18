import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ,
    ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      (∃ H : Subgroup G, Monoid.exponent H = p ∧ H.index = p) →
      ∃ K : Subgroup G, K.Characteristic ∧ Monoid.exponent K = p ∧ K.index ≤ B