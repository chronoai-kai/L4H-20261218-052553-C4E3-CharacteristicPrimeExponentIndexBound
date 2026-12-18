import AbelianIndexPrime
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace CharacteristicExponent

open DihedralGroup Subgroup

abbrev SquareGroup := DihedralGroup 4

private def evenSubgroup : Subgroup SquareGroup where
  carrier := {g | g = r 0 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : SquareGroup,
        (a = r 0 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
        (b = r 0 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) →
        (a * b = r 0 ∨ a * b = r 2 ∨ a * b = sr 0 ∨ a * b = sr 2) := by
      decide +kernel
    exact fun {a b} => h a b
  inv_mem' := by
    have h : ∀ a : SquareGroup,
        (a = r 0 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
        (a⁻¹ = r 0 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = sr 2) := by
      decide +kernel
    exact fun {a} => h a

private def shiftReflection : SquareGroup ≃* SquareGroup where
  toFun
    | r i => r i
    | sr i => sr (i + 1)
  invFun
    | r i => r i
    | sr i => sr (i - 1)
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro (i | i) <;> simp
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, r.injEq, sr.injEq] <;> abel

private lemma evenSubgroup_card : Nat.card evenSubgroup = 4 := by
  let s : Finset SquareGroup := {r 0, r 2, sr 0, sr 2}
  have equal : (evenSubgroup : Set SquareGroup) = (s : Set SquareGroup) := by
    ext a
    change (_ ∨ _ ∨ _ ∨ _) ↔ a ∈ s
    simp [s]
  rw [show Nat.card evenSubgroup = Nat.card (s : Set SquareGroup) from
    Nat.card_congr (Set.equivOfEq equal)]
  change Nat.card ↥s = 4
  rw [Nat.card_eq_finsetCard]
  decide +kernel

private lemma evenSubgroup_exponent : Monoid.exponent evenSubgroup = 2 := by
  have member : (sr 0 : SquareGroup) ∈ evenSubgroup := Or.inr (Or.inr (Or.inl rfl))
  let x : evenSubgroup := ⟨sr 0, member⟩
  have order : orderOf x = 2 :=
    (orderOf_injective evenSubgroup.subtype evenSubgroup.subtype_injective x).symm.trans
      (orderOf_sr 0)
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro a
    have square : (a : SquareGroup) ^ 2 = 1 := by
      have ha : (a : SquareGroup) = r 0 ∨ (a : SquareGroup) = r 2 ∨
          (a : SquareGroup) = sr 0 ∨ (a : SquareGroup) = sr 2 := a.2
      rcases ha with h | h | h | h <;> rw [h] <;> decide +kernel
    exact Subtype.ext square
  · simpa only [order] using Monoid.order_dvd_exponent x

theorem square_group_hypotheses :
    IsPGroup 2 SquareGroup ∧
      ∃ H : Subgroup SquareGroup, Monoid.exponent H = 2 ∧ H.index = 2 := by
  refine ⟨IsPGroup.of_card (n := 3) ((DihedralGroup.nat_card (n := 4)).trans (by decide)), evenSubgroup,
    evenSubgroup_exponent, ?_⟩
  have cardIndex := evenSubgroup.card_mul_index
  rw [evenSubgroup_card, DihedralGroup.nat_card] at cardIndex
  omega

/-- Every characteristic exponent-two subgroup of the square group has index
at least four. A reflection and its image under the shift multiply to a
rotation of order four. -/
theorem square_group_index_lower (K : Subgroup SquareGroup) (characteristic : K.Characteristic)
    (exponentTwo : Monoid.exponent K = 2) : 4 ≤ K.index := by
  have square {g : SquareGroup} (hg : g ∈ K) : g ^ 2 = 1 :=
    congrArg Subtype.val (exponentTwo ▸ Monoid.pow_exponent_eq_one (⟨g, hg⟩ : K))
  have member (g : K) : (g : SquareGroup) ∈ ({r 0, r 2} : Finset SquareGroup) := by
    obtain ⟨g, hg⟩ := g
    cases g with
    | r i =>
      have classify : ∀ i : ZMod 4,
          (r i : SquareGroup) ^ 2 = 1 → (r i : SquareGroup) ∈ ({r 0, r 2} : Finset SquareGroup) := by
        decide +kernel
      exact classify i (square hg)
    | sr i =>
      have shifted : (sr (i + 1) : SquareGroup) ∈ K :=
        characteristic_iff_le_comap.mp characteristic shiftReflection hg
      have product := square (K.mul_mem hg shifted)
      rw [sr_mul_sr, add_sub_cancel_left] at product
      exact False.elim ((show (r 1 : SquareGroup) ^ 2 ≠ 1 by decide +kernel) product)
  let s : Finset SquareGroup := {r 0, r 2}
  have atMostTwo : Nat.card K ≤ 2 := by
    let f : K → s := fun g => ⟨g, member g⟩
    have inj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : s => (x : SquareGroup)) h
    have bound := Nat.card_le_card_of_injective f inj
    rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe] at bound
    exact bound.trans (by decide +kernel)
  have cardIndex := K.card_mul_index
  rw [DihedralGroup.nat_card] at cardIndex
  nlinarith

/-- Four is the least bound in the frozen question at p = 2. -/
theorem indexTwoBound_iff (B : ℕ) :
    (∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G →
      (∃ H : Subgroup G, Monoid.exponent H = 2 ∧ H.index = 2) →
      ∃ K : Subgroup G, K.Characteristic ∧ Monoid.exponent K = 2 ∧ K.index ≤ B) ↔
    4 ≤ B := by
  constructor
  · intro every
    obtain ⟨K, char, exp, index⟩ :=
      every SquareGroup square_group_hypotheses.1 square_group_hypotheses.2
    exact (square_group_index_lower K char exp).trans index
  · intro bound G _ _ groupP h
    obtain ⟨K, char, exp, index⟩ := bounded_characteristic_at_two groupP h
    exact ⟨K, char, exp, index.trans bound⟩

end CharacteristicExponent

#print axioms CharacteristicExponent.square_group_hypotheses
#print axioms CharacteristicExponent.square_group_index_lower
#print axioms CharacteristicExponent.indexTwoBound_iff
