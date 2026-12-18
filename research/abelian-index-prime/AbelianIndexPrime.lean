import Target

namespace CharacteristicExponent

open Subgroup

/-- The central elements killed by the given power form a characteristic subgroup. -/
def centralPowerKernel (G : Type*) [Group G] (p : ℕ) : Subgroup G where
  carrier := {g | g ∈ center G ∧ g ^ p = 1}
  one_mem' := ⟨one_mem _, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha, hpa⟩ ⟨hb, hpb⟩
    have commutes : Commute a b := (mem_center_iff.mp hb) a
    exact ⟨(center G).mul_mem ha hb, by rw [commutes.mul_pow, hpa, hpb, mul_one]⟩
  inv_mem' := by
    rintro a ⟨ha, hpa⟩
    exact ⟨(center G).inv_mem ha, by rw [inv_pow, hpa, inv_one]⟩

theorem centralPowerKernel_characteristic (G : Type*) [Group G] (p : ℕ) :
    (centralPowerKernel G p).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro f g hg
  change f g ∈ center G ∧ (f g) ^ p = 1
  change g ∈ center G ∧ g ^ p = 1 at hg
  exact ⟨characteristic_iff_le_comap.mp (centerCharacteristic (G := G)) f hg.1,
    by rw [← map_pow, hg.2, map_one]⟩

theorem centralPowerKernel_exponent {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (groupP : IsPGroup p G) :
    Monoid.exponent (centralPowerKernel G p) = p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Nontrivial (center G) := groupP.center_nontrivial
  obtain ⟨n, hn, hcard⟩ := (groupP.to_subgroup (center G)).nontrivial_iff_card.mp inferInstance
  have hdiv : p ∣ Nat.card (center G) := by
    rw [hcard]
    exact dvd_pow_self p hn.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdiv
  have zpow : (z : G) ^ p = 1 := by
    have := congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp (show orderOf z ∣ p by rw [hz]))
    exact this
  let witness : centralPowerKernel G p := ⟨z, z.property, zpow⟩
  have worder : orderOf witness = p := by
    rw [← orderOf_injective (centralPowerKernel G p).subtype
      (centralPowerKernel G p).subtype_injective]
    change orderOf (z : G) = p
    exact (orderOf_injective (center G).subtype (center G).subtype_injective z).trans hz
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Subtype.ext x.property.2
  · simpa only [worder] using Monoid.order_dvd_exponent witness

/-- Two distinct abelian subgroups of prime index have central intersection. -/
theorem inf_le_center_of_abelian {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H J : Subgroup G} (hH : H.index = p) (hJ : J.index = p) (different : H ≠ J)
    (abelianH : ∀ a b : H, a * b = b * a) (abelianJ : ∀ a b : J, a * b = b * a) :
    H ⊓ J ≤ center G := by
  have supTop : H ⊔ J = ⊤ := by
    obtain one | same := (Nat.dvd_prime hp).mp
      (hH ▸ index_dvd_of_le (le_sup_left : H ≤ H ⊔ J))
    · exact index_eq_one.mp one
    · have h : H = H ⊔ J := eq_of_index_dvd_index le_sup_left (hH ▸ same ▸ dvd_rfl)
      have j : J = H ⊔ J := eq_of_index_dvd_index le_sup_right (hJ ▸ same ▸ dvd_rfl)
      exact False.elim (different (h.trans j.symm))
  intro g hg
  change g ∈ H ∧ g ∈ J at hg
  have hall : H ⊔ J ≤ centralizer ({g} : Set G) := by
    apply sup_le
    · intro a ha
      refine mem_centralizer_iff.mpr ?_
      intro b hb
      have eq : b = g := Set.mem_singleton_iff.mp hb
      subst b
      exact congrArg Subtype.val (abelianH ⟨g, hg.1⟩ ⟨a, ha⟩)
    · intro a ha
      refine mem_centralizer_iff.mpr ?_
      intro b hb
      have eq : b = g := Set.mem_singleton_iff.mp hb
      subst b
      exact congrArg Subtype.val (abelianJ ⟨g, hg.2⟩ ⟨a, ha⟩)
  rw [supTop] at hall
  exact mem_center_iff.mpr fun a =>
    (mem_centralizer_iff.mp (hall (mem_top a)) g (Set.mem_singleton g)).symm

/-- An abelian subgroup of exponent and index p gives the bound p² in
Khukhro's question. The ambient p-group need not be abelian. -/
theorem bounded_characteristic_of_abelian {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (groupP : IsPGroup p G) (H : Subgroup G)
    (hExp : Monoid.exponent H = p) (hIndex : H.index = p)
    (abelian : ∀ a b : H, a * b = b * a) :
    ∃ K : Subgroup G, K.Characteristic ∧ Monoid.exponent K = p ∧ K.index ≤ p * p := by
  by_cases hChar : H.Characteristic
  · exact ⟨H, hChar, hExp, hIndex ▸ Nat.le_mul_of_pos_right p hp.pos⟩
  · obtain ⟨f, changed⟩ := not_forall.mp (mt characteristic_iff_map_eq.mpr hChar)
    let J := H.map f.toMonoidHom
    have hJ : J.index = p := (index_map_equiv H f).trans hIndex
    let equiv : H ≃* J := H.equivMapOfInjective f.toMonoidHom f.injective
    have abelianJ (a b : J) : a * b = b * a := by
      obtain ⟨a, rfl⟩ := equiv.surjective a
      obtain ⟨b, rfl⟩ := equiv.surjective b
      rw [← map_mul, ← map_mul, abelian]
    have central := inf_le_center_of_abelian hp hIndex hJ (Ne.symm changed) abelian abelianJ
    have contain : H ⊓ J ≤ centralPowerKernel G p := by
      intro a ha
      have sq : (⟨a, ha.1⟩ : H) ^ p = 1 := hExp ▸ Monoid.pow_exponent_eq_one _
      exact ⟨central ha, congrArg Subtype.val sq⟩
    have : Nontrivial G := by
      by_contra! h
      have Htop : H = ⊤ := eq_top_iff.mpr fun g _ => h.elim g 1 ▸ H.one_mem
      exact hp.ne_one (hIndex.symm.trans (index_eq_one.mpr Htop))
    refine ⟨centralPowerKernel G p, centralPowerKernel_characteristic G p,
      centralPowerKernel_exponent hp groupP, (index_antitone contain).trans ?_⟩
    simpa only [hIndex, hJ] using (index_inf_le : (H ⊓ J).index ≤ H.index * J.index)

theorem bounded_characteristic_at_two {G : Type*} [Group G] [Finite G]
    (groupP : IsPGroup 2 G)
    (existsH : ∃ H : Subgroup G, Monoid.exponent H = 2 ∧ H.index = 2) :
    ∃ K : Subgroup G, K.Characteristic ∧ Monoid.exponent K = 2 ∧ K.index ≤ 4 := by
  obtain ⟨H, hExp, hIndex⟩ := existsH
  apply bounded_characteristic_of_abelian Nat.prime_two groupP H hExp hIndex
  have invSelf (x : H) : x⁻¹ = x := by
    have sq : x ^ 2 = 1 := hExp ▸ Monoid.pow_exponent_eq_one x
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using sq)
  intro a b
  calc
    a * b = (a * b)⁻¹ := (invSelf _).symm
    _ = b * a := by rw [mul_inv_rev, invSelf b, invSelf a]

end CharacteristicExponent

#print axioms CharacteristicExponent.bounded_characteristic_of_abelian
#print axioms CharacteristicExponent.bounded_characteristic_at_two
