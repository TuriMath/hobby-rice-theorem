import Mathlib

/-!
# Tucker's lemma, combinatorial core: label counting (Euler)

Pure finite combinatorics about a labelling `lab : β → α` of a finite set `ρ`; no geometry.
-/

open Finset

namespace TuriMath.HobbyRice.TC

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem image_erase_of_injOn (ρ : Finset β) (lab : β → α) (hinj : Set.InjOn lab ρ) {c : β}
    (hc : c ∈ ρ) : (ρ.erase c).image lab = (ρ.image lab).erase (lab c) := by
  ext y
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨x, ⟨hxc, hx⟩, rfl⟩
    exact ⟨fun h => hxc (hinj hx hc h), x, hx, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hy (by rw [h]), hx⟩, rfl⟩

/-- If the labels of `ρ` are all distinct and `U` misses exactly one of them, exactly one element's
removal leaves the label set `U`. -/
theorem degA_one (ρ : Finset β) (lab : β → α) (U : Finset α) (hU : U ⊆ ρ.image lab)
    (hc : ρ.card = U.card + 1) (hl : (ρ.image lab).card = U.card + 1) :
    (ρ.filter fun c => (ρ.erase c).image lab = U).card = 1 := by
  have hinj : Set.InjOn lab ρ := Finset.card_image_iff.mp (hl.trans hc.symm)
  have hd : (ρ.image lab \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hU]; omega
  obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp hd
  have hℓmem : ℓ ∈ ρ.image lab \ U := by rw [hℓ]; exact mem_singleton_self _
  rw [mem_sdiff] at hℓmem
  obtain ⟨c0, hc0, hc0ℓ⟩ := mem_image.mp hℓmem.1
  have key : ∀ x ∈ ρ, ((ρ.erase x).image lab = U ↔ x = c0) := by
    intro x hx
    rw [image_erase_of_injOn ρ lab hinj hx]
    constructor
    · intro h
      have hxU : lab x ∉ U := by
        rw [← h]; exact fun h' => (mem_erase.mp h').1 rfl
      have : lab x ∈ ρ.image lab \ U := mem_sdiff.mpr ⟨mem_image_of_mem _ hx, hxU⟩
      rw [hℓ, mem_singleton] at this
      exact hinj hx hc0 (this.trans hc0ℓ.symm)
    · rintro rfl
      ext y
      simp only [mem_erase]
      constructor
      · rintro ⟨hy, hyL⟩
        by_contra hyU
        have : y ∈ ρ.image lab \ U := mem_sdiff.mpr ⟨hyL, hyU⟩
        rw [hℓ, mem_singleton] at this
        exact hy (this.trans hc0ℓ.symm)
      · intro hy
        refine ⟨?_, hU hy⟩
        rintro rfl
        exact hℓmem.2 (hc0ℓ ▸ hy)
  rw [Finset.card_eq_one]
  refine ⟨c0, ?_⟩
  ext x
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, h⟩; exact (key x hx).mp h
  · rintro rfl; exact ⟨hc0, (key _ hc0).mpr rfl⟩

/-- If `ρ` has one more element than it has labels, exactly two removals keep the label set. -/
theorem degA_two (ρ : Finset β) (lab : β → α)
    (hc : ρ.card = (ρ.image lab).card + 1) :
    (ρ.filter fun c => (ρ.erase c).image lab = ρ.image lab).card = 2 := by
  have hnot : ¬ Set.InjOn lab ρ := fun h => by
    have := Finset.card_image_of_injOn h; omega
  simp only [Set.InjOn, not_forall] at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  -- after erasing `x`, the labels are still all of them
  have hsurj : (ρ.erase x).image lab = ρ.image lab := by
    ext z
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hwx : w = x
      · subst hwx; exact ⟨y, ⟨fun h => hne h.symm, hy⟩, hxy.symm⟩
      · exact ⟨w, ⟨hwx, hw⟩, rfl⟩
  have hinj : Set.InjOn lab (ρ.erase x : Finset β) := by
    apply Finset.card_image_iff.mp
    rw [hsurj, Finset.card_erase_of_mem hx]; omega
  have hmem : ∀ z ∈ ρ, ((ρ.erase z).image lab = ρ.image lab ↔ z = x ∨ z = y) := by
    intro z hz
    constructor
    · intro h
      by_contra hzz
      push Not at hzz
      -- the label of z must be attained by another element
      have hzl : lab z ∈ (ρ.erase z).image lab := by rw [h]; exact mem_image_of_mem _ hz
      obtain ⟨w, hw, hwz⟩ := mem_image.mp hzl
      rw [mem_erase] at hw
      by_cases hwx : w = x
      · subst hwx
        have hzx : z ∈ ρ.erase w := mem_erase.mpr ⟨hzz.1, hz⟩
        have hyx : y ∈ ρ.erase w := mem_erase.mpr ⟨fun h => hne h.symm, hy⟩
        exact hzz.2 (hinj hzx hyx (hwz.symm.trans hxy))
      · have hzx : z ∈ ρ.erase x := mem_erase.mpr ⟨hzz.1, hz⟩
        have hwx' : w ∈ ρ.erase x := mem_erase.mpr ⟨hwx, hw.2⟩
        exact hw.1 (hinj hwx' hzx hwz)
    · intro h
      rcases h with rfl | rfl
      · exact hsurj
      · ext u
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          by_cases hwz : w = z
          · subst hwz; exact ⟨x, ⟨hne, hx⟩, hxy⟩
          · exact ⟨w, ⟨hwz, hw⟩, rfl⟩
  have : (ρ.filter fun c => (ρ.erase c).image lab = ρ.image lab) = {x, y} := by
    ext z
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, h⟩; exact (hmem z hz).mp h
    · intro h
      have hz : z ∈ ρ := by rcases h with rfl | rfl <;> assumption
      exact ⟨hz, (hmem z hz).mpr h⟩
  rw [this, Finset.card_pair hne]

end TuriMath.HobbyRice.TC
