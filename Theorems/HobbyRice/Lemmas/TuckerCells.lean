import Mathlib

/-!
# Tucker's lemma, combinatorial core: cells (Euler)

Tracking issue TuriMath/hobby-rice-theorem#4.

We work with the barycentric subdivision of the cubical grid on `[-m, m]^n`.  A *cell* is a vector
`c : Fin n → ℤ` of doubled coordinates: an even entry `2a` is the grid point `a`, an odd entry
`2a+1` is the open unit edge `(a, a+1)`.  `cle a b` says `a` is a face of `b`.
-/

open Finset

namespace TuriMath.HobbyRice.TC

variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n → ℤ

/-- `a` is a face of `b`: each coordinate is equal, or an even (point) coordinate is an endpoint of an
odd (edge) coordinate. -/
def cle (a b : Cell n) : Prop :=
  ∀ i, a i = b i ∨ (a i % 2 = 0 ∧ (b i = a i + 1 ∨ b i = a i - 1))

/-- The dimension of the cell: the number of odd (edge) coordinates. -/
def rk (c : Cell n) : ℕ := (univ.filter fun i => c i % 2 = 1).card

/-- Signed support of a cell: `(i, true)` for `c i > 0`, `(i, false)` for `c i < 0`. -/
def sgn (c : Cell n) : Finset (Fin n × Bool) :=
  univ.filter fun p => (p.2 = true ∧ 0 < c p.1) ∨ (p.2 = false ∧ c p.1 < 0)

theorem mem_sgn {c : Cell n} {p : Fin n × Bool} :
    p ∈ sgn c ↔ (p.2 = true ∧ 0 < c p.1) ∨ (p.2 = false ∧ c p.1 < 0) := by
  simp [sgn]

theorem cle_refl (a : Cell n) : cle a a := fun _ => Or.inl rfl

theorem cle_trans {a b c : Cell n} (h1 : cle a b) (h2 : cle b c) : cle a c := by
  intro i
  have := h1 i
  have := h2 i
  omega

theorem cle_antisymm {a b : Cell n} (h1 : cle a b) (h2 : cle b a) : a = b := by
  funext i
  have := h1 i
  have := h2 i
  omega

theorem rk_add_card {a b : Cell n} (h : cle a b) :
    rk b = rk a + (univ.filter fun i => a i ≠ b i).card := by
  unfold rk
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    have := h i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    have := h i
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

theorem rk_le {a b : Cell n} (h : cle a b) : rk a ≤ rk b := by
  rw [rk_add_card h]; omega

theorem eq_of_cle_of_rk {a b : Cell n} (h : cle a b) (hr : rk b ≤ rk a) : a = b := by
  have h1 := rk_add_card h
  have h0 : (univ.filter fun i => a i ≠ b i).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  funext i
  have := h0 (mem_univ i)
  simpa using this

theorem rk_lt {a b : Cell n} (h : cle a b) (hne : a ≠ b) : rk a < rk b := by
  by_contra hh
  exact hne (eq_of_cle_of_rk h (not_lt.mp hh))

theorem sgn_mono {a b : Cell n} (h : cle a b) : sgn a ⊆ sgn b := by
  rintro ⟨i, s⟩ hp
  rw [mem_sgn] at hp ⊢
  have := h i
  cases s <;> simp at hp ⊢ <;> omega

theorem rk_le_card_sgn (c : Cell n) : rk c ≤ (sgn c).card := by
  unfold rk
  apply Finset.card_le_card_of_injOn (fun i => (i, decide (0 < c i)))
  · intro i hi
    have hi' : c i % 2 = 1 := by simpa using hi
    show (i, decide (0 < c i)) ∈ sgn c
    rw [mem_sgn]
    by_cases h : 0 < c i
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, false_and, false_or, true_and]
      omega
  · intro i _ j _ h
    simpa using congrArg Prod.fst h


/-! ### Chains (simplices of the barycentric subdivision) -/

/-- A simplex: a set of pairwise comparable cells. -/
def IsCh (σ : Finset (Cell n)) : Prop := ∀ a ∈ σ, ∀ b ∈ σ, cle a b ∨ cle b a

/-- The signed support of a simplex. -/
def SS (σ : Finset (Cell n)) : Finset (Fin n × Bool) := σ.biUnion sgn

theorem mem_SS {σ : Finset (Cell n)} {p : Fin n × Bool} : p ∈ SS σ ↔ ∃ c ∈ σ, p ∈ sgn c := by
  simp [SS]

theorem SS_mono {σ ρ : Finset (Cell n)} (h : σ ⊆ ρ) : SS σ ⊆ SS ρ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem IsCh.mono {σ ρ : Finset (Cell n)} (h : IsCh ρ) (hs : σ ⊆ ρ) : IsCh σ :=
  fun a ha b hb => h a (hs ha) b (hs hb)

theorem IsCh.rk_injOn {σ : Finset (Cell n)} (h : IsCh σ) : Set.InjOn rk (σ : Set (Cell n)) := by
  intro a ha b hb hab
  rcases h a ha b hb with h1 | h1
  · exact eq_of_cle_of_rk h1 hab.ge
  · exact (eq_of_cle_of_rk h1 hab.le).symm

theorem IsCh.exists_top {σ : Finset (Cell n)} (h : IsCh σ) (hne : σ.Nonempty) :
    ∃ t ∈ σ, ∀ a ∈ σ, cle a t := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image σ rk hne
  refine ⟨t, ht, fun a ha => ?_⟩
  rcases h a ha t ht with h1 | h1
  · exact h1
  · have := eq_of_cle_of_rk h1 (hmax a ha)
    rw [this]; exact cle_refl _

theorem IsCh.below {σ : Finset (Cell n)} (h : IsCh σ) {x a : Cell n} (hx : x ∈ σ) (ha : a ∈ σ)
    (hr : rk x ≤ rk a) : cle x a := by
  rcases h x hx a ha with h1 | h1
  · exact h1
  · have := eq_of_cle_of_rk h1 hr
    rw [this]; exact cle_refl _

theorem SS_eq_top {σ : Finset (Cell n)} {t : Cell n} (ht : t ∈ σ) (hall : ∀ a ∈ σ, cle a t) :
    SS σ = sgn t := by
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨c, hc, hpc⟩ := mem_SS.mp hp
    exact sgn_mono (hall c hc) hpc
  · intro p hp
    exact mem_SS.mpr ⟨t, ht, hp⟩

theorem IsCh.rk_le_SS {σ : Finset (Cell n)} (h : IsCh σ) (hne : σ.Nonempty) {a : Cell n}
    (ha : a ∈ σ) : rk a ≤ (SS σ).card := by
  obtain ⟨t, ht, hall⟩ := h.exists_top hne
  rw [SS_eq_top ht hall]
  exact (rk_le (hall a ha)).trans (rk_le_card_sgn t)

theorem IsCh.card_le_SS {σ : Finset (Cell n)} (h : IsCh σ) (hne : σ.Nonempty) :
    σ.card ≤ (SS σ).card + 1 := by
  have hinj : (σ.image rk).card = σ.card := Finset.card_image_of_injOn h.rk_injOn
  have hsub : σ.image rk ⊆ Finset.range ((SS σ).card + 1) := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.rk_le_SS hne ha))
  have := Finset.card_le_card hsub
  simp only [Finset.card_range] at this
  omega

end TuriMath.HobbyRice.TC
