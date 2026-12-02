import Mathlib
import Theorems.HobbyRice.Lemmas.TuckerFill

/-!
# Tucker's lemma, combinatorial core: counting the cofacets (Euler)

The grid box `[-m, m]^n` in doubled coordinates, the boundary, and the count of the cells that
complete a simplex.
-/

open Finset
open scoped Classical

namespace TuriMath.HobbyRice.TC

variable {n : ℕ}

def inBox (m : ℕ) (c : Cell n) : Prop := ∀ i, -(2 * (m : ℤ)) ≤ c i ∧ c i ≤ 2 * (m : ℤ)

/-- The cell lies in the boundary of the cube. -/
def bdry (m : ℕ) (c : Cell n) : Prop := ∃ i, c i = 2 * (m : ℤ) ∨ c i = -(2 * (m : ℤ))

noncomputable def boxF (n m : ℕ) : Finset (Cell n) :=
  Fintype.piFinset fun _ => Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))

theorem mem_boxF {m : ℕ} {c : Cell n} : c ∈ boxF n m ↔ inBox m c := by
  simp [boxF, Fintype.mem_piFinset, inBox]

theorem inBox_of_cle {m : ℕ} {a b : Cell n} (h : cle a b) (hb : inBox m b) : inBox m a := by
  intro i
  have := h i
  have := hb i
  omega

theorem bdry_of_cle {m : ℕ} {a b : Cell n} (h : cle a b) (hb : bdry m b) : bdry m a := by
  obtain ⟨i, hi⟩ := hb
  refine ⟨i, ?_⟩
  have := h i
  omega

/-- The cells that complete `σ` to a simplex with signed support `U`. -/
noncomputable def Fill (m : ℕ) (σ : Finset (Cell n)) (U : Finset (Fin n × Bool)) : Finset (Cell n) :=
  (boxF n m).filter fun c => c ∉ σ ∧ IsCh (insert c σ) ∧ SS (insert c σ) = U

theorem mem_Fill {m : ℕ} {σ : Finset (Cell n)} {U : Finset (Fin n × Bool)} {c : Cell n} :
    c ∈ Fill m σ U ↔ inBox m c ∧ c ∉ σ ∧ IsCh (insert c σ) ∧ SS (insert c σ) = U := by
  simp [Fill, mem_boxF]

theorem SS_insert (σ : Finset (Cell n)) (c : Cell n) : SS (insert c σ) = sgn c ∪ SS σ := by
  ext p; simp [mem_SS]

/-- A chain of `k` cells whose ranks are `≤ k` misses exactly one rank `r ≤ k`. -/
theorem exists_missing {σ : Finset (Cell n)} {k : ℕ} (hch : IsCh σ) (hcard : σ.card = k)
    (hrk : ∀ x ∈ σ, rk x ≤ k) :
    ∃ r, r ≤ k ∧ (∀ x ∈ σ, rk x ≠ r) ∧ ∀ j, j ≤ k → j ≠ r → ∃ x ∈ σ, rk x = j := by
  have hinj : (σ.image rk).card = k := by
    rw [Finset.card_image_of_injOn hch.rk_injOn, hcard]
  have hsub : σ.image rk ⊆ range (k + 1) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hrk x hx))
  have hd : (range (k + 1) \ σ.image rk).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]; simp [hinj]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hd
  have hrm : r ∈ range (k + 1) \ σ.image rk := by rw [hr]; exact mem_singleton_self r
  rw [mem_sdiff, mem_range] at hrm
  refine ⟨r, by omega, fun x hx h => hrm.2 (mem_image.mpr ⟨x, hx, h⟩), fun j hj hjr => ?_⟩
  by_contra hno
  push Not at hno
  have : j ∈ range (k + 1) \ σ.image rk := by
    rw [mem_sdiff, mem_range]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact hno x hx rfl
  rw [hr, mem_singleton] at this
  exact hjr this


theorem fill_rank {m k : ℕ} {σ : Finset (Cell n)} {U : Finset (Fin n × Bool)} (hch : IsCh σ)
    (hU : U.card = k) {r : ℕ} (hr_all : ∀ j, j ≤ k → j ≠ r → ∃ x ∈ σ, rk x = j)
    (hr_le : r ≤ k) {c : Cell n} (hc : c ∈ Fill m σ U) : rk c = r := by
  obtain ⟨_, hcσ, hchρ, hS⟩ := mem_Fill.mp hc
  have hle : rk c ≤ k := by
    have := hchρ.rk_le_SS (Finset.insert_nonempty c σ) (mem_insert_self c σ)
    rw [hS, hU] at this; exact this
  by_contra hne
  obtain ⟨x, hx, hxr⟩ := hr_all (rk c) hle hne
  have := hchρ.rk_injOn (x₁ := x) (x₂ := c) (mem_insert_of_mem hx) (mem_insert_self c σ) hxr
  exact hcσ (this ▸ hx)

theorem mem_Fill_of {m : ℕ} {σ : Finset (Cell n)} {U : Finset (Fin n × Bool)} {c : Cell n}
    (hch : IsCh σ) (hbox : inBox m c) {r : ℕ} (hrc : rk c = r) (hr_ne : ∀ x ∈ σ, rk x ≠ r)
    (hlow : ∀ x ∈ σ, rk x < r → cle x c) (hhigh : ∀ x ∈ σ, r < rk x → cle c x)
    (hS : SS (insert c σ) = U) : c ∈ Fill m σ U := by
  have hcσ : c ∉ σ := fun h => hr_ne c h hrc
  refine mem_Fill.mpr ⟨hbox, hcσ, ?_, hS⟩
  intro x hx y hy
  rw [mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact Or.inl (cle_refl _)
  · have := hr_ne y hy
    rcases lt_or_gt_of_ne this with h | h
    · exact Or.inr (hlow y hy (by omega))
    · exact Or.inl (hhigh y hy (by omega))
  · have := hr_ne x hx
    rcases lt_or_gt_of_ne this with h | h
    · exact Or.inl (hlow x hx (by omega))
    · exact Or.inr (hhigh x hx (by omega))
  · exact hch x hx y hy

theorem SS_insert_of_sub {σ : Finset (Cell n)} {c b : Cell n} (hb : b ∈ σ) (h : cle c b) :
    SS (insert c σ) = SS σ := by
  rw [SS_insert]
  apply Finset.union_eq_right.mpr
  intro p hp
  exact mem_SS.mpr ⟨b, hb, sgn_mono h hp⟩

theorem fill_mid {m : ℕ} {σ : Finset (Cell n)} {U : Finset (Fin n × Bool)}
    (hbox : ∀ x ∈ σ, inBox m x) (hch : IsCh σ) (hSU : SS σ = U) {r : ℕ}
    (hr_ne : ∀ x ∈ σ, rk x ≠ r) (hrank : ∀ c ∈ Fill m σ U, rk c = r)
    {a b : Cell n} (ha : a ∈ σ) (hb : b ∈ σ) (hra : rk a + 1 = r) (hrb : rk b = r + 1) :
    (Fill m σ U).card = 2 := by
  have hab : cle a b := hch.below ha hb (by omega)
  obtain ⟨c₁, c₂, hne, hiff⟩ := diamond hab (by omega)
  have : Fill m σ U = {c₁, c₂} := by
    ext c
    rw [mem_insert, mem_singleton]
    constructor
    · intro hc
      have hrc := hrank c hc
      have hcomp := (mem_Fill.mp hc).2.2.1
      have h1 : cle a c := by
        rcases hcomp a (mem_insert_of_mem ha) c (mem_insert_self c σ) with h | h
        · exact h
        · have := rk_le h; omega
      have h2 : cle c b := by
        rcases hcomp c (mem_insert_self c σ) b (mem_insert_of_mem hb) with h | h
        · exact h
        · have := rk_le h; omega
      exact (hiff c).mp ⟨h1, h2, by omega⟩
    · intro h
      obtain ⟨hac, hcb, hrc⟩ := (hiff c).mpr h
      refine mem_Fill_of hch (inBox_of_cle hcb (hbox b hb)) (r := r) (by omega) hr_ne ?_ ?_ ?_
      · intro x hx hxr
        exact cle_trans (hch.below hx ha (by omega)) hac
      · intro x hx hxr
        exact cle_trans hcb (hch.below hb hx (by omega))
      · rw [SS_insert_of_sub hb hcb, hSU]
  rw [this, Finset.card_pair hne]

theorem fill_bottom {m : ℕ} {σ : Finset (Cell n)} {U : Finset (Fin n × Bool)}
    (hbox : ∀ x ∈ σ, inBox m x) (hch : IsCh σ) (hSU : SS σ = U)
    (hr_ne : ∀ x ∈ σ, rk x ≠ 0) (hrank : ∀ c ∈ Fill m σ U, rk c = 0)
    {b : Cell n} (hb : b ∈ σ) (hrb : rk b = 1) :
    (Fill m σ U).card = 2 := by
  obtain ⟨c₁, c₂, hne, hiff⟩ := below_vertices hrb
  have : Fill m σ U = {c₁, c₂} := by
    ext c
    rw [mem_insert, mem_singleton]
    constructor
    · intro hc
      have hrc := hrank c hc
      have hcomp := (mem_Fill.mp hc).2.2.1
      have h2 : cle c b := by
        rcases hcomp c (mem_insert_self c σ) b (mem_insert_of_mem hb) with h | h
        · exact h
        · have := rk_le h; omega
      exact (hiff c).mp ⟨h2, hrc⟩
    · intro h
      obtain ⟨hcb, hrc⟩ := (hiff c).mpr h
      refine mem_Fill_of hch (inBox_of_cle hcb (hbox b hb)) (r := 0) hrc hr_ne ?_ ?_ ?_
      · intro x hx hxr; omega
      · intro x hx hxr
        exact cle_trans hcb (hch.below hb hx (by omega))
      · rw [SS_insert_of_sub hb hcb, hSU]
  rw [this, Finset.card_pair hne]


/-! ### The top regime: covers of the top cell -/

theorem card_sgn (c : Cell n) : (sgn c).card = (univ.filter fun i => c i ≠ 0).card := by
  have : sgn c = (univ.filter fun i => c i ≠ 0).image (fun i => (i, decide (0 < c i))) := by
    ext ⟨i, s⟩
    simp only [mem_sgn, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨i, by omega, rfl, by simp [h]⟩
      · exact ⟨i, by omega, rfl, by simp; omega⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      by_cases h : 0 < c j
      · left; simp [h]
      · right; simp [h]; omega
  rw [this, Finset.card_image_of_injective]
  intro i j h
  simpa using congrArg Prod.fst h

theorem mem_sgn_update {t : Cell n} {j : Fin n} {v : ℤ} {p : Fin n × Bool} :
    p ∈ sgn (Function.update t j v) ↔
      (p.1 = j ∧ ((p.2 = true ∧ 0 < v) ∨ (p.2 = false ∧ v < 0))) ∨ (p.1 ≠ j ∧ p ∈ sgn t) := by
  rw [mem_sgn, mem_sgn]
  by_cases h : p.1 = j
  · simp [h]
  · simp [h, Function.update_of_ne h]

theorem inBox_update {m : ℕ} {t : Cell n} {j : Fin n} {v : ℤ} (ht : inBox m t)
    (hv : -(2 * (m : ℤ)) ≤ v ∧ v ≤ 2 * (m : ℤ)) : inBox m (Function.update t j v) := by
  intro i
  by_cases h : i = j
  · subst h; simpa using hv
  · simpa [h] using ht i

/-- Covers of the top cell inside the box, with a given signed support. -/
theorem fill_top_char {m : ℕ} {σ : Finset (Cell n)} {U : Finset (Fin n × Bool)}
    (hbox : ∀ x ∈ σ, inBox m x) (hch : IsCh σ) {t : Cell n} (ht : t ∈ σ)
    (hall : ∀ x ∈ σ, cle x t) (hSt : SS σ = sgn t) (hSU : sgn t ⊆ U) {r : ℕ}
    (hr_ne : ∀ x ∈ σ, rk x ≠ r) (hrank : ∀ c ∈ Fill m σ U, rk c = r) (hrt : rk t + 1 = r) (c : Cell n) :
    c ∈ Fill m σ U ↔ inBox m c ∧ rk c = r ∧ cle t c ∧ sgn c = U := by
  constructor
  · intro hc
    obtain ⟨hbc, hcσ, hchρ, hS⟩ := mem_Fill.mp hc
    have hrc := hrank c hc
    have hcle : cle t c := by
      rcases hchρ t (mem_insert_of_mem ht) c (mem_insert_self c σ) with h | h
      · exact h
      · have := rk_le h; omega
    refine ⟨hbc, hrc, hcle, ?_⟩
    rw [SS_insert, hSt, Finset.union_eq_left.mpr (sgn_mono hcle)] at hS
    exact hS
  · rintro ⟨hbc, hrc, hcle, hsg⟩
    refine mem_Fill_of hch hbc hrc hr_ne ?_ ?_ ?_
    · intro x hx _
      exact cle_trans (hall x hx) hcle
    · intro x hx hxr
      have := rk_le (hall x hx)
      omega
    · rw [SS_insert, hSt, Finset.union_eq_left.mpr (sgn_mono hcle), hsg]


theorem exists_unique_even_nonzero {t : Cell n} {k : ℕ} (hs : (sgn t).card = k) (hrt : rk t + 1 = k) :
    ∃ j₀, t j₀ ≠ 0 ∧ t j₀ % 2 = 0 ∧ ∀ i, i ≠ j₀ → t i = 0 ∨ t i % 2 = 1 := by
  rw [card_sgn] at hs
  have hsub : (univ.filter fun i => t i % 2 = 1) ⊆ univ.filter fun i => t i ≠ 0 := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  have hd : ((univ.filter fun i => t i ≠ 0) \ (univ.filter fun i => t i % 2 = 1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    have : (univ.filter fun i => t i % 2 = 1).card = rk t := rfl
    omega
  obtain ⟨j₀, hj⟩ := Finset.card_eq_one.mp hd
  have hm : j₀ ∈ (univ.filter fun i => t i ≠ 0) \ (univ.filter fun i => t i % 2 = 1) := by
    rw [hj]; exact mem_singleton_self _
  simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hm
  refine ⟨j₀, hm.1, by omega, fun i hi => ?_⟩
  by_contra hne
  push Not at hne
  have : i ∈ (univ.filter fun i => t i ≠ 0) \ (univ.filter fun i => t i % 2 = 1) := by
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]; omega
  rw [hj, mem_singleton] at this
  exact hi this

theorem cov_tight {m k : ℕ} (hm : 1 ≤ m) {t : Cell n} (htb : inBox m t) {U : Finset (Fin n × Bool)}
    (hsU : sgn t = U) (hU : U.card = k) (hrt : rk t + 1 = k) :
    ((boxF n m).filter fun c => rk c = k ∧ cle t c ∧ sgn c = U).card = if bdry m t then 1 else 2 := by
  subst hsU
  obtain ⟨j₀, hj0, hj0e, hoth⟩ := exists_unique_even_nonzero hU hrt
  have hjb := htb j₀
  have hchar : ∀ c, c ∈ (boxF n m).filter (fun c => rk c = k ∧ cle t c ∧ sgn c = sgn t) ↔
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ -(2 * (m : ℤ)) ≤ t j₀ + ε ∧ t j₀ + ε ≤ 2 * (m : ℤ) ∧
        c = Function.update t j₀ (t j₀ + ε) := by
    intro c
    simp only [mem_filter, mem_boxF]
    constructor
    · rintro ⟨hbc, hrc, hcle, hsg⟩
      obtain ⟨j, ε, hε, hjev, rfl⟩ := cover_iff hcle (by omega)
      have hjne : t j ≠ 0 := by
        intro h0
        have hmem : (j, decide (0 < ε)) ∈ sgn (Function.update t j (t j + ε)) := by
          rw [mem_sgn_update]; left
          refine ⟨rfl, ?_⟩
          rcases hε with rfl | rfl <;> simp [h0]
        rw [hsg, mem_sgn] at hmem
        rcases hε with rfl | rfl <;> simp [h0] at hmem
      have hjj : j = j₀ := by
        by_contra hne
        rcases hoth j hne with h | h <;> omega
      subst hjj
      have := hbc j
      simp at this
      exact ⟨ε, hε, this.1, this.2, rfl⟩
    · rintro ⟨ε, hε, hlo, hhi, rfl⟩
      obtain ⟨h1, h2⟩ := cle_update_cover t j₀ ε hε hj0e
      refine ⟨inBox_update htb ⟨hlo, hhi⟩, by omega, h1, ?_⟩
      ext ⟨i, b⟩
      rw [mem_sgn_update]
      by_cases hij : i = j₀
      · subst hij
        rw [mem_sgn]
        cases b <;> simp <;> rcases hε with rfl | rfl <;> omega
      · simp [hij]
  have hbd : bdry m t ↔ t j₀ = 2 * (m : ℤ) ∨ t j₀ = -(2 * (m : ℤ)) := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i = j₀
      · subst hij; exact hi
      · rcases hoth i hij with h | h <;> omega
    · intro h; exact ⟨j₀, h⟩
  by_cases h1 : t j₀ = 2 * (m : ℤ)
  · have hb : bdry m t := hbd.mpr (Or.inl h1)
    rw [if_pos hb, Finset.card_eq_one]
    refine ⟨Function.update t j₀ (t j₀ + -1), ?_⟩
    ext c
    rw [hchar, mem_singleton]
    constructor
    · rintro ⟨ε, hε, hlo, hhi, rfl⟩
      rcases hε with rfl | rfl
      · omega
      · rfl
    · rintro rfl
      exact ⟨-1, Or.inr rfl, by omega, by omega, rfl⟩
  · by_cases h2 : t j₀ = -(2 * (m : ℤ))
    · have hb : bdry m t := hbd.mpr (Or.inr h2)
      rw [if_pos hb, Finset.card_eq_one]
      refine ⟨Function.update t j₀ (t j₀ + 1), ?_⟩
      ext c
      rw [hchar, mem_singleton]
      constructor
      · rintro ⟨ε, hε, hlo, hhi, rfl⟩
        rcases hε with rfl | rfl
        · rfl
        · omega
      · rintro rfl
        exact ⟨1, Or.inl rfl, by omega, by omega, rfl⟩
    · have hb : ¬ bdry m t := fun h => by rcases hbd.mp h with h | h <;> contradiction
      rw [if_neg hb, Finset.card_eq_two]
      refine ⟨Function.update t j₀ (t j₀ + 1), Function.update t j₀ (t j₀ + -1), ?_, ?_⟩
      · intro heq
        have := congrFun heq j₀
        simp at this
      · ext c
        rw [hchar, mem_insert, mem_singleton]
        constructor
        · rintro ⟨ε, hε, hlo, hhi, rfl⟩
          rcases hε with rfl | rfl
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨1, Or.inl rfl, by omega, by omega, rfl⟩
          · exact ⟨-1, Or.inr rfl, by omega, by omega, rfl⟩


theorem cov_loose {m k : ℕ} (hm : 1 ≤ m) {t : Cell n} (htb : inBox m t) {U : Finset (Fin n × Bool)}
    (hsU : sgn t ⊆ U) (hU : U.card = k) (hrt : rk t + 1 = k) (hsg : (sgn t).card = rk t)
    (hfree : ∀ p ∈ U, (p.1, !p.2) ∉ U) :
    ((boxF n m).filter fun c => rk c = k ∧ cle t c ∧ sgn c = U).card = 1 := by
  have hd : (U \ sgn t).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsU]; omega
  obtain ⟨⟨i₀, b₀⟩, hℓ⟩ := Finset.card_eq_one.mp hd
  have hℓm : (i₀, b₀) ∈ U \ sgn t := by rw [hℓ]; exact mem_singleton_self _
  rw [mem_sdiff] at hℓm
  have hUeq : ∀ p, p ∈ U ↔ p = (i₀, b₀) ∨ p ∈ sgn t := by
    intro p
    constructor
    · intro hp
      by_cases h : p ∈ sgn t
      · exact Or.inr h
      · left
        have : p ∈ U \ sgn t := mem_sdiff.mpr ⟨hp, h⟩
        rw [hℓ, mem_singleton] at this
        exact this
    · rintro (rfl | h)
      · exact hℓm.1
      · exact hsU h
  -- all nonzero coordinates of `t` are odd
  have hodd : ∀ i, t i ≠ 0 → t i % 2 = 1 := by
    have hsub : (univ.filter fun i => t i % 2 = 1) ⊆ univ.filter fun i => t i ≠ 0 := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      omega
    have hcard : (univ.filter fun i => t i ≠ 0).card ≤ (univ.filter fun i => t i % 2 = 1).card := by
      rw [← card_sgn]; exact hsg.le
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro i hi
    have : i ∈ univ.filter fun i => t i ≠ 0 := by simp [hi]
    rw [← heq] at this
    simpa using this
  have ht0 : t i₀ = 0 := by
    by_contra h
    have hodd' := hodd i₀ h
    have hq : (i₀, decide (0 < t i₀)) ∈ sgn t := by
      rw [mem_sgn]
      by_cases hp : 0 < t i₀
      · left; simp [hp]
      · right; simp [hp]; omega
    have hqU := hsU hq
    have hne : (i₀, decide (0 < t i₀)) ≠ (i₀, b₀) := fun h => hℓm.2 (h ▸ hq)
    have hb : decide (0 < t i₀) = !b₀ := by
      cases hb₀ : b₀ <;> cases hd' : decide (0 < t i₀) <;> simp_all
    rw [hb] at hqU
    exact hfree (i₀, b₀) hℓm.1 hqU
  set εℓ : ℤ := if b₀ then 1 else -1 with hεℓ
  have hεℓ' : εℓ = 1 ∨ εℓ = -1 := by by_cases h : b₀ <;> simp [hεℓ, h]
  rw [Finset.card_eq_one]
  refine ⟨Function.update t i₀ (t i₀ + εℓ), ?_⟩
  ext c
  simp only [mem_filter, mem_boxF, mem_singleton]
  constructor
  · rintro ⟨hbc, hrc, hcle, hsgc⟩
    obtain ⟨j, ε, hε, hjev, rfl⟩ := cover_iff hcle (by omega)
    have hj0 : t j = 0 := by
      by_contra h
      have := hodd j h
      omega
    have hmem : (j, decide (0 < ε)) ∈ sgn (Function.update t j (t j + ε)) := by
      rw [mem_sgn_update]; left
      refine ⟨rfl, ?_⟩
      rcases hε with rfl | rfl <;> simp [hj0]
    rw [hsgc, hUeq] at hmem
    have hnot : (j, decide (0 < ε)) ∉ sgn t := by
      rw [mem_sgn]
      rcases hε with rfl | rfl <;> simp [hj0]
    have hjj : (j, decide (0 < ε)) = (i₀, b₀) := hmem.resolve_right hnot
    simp only [Prod.mk.injEq] at hjj
    obtain ⟨rfl, hb⟩ := hjj
    have : ε = εℓ := by
      rcases hε with rfl | rfl <;> cases hb₀ : b₀ <;> simp_all [hεℓ]
    rw [this]
  · rintro rfl
    obtain ⟨h1, h2⟩ := cle_update_cover t i₀ εℓ hεℓ' (by omega)
    refine ⟨inBox_update htb ⟨by rcases hεℓ' with h | h <;> omega, by rcases hεℓ' with h | h <;> omega⟩,
      by omega, h1, ?_⟩
    ext ⟨i, b⟩
    rw [mem_sgn_update, hUeq]
    by_cases hij : i = i₀
    · subst hij
      have : (i, b) ∉ sgn t := by rw [mem_sgn]; cases b <;> simp [ht0]
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, Prod.mk.injEq, this,
        and_true, or_false, true_and]
      cases b <;> cases hb₀ : b₀ <;> simp [hεℓ, hb₀]
      all_goals omega
    · simp [hij]


theorem odd_of_full {t : Cell n} (h : rk t = (sgn t).card) : ∀ i, t i ≠ 0 → t i % 2 = 1 := by
  have hsub : (univ.filter fun i => t i % 2 = 1) ⊆ univ.filter fun i => t i ≠ 0 := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  have hcard : (univ.filter fun i => t i ≠ 0).card ≤ (univ.filter fun i => t i % 2 = 1).card := by
    rw [← card_sgn]; exact h.symm.le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro i hi
  have : i ∈ univ.filter fun i => t i ≠ 0 := by simp [hi]
  rw [← heq] at this
  simpa using this

theorem not_bdry_of_full {m : ℕ} (hm : 1 ≤ m) {t : Cell n} (h : rk t = (sgn t).card) :
    ¬ bdry m t := by
  rintro ⟨i, hi⟩
  have := odd_of_full h i (by omega)
  omega

/-- **The cofacet count.**  A simplex `σ` of `k` cells whose signed support is inside `U`, `|U| = k`:
the number of ways to complete it to a simplex with signed support exactly `U` is `2` (interior) or
`1` (boundary) when `σ` is tight (`SS σ = U`), and `1` when it is loose (`SS σ ⊊ U`, `U` free of
complementary pairs). -/
theorem fill_count {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {σ : Finset (Cell n)}
    {U : Finset (Fin n × Bool)} (hbox : ∀ x ∈ σ, inBox m x) (hch : IsCh σ) (hcard : σ.card = k)
    (hU : U.card = k) (hS : SS σ ⊆ U) (hfree : ∀ p ∈ U, (p.1, !p.2) ∉ U) :
    (SS σ = U → (Fill m σ U).card = if (∀ c ∈ σ, bdry m c) then 1 else 2) ∧
    (SS σ ≠ U → (Fill m σ U).card = 1) := by
  have hne : σ.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hrk : ∀ x ∈ σ, rk x ≤ k := fun x hx => by
    have := hch.rk_le_SS hne hx
    have := Finset.card_le_card hS
    omega
  obtain ⟨r, hr_le, hr_ne, hr_all⟩ := exists_missing hch hcard hrk
  have hrank : ∀ c ∈ Fill m σ U, rk c = r := fun c hc => fill_rank hch hU hr_all hr_le hc
  rcases lt_or_eq_of_le hr_le with hrlt | hreq
  · -- the missing rank is below `k`: `σ` is tight and has a top cell of rank `k`
    obtain ⟨t, ht, htk⟩ := hr_all k le_rfl (by omega)
    have hall : ∀ x ∈ σ, cle x t := fun x hx => hch.below hx ht (by have := hrk x hx; omega)
    have hSt : SS σ = sgn t := SS_eq_top ht hall
    have htight : SS σ = U := by
      apply Finset.eq_of_subset_of_card_le hS
      rw [hSt, hU]
      have := rk_le_card_sgn t
      omega
    have hbd : ¬ ∀ c ∈ σ, bdry m c := by
      intro h
      apply not_bdry_of_full hm (t := t) _ (h t ht)
      have := rk_le_card_sgn t
      have : (sgn t).card = k := by rw [← hSt, htight, hU]
      omega
    refine ⟨fun _ => ?_, fun h => absurd htight h⟩
    rw [if_neg hbd]
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      obtain ⟨b, hb, hbk⟩ := hr_all 1 (by omega) (by omega)
      exact fill_bottom hbox hch htight hr_ne hrank hb hbk
    · obtain ⟨a, ha, hak⟩ := hr_all (r - 1) (by omega) (by omega)
      obtain ⟨b, hb, hbk⟩ := hr_all (r + 1) (by omega) (by omega)
      exact fill_mid hbox hch htight hr_ne hrank ha hb (by omega) hbk
  · -- the missing rank is `k`: the top cell has rank `k - 1`
    subst hreq
    obtain ⟨t, ht, htk⟩ := hr_all (r - 1) (by omega) (by omega)
    have hall : ∀ x ∈ σ, cle x t := fun x hx =>
      hch.below hx ht (by have := hrk x hx; have := hr_ne x hx; omega)
    have hSt : SS σ = sgn t := SS_eq_top ht hall
    have hsU : sgn t ⊆ U := hSt ▸ hS
    have hFill : Fill m σ U = (boxF n m).filter fun c => rk c = r ∧ cle t c ∧ sgn c = U := by
      ext c
      rw [fill_top_char hbox hch ht hall hSt hsU hr_ne hrank (by omega) c]
      simp [mem_boxF]
    have htb := hbox t ht
    have hbdry : (∀ c ∈ σ, bdry m c) ↔ bdry m t :=
      ⟨fun h => h t ht, fun h c hc => bdry_of_cle (hall c hc) h⟩
    constructor
    · intro htight
      rw [hFill, cov_tight hm htb (hSt ▸ htight) hU (by omega)]
      exact if_congr hbdry.symm rfl rfl
    · intro hnt
      rw [hFill]
      have hlt : (sgn t).card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsU, fun h => hnt (hSt.trans h)⟩)
      have hle := hch.card_le_SS hne
      rw [hSt] at hle
      exact cov_loose hm htb hsU hU (by omega) (by omega) hfree

end TuriMath.HobbyRice.TC
