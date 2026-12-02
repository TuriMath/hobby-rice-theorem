import Mathlib
import Theorems.HobbyRice.Lemmas.TuckerCells

/-!
# Tucker's lemma, combinatorial core: local structure of the cell poset (Euler)

Diamond / cover lemmas for the face relation `cle`.
-/

open Finset

namespace TuriMath.HobbyRice.TC

variable {n : ℕ}

theorem rk_eq_zero_iff (c : Cell n) : rk c = 0 ↔ ∀ i, c i % 2 = 0 := by
  unfold rk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    have := h (mem_univ i)
    omega
  · intro h i _
    have := h i
    omega

/-- The set of coordinates where `a` and `b` differ, for `cle a b`. -/
def dset (a b : Cell n) : Finset (Fin n) := univ.filter fun i => a i ≠ b i

theorem mem_dset {a b : Cell n} {i : Fin n} : i ∈ dset a b ↔ a i ≠ b i := by simp [dset]

theorem rk_add_dset {a b : Cell n} (h : cle a b) : rk b = rk a + (dset a b).card := rk_add_card h

theorem dset_update_single (a : Cell n) (j : Fin n) (v : ℤ) (hv : a j ≠ v) :
    dset a (Function.update a j v) = {j} := by
  ext i
  rw [mem_dset, mem_singleton]
  by_cases hij : i = j
  · subst hij; simp [hv]
  · simp [hij]

/-- Covers: the cells of rank one more above `t` are obtained by moving one even coordinate by `±1`. -/
theorem cover_iff {t c : Cell n} (hc : cle t c) (hr : rk c = rk t + 1) :
    ∃ j, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ t j % 2 = 0 ∧ c = Function.update t j (t j + ε) := by
  have h1 : (dset t c).card = 1 := by have := rk_add_dset hc; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
  have hjm : t j ≠ c j := mem_dset.mp (by rw [hj]; exact mem_singleton_self j)
  have hoff : ∀ i, i ≠ j → t i = c i := by
    intro i hi
    by_contra h
    have : i ∈ dset t c := mem_dset.mpr h
    rw [hj, mem_singleton] at this
    exact hi this
  have := hc j
  refine ⟨j, c j - t j, by omega, by omega, ?_⟩
  funext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hoff i hij]

theorem cle_update_cover (t : Cell n) (j : Fin n) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hj : t j % 2 = 0) :
    cle t (Function.update t j (t j + ε)) ∧ rk (Function.update t j (t j + ε)) = rk t + 1 := by
  have hcle : cle t (Function.update t j (t j + ε)) := by
    intro i
    by_cases hij : i = j
    · subst hij; right; simp; omega
    · left; simp [hij]
  refine ⟨hcle, ?_⟩
  have := rk_add_dset hcle
  rw [dset_update_single t j _ (by omega)] at this
  simpa using this

/-- Diamond: between `a ≤ b` of rank difference `2` there are exactly two cells of the middle rank. -/
theorem diamond {a b : Cell n} (h : cle a b) (hr : rk b = rk a + 2) :
    ∃ c₁ c₂ : Cell n, c₁ ≠ c₂ ∧ ∀ c, (cle a c ∧ cle c b ∧ rk c = rk a + 1) ↔ (c = c₁ ∨ c = c₂) := by
  have hd : (dset a b).card = 2 := by have := rk_add_dset h; omega
  obtain ⟨p, q, hpq, hpqs⟩ := Finset.card_eq_two.mp hd
  have hp : a p ≠ b p := mem_dset.mp (by rw [hpqs]; simp)
  have hq : a q ≠ b q := mem_dset.mp (by rw [hpqs]; simp)
  have hoff : ∀ i, i ≠ p → i ≠ q → a i = b i := by
    intro i h1 h2
    by_contra hne
    have : i ∈ dset a b := mem_dset.mpr hne
    rw [hpqs] at this; simp at this; tauto
  have hap := h p
  have haq := h q
  refine ⟨Function.update a p (b p), Function.update a q (b q), ?_, ?_⟩
  · intro heq
    have := congrFun heq p
    simp [hpq] at this
    exact hp this.symm
  · intro c
    constructor
    · rintro ⟨hac, hcb, hrc⟩
      have h1 : (dset a c).card = 1 := by have := rk_add_dset hac; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      have hjm : a j ≠ c j := mem_dset.mp (by rw [hj]; exact mem_singleton_self j)
      have hoffc : ∀ i, i ≠ j → a i = c i := by
        intro i hi
        by_contra hh
        have : i ∈ dset a c := mem_dset.mpr hh
        rw [hj, mem_singleton] at this
        exact hi this
      have h2 := hac j
      have h3 := hcb j
      have hcj : c j = b j := by omega
      have hjD : j ∈ dset a b := mem_dset.mpr (by omega)
      rw [hpqs] at hjD
      simp at hjD
      rcases hjD with rfl | rfl
      · left; funext i
        by_cases hij : i = j
        · subst hij; simp [hcj]
        · simp [hij, hoffc i hij]
      · right; funext i
        by_cases hij : i = j
        · subst hij; simp [hcj]
        · simp [hij, hoffc i hij]
    · rintro (rfl | rfl)
      · have hac : cle a (Function.update a p (b p)) := by
          intro i
          by_cases hi : i = p
          · subst hi; simp; omega
          · left; simp [hi]
        refine ⟨hac, ?_, ?_⟩
        · intro i
          by_cases hi : i = p
          · subst hi; left; simp
          · by_cases hiq : i = q
            · subst hiq; simp [hi]; have := h i; omega
            · left; simp [hi, hoff i hi hiq]
        · have := rk_add_dset hac
          rw [dset_update_single a p _ hp] at this
          simpa using this
      · have hac : cle a (Function.update a q (b q)) := by
          intro i
          by_cases hi : i = q
          · subst hi; simp; omega
          · left; simp [hi]
        refine ⟨hac, ?_, ?_⟩
        · intro i
          by_cases hi : i = q
          · subst hi; left; simp
          · by_cases hip : i = p
            · subst hip; simp [hi]; have := h i; omega
            · left; simp [hi, hoff i hip hi]
        · have := rk_add_dset hac
          rw [dset_update_single a q _ hq] at this
          simpa using this

/-- Below a rank-one cell there are exactly two vertices. -/
theorem below_vertices {b : Cell n} (hb : rk b = 1) :
    ∃ c₁ c₂ : Cell n, c₁ ≠ c₂ ∧ ∀ c, (cle c b ∧ rk c = 0) ↔ (c = c₁ ∨ c = c₂) := by
  have h1 : (univ.filter fun i => b i % 2 = 1).card = 1 := hb
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have hpodd : b p % 2 = 1 := by
    have : p ∈ univ.filter fun i => b i % 2 = 1 := by rw [hp]; exact mem_singleton_self p
    simpa using this
  have hoth : ∀ i, i ≠ p → b i % 2 = 0 := by
    intro i hi
    by_contra hne
    have : i ∈ univ.filter fun i => b i % 2 = 1 := by simp; omega
    rw [hp, mem_singleton] at this
    exact hi this
  refine ⟨Function.update b p (b p + 1), Function.update b p (b p - 1), ?_, ?_⟩
  · intro heq
    have := congrFun heq p
    simp at this
    omega
  · intro c
    constructor
    · rintro ⟨hcb, hr0⟩
      rw [rk_eq_zero_iff] at hr0
      have hcp := hcb p
      have hcp0 := hr0 p
      have hc_off : ∀ i, i ≠ p → c i = b i := by
        intro i hi
        have := hcb i; have := hoth i hi; have := hr0 i; omega
      have : c p = b p + 1 ∨ c p = b p - 1 := by omega
      rcases this with h | h
      · left; funext i
        by_cases hi : i = p
        · subst hi; simp [h]
        · simp [hi, hc_off i hi]
      · right; funext i
        by_cases hi : i = p
        · subst hi; simp [h]
        · simp [hi, hc_off i hi]
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · intro i
          by_cases hi : i = p
          · subst hi; right; simp; omega
          · left; simp [hi]
        · rw [rk_eq_zero_iff]
          intro i
          by_cases hi : i = p
          · subst hi; simp; omega
          · simp [hi]; have := hoth i hi; omega
      · refine ⟨?_, ?_⟩
        · intro i
          by_cases hi : i = p
          · subst hi; right; simp; omega
          · left; simp [hi]
        · rw [rk_eq_zero_iff]
          intro i
          by_cases hi : i = p
          · subst hi; simp; omega
          · simp [hi]; have := hoth i hi; omega

end TuriMath.HobbyRice.TC
