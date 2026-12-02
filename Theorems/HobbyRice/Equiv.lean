import Theorems.HobbyRice.A
import Theorems.HobbyRice.B

/-!
# Hobby–Rice: A ↔ B (Euler)

Matching of the two statements: `Fin (r+2)`-indexed points ↔ `ℕ`-indexed points (extended by `1`),
and `∑ j : Fin (r+1)` with shifted index ↔ `∑ j ∈ Icc 1 (r+1)`.
No Mathlib copy of the theorem is used.
-/

namespace TuriMath.HobbyRice

open MeasureTheory

lemma sum_fin_eq_Icc (r : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin (r + 1), f ((j : ℕ) + 1) = ∑ j ∈ Finset.Icc 1 (r + 1), f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) (r + 1)]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (r + 1) 1]
  rfl

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n hn g hg
    obtain ⟨r, ξ, hr, h0, h1, hmono, hsum⟩ := hA n hn g hg
    refine ⟨r, hr, fun k => if h : k < r + 2 then ξ ⟨k, h⟩ else 1, ?_, ?_, ?_, ?_⟩
    · simpa using h0
    · have : (Fin.last (r + 1)) = ⟨r + 1, by omega⟩ := rfl
      simp only [show r + 1 < r + 2 by omega, dite_true]
      rw [← this]; exact h1
    · intro k hk
      simp only [show k < r + 2 by omega, show k + 1 < r + 2 by omega, dite_true]
      exact hmono (by simp [Fin.lt_def])
    · intro i
      rw [← sum_fin_eq_Icc r (fun j => (-1 : ℝ) ^ j * ∫ t in
        (fun k => if h : k < r + 2 then ξ ⟨k, h⟩ else 1) (j - 1)..
        (fun k => if h : k < r + 2 then ξ ⟨k, h⟩ else 1) j, g i t)]
      rw [← hsum i]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j : ℕ) < r + 1 := j.2
      simp only [Nat.add_sub_cancel, show (j : ℕ) < r + 2 by omega,
        show (j : ℕ) + 1 < r + 2 by omega, dite_true]
      rfl
  · intro hB n hn g hg
    obtain ⟨r, hr, ξ, h0, h1, hmono, hsum⟩ := hB n hn g hg
    refine ⟨r, fun k => ξ k, hr, h0, ?_, ?_, ?_⟩
    · simpa using h1
    · rw [Fin.strictMono_iff_lt_succ]
      intro k
      simpa using hmono k (by omega)
    · intro i
      rw [← hsum i, ← sum_fin_eq_Icc r (fun j => (-1 : ℝ) ^ j * ∫ t in ξ (j - 1)..ξ j, g i t)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp

end TuriMath.HobbyRice
