import Mathlib

/-!
# Lemma 1, combinatorial half: merging cells of equal sign (Euler)

Parent issue TuriMath/hobby-rice-theorem#1, tracking issue #3.

A partition of `[a, b]` into `N` (possibly empty) cells with signs `±1` is turned into a partition with
strictly increasing points, at most `N` cells and alternating signs, with the same signed sum.
The integral is abstracted to an increment `G (t (k+1)) - G (t k)` of a primitive `G`.
-/

namespace TuriMath.HobbyRice

open Finset

theorem pinkus_merge {V : Type*} [AddCommGroup V] [Module ℝ V] (G : ℝ → V) (σ t : ℕ → ℝ)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (ht : Monotone t) :
    ∀ N : ℕ, t 0 < t N →
      ∃ (r : ℕ) (ε : ℝ) (ξ : ℕ → ℝ), r + 1 ≤ N ∧ ξ 0 = t 0 ∧ ξ (r + 1) = t N ∧
        (∀ j ≤ r, ξ j < ξ (j + 1)) ∧ (ε = 1 ∨ ε = -1) ∧
        ∑ k ∈ range N, σ k • (G (t (k + 1)) - G (t k)) =
          ∑ j ∈ range (r + 1), (ε * (-1) ^ (j + 1)) • (G (ξ (j + 1)) - G (ξ j)) := by
  intro N
  induction N with
  | zero => intro h; exact absurd h (lt_irrefl _)
  | succ N ih =>
    intro hlt
    rcases (ht (Nat.le_succ N)).eq_or_lt with heq | hNlt
    · -- last cell empty
      have h0 : t 0 < t N := heq ▸ hlt
      obtain ⟨r, ε, ξ, h1, h2, h3, h4, h5, h6⟩ := ih h0
      refine ⟨r, ε, ξ, by omega, h2, by rw [h3, heq], h4, h5, ?_⟩
      rw [sum_range_succ, h6, heq]; simp
    · rcases (ht (Nat.zero_le N)).eq_or_lt with h0 | h0
      · -- all earlier cells empty
        have hz : ∑ k ∈ range N, σ k • (G (t (k + 1)) - G (t k)) = 0 := by
          apply sum_eq_zero
          intro k hk
          have hk' := mem_range.mp hk
          have e1 : t (k + 1) = t 0 := le_antisymm (h0 ▸ ht (by omega)) (ht (by omega))
          have e2 : t k = t 0 := le_antisymm (h0 ▸ ht (by omega)) (ht (by omega))
          rw [e1, e2]; simp
        refine ⟨0, -σ N, fun j => if j = 0 then t 0 else t (N + 1), by omega, by simp, by simp,
          ?_, ?_, ?_⟩
        · intro j hj
          have : j = 0 := by omega
          subst this; simpa using hlt
        · rcases hσ N with h | h <;> simp [h]
        · rw [sum_range_succ, hz, h0]; simp
      · obtain ⟨r, ε, ξ, h1, h2, h3, h4, h5, h6⟩ := ih h0
        have hlam : ε * (-1) ^ (r + 1) = 1 ∨ ε * (-1) ^ (r + 1) = -1 := by
          rcases h5 with h | h <;> rcases neg_one_pow_eq_or ℝ (r + 1) with h' | h' <;>
            simp [h, h']
        have hlast : ξ (r + 1) = t N := h3
        by_cases hs : σ N = ε * (-1) ^ (r + 1)
        · -- merge
          refine ⟨r, ε, fun j => if j ≤ r then ξ j else t (N + 1), by omega, by simpa using h2,
            by simp, ?_, h5, ?_⟩
          · intro j hj
            by_cases hjr : j < r
            · simp [hj, Nat.succ_le_of_lt hjr]; exact h4 j hj
            · have : j = r := by omega
              subst this
              simp
              calc ξ j < ξ (j + 1) := h4 j le_rfl
                _ = t N := hlast
                _ < t (N + 1) := hNlt
          · rw [sum_range_succ, h6, sum_range_succ, sum_range_succ (n := r)]
            have hA : ∑ j ∈ range r, (ε * (-1) ^ (j + 1)) •
                (G (if j + 1 ≤ r then ξ (j + 1) else t (N + 1)) - G (if j ≤ r then ξ j else t (N + 1)))
                = ∑ j ∈ range r, (ε * (-1) ^ (j + 1)) • (G (ξ (j + 1)) - G (ξ j)) := by
              apply sum_congr rfl
              intro j hj
              have := mem_range.mp hj
              simp [show j + 1 ≤ r by omega, show j ≤ r by omega]
            beta_reduce
            rw [hA]
            simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
            rw [hlast, ← hs]
            simp only [smul_sub, add_assoc]
            congr 1
            abel
        · -- append
          have hs' : σ N = -(ε * (-1) ^ (r + 1)) := by
            rcases hσ N with h | h <;> rcases hlam with h' | h' <;> simp_all
          refine ⟨r + 1, ε, fun j => if j ≤ r + 1 then ξ j else t (N + 1), by omega,
            by simpa using h2, by simp, ?_, h5, ?_⟩
          · intro j hj
            by_cases hjr : j < r + 1
            · simp [hjr.le, Nat.succ_le_of_lt hjr]; exact h4 j (by omega)
            · have : j = r + 1 := by omega
              subst this
              simp
              rw [hlast]; exact hNlt
          · rw [sum_range_succ, h6, sum_range_succ (n := r + 1)]
            have hA : ∑ j ∈ range (r + 1), (ε * (-1) ^ (j + 1)) •
                (G (if j + 1 ≤ r + 1 then ξ (j + 1) else t (N + 1)) -
                  G (if j ≤ r + 1 then ξ j else t (N + 1)))
                = ∑ j ∈ range (r + 1), (ε * (-1) ^ (j + 1)) • (G (ξ (j + 1)) - G (ξ j)) := by
              apply sum_congr rfl
              intro j hj
              have := mem_range.mp hj
              simp [show j + 1 ≤ r + 1 by omega, show j ≤ r + 1 by omega]
            beta_reduce
            rw [hA]
            simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
            rw [hlast, hs', pow_succ (-1 : ℝ) (r + 1)]
            congr 1
            have : ε * ((-1) ^ (r + 1) * -1) = -(ε * (-1) ^ (r + 1)) := by ring
            rw [this]

end TuriMath.HobbyRice
