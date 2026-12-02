import Mathlib

/-!
# Hobby–Rice theorem: statement A (Noether)

Source (issue TuriMath/hobby-rice-theorem#1; Pinkus, Proc. AMS 60 (1976), 82–84):
Let g₁,…,gₙ ∈ L¹[0,1]. Then there exist points 0 = ξ₀ < ξ₁ < ⋯ < ξᵣ < ξᵣ₊₁ = 1, r ≤ n,
such that ∑_{j=1}^{r+1} (-1)^j ∫_{ξ_{j-1}}^{ξ_j} gᵢ(t) dt = 0 for i = 1,…,n.
-/

namespace TuriMath.HobbyRice.A

open MeasureTheory

/-- **Hobby–Rice theorem.**

Mapping from the source quote to the Lean, one line each:
* "g₁,…,gₙ" — `n : ℕ` with `1 ≤ n` (the issue's scope: every n ≥ 1), and `g : Fin n → ℝ → ℝ`;
  index `i : Fin n` is the source's `i+1`. Real-valued, as the issue fixes.
* "∈ L¹[0,1]" — `IntegrableOn (g i) (Set.Icc 0 1)` for Lebesgue measure `volume`. A function rather
  than an a.e.-class: every integral in the conclusion depends only on the class, so this is the same.
* "r ≤ n" — `r : ℕ` (so 0 ≤ r) and `r ≤ n`.
* "points ξ₀,…,ξᵣ₊₁" — `ξ : Fin (r + 2) → ℝ`, `ξ k` is the source's `ξ_k`.
* "0 = ξ₀" — `ξ 0 = 0`;  "ξᵣ₊₁ = 1" — `ξ (Fin.last (r + 1)) = 1`.
* "ξ₀ < ξ₁ < ⋯ < ξᵣ₊₁" — `StrictMono ξ`.
* "∑_{j=1}^{r+1}" — `∑ j : Fin (r + 1)`; Lean's `j` is the source's `j+1`, so
  "ξ_{j-1}, ξ_j" are `ξ j.castSucc, ξ j.succ` and "(-1)^j" is `(-1 : ℝ) ^ ((j : ℕ) + 1)`.
* "∫_{ξ_{j-1}}^{ξ_j} gᵢ(t) dt" — the interval integral `∫ t in ξ j.castSucc..ξ j.succ, g i t`.
* "= 0, i = 1,…,n" — `∀ i : Fin n, … = 0`, inside the existential (one choice of points for all i). -/
def Statement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (g : Fin n → ℝ → ℝ), (∀ i, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) volume) →
      ∃ (r : ℕ) (ξ : Fin (r + 2) → ℝ),
        r ≤ n ∧ ξ 0 = 0 ∧ ξ (Fin.last (r + 1)) = 1 ∧ StrictMono ξ ∧
        ∀ i : Fin n,
          ∑ j : Fin (r + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) * ∫ t in ξ j.castSucc..ξ j.succ, g i t = 0

/-! ## Sanity section -/

/-- The hypotheses (`1 ≤ n`, every `gᵢ` integrable on `[0,1]`) can all hold at once:
`n = 1`, `g₁ = 1`. -/
example : ∃ (n : ℕ) (g : Fin n → ℝ → ℝ),
    1 ≤ n ∧ ∀ i, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) volume :=
  ⟨1, fun _ _ => 1, le_rfl, fun _ => integrableOn_const (by simp)⟩

/-- The conclusion is not vacuous in shape: for `g₁ = 1`, `r = 1` and the points `0 < 1/2 < 1`
satisfy it (−1/2 + 1/2 = 0). -/
example : ∃ (r : ℕ) (ξ : Fin (r + 2) → ℝ),
    r ≤ 1 ∧ ξ 0 = 0 ∧ ξ (Fin.last (r + 1)) = 1 ∧ StrictMono ξ ∧
    ∀ _i : Fin 1,
      ∑ j : Fin (r + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) * ∫ _t in ξ j.castSucc..ξ j.succ, (1 : ℝ) = 0 := by
  refine ⟨1, ![0, 1/2, 1], le_rfl, rfl, rfl, ?_, fun _ => ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]; norm_num
  · simp [Fin.sum_univ_two]
    norm_num

end TuriMath.HobbyRice.A
