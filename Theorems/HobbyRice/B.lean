import Mathlib

/-!
# Hobby–Rice theorem: statement B (Gauss, blind to A)

Source (issue TuriMath/hobby-rice-theorem#1; Pinkus, PAMS 60 (1976), 82–84):

> Let $g_1,\dots,g_n \in L^1[0,1]$. Then there exist points
> $0=\xi_0<\xi_1<\cdots<\xi_r<\xi_{r+1}=1$, $r\le n$, such that
> $\sum_{j=1}^{r+1} (-1)^j \int_{\xi_{j-1}}^{\xi_j} g_i(t)\,dt = 0$, $i=1,\dots,n$.

Mapping, source → Lean (one line each):
* "$n$" (scope: every $n \ge 1$)               → `∀ n : ℕ, 1 ≤ n → …`
* "$g_1,\dots,g_n$", real-valued              → `g : Fin n → ℝ → ℝ` (index `i : Fin n` stands for $i+1$)
* "$g_i \in L^1[0,1]$"                         → `IntegrableOn (g i) (Set.Icc 0 1)` (Lebesgue measure)
* "there exist points … $r$"                   → `∃ r : ℕ, ∃ ξ : ℕ → ℝ` (only `ξ 0, …, ξ (r+1)` matter)
* "$r \le n$"                                  → `r ≤ n`
* "$0 = \xi_0$"                                → `ξ 0 = 0`
* "$\xi_{r+1} = 1$"                            → `ξ (r + 1) = 1`
* "$\xi_0 < \xi_1 < \cdots < \xi_{r+1}$"       → `∀ k, k ≤ r → ξ k < ξ (k + 1)`
* "$\sum_{j=1}^{r+1}$"                         → `∑ j ∈ Finset.Icc 1 (r + 1)`
* "$(-1)^j$"                                   → `(-1 : ℝ) ^ j`
* "$\int_{\xi_{j-1}}^{\xi_j} g_i(t)\,dt$"      → `∫ t in ξ (j - 1)..ξ j, g i t` (`j ≥ 1`, so `j - 1` is honest)
* "$= 0,\ i = 1,\dots,n$"                      → `∀ i : Fin n, … = 0`

Phrasing choice: the partition is an ℕ-indexed sequence and the sum runs over
`j ∈ [1, r+1]` exactly as printed, rather than over `Fin`-indexed points.
-/

namespace TuriMath.HobbyRice.B

open MeasureTheory

/-- The Hobby–Rice theorem, statement B. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ g : Fin n → ℝ → ℝ, (∀ i, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1)) →
      ∃ r : ℕ, r ≤ n ∧ ∃ ξ : ℕ → ℝ,
        ξ 0 = 0 ∧ ξ (r + 1) = 1 ∧ (∀ k, k ≤ r → ξ k < ξ (k + 1)) ∧
        ∀ i : Fin n,
          ∑ j ∈ Finset.Icc 1 (r + 1), (-1 : ℝ) ^ j * ∫ t in ξ (j - 1)..ξ j, g i t = 0

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `n = 1`, `g₁ = 1` is integrable on `[0,1]`. -/
example : 1 ≤ (1 : ℕ) ∧
    ∀ i : Fin 1, IntegrableOn ((fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) i) (Set.Icc (0 : ℝ) 1) :=
  ⟨le_rfl, fun _ => integrableOn_const (by simp)⟩

/-- Same for `n = 2`, `g₁ = 1`, `g₂ = t` (continuous, hence integrable on a compact set). -/
example : ∀ i : Fin 2,
    IntegrableOn (![fun _ => (1 : ℝ), fun t => t] i) (Set.Icc (0 : ℝ) 1) := by
  intro i
  fin_cases i
  · exact integrableOn_const (by simp)
  · exact (continuous_id.continuousOn).integrableOn_compact isCompact_Icc

/-! ## Concrete checks -/

/-- `n = 1`, `g₁ = 1`: with `r = 1`, `ξ = 0, 1/2, 1` the conclusion holds:
`(-1)·(1/2) + (+1)·(1/2) = 0`. -/
example : ∃ r : ℕ, r ≤ 1 ∧ ∃ ξ : ℕ → ℝ,
    ξ 0 = 0 ∧ ξ (r + 1) = 1 ∧ (∀ k, k ≤ r → ξ k < ξ (k + 1)) ∧
    ∀ _i : Fin 1,
      ∑ j ∈ Finset.Icc 1 (r + 1), (-1 : ℝ) ^ j * ∫ _t in ξ (j - 1)..ξ j, (1 : ℝ) = 0 := by
  refine ⟨1, le_rfl, fun k => (k : ℝ) / 2, by simp, by norm_num, ?_, ?_⟩
  · intro k _; push_cast; linarith
  · intro _
    simp [Finset.sum_Icc_succ_top]
    norm_num

/-- `n = 1`, `g₁ = 1`: `r = 0` (no cut) does NOT work, since `(-1)·∫₀¹ 1 = -1 ≠ 0`.
So the statement genuinely asks for a cut. -/
example : ∀ ξ : ℕ → ℝ, ξ 0 = 0 → ξ (0 + 1) = 1 →
    ∑ j ∈ Finset.Icc 1 (0 + 1), (-1 : ℝ) ^ j * ∫ _t in ξ (j - 1)..ξ j, (1 : ℝ) ≠ 0 := by
  intro ξ h0 h1
  simp [h0, h1]

/-- `n = 2`, `g₁ = 1`, `g₂ = t`: the points `0, 1/4, 3/4, 1` (`r = 2 ≤ n`) work.
For `g₁`: `-1/4 + 1/2 - 1/4 = 0`. For `g₂`: `-1/32 + 1/4 - 7/32 = 0`. -/
example : ∃ r : ℕ, r ≤ 2 ∧ ∃ ξ : ℕ → ℝ,
    ξ 0 = 0 ∧ ξ (r + 1) = 1 ∧ (∀ k, k ≤ r → ξ k < ξ (k + 1)) ∧
    ∀ i : Fin 2,
      ∑ j ∈ Finset.Icc 1 (r + 1), (-1 : ℝ) ^ j *
        ∫ t in ξ (j - 1)..ξ j, (![fun _ => (1 : ℝ), fun t => t] i) t = 0 := by
  refine ⟨2, le_rfl,
    fun k => if k = 0 then 0 else if k = 1 then 1/4 else if k = 2 then 3/4 else 1,
    by simp, by simp, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> norm_num
  · intro i
    fin_cases i <;>
      simp [Finset.sum_Icc_succ_top, integral_id] <;> norm_num

end TuriMath.HobbyRice.B
