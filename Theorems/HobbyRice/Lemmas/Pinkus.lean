import Mathlib
import Theorems.HobbyRice.A
import Theorems.HobbyRice.Lemmas.BorsukUlam
import Theorems.HobbyRice.Lemmas.PinkusComb

/-!
# Lemma 1: Pinkus' reduction of Hobby–Rice to Borsuk–Ulam (Euler)

Parent issue TuriMath/hobby-rice-theorem#1, tracking issue #3.

Borsuk–Ulam enters only as the hypothesis `BorsukUlam n` (no axiom).
For `x ∈ S^n ⊂ ℝ^{n+1}` the cells have lengths `x_k²` (sum `1`), and
`F(x)_i = ∑_k sgn(x_k) ∫_{cell k} g_i` is continuous and odd. A zero of `F` gives signed cells with
zero total; merging neighbouring cells of equal sign (`pinkus_merge`) gives at most `n` interior points
with alternating signs.

Main result: `TuriMath.HobbyRice.hobbyRice_of_borsukUlam`.
-/

namespace TuriMath.HobbyRice

open MeasureTheory Finset

section Analysis

variable (g : ℝ → ℝ)

/-- The primitive `∫_0^t g·1_{[0,1]}`. -/
noncomputable def prim (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Set.indicator (Set.Icc (0 : ℝ) 1) g s

variable {g}

lemma prim_continuous (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) : Continuous (prim g) := by
  have : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg
  exact intervalIntegral.continuous_primitive (fun a b => this.intervalIntegrable) 0

lemma integral_eq_prim (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in a..b, g t = prim g b - prim g a := by
  have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  have := Set.uIcc_subset_Icc ha hb hx
  simp [Set.indicator_of_mem this]

end Analysis

/-- Coordinate `k` of `x ∈ ℝ^{n+1}`, extended by `0`. -/
def coord {n : ℕ} (x : Sph n) (k : ℕ) : ℝ := if h : k < n + 1 then x ⟨k, h⟩ else 0

/-- Left endpoint of cell `k`: `∑_{j<k} x_j²`. -/
def cut {n : ℕ} (x : Sph n) (k : ℕ) : ℝ := ∑ j ∈ range k, coord x j ^ 2

lemma continuous_coord {n : ℕ} (k : ℕ) : Continuous fun x : Sph n => coord x k := by
  unfold coord
  by_cases h : k < n + 1
  · simp only [h, dite_true]
    exact (EuclideanSpace.proj (⟨k, h⟩ : Fin (n + 1))).continuous
  · simp [h]; exact continuous_const

lemma continuous_cut {n : ℕ} (k : ℕ) : Continuous fun x : Sph n => cut x k := by
  unfold cut
  exact continuous_finsetSum _ fun j _ => (continuous_coord j).pow 2

lemma cut_succ {n : ℕ} (x : Sph n) (k : ℕ) : cut x (k + 1) = cut x k + coord x k ^ 2 :=
  sum_range_succ _ _

lemma cut_zero {n : ℕ} (x : Sph n) : cut x 0 = 0 := by simp [cut]

lemma cut_mono {n : ℕ} (x : Sph n) : Monotone (cut x) :=
  monotone_nat_of_le_succ fun k => by rw [cut_succ]; nlinarith [sq_nonneg (coord x k)]

lemma cut_last {n : ℕ} (x : Sph n) (hx : ‖x‖ = 1) : cut x (n + 1) = 1 := by
  have h1 : ‖x‖ ^ 2 = ∑ i : Fin (n + 1), x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have h2 : ∑ i : Fin (n + 1), x i ^ 2 = ∑ k ∈ range (n + 1), coord x k ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => coord x k ^ 2)]
    apply sum_congr rfl; intro i _; simp [coord, i.isLt]
  rw [cut, ← h2, ← h1, hx]; norm_num

lemma coord_neg {n : ℕ} (x : Sph n) (k : ℕ) : coord (-x) k = - coord x k := by
  unfold coord; split_ifs <;> simp

lemma cut_neg {n : ℕ} (x : Sph n) (k : ℕ) : cut (-x) k = cut x k := by
  simp [cut, coord_neg]

/-- `sign u * D` is continuous when `D` vanishes wherever `u` does. -/
lemma continuous_sign_mul {X : Type*} [TopologicalSpace X] {u D : X → ℝ} (hu : Continuous u)
    (hD : Continuous D) (h0 : ∀ x, u x = 0 → D x = 0) :
    Continuous fun x => Real.sign (u x) * D x := by
  rw [continuous_iff_continuousAt]
  intro x0
  by_cases hx : u x0 = 0
  · have hD0 := h0 x0 hx
    have : ContinuousAt (fun x => ‖D x‖) x0 := hD.continuousAt.norm
    have ht : Filter.Tendsto (fun x => Real.sign (u x) * D x) (nhds x0) (nhds 0) := by
      apply squeeze_zero_norm (a := fun x => ‖D x‖)
      · intro x
        rw [norm_mul]
        have : ‖Real.sign (u x)‖ ≤ 1 := by
          rcases Real.sign_apply_eq (u x) with h | h | h <;> simp [h]
        calc _ ≤ 1 * ‖D x‖ := by gcongr
          _ = _ := one_mul _
      · have := this.tendsto
        simpa [hD0] using this
    simpa [ContinuousAt, hx, hD0] using ht
  · have hne : ∀ᶠ x in nhds x0, u x ≠ 0 :=
      hu.continuousAt.eventually_ne hx
    have hsign : ContinuousAt (fun x => Real.sign (u x)) x0 := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have : ∀ᶠ x in nhds x0, u x < 0 := hu.continuousAt.eventually (gt_mem_nhds hneg)
        exact (continuousAt_const (y := (-1 : ℝ))).congr
          (this.mono fun x hx => by simp [Real.sign_of_neg hx])
      · have : ∀ᶠ x in nhds x0, 0 < u x := hu.continuousAt.eventually (lt_mem_nhds hpos)
        exact (continuousAt_const (y := (1 : ℝ))).congr
          (this.mono fun x hx => by simp [Real.sign_of_pos hx])
    exact hsign.mul hD.continuousAt


/-- The Borsuk–Ulam map attached to `g`. -/
noncomputable def pinkusMap {n : ℕ} (g : Fin n → ℝ → ℝ) (x : Sph n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => ∑ k ∈ range (n + 1),
    Real.sign (coord x k) * (prim (g i) (cut x (k + 1)) - prim (g i) (cut x k))

lemma pinkusMap_continuous {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) volume) : Continuous (pinkusMap g) := by
  unfold pinkusMap
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine continuous_finsetSum _ fun k _ => ?_
  have hp := prim_continuous (hg i)
  refine continuous_sign_mul (continuous_coord k) ?_ ?_
  · exact (hp.comp (continuous_cut (n := n) (k + 1))).sub (hp.comp (continuous_cut k))
  · intro x hx
    simp [cut_succ, hx]

lemma pinkusMap_odd {n : ℕ} (g : Fin n → ℝ → ℝ) (x : Sph n) :
    pinkusMap g (-x) = -pinkusMap g x := by
  ext i
  simp only [pinkusMap, PiLp.neg_apply, cut_neg, coord_neg, Real.sign_neg, neg_mul]
  rw [← sum_neg_distrib]

theorem hobbyRice_of_borsukUlam (n : ℕ) (hBU : BorsukUlam n)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) volume) :
    ∃ (r : ℕ) (ξ : Fin (r + 2) → ℝ),
      r ≤ n ∧ ξ 0 = 0 ∧ ξ (Fin.last (r + 1)) = 1 ∧ StrictMono ξ ∧
      ∀ i : Fin n,
        ∑ j : Fin (r + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) * ∫ t in ξ j.castSucc..ξ j.succ, g i t = 0 := by
  obtain ⟨x, hxs, hx0⟩ := hBU (pinkusMap g) (pinkusMap_continuous hg).continuousOn
    (fun x _ => pinkusMap_odd g x)
  have hx : ‖x‖ = 1 := by simpa using hxs
  have hzero : ∀ i, ∑ k ∈ range (n + 1),
      Real.sign (coord x k) * (prim (g i) (cut x (k + 1)) - prim (g i) (cut x k)) = 0 := by
    intro i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hx0
    simpa [pinkusMap] using this
  -- replace `sign` by a genuine `±1` sign
  set σ : ℕ → ℝ := fun k => if coord x k < 0 then -1 else 1 with hσdef
  have hσ : ∀ k, σ k = 1 ∨ σ k = -1 := fun k => by
    by_cases h : coord x k < 0 <;> simp [hσdef, h]
  set Gv : ℝ → (Fin n → ℝ) := fun s i => prim (g i) s with hGv
  have hV : ∑ k ∈ range (n + 1), σ k • (Gv (cut x (k + 1)) - Gv (cut x k)) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hzero i]
    apply sum_congr rfl
    intro k _
    by_cases h0 : coord x k = 0
    · simp [cut_succ, h0]
    · congr 1
      rcases lt_or_gt_of_ne h0 with h | h
      · simp [hσdef, h, Real.sign_of_neg h]
      · simp [hσdef, not_lt.mpr h.le, Real.sign_of_pos h]
  have hlt : cut x 0 < cut x (n + 1) := by rw [cut_zero, cut_last x hx]; norm_num
  obtain ⟨r, ε, ξ, h1, h2, h3, h4, h5, h6⟩ := pinkus_merge Gv σ (cut x) hσ (cut_mono x) (n + 1) hlt
  rw [hV] at h6
  have hξ0 : ξ 0 = 0 := by rw [h2, cut_zero]
  have hξ1 : ξ (r + 1) = 1 := by rw [h3, cut_last x hx]
  have hstrict : StrictMono (fun k : Fin (r + 2) => ξ (k : ℕ)) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    simpa using h4 j (by omega)
  have hmono := hstrict.monotone
  have hmem : ∀ k : Fin (r + 2), ξ (k : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · have := hmono (Fin.zero_le k); simpa [hξ0] using this
    · have := hmono (Fin.le_last k); simpa [hξ1] using this
  refine ⟨r, fun k => ξ k, by omega, by simpa using hξ0, by simpa using hξ1, hstrict, ?_⟩
  intro i
  have hi := congrArg (fun v : Fin n → ℝ => v i) h6
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, hGv] at hi
  have hsum : ∑ j : Fin (r + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) *
      ∫ t in ξ (j.castSucc : ℕ)..ξ (j.succ : ℕ), g i t =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ (j + 1) * (prim (g i) (ξ (j + 1)) - prim (g i) (ξ j)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (-1 : ℝ) ^ (j + 1) *
      (prim (g i) (ξ (j + 1)) - prim (g i) (ξ j)))]
    apply sum_congr rfl
    intro j _
    rw [integral_eq_prim (hg i) (hmem j.castSucc) (hmem j.succ)]
    simp
  have hε : ε ≠ 0 := by rcases h5 with h | h <;> simp [h]
  show ∑ j : Fin (r + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) *
      ∫ t in ξ (j.castSucc : ℕ)..ξ (j.succ : ℕ), g i t = 0
  rw [hsum]
  have : ε * ∑ j ∈ range (r + 1), (-1 : ℝ) ^ (j + 1) *
      (prim (g i) (ξ (j + 1)) - prim (g i) (ξ j)) = 0 := by
    rw [mul_sum, ← hi.symm]
    apply sum_congr rfl; intro j _; ring
  exact (mul_eq_zero.mp this).resolve_left hε

/-- Pinkus' reduction: Borsuk–Ulam in all dimensions implies the Hobby–Rice theorem (statement A). -/
theorem statementA_of_borsukUlam (h : ∀ n, BorsukUlam n) : A.Statement :=
  fun n _ g hg => hobbyRice_of_borsukUlam n (h n) g hg

end TuriMath.HobbyRice
