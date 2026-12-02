import Mathlib

/-!
# Lemma 3: Borsuk–Ulam (odd form) from Tucker's lemma (Euler)

Parent issue TuriMath/hobby-rice-theorem#1, tracking issue #5.

Tucker's lemma enters only as the explicit hypothesis `TuckerFine n` (no axiom). It is the sphere form
of Tucker's lemma for arbitrarily fine antipodally symmetric triangulations of `S^n`, keeping only what
the limit argument needs: a finite antipodal set `V` of points of `S^n` such that every odd labelling
with labels `±1, …, ±n` has two points at distance `≤ δ` (the endpoints of a complementary edge)
carrying opposite labels. A label is `(i, s) : Fin n × Bool`; its negative is `(i, !s)`.

Main result: `TuriMath.HobbyRice.borsukUlam_of_tucker : TuckerFine n → BorsukUlam n`.
-/

namespace TuriMath.HobbyRice

/-- The ambient space `ℝ^{n+1}` containing `S^n`. -/
abbrev Sph (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- Negation of a Tucker label `(i, s)`, i.e. `-(±i)`. -/
def labNeg {n : ℕ} (l : Fin n × Bool) : Fin n × Bool := (l.1, !l.2)

/-- Tucker's lemma, fine-mesh sphere form (the output of Lemma 2). -/
def TuckerFine (n : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ V : Finset (Sph n), (∀ v ∈ V, ‖v‖ = 1 ∧ -v ∈ V) ∧
    ∀ lab : Sph n → Fin n × Bool, (∀ v ∈ V, lab (-v) = labNeg (lab v)) →
      ∃ u ∈ V, ∃ v ∈ V, dist u v ≤ δ ∧ lab v = labNeg (lab u)

/-- Borsuk–Ulam, odd form: a continuous odd map `S^n → ℝ^n` has a zero. -/
def BorsukUlam (n : ℕ) : Prop :=
  ∀ f : Sph n → EuclideanSpace ℝ (Fin n),
    ContinuousOn f (Metric.sphere 0 1) → (∀ x ∈ Metric.sphere (0 : Sph n) 1, f (-x) = -f x) →
      ∃ x ∈ Metric.sphere (0 : Sph n) 1, f x = 0

/-- An index of a coordinate of maximal absolute value (canonical: depends only on `a`). -/
noncomputable def argmaxIdx {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin n)) a
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

lemma argmaxIdx_spec {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (j : Fin n) :
    a j ≤ a (argmaxIdx hn a) :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin n)) a
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ _)

/-- The Tucker labelling attached to `f`. -/
noncomputable def tuckerLab {n : ℕ} (hn : 1 ≤ n) (f : Sph n → EuclideanSpace ℝ (Fin n))
    (x : Sph n) : Fin n × Bool :=
  let i := argmaxIdx hn (fun j => |f x j|)
  (i, decide (0 < f x i))

lemma tuckerLab_neg {n : ℕ} (hn : 1 ≤ n) (f : Sph n → EuclideanSpace ℝ (Fin n)) (x : Sph n)
    (hodd : f (-x) = -f x) (hne : f x ≠ 0) :
    tuckerLab hn f (-x) = labNeg (tuckerLab hn f x) := by
  have h1 : (fun j => |f (-x) j|) = (fun j => |f x j|) := by
    funext j; simp [hodd]
  have hpos : 0 < |f x (argmaxIdx hn (fun j => |f x j|))| := by
    by_contra hle
    apply hne
    have h0 : ∀ j, |f x j| ≤ 0 := fun j =>
      (argmaxIdx_spec hn (fun j => |f x j|) j).trans (not_lt.mp hle)
    ext j
    simpa using h0 j
  have hne' : f x (argmaxIdx hn (fun j => |f x j|)) ≠ 0 := fun h => by simp [h] at hpos
  simp only [tuckerLab, labNeg, hodd, PiLp.neg_apply, Prod.mk.injEq]
  rcases lt_or_gt_of_ne hne' with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

theorem borsukUlam_of_tucker {n : ℕ} (hT : TuckerFine n) : BorsukUlam n := by
  intro f hcont hodd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨EuclideanSpace.single 0 1, by simp, Subsingleton.elim _ _⟩
  by_contra hno
  push Not at hno
  have hS : IsCompact (Metric.sphere (0 : Sph n) 1) := isCompact_sphere 0 1
  have hnonempty : (Metric.sphere (0 : Sph n) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨x0, hx0, hmin⟩ :=
    hS.exists_isMinOn hnonempty (continuous_norm.comp_continuousOn hcont)
  set m := ‖f x0‖ with hm
  have hmpos : 0 < m := norm_pos_iff.mpr (hno x0 hx0)
  have hmin' : ∀ x ∈ Metric.sphere (0 : Sph n) 1, m ≤ ‖f x‖ := fun x hx => hmin hx
  set η : ℝ := m / (n + 1) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hcont) η hηpos
  obtain ⟨V, hV, hlab⟩ := hT (δ / 2) (by positivity)
  have hVs : ∀ v ∈ V, v ∈ Metric.sphere (0 : Sph n) 1 := fun v hv => by
    simpa using (hV v hv).1
  obtain ⟨u, hu, v, hv, huv, hcomp⟩ := hlab (tuckerLab hn f) (fun v hv =>
    tuckerLab_neg hn f v (hodd v (hVs v hv)) (hno v (hVs v hv)))
  have hd : dist (f u) (f v) < η := hunif u (hVs u hu) v (hVs v hv) (by linarith)
  -- unfold the complementary labels
  set i := argmaxIdx hn (fun j => |f u j|) with hi
  set i' := argmaxIdx hn (fun j => |f v j|) with hi'
  simp only [tuckerLab, labNeg, Prod.mk.injEq] at hcomp
  obtain ⟨hii, hs⟩ := hcomp
  have hii' : i' = i := hii
  -- opposite signs at coordinate i
  have hopp : |f u i| ≤ |f u i - f v i| := by
    have hs' : decide (0 < f v i') = !decide (0 < f u i) := hs
    rw [hii'] at hs'
    by_cases h : 0 < f u i
    · have h2 : ¬ 0 < f v i := by simpa [h] using hs'
      rw [abs_of_pos h, abs_of_pos (by linarith [not_lt.mp h2])]
      linarith [not_lt.mp h2]
    · have h2 : 0 < f v i := by simpa [h] using hs'
      rw [abs_of_nonpos (not_lt.mp h), abs_of_neg (by linarith [not_lt.mp h])]
      linarith
  have hcoord : |f u i - f v i| ≤ dist (f u) (f v) := by
    have := EuclideanSpace.dist_eq (f u) (f v)
    calc |f u i - f v i| = Real.sqrt ((f u i - f v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ dist (f u) (f v) := by
        rw [this]
        apply Real.sqrt_le_sqrt
        simp only [Real.dist_eq, sq_abs]
        exact Finset.single_le_sum (f := fun j => (f u j - f v j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hc : |f u i| < η := lt_of_le_of_lt (hopp.trans hcoord) hd
  -- norm of f u is controlled by its largest coordinate
  have hnorm : ‖f u‖ ^ 2 ≤ n * |f u i| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    calc ∑ j, ‖f u j‖ ^ 2 ≤ ∑ _j : Fin n, |f u i| ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (argmaxIdx_spec hn (fun j => |f u j|) j) 2
      _ = n * |f u i| ^ 2 := by simp
  have hm2 : m ^ 2 ≤ ‖f u‖ ^ 2 :=
    pow_le_pow_left₀ hmpos.le (hmin' u (hVs u hu)) 2
  have hc2 : |f u i| ^ 2 < η ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (n : ℝ) * η ^ 2 < m ^ 2 := by
    have : η * (n + 1) = m := by rw [hη]; field_simp
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    nlinarith [mul_pos hηpos hηpos, mul_pos hnpos hηpos]
  nlinarith [mul_lt_mul_of_pos_left hc2 hnpos]

end TuriMath.HobbyRice
