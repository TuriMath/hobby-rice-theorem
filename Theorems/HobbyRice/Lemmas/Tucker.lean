import Mathlib
import Theorems.HobbyRice.Lemmas.BorsukUlam
import Theorems.HobbyRice.Lemmas.TuckerParity

/-!
# Lemma 2: Tucker's lemma, fine-mesh sphere form (Euler)

Tracking issue TuriMath/hobby-rice-theorem#4.

`TuriMath.HobbyRice.tuckerFine : ∀ n, TuckerFine n`.

The combinatorial core is `TC.cell_tucker` (`TuckerParity.lean`): Tucker's lemma for the barycentric
subdivision of the cubical grid of `[-m, m]^n`, proved by the Freund–Todd parity argument (double
counting in `Sig k`/`Lam k`, induction on `k`).  Here we transport it to the sphere: the grid
points are mapped into `S^n` by `x ↦ (x, 1 - ‖x‖∞) / ‖(x, 1 - ‖x‖∞)‖`, which is odd on the boundary
of the cube and uniformly continuous.
-/

namespace TuriMath.HobbyRice

open TC

variable {n : ℕ}

/-- The point `(x, 1 - ‖x‖) ∈ ℝ^(n+1)` (sup norm on `x`). -/
noncomputable def lift (n : ℕ) (x : Fin n → ℝ) : Sph n :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x (1 - ‖x‖))

theorem lift_castSucc (x : Fin n → ℝ) (i : Fin n) : lift n x (Fin.castSucc i) = x i := by
  simp [lift]

theorem lift_last (x : Fin n → ℝ) : lift n x (Fin.last n) = 1 - ‖x‖ := by
  simp [lift]

theorem lift_ne_zero (x : Fin n → ℝ) : lift n x ≠ 0 := by
  intro h
  have h1 : x = 0 := by
    funext i
    have := congrArg (fun v : Sph n => v (Fin.castSucc i)) h
    simpa [lift_castSucc] using this
  have h2 := congrArg (fun v : Sph n => v (Fin.last n)) h
  simp [lift_last, h1] at h2

theorem continuous_lift : Continuous (lift n) := by
  unfold lift
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine Continuous.finSnoc continuous_id ?_
  exact continuous_const.sub continuous_norm

/-- Radial projection of `lift` to the unit sphere. -/
noncomputable def proj (n : ℕ) (x : Fin n → ℝ) : Sph n := (‖lift n x‖)⁻¹ • lift n x

theorem norm_proj (x : Fin n → ℝ) : ‖proj n x‖ = 1 := by
  unfold proj
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (lift_ne_zero x))

theorem continuous_proj : Continuous (proj n) := by
  unfold proj
  refine Continuous.smul (Continuous.inv₀ continuous_lift.norm fun x => ?_) continuous_lift
  exact norm_ne_zero_iff.mpr (lift_ne_zero x)

theorem lift_neg {x : Fin n → ℝ} (hx : ‖x‖ = 1) : lift n (-x) = - lift n x := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift_last, hx]
  | cast i => simp [lift_castSucc]

theorem proj_neg {x : Fin n → ℝ} (hx : ‖x‖ = 1) : proj n (-x) = - proj n x := by
  unfold proj
  rw [lift_neg hx, norm_neg, smul_neg]

/-- The real point of a cell, in the cube `[-1, 1]^n`. -/
noncomputable def xc (m : ℕ) (c : Cell n) : Fin n → ℝ := fun i => (c i : ℝ) / (2 * m)

theorem xc_neg (m : ℕ) (c : Cell n) : xc m (-c) = -xc m c := by
  funext i; simp [xc, neg_div]

theorem norm_xc_le {m : ℕ} (hm : 1 ≤ m) {c : Cell n} (hc : inBox m c) : ‖xc m c‖ ≤ 1 := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have h := hc i
  have h1 : (-(2 * (m : ℝ)) ≤ c i) := by exact_mod_cast h.1
  have h2 : ((c i : ℝ) ≤ 2 * m) := by exact_mod_cast h.2
  simp only [xc, Real.norm_eq_abs, abs_div, abs_of_pos hm']
  rw [div_le_one hm']
  exact abs_le.mpr ⟨h1, h2⟩

theorem norm_xc_eq {m : ℕ} (hm : 1 ≤ m) {c : Cell n} (hc : inBox m c) (hb : bdry m c) :
    ‖xc m c‖ = 1 := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  refine le_antisymm (norm_xc_le hm hc) ?_
  obtain ⟨i, hi⟩ := hb
  have : ‖xc m c i‖ = 1 := by
    simp only [xc, Real.norm_eq_abs, abs_div, abs_of_pos hm']
    rw [div_eq_one_iff_eq hm'.ne']
    rcases hi with h | h
    · rw [h]; simp
    · rw [h]; simp
  rw [← this]
  exact norm_le_pi_norm (xc m c) i

theorem dist_xc_le {m : ℕ} (hm : 1 ≤ m) {a b : Cell n} (h : cle a b) :
    dist (xc m a) (xc m b) ≤ 1 / (2 * m) := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hi := h i
  have : |((a i : ℝ) - b i)| ≤ 1 := by
    rw [abs_le]
    rcases hi with h | ⟨_, h | h⟩
    · rw [h]; simp
    · rw [h]; push_cast; constructor <;> linarith
    · rw [h]; push_cast; constructor <;> linarith
  simp only [xc, Real.dist_eq]
  rw [← sub_div, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right this hm'.le

/-- **Tucker's lemma, fine-mesh form** (output of Lemma 2). -/
theorem tuckerFine (n : ℕ) : TuckerFine n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro δ hδ
    refine ⟨∅, by simp, fun lab _ => ?_⟩
    exact (lab 0).1.elim0
  intro δ hδ
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall _ _
  have huc := hK.uniformContinuousOn_of_continuous continuous_proj.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη'⟩ := huc δ hδ
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / η)
  set m : ℕ := m0 + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmη : 1 / (2 * (m : ℝ)) < η := by
    have h1 : 1 / η < (m : ℝ) := by
      have : (m0 : ℝ) < m := by rw [hmdef]; push_cast; linarith
      linarith
    have hm' : (0 : ℝ) < m := by positivity
    rw [div_lt_iff₀ hη] at h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  set S : Finset (Sph n) := (boxF n m).image (fun c => proj n (xc m c)) with hS
  refine ⟨S ∪ S.image Neg.neg, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨norm_proj _, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hv, rfl⟩)⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨by rw [norm_neg]; exact norm_proj _, Finset.mem_union_left _ ?_⟩
      rw [neg_neg]; exact hw
  · intro lab hlab
    set lab' : Cell n → Fin n × Bool := fun c => lab (proj n (xc m c)) with hlab'
    have hodd : ∀ c : Cell n, inBox m c → bdry m c → lab' (-c) = lneg (lab' c) := by
      intro c hc hb
      have hmem : proj n (xc m c) ∈ S ∪ S.image Neg.neg :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, mem_boxF.mpr hc, rfl⟩)
      simp only [hlab', xc_neg, proj_neg (norm_xc_eq hm1 hc hb)]
      exact hlab _ hmem
    obtain ⟨a, b, ha, hb, hab, hl⟩ := cell_tucker m lab' hm1 hodd
    have hmemS : ∀ c, inBox m c → proj n (xc m c) ∈ S ∪ S.image Neg.neg := fun c hc =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, mem_boxF.mpr hc, rfl⟩)
    refine ⟨proj n (xc m a), hmemS a ha, proj n (xc m b), hmemS b hb, ?_, hl⟩
    have h1 : xc m a ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      rw [mem_closedBall_zero_iff]; exact norm_xc_le hm1 ha
    have h2 : xc m b ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      rw [mem_closedBall_zero_iff]; exact norm_xc_le hm1 hb
    exact (hη' _ h1 _ h2 ((dist_xc_le hm1 hab).trans_lt hmη)).le

/-- Borsuk–Ulam, odd form, unconditionally (Lemma 3 applied to Lemma 2). -/
theorem borsukUlam (n : ℕ) : BorsukUlam n := borsukUlam_of_tucker (tuckerFine n)

end TuriMath.HobbyRice
