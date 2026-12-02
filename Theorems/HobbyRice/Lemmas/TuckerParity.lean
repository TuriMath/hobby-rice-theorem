import Mathlib
import Theorems.HobbyRice.Lemmas.TuckerLabels
import Theorems.HobbyRice.Lemmas.TuckerCount

/-!
# Tucker's lemma, combinatorial core: the parity argument (Euler)

Double counting of the incidences "facet `σ` of `ρ` with `λ(σ) = S(ρ)`" between
`Sig k` (simplices with `k` cells and `k` distinct labels covering their signed support) and
`Lam k` (simplices with `k+1` cells and signed support of size `k`).
-/

open Finset
open scoped Classical

namespace TuriMath.HobbyRice.TC

variable {n : ℕ}

/-- The negative of a label. -/
def lneg (p : Fin n × Bool) : Fin n × Bool := (p.1, !p.2)

theorem lneg_lneg (p : Fin n × Bool) : lneg (lneg p) = p := by simp [lneg]

variable (m : ℕ) (lab : Cell n → Fin n × Bool)

/-- No complementary pair of labels on comparable cells of the box. -/
def NoCompl : Prop :=
  ∀ a b : Cell n, inBox m a → inBox m b → cle a b → lab b ≠ lneg (lab a)

/-- Simplices with `k` cells and `k` distinct... (`k` labels) covering the signed support. -/
noncomputable def Sig (k : ℕ) : Finset (Finset (Cell n)) :=
  (boxF n m).powerset.filter fun σ =>
    σ.card = k ∧ IsCh σ ∧ (σ.image lab).card = k ∧ SS σ ⊆ σ.image lab

/-- Simplices with `k+1` cells and signed support of size `k`, labels covering the support. -/
noncomputable def Lam (k : ℕ) : Finset (Finset (Cell n)) :=
  (boxF n m).powerset.filter fun ρ =>
    ρ.card = k + 1 ∧ IsCh ρ ∧ (SS ρ).card = k ∧ SS ρ ⊆ ρ.image lab

theorem mem_Sig {k : ℕ} {σ : Finset (Cell n)} :
    σ ∈ Sig m lab k ↔ σ ⊆ boxF n m ∧ σ.card = k ∧ IsCh σ ∧ (σ.image lab).card = k ∧
      SS σ ⊆ σ.image lab := by
  simp [Sig]

theorem mem_Lam {k : ℕ} {ρ : Finset (Cell n)} :
    ρ ∈ Lam m lab k ↔ ρ ⊆ boxF n m ∧ ρ.card = k + 1 ∧ IsCh ρ ∧ (SS ρ).card = k ∧
      SS ρ ⊆ ρ.image lab := by
  simp [Lam]

/-- `σ` is a facet of `ρ` whose labels are exactly the signed support of `ρ`. -/
def Rel (σ ρ : Finset (Cell n)) : Prop :=
  σ ⊆ ρ ∧ σ.card + 1 = ρ.card ∧ σ.image lab = SS ρ

theorem exists_erase_of_rel {σ ρ : Finset (Cell n)} (h : σ ⊆ ρ) (hc : σ.card + 1 = ρ.card) :
    ∃ c ∈ ρ, σ = ρ.erase c := by
  have hd : (ρ \ σ).card = 1 := by rw [Finset.card_sdiff_of_subset h]; omega
  obtain ⟨c, hcs⟩ := Finset.card_eq_one.mp hd
  have hcm : c ∈ ρ \ σ := by rw [hcs]; exact mem_singleton_self c
  rw [mem_sdiff] at hcm
  refine ⟨c, hcm.1, ?_⟩
  ext x
  rw [mem_erase]
  constructor
  · intro hx
    refine ⟨fun hxc => hcm.2 (hxc ▸ hx), h hx⟩
  · rintro ⟨hxc, hx⟩
    by_contra hxs
    have : x ∈ ρ \ σ := mem_sdiff.mpr ⟨hx, hxs⟩
    rw [hcs, mem_singleton] at this
    exact hxc this

theorem erase_injOn (ρ : Finset (Cell n)) : Set.InjOn (fun c => ρ.erase c) (ρ : Set (Cell n)) := by
  intro c hc c' hc' h
  by_contra hne
  have : c ∈ ρ.erase c' := mem_erase.mpr ⟨hne, hc⟩
  simp only at h
  rw [← h] at this
  exact (mem_erase.mp this).1 rfl

/-- Degree on the `Lam` side: one or two facets. -/
theorem degA (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) {ρ : Finset (Cell n)} (hρ : ρ ∈ Lam m lab k) :
    ((Sig m lab k).filter fun σ => Rel lab σ ρ).card =
      if (ρ.image lab).card = k + 1 then 1 else 2 := by
  rw [mem_Lam] at hρ
  obtain ⟨hρbox, hcard, hch, hS, hhap⟩ := hρ
  have key : ((Sig m lab k).filter fun σ => Rel lab σ ρ) =
      (ρ.filter fun c => (ρ.erase c).image lab = SS ρ).image (fun c => ρ.erase c) := by
    ext σ
    rw [mem_filter, mem_Sig, mem_image]
    unfold Rel
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨_, hσc, _, _, _⟩, hsub, hcc, himg⟩
      obtain ⟨c, hc, rfl⟩ := exists_erase_of_rel hsub hcc
      exact ⟨c, ⟨hc, himg⟩, rfl⟩
    · rintro ⟨c, ⟨hc, himg⟩, rfl⟩
      have hcard' : (ρ.erase c).card = k := by rw [Finset.card_erase_of_mem hc]; omega
      refine ⟨⟨(Finset.erase_subset _ _).trans hρbox, hcard', hch.mono (Finset.erase_subset _ _),
        by rw [himg]; exact hS, ?_⟩, Finset.erase_subset _ _, by rw [hcard']; omega, himg⟩
      rw [himg]
      exact SS_mono (Finset.erase_subset _ _)
  rw [key, Finset.card_image_of_injOn ((erase_injOn ρ).mono (by intro x hx; exact (mem_filter.mp hx).1))]
  have hle : (ρ.image lab).card ≤ ρ.card := Finset.card_image_le
  have hge : (SS ρ).card ≤ (ρ.image lab).card := Finset.card_le_card hhap
  by_cases hl : (ρ.image lab).card = k + 1
  · rw [if_pos hl]
    exact degA_one ρ lab (SS ρ) hhap (by omega) (by omega)
  · rw [if_neg hl]
    have hl' : (ρ.image lab).card = k := by omega
    have heq : ρ.image lab = SS ρ := (Finset.eq_of_subset_of_card_le hhap (by omega)).symm
    have := degA_two ρ lab (by omega)
    rw [heq] at this
    exact this


/-- Degree on the `Sig` side: the number of cells completing `σ`. -/
theorem degB {k : ℕ} {σ : Finset (Cell n)} (hσ : σ ∈ Sig m lab k) :
    ((Lam m lab k).filter fun ρ => Rel lab σ ρ).card = (Fill m σ (σ.image lab)).card := by
  rw [mem_Sig] at hσ
  obtain ⟨hσbox, hcard, hch, hl, hhap⟩ := hσ
  have key : ((Lam m lab k).filter fun ρ => Rel lab σ ρ) =
      (Fill m σ (σ.image lab)).image (fun c => insert c σ) := by
    ext ρ
    rw [mem_filter, mem_Lam, mem_image]
    unfold Rel
    constructor
    · rintro ⟨⟨hρbox, hρc, hρch, hρS, hρhap⟩, hsub, hcc, himg⟩
      obtain ⟨c, hc, hσe⟩ := exists_erase_of_rel hsub hcc
      have hρe : ρ = insert c σ := by rw [hσe, Finset.insert_erase hc]
      have hcσ : c ∉ σ := by rw [hσe]; exact fun h => (mem_erase.mp h).1 rfl
      subst hρe
      exact ⟨c, mem_Fill.mpr ⟨mem_boxF.mp (hρbox (mem_insert_self c σ)), hcσ, hρch, himg.symm⟩,
        rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hcb, hcσ, hchρ, hS⟩ := mem_Fill.mp hc
      refine ⟨⟨?_, ?_, hchρ, ?_, ?_⟩, Finset.subset_insert _ _, ?_, hS.symm⟩
      · exact Finset.insert_subset (mem_boxF.mpr hcb) hσbox
      · rw [Finset.card_insert_of_notMem hcσ, hcard]
      · rw [hS]; exact hl
      · rw [hS]; exact Finset.image_subset_image (Finset.subset_insert _ _)
      · rw [Finset.card_insert_of_notMem hcσ]
  rw [key, Finset.card_image_of_injOn]
  intro c hc c' hc' h
  have hcσ := (mem_Fill.mp hc).2.1
  have hcσ' := (mem_Fill.mp hc').2.1
  simp only at h
  have : c ∈ insert c' σ := by rw [← h]; exact mem_insert_self c σ
  rcases mem_insert.mp this with h1 | h1
  · exact h1
  · exact absurd h1 hcσ


theorem Sig_free {k : ℕ} (hfree : NoCompl m lab) {σ : Finset (Cell n)} (hσ : σ ∈ Sig m lab k) :
    ∀ p ∈ σ.image lab, (p.1, !p.2) ∉ σ.image lab := by
  rw [mem_Sig] at hσ
  obtain ⟨hbox, -, hch, -, -⟩ := hσ
  intro p hp hq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  obtain ⟨b, hb, hbq⟩ := mem_image.mp hq
  have hbq' : lab b = lneg (lab a) := hbq
  rcases hch a ha b hb with h | h
  · exact hfree a b (mem_boxF.mp (hbox ha)) (mem_boxF.mp (hbox hb)) h hbq'
  · apply hfree b a (mem_boxF.mp (hbox hb)) (mem_boxF.mp (hbox ha)) h
    rw [hbq', lneg_lneg]

/-- The tight simplices of `Sig k` lying in the boundary of the cube. -/
noncomputable def TB (k : ℕ) : Finset (Finset (Cell n)) :=
  (Sig m lab k).filter fun σ => SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c

/-- The loose simplices of `Sig k`. -/
noncomputable def Lo (k : ℕ) : Finset (Finset (Cell n)) :=
  (Sig m lab k).filter fun σ => SS σ ≠ σ.image lab

/-- The number of `ρ ∈ Lam k` with `k + 1` distinct labels. -/
noncomputable def aN (k : ℕ) : ℕ :=
  ((Lam m lab k).filter fun ρ => (ρ.image lab).card = k + 1).card

theorem Lo_eq {k : ℕ} (hk : 1 ≤ k) :
    Lo m lab k = (Lam m lab (k - 1)).filter fun ρ => (ρ.image lab).card = (k - 1) + 1 := by
  ext σ
  rw [Lo, mem_filter, mem_filter, mem_Sig, mem_Lam]
  constructor
  · rintro ⟨⟨hbox, hcard, hch, hl, hhap⟩, hne⟩
    have hlt : (SS σ).card < (σ.image lab).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hhap, hne⟩)
    have hne' : σ.Nonempty := by rw [← Finset.card_pos]; omega
    have := hch.card_le_SS hne'
    refine ⟨⟨hbox, by omega, hch, by omega, hhap⟩, by omega⟩
  · rintro ⟨⟨hbox, hcard, hch, hS, hhap⟩, hl⟩
    refine ⟨⟨hbox, by omega, hch, by omega, hhap⟩, ?_⟩
    intro h
    rw [h] at hS
    omega


theorem parity_step (hm : 1 ≤ m) (hfree : NoCompl m lab) {k : ℕ} (hk : 1 ≤ k) :
    (aN m lab k : ZMod 2) = ((TB m lab k).card : ZMod 2) + (aN m lab (k - 1) : ZMod 2) := by
  have dc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Rel lab)
    (s := Sig m lab k) (t := Lam m lab k)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at dc
  have hdc := congrArg (fun x : ℕ => (x : ZMod 2)) dc
  simp only [Nat.cast_sum] at hdc
  -- the `Lam` side
  have hR : (∑ ρ ∈ Lam m lab k, (((Sig m lab k).filter fun σ => Rel lab σ ρ).card : ZMod 2)) =
      (aN m lab k : ZMod 2) := by
    unfold aN
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [degA m lab hm hk hρ]
    by_cases h : (ρ.image lab).card = k + 1 <;> simp [h]
    decide
  -- the `Sig` side
  have hLsum : (∑ σ ∈ Sig m lab k, (((Lam m lab k).filter fun ρ => Rel lab σ ρ).card : ZMod 2)) =
      (((Sig m lab k).filter fun σ =>
        (SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c) ∨ SS σ ≠ σ.image lab).card : ℕ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [degB m lab hσ]
    have hσ' := hσ
    rw [mem_Sig] at hσ'
    obtain ⟨hσbox, hcard, hch, hl, hhap⟩ := hσ'
    have fc := fill_count (m := m) (k := k) hm hk (σ := σ) (U := σ.image lab)
      (fun x hx => mem_boxF.mp (hσbox hx)) hch hcard hl hhap (Sig_free m lab hfree hσ)
    by_cases ht : SS σ = σ.image lab
    · rw [fc.1 ht]
      by_cases hb : ∀ c ∈ σ, bdry m c
      · have hP : (SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c) ∨ SS σ ≠ σ.image lab := Or.inl ⟨ht, hb⟩
        rw [if_pos hb, if_pos hP]; try simp
      · have hP : ¬ ((SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c) ∨ SS σ ≠ σ.image lab) := by tauto
        rw [if_neg hb, if_neg hP]; decide
    · rw [fc.2 ht]
      have hP : (SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c) ∨ SS σ ≠ σ.image lab := Or.inr ht
      rw [if_pos hP]; try simp
  have hsplit : ((Sig m lab k).filter fun σ =>
        (SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c) ∨ SS σ ≠ σ.image lab).card =
      (TB m lab k).card + (aN m lab (k - 1)) := by
    rw [Finset.filter_or]
    have hd : Disjoint ((Sig m lab k).filter fun σ => SS σ = σ.image lab ∧ ∀ c ∈ σ, bdry m c)
        ((Sig m lab k).filter fun σ => SS σ ≠ σ.image lab) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      exact h2 h1.1
    rw [Finset.card_union_of_disjoint hd]
    have : ((Sig m lab k).filter fun σ => SS σ ≠ σ.image lab) = Lo m lab k := rfl
    rw [this, Lo_eq m lab hk]
    rfl
  rw [← hR, ← hdc, hLsum, hsplit]
  push_cast
  rfl


/-! ### Antipodal involution on the boundary simplices -/

theorem cle_neg {a b : Cell n} (h : cle a b) : cle (-a) (-b) := by
  intro i
  have := h i
  simp only [Pi.neg_apply]
  omega

theorem rk_neg (c : Cell n) : rk (-c) = rk c := by
  unfold rk
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
  omega

theorem inBox_neg {c : Cell n} (h : inBox m c) : inBox m (-c) := by
  intro i
  have := h i
  simp only [Pi.neg_apply]
  omega

theorem bdry_neg {c : Cell n} (h : bdry m c) : bdry m (-c) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  simp only [Pi.neg_apply]
  omega

theorem sgn_neg (c : Cell n) : sgn (-c) = (sgn c).image lneg := by
  ext ⟨i, b⟩
  rw [mem_sgn, mem_image]
  constructor
  · intro h
    refine ⟨(i, !b), ?_, ?_⟩
    · rw [mem_sgn]
      cases b <;> simp at h ⊢ <;> omega
    · simp [lneg]
  · rintro ⟨⟨j, b'⟩, hq, hl⟩
    rw [mem_sgn] at hq
    simp only [lneg, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases b' <;> simp at hq ⊢ <;> omega

theorem SS_neg_image (σ : Finset (Cell n)) :
    SS (σ.image fun c => -c) = (SS σ).image lneg := by
  ext p
  rw [mem_SS, mem_image]
  constructor
  · rintro ⟨c, hc, hp⟩
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    rw [sgn_neg, mem_image] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    exact ⟨q, mem_SS.mpr ⟨c', hc', hq⟩, hqp⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨c, hc, hqc⟩ := mem_SS.mp hq
    refine ⟨-c, mem_image_of_mem _ hc, ?_⟩
    rw [sgn_neg]
    exact mem_image_of_mem _ hqc

theorem lneg_injective : Function.Injective (lneg : Fin n × Bool → Fin n × Bool) := by
  intro p q h
  have := congrArg lneg h
  rwa [lneg_lneg, lneg_lneg] at this

/-- The boundary simplices are paired by the antipodal map, so there is an even number of them. -/
theorem TB_even (hm : 1 ≤ m)
    (hodd : ∀ c : Cell n, inBox m c → bdry m c → lab (-c) = lneg (lab c)) {k : ℕ} (hk : 1 ≤ k) :
    ((TB m lab k).card : ZMod 2) = 0 := by
  have hmem : ∀ σ ∈ TB m lab k, σ.image (fun c => -c) ∈ TB m lab k := by
    intro σ hσ
    rw [TB, mem_filter, mem_Sig] at hσ
    obtain ⟨⟨hbox, hcard, hch, hl, hhap⟩, htight, hbd⟩ := hσ
    have hlab : ∀ c ∈ σ, lab (-c) = lneg (lab c) := fun c hc =>
      hodd c (mem_boxF.mp (hbox hc)) (hbd c hc)
    have himg : (σ.image fun c => -c).image lab = (σ.image lab).image lneg := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr (fun c hc => hlab c hc)
    rw [TB, mem_filter, mem_Sig]
    have hinj : Function.Injective (fun c : Cell n => -c) := neg_injective
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      exact mem_boxF.mpr (inBox_neg m (mem_boxF.mp (hbox hc)))
    · rw [Finset.card_image_of_injective _ hinj, hcard]
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      rcases hch a' ha' b' hb' with h | h
      · exact Or.inl (cle_neg h)
      · exact Or.inr (cle_neg h)
    · rw [himg, Finset.card_image_of_injective _ lneg_injective, hl]
    · rw [SS_neg_image, himg, htight]
    · rw [SS_neg_image, himg, htight]
    · intro c hc
      obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
      exact bdry_neg m (hbd c' hc')
  have hsum := Finset.sum_involution (s := TB m lab k) (f := fun _ => (1 : ZMod 2))
    (fun σ _ => σ.image fun c => -c)
    (fun σ _ => by decide)
    (fun σ hσ _ hfix => by
      rw [TB, mem_filter, mem_Sig] at hσ
      obtain ⟨⟨hbox, hcard, hch, hl, hhap⟩, htight, hbd⟩ := hσ
      have hne : σ.Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨t, ht, hall⟩ := hch.exists_top hne
      have hmt : -t ∈ σ := by rw [← hfix]; exact mem_image_of_mem _ ht
      have := eq_of_cle_of_rk (hall (-t) hmt) (by rw [rk_neg])
      obtain ⟨i, hi⟩ := hbd t ht
      have h2 := congrFun this i
      simp only [Pi.neg_apply] at h2
      omega)
    hmem
    (fun σ _ => by
      rw [Finset.image_image]
      simp)
  simpa using hsum


/-! ### Conclusion -/

theorem free_of_chain (hfree : NoCompl m lab) {ρ : Finset (Cell n)} (hbox : ρ ⊆ boxF n m)
    (hch : IsCh ρ) : ∀ p ∈ ρ.image lab, (p.1, !p.2) ∉ ρ.image lab := by
  intro p hp hq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  obtain ⟨b, hb, hbq⟩ := mem_image.mp hq
  have hbq' : lab b = lneg (lab a) := hbq
  rcases hch a ha b hb with h | h
  · exact hfree a b (mem_boxF.mp (hbox ha)) (mem_boxF.mp (hbox hb)) h hbq'
  · apply hfree b a (mem_boxF.mp (hbox hb)) (mem_boxF.mp (hbox ha)) h
    rw [hbq', lneg_lneg]

theorem aN_zero : aN m lab 0 = 1 := by
  unfold aN
  rw [Finset.card_eq_one]
  refine ⟨{(0 : Cell n)}, ?_⟩
  ext ρ
  rw [mem_filter, mem_Lam, mem_singleton]
  constructor
  · rintro ⟨⟨hbox, hcard, hch, hS, hhap⟩, hl⟩
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
    have hSc : SS {c} = sgn c := by
      ext p; simp [mem_SS]
    rw [hSc, Finset.card_eq_zero] at hS
    congr 1
    funext i
    show c i = 0
    by_contra hne
    have hmem : (i, decide (0 < c i)) ∈ sgn c := by
      rw [mem_sgn]
      by_cases h : 0 < c i
      · left; simp [h]
      · right; simp [h]; omega
    rw [hS] at hmem
    exact notMem_empty _ hmem
  · rintro rfl
    have hSc : SS {(0 : Cell n)} = ∅ := by
      ext p; simp [mem_SS, mem_sgn]
    refine ⟨⟨?_, by simp, ?_, by rw [hSc]; rfl, by rw [hSc]; exact Finset.empty_subset _⟩, by simp⟩
    · intro x hx
      rw [mem_singleton] at hx
      subst hx
      exact mem_boxF.mpr (fun i => ⟨by simp, by simp⟩)
    · intro a ha b hb
      rw [mem_singleton] at ha hb
      subst ha; subst hb
      exact Or.inl (cle_refl _)

theorem aN_top (hfree : NoCompl m lab) : aN m lab n = 0 := by
  unfold aN
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ρ hρ hl
  rw [mem_Lam] at hρ
  obtain ⟨hbox, hcard, hch, hS, hhap⟩ := hρ
  have hfr := free_of_chain m lab hfree hbox hch
  have hinj : Set.InjOn (fun p : Fin n × Bool => p.1) (ρ.image lab : Set (Fin n × Bool)) := by
    rintro ⟨i, b⟩ hp ⟨j, b'⟩ hq hij
    simp only at hij
    subst hij
    by_contra hne
    have hb : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb
    exact hfr (i, b) hp hq
  have := Finset.card_le_card_of_injOn (fun p : Fin n × Bool => p.1) (t := (univ : Finset (Fin n)))
    (fun _ _ => mem_univ _) hinj
  simp at this
  omega

/-- **Tucker's lemma on the grid.** -/
theorem cell_tucker (hm : 1 ≤ m)
    (hodd : ∀ c : Cell n, inBox m c → bdry m c → lab (-c) = lneg (lab c)) :
    ∃ a b : Cell n, inBox m a ∧ inBox m b ∧ cle a b ∧ lab b = lneg (lab a) := by
  by_contra hno
  push Not at hno
  have hfree : NoCompl m lab := fun a b ha hb hab h => hno a b ha hb hab h
  have : ∀ k, k ≤ n → (aN m lab k : ZMod 2) = 1 := by
    intro k
    induction k with
    | zero => intro _; simp [aN_zero]
    | succ k ih =>
      intro hk
      rw [parity_step m lab hm hfree (by omega), TB_even m lab hm hodd (by omega)]
      simp [ih (by omega)]
  have h := this n le_rfl
  rw [aN_top m lab hfree] at h
  simp at h

end TuriMath.HobbyRice.TC
