module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

/-! Query a block hit by the revealed component, using a fixed choice from
the available blocks. The deterministic implication is proved before taking
probabilities. See continuity/scalar-variance/finite.md, lines 77–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

variable {E ι : Type*}

open scoped Classical in
def chooseOne (D : Finset ι) : Option ι :=
  if h : D.Nonempty then some h.choose else none

open scoped Classical in
def selectHit (hit : Finset ι → (E → Bool) → ι → Prop)
    (D : Finset ι) (ω : E → Bool) : Option ι :=
  chooseOne (D.filter (hit D ω))

theorem selectHit_some {hit : Finset ι → (E → Bool) → ι → Prop} {D : Finset ι}
    {ω : E → Bool} (h : ∃ c ∈ D, hit D ω c) :
    ∃ c ∈ D, selectHit hit D ω = some c ∧ hit D ω c := by
  classical
  have hn := Finset.filter_nonempty_iff.mpr h
  obtain ⟨hc, hh⟩ := Finset.mem_filter.mp hn.choose_spec
  exact ⟨hn.choose, hc, by rw [selectHit, chooseOne, dite_eq_left hn], hh⟩

variable [DecidableEq E] {T : ι → Finset E} {C : Finset ι}
    {hit : Finset ι → (E → Bool) → ι → Prop}
    {full : (E → Bool) → ι → Prop} {success : Set (E → Bool)}

theorem adapted_selectHit
    (ha : ∀ D ω τ, (∀ e, e ∉ D.biUnion T → ω e = τ e) →
      ∀ c ∈ D, hit D ω c ↔ hit D τ c) : Adapted T (selectHit hit) := by
  classical
  intro D ω τ h
  exact congrArg chooseOne (Finset.filter_congr (ha D ω τ h))

variable [DecidableEq ι]

omit [DecidableEq E] in
theorem failed_of_hits
    (hstop : ∀ D ⊆ C, ∀ ω, (∀ c ∈ D, ¬hit D ω c) → ∀ c ∈ D, ¬full ω c)
    (hopen : ∀ D ⊆ C, ∀ ω, ∀ c ∈ D, hit D ω c → ω ∈ opened (T c) → ω ∈ success)
    {ω : E → Bool} (hf : ω ∉ success) (hh : ∀ D ⊆ C, C.card ≤ 2*D.card → ∃ c ∈ D, full ω c)
    (j : ℕ) {D : Finset ι} (hs : D ⊆ C) (hn : C.card/2 + j ≤ D.card) :
    ω ∈ failed T (selectHit hit) j D := by
  induction j generalizing D with
  | zero => exact Set.mem_univ _
  | succ j ih =>
    have h : ∃ c ∈ D, hit D ω c := by
      by_contra hnone
      obtain ⟨c, hc, hfull⟩ := hh D hs (by omega)
      exact hstop D hs ω (fun d hd hh' => hnone ⟨d,hd,hh'⟩) c hc hfull
    obtain ⟨c, hc, he, hhit⟩ := selectHit_some h
    rw [failed]
    refine ⟨c, hc, he, fun ho => hf (hopen D hs ω c hc hhit ho),
      ih ((Finset.erase_subset c D).trans hs) ?_⟩
    have := Finset.card_erase_add_one hc
    omega

theorem hit_le [Fintype E] {p : ℝ} {b : ℕ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : (C : Set ι).PairwiseDisjoint T) (hb : ∀ c ∈ C, (T c).card ≤ b)
    (ha : ∀ D ω τ, (∀ e, e ∉ D.biUnion T → ω e = τ e) → ∀ c ∈ D, hit D ω c ↔ hit D τ c)
    (hstop : ∀ D ⊆ C, ∀ ω, (∀ c ∈ D, ¬hit D ω c) → ∀ c ∈ D, ¬full ω c)
    (hopen : ∀ D ⊆ C, ∀ ω, ∀ c ∈ D, hit D ω c → ω ∈ opened (T c) → ω ∈ success) :
    prob p {ω | ω ∉ success ∧ ∀ D ⊆ C, C.card ≤ 2*D.card → ∃ c ∈ D, full ω c} ≤
      (1-p^b)^((C.card+1)/2) := by
  refine (prob_mono hp ?_).trans (failed_le hp hd hb (adapted_selectHit ha) _)
  intro ω h
  exact failed_of_hits hstop hopen h.1 h.2 _ (Finset.Subset.refl _) (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal
end
end
