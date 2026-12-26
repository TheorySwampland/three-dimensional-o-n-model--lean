module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Character
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Relabel

/-! Every cycle of a contributing permutation has total charge zero. This is the
condition that the charge sum vanish on every invariant subset, independent of
the numbering of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Equiv.Perm
open scoped ComplexConjugate
open scoped Classical ENNReal Topology

variable {N : ℕ+} {V W : Type} [Fintype V] [Fintype W] {σ : Equiv.Perm V}

theorem turns_eq [DecidableEq V] (σ : Equiv.Perm V) : turns σ = σ.cycleFactorsFinset.card := by
  unfold turns
  congr 2
  exact Subsingleton.elim _ _

theorem cycle_fibre [DecidableEq V] (hσ : ∀ v, σ v ≠ v) (A : Finset V)
    (hA : ∀ v ∈ A, σ v ∈ A) {d : Equiv.Perm V} (h : (A.filter fun v => σ.cycleOf v = d).Nonempty) :
    (A.filter fun v => σ.cycleOf v = d) = d.support := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hvA, rfl⟩ := mem_filter.mp hv
  ext w
  rw [mem_filter, mem_support_cycleOf_iff]
  constructor
  · rintro ⟨_, hw⟩
    have h1 : w ∈ (σ.cycleOf v).support := by
      rw [← hw]
      exact mem_support_cycleOf_iff.mpr ⟨SameCycle.refl _ _, mem_support.mpr (hσ w)⟩
    exact mem_support_cycleOf_iff.mp h1
  · exact fun h => ⟨closed_same hA h.1 hvA, h.1.cycleOf_eq.symm⟩

theorem quiet_iff [DecidableEq V] (hσ : ∀ v, σ v ≠ v) (c : V → ZMod 3) :
    Quiet σ c ↔ ∀ d ∈ σ.cycleFactorsFinset, ∑ v ∈ d.support, c v = 0 := by
  constructor
  · refine fun h d hd => h _ fun v hv => ?_
    rw [← (mem_cycleFactorsFinset_iff.mp hd).2 v hv]
    exact apply_mem_support.mpr hv
  · intro h A hA
    rw [← sum_fiberwise_of_maps_to (t := σ.cycleFactorsFinset) (g := σ.cycleOf)
      fun v _ => cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hσ v))]
    refine sum_eq_zero fun d hd => ?_
    rcases (A.filter fun v => σ.cycleOf v = d).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]
    · rw [cycle_fibre hσ A hA he, h d hd]

theorem cycle_color [DecidableEq V] (E : Frame N) (hσ : ∀ v, σ v ≠ v) (c : V → ZMod 3) :
    ∏ d ∈ σ.cycleFactorsFinset, (1 / 2 : ℂ) * ∑ j, ∏ v ∈ d.support, color E (c v) j =
      if Quiet σ c then (3 / 2) ^ turns σ else 0 := by
  by_cases hc : Quiet σ c
  · rw [ite_eq_left hc, turns_eq, ← prod_const]
    refine prod_congr rfl fun d hd => ?_
    rw [color_closed E c (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support,
      ite_eq_left ((quiet_iff hσ c).mp hc d hd)]
    ring
  · rw [ite_eq_right hc]
    rw [quiet_iff hσ] at hc
    push Not at hc
    obtain ⟨d, hd, h0⟩ := hc
    refine prod_eq_zero hd ?_
    rw [color_closed E c (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support,
      ite_eq_right h0, mul_zero]

omit [Fintype V] [Fintype W] in
theorem quiet_map (e : V ≃ W) (σ : Equiv.Perm V) (c : V → ZMod 3) :
    Quiet (e.permCongr σ) (c ∘ e.symm) ↔ Quiet σ c := by
  constructor
  · intro h A hA
    have h1 := h (A.map e.toEmbedding) fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨σ v, hA v hv, by simp [Equiv.permCongr_apply]⟩
    simpa only [sum_map, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using h1
  · intro h A hA
    have h1 := h (A.map e.symm.toEmbedding) fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨e.permCongr σ w, hA w hw, by simp [Equiv.permCongr_apply]⟩
    rwa [sum_map] at h1

theorem turns_le (e : V ≃ W) (hσ : ∀ v, σ v ≠ v) : turns σ ≤ turns (e.permCongr σ) := by
  have hs (d : σ.cycleFactorsFinset) : ∃ v, d.val = σ.cycleOf v := by
    obtain ⟨v, hv⟩ := (mem_cycleFactorsFinset_iff.mp d.prop).1.nonempty_support
    exact ⟨v, cycle_is_cycleOf hv d.prop⟩
  choose p hp using hs
  have hx (v) : e v ∈ (e.permCongr σ).support := mem_support.mpr (Duration.permCongr_ne e hσ _)
  let q : σ.cycleFactorsFinset → (e.permCongr σ).cycleFactorsFinset := fun d =>
    ⟨(e.permCongr σ).cycleOf (e (p d)), cycleOf_mem_cycleFactorsFinset_iff.mpr (hx _)⟩
  rw [turns_eq, turns_eq, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective q fun a b h => Subtype.ext ?_
  rw [hp a, hp b]
  exact ((Mark.sameCycle e σ _ _).mpr
    ((sameCycle_iff_cycleOf_eq_of_mem_support (hx _) (hx _)).mpr (congrArg Subtype.val h))).cycleOf_eq

theorem turns_map (e : V ≃ W) (hσ : ∀ v, σ v ≠ v) : turns (e.permCongr σ) = turns σ := by
  refine le_antisymm ?_ (turns_le e hσ)
  have h := turns_le e.symm (Duration.permCongr_ne e hσ)
  rwa [← Equiv.permCongr_symm, Equiv.symm_apply_apply] at h

theorem neutral_map (e : V ≃ W) (c : V → ZMod 3) (σ : Equiv.Perm V) :
    σ ∈ neutral c ↔ e.permCongr σ ∈ neutral (c ∘ e.symm) := by
  simp only [neutral, mem_filter, mem_univ, true_and, quiet_map]
  refine and_congr ⟨Duration.permCongr_ne e, fun h => ?_⟩ Iff.rfl
  have h1 := Duration.permCongr_ne e.symm h
  rwa [← Equiv.permCongr_symm, Equiv.symm_apply_apply] at h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
