module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Clip

/-! A low order tensor split in two has a singleton on at least one side. The same
relabeling works for any symmetric family of matrix norm bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V]
  {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
  (hB : IsCross B)

include hB

/-- A division of the slots with one slot on one side. -/
theorem singleton_cross {T : (J → V) → ℝ} {c : ℝ} {a : J} (h : B (Deficit.Tensor.slot a T) c) (s : J → Prop)
    [DecidablePred s] (hs : ∀ i, s i ↔ i = a) : B (bend s T) c := by
  let e : ({j // s j} → V) ≃ V :=
    { toFun := fun p => p ⟨a, (hs a).2 rfl⟩
      invFun := fun v _ => v
      left_inv := fun p => by
        funext j
        exact congrArg p (Subtype.ext ((hs j).1 j.2).symm)
      right_inv := fun v => rfl }
  let f : ({j // ¬ s j} → V) ≃ ({j // j ≠ a} → V) :=
    (Equiv.subtypeEquivRight fun j => not_congr (hs j)).arrowCongr (Equiv.refl V)
  have h1 := hB.equiv h e f
  refine Eq.mp (congrArg (fun M => B M c) ?_) h1
  funext p q
  refine congrArg T (funext fun j => ?_)
  by_cases hj : j = a
  · subst hj
    rw [dite_eq_left rfl, dite_eq_left ((hs j).2 rfl)]
    rfl
  · rw [dite_eq_right hj, dite_eq_right (fun k => hj ((hs j).1 k))]
    rfl

/-- All divisions of two or three slots. -/
theorem partition_cross
    (transpose : ∀ {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℝ} {c : ℝ},
      B M c → B (fun y x => M x y) c) {T : (J → V) → ℝ} {c : ℝ} (h : ∀ a, B (Deficit.Tensor.slot a T) c)
    (hJ : Fintype.card J ≤ 3) (s : J → Prop) [DecidablePred s] (h1 : ∃ i, s i) (h2 : ∃ i, ¬ s i) :
    B (bend s T) c := by
  have hc : #{i | s i} + #{i | ¬ s i} = Fintype.card J := by
    rw [card_filter_add_card_filter_not, card_univ]
  have h1' : 0 < #{i | s i} := card_pos.2 (h1.imp fun i hi => by simpa using hi)
  have h2' : 0 < #{i | ¬ s i} := card_pos.2 (h2.imp fun i hi => by simpa using hi)
  by_cases h3 : #{i | s i} = 1
  · obtain ⟨a, ha⟩ := card_eq_one.1 h3
    refine singleton_cross hB (h a) s fun i => ?_
    have := congrArg (i ∈ ·) ha
    simpa using this
  · obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : #{i | ¬ s i} = 1)
    have h4 := transpose (singleton_cross hB (h a) (fun i => ¬ s i) fun i => by
      have := congrArg (i ∈ ·) ha
      simpa using this)
    let e : ({j // s j} → V) ≃ ({j // ¬ ¬ s j} → V) :=
      (Equiv.subtypeEquivRight fun j => not_not.symm).arrowCongr (Equiv.refl V)
    have h5 := hB.equiv h4 e (Equiv.refl _)
    refine Eq.mp (congrArg (fun M => B M c) ?_) h5
    funext p q
    refine congrArg T (funext fun j => ?_)
    by_cases hj : s j
    · rw [dite_eq_left hj, dite_eq_right (not_not.2 hj)]; rfl
    · rw [dite_eq_right hj, dite_eq_left hj]; rfl


/-- Transfer a matrix estimate from one numbering of the slots to another. -/
theorem slot_relabel {I : Type} [Fintype I] [DecidableEq I] (e : J ≃ I)
    (a : J) {T : (J → V) → ℝ} {G : (I → V) → ℝ} {c : ℝ} (he : ∀ x, T x = G (x ∘ e.symm))
    (h : B (Tensor.slot (e a) G) c) : B (Tensor.slot a T) c := by
  let f : ({l // l ≠ a} → V) ≃ ({l // l ≠ e a} → V) :=
    (e.subtypeEquiv fun l => by simp).arrowCongr (Equiv.refl _)
  refine Eq.mp (congrArg (fun M => B M c) ?_) (hB.equiv h (Equiv.refl _) f)
  funext x y
  rw [Tensor.slot,Tensor.slot,he]
  refine congrArg G (funext fun l => ?_)
  by_cases hl : l = e a
  · subst hl
    simp
  · have hl' : e.symm l ≠ a := fun h => hl (by rw [← h,e.apply_symm_apply])
    simp only [Function.comp_apply,hl,hl',dite_false]
    rfl


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
