module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Gram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Schatten

/-! The cumulants of the scaled amplitudes without a report are small in a thin layer, with some
slots restricted to an interval, from the bounds of module 五 of
research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset MeasureTheory
open Table.Partition
open Deficit.Tensor (joint)

section Norm

variable {α β V J : Type} [Fintype α] [Fintype β] [Fintype V]

theorem four_abs {M N : α → β → ℝ} {c : ℝ} (h : Four N c) (hM : ∀ p q, |M p q| ≤ N p q) : Four M c := by
  refine ⟨h.1, (size_mono fun q => ?_).trans h.2⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hM _ _) (hM _ _) (abs_nonneg _) ((abs_nonneg _).trans (hM _ _))

theorem four_transpose {M : α → β → ℝ} {c : ℝ} (h : Four M c) : Four (fun q p => M p q) c := by
  classical
  obtain ⟨h0, h1⟩ := four_iff.1 h
  exact four_iff.2 ⟨h0, (Schatten.norm_transpose (by norm_num) (Matrix.of M)).trans_le h1⟩

variable [Fintype J] [DecidableEq J]

/-- A division of the slots with one slot on one side. -/
theorem four_one {T : (J → V) → ℝ} {c : ℝ} {a : J} (h : Four (Deficit.Tensor.slot a T) c) (s : J → Prop)
    [DecidablePred s] (hs : ∀ i, s i ↔ i = a) : Four (bend s T) c := by
  let e : ({j // s j} → V) ≃ V :=
    { toFun := fun p => p ⟨a, (hs a).2 rfl⟩
      invFun := fun v _ => v
      left_inv := fun p => by
        funext j
        exact congrArg p (Subtype.ext ((hs j).1 j.2).symm)
      right_inv := fun v => rfl }
  let f : ({j // ¬ s j} → V) ≃ ({j // j ≠ a} → V) :=
    (Equiv.subtypeEquivRight fun j => not_congr (hs j)).arrowCongr (Equiv.refl V)
  have h1 := isCross_four.equiv h e f
  refine Eq.mp (congrArg (fun M => Four M c) ?_) h1
  funext p q
  refine congrArg T (funext fun j => ?_)
  by_cases hj : j = a
  · subst hj
    rw [dite_eq_left rfl, dite_eq_left ((hs j).2 rfl)]
    rfl
  · rw [dite_eq_right hj, dite_eq_right (fun k => hj ((hs j).1 k))]
    rfl

/-- All divisions of two or three slots. -/
theorem four_low {T : (J → V) → ℝ} {c : ℝ} (h : ∀ a, Four (Deficit.Tensor.slot a T) c)
    (hJ : Fintype.card J ≤ 3) (s : J → Prop) [DecidablePred s] (h1 : ∃ i, s i) (h2 : ∃ i, ¬ s i) :
    Four (bend s T) c := by
  have hc : #{i | s i} + #{i | ¬ s i} = Fintype.card J := by
    rw [card_filter_add_card_filter_not, card_univ]
  have h1' : 0 < #{i | s i} := card_pos.2 (h1.imp fun i hi => by simpa using hi)
  have h2' : 0 < #{i | ¬ s i} := card_pos.2 (h2.imp fun i hi => by simpa using hi)
  by_cases h3 : #{i | s i} = 1
  · obtain ⟨a, ha⟩ := card_eq_one.1 h3
    refine four_one (h a) s fun i => ?_
    have := congrArg (i ∈ ·) ha
    simpa using this
  · obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : #{i | ¬ s i} = 1)
    have h4 := four_transpose (four_one (h a) (fun i => ¬ s i) fun i => by
      have := congrArg (i ∈ ·) ha
      simpa using this)
    let e : ({j // s j} → V) ≃ ({j // ¬ ¬ s j} → V) :=
      (Equiv.subtypeEquivRight fun j => not_not.symm).arrowCongr (Equiv.refl V)
    have h5 := isCross_four.equiv h4 e (Equiv.refl _)
    refine Eq.mp (congrArg (fun M => Four M c) ?_) h5
    funext p q
    refine congrArg T (funext fun j => ?_)
    by_cases hj : s j
    · rw [dite_eq_left hj, dite_eq_right (not_not.2 hj)]; rfl
    · rw [dite_eq_right hj, dite_eq_left hj]; rfl

end Norm

theorem prod_fac {J : Type} [Fintype J] (t θ : ℝ) (mark : J → Bool) :
    ∏ i, fac t θ mark i = t ^ Fintype.card J * θ ^ marks mark := by
  classical
  have e (i : J) : fac t θ mark i = t * if mark i = true then θ else 1 := by
    unfold fac; split_ifs <;> simp
  simp only [e, prod_mul_distrib, prod_const, card_univ]
  rw [← prod_filter, prod_const]; rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
