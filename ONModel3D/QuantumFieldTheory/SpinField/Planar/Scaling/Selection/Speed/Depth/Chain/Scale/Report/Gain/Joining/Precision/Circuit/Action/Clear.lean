module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Site

/-! Replace the unread sites by a fixed normal input and remove exactly those sites from the list of used slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open scoped Classical

variable {I : Type} [DecidableEq I] {P : I → Type} [∀ i, MeasurableSpace (P i)]
    {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {S D : Finset I} {i : I}
    {a : (∀ j, N (P j)) → N U} {b : (∀ j, N (P j)) → N V}

set_option maxHeartbeats 900000

def reset (D : Finset I) (y x : ∀ i, N (P i)) (i : I) :=
  if i ∈ D then y i else x i

theorem reset_update (h : i ∉ D) (y x : ∀ j, N (P j)) (w : N (P i)) :
    reset D y (update x i w) = update (reset D y x) i w := by
  funext j
  by_cases hj : j = i
  · subst j; simp [reset,h]
  simp only [reset,update_of_ne hj]

theorem Uses.reset (ha : Uses S a) (D : Finset I) (y : ∀ i, N (P i)) :
    Uses (S \ D) (fun x => a (Action.reset D y x)) := by
  constructor
  · intro x z h
    refine ha.only _ _ fun j hj => ?_
    by_cases hm : j ∈ D
    · simp [Action.reset,hm]
    simp only [Action.reset,ite_eq_right hm,h j (mem_sdiff.mpr ⟨hj,hm⟩)]
  intro x i hi T hT
  obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
  simp only [reset_update hh]
  exact ha.test _ i hi T hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
