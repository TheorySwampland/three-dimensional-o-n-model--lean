module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend

/-! Enlarging the graph carrier has a contractive retraction.
Thus the original and extended measures have exactly the same norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Support (Space Carrier Fiber)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}

def retract (v : ℝ) (w : Fiber F u r X) : Fiber F v r X :=
  if h : Carrier F v r X w.val then ⟨w.val,h⟩ else Support.unit F v r X

theorem measurable_retract : Measurable (retract (F := F) (u := u) (r := r) (X := X) v) := by
  have hm : MeasurableSet {w : Fiber F u r X | Carrier F v r X w.val} :=
    measurable_subtypeVal (Support.measurable_carrier F v r X)
  have ht : Measurable (fun w : Fiber F u r X =>
      if Carrier F v r X w.val then w.val else (Support.unit F v r X).val) :=
    Measurable.ite hm measurable_subtypeVal measurable_const
  have he : (fun w : Fiber F u r X => (retract v w).val) =
      (fun w : Fiber F u r X =>
        if Carrier F v r X w.val then w.val else (Support.unit F v r X).val) := by
    funext w
    by_cases h : Carrier F v r X w.val <;> simp [retract,h]
  exact (he.symm ▸ ht : Measurable (fun w : Fiber F u r X => (retract v w).val)).subtype_mk

theorem retract_extend (hu : v ≤ u) (x : Space F v r X) :
    N.reindex (retract v) measurable_retract (Bundle.extend F r hu X x) = x := by
  apply N.ext
  intro t
  rw [N.eval_reindex,Bundle.extend,Start.includeCell,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply]
  exact congrArg t (dite_eq_left (show Carrier F v r X w.val from w.property))

theorem extend_norm (hu : v ≤ u) (x : Space F v r X) : ‖Bundle.extend F r hu X x‖ = ‖x‖ := by
  apply le_antisymm
  · exact N.reindex_bound _ _ _
  exact (congrArg norm (retract_extend hu x)).symm.trans_le (N.reindex_bound _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
