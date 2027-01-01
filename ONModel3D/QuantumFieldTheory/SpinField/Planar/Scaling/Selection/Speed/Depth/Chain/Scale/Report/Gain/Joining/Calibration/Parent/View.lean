module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Delay

/-! A singleton is read after shifting its origin to the parent
and widening to the ambient testing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration
open Slot (Mass Local Room ValidLocal point)
open Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber)
open Symmetry.Cube (probe)

variable {κ : Type} {F : Frame κ} {u v r γ : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (hv : v ≤ u) (z : Site) (O : Family)

def enlarge (w : Local F v) : Local F u :=
  ⟨w.val,w.property.1,w.property.2.1,fun i => lt_of_lt_of_le (w.property.2.2 i) hv⟩

def widen : Mass F v →L[ℝ] Mass F u :=
  N.reindex (enlarge hv) measurable_subtypeVal.subtype_mk

theorem widen_point (w : Local F v) :
    widen hv (point η w) = point η (enlarge hv w) := by
  exact congrArg (Slot.price F η.val w.val • ·)
    (N.reindex_dirac (enlarge hv) measurable_subtypeVal.subtype_mk w)

theorem widen_home (x : Space F v r {z}) :
    Bundle.home z (Bundle.extend F r hv {z} x) = widen hv (Bundle.home z x) := by
  rw [widen,Bundle.extend,Start.includeCell,Bundle.home,Bundle.home,N.reindex_comp]
  exact (N.reindex_comp (Bundle.recenter z) (Bundle.measurable_recenter z)
    (enlarge hv) measurable_subtypeVal.subtype_mk x).symm

def view (r : ℝ) : Space F v r {z} →L[ℝ] ℝ :=
  (probe h o O).comp ((Bundle.home z).comp (Bundle.extend F r hv {z}))

theorem view_tested : Tested (view h o hv z O r) :=
  Turn.tested_reindex _ _ (Turn.tested_reindex _ _
    (show Tested (probe h o O) from ⟨_,fun _ => rfl⟩))

theorem view_point (w : Fiber F v r {z}) :
    view h o hv z O r (Support.point η w) =
      probe h o O (point η (enlarge hv (Bundle.recenter z w))) := by
  rw [view,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    widen_home,Bundle.home_point,widen_point]

theorem view_place (x : Mass F v) :
    view h o hv z O r (place r z x) = probe h o O (widen hv x) := by
  rw [view,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    widen_home,home_place]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
