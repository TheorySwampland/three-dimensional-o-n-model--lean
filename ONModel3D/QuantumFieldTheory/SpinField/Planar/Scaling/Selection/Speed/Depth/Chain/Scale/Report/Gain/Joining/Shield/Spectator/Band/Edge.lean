module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Agree

/-! At a point in the outer part of a cell, first operate on the old graph and then append the untouched letter with its stronger price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Acceleration.Start.Local (site site_measurable)
variable {T : Tuning κ} {b : ℝ} {η : Wide} {y : Network.Volume.Space}
    {S : Set Network.Volume.Space} {B : Kernel}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

abbrev RowSpace := Rows Place Flow.Family

def frame (r : ℝ) (i : Site) (hS : MeasurableSet S) : RowSpace →L[ℝ] Map Place Words :=
  (ContinuousLinearMap.compL ℝ _ _ _ (restrict r i hS)).comp
    (sectionMap (measurable_fst : Measurable (Prod.fst : Place → Wide)))

theorem frame_norm (r : ℝ) (i : Site) (hS : MeasurableSet S) : ‖frame r i hS‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro D
  rw [one_mul]
  let A : Map Place Words := sectionMap measurable_fst D
  exact ((restrict r i hS).opNorm_comp_le A).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (restrict_norm hS)).trans
      (lifted_bound _ D.property.1))

def edge (F : Frame κ) (v r : ℝ) (i : Site) (χ : Wide) (hS : MeasurableSet S)
    (D : RowSpace) (m : Space F v r {i}) : Kernel :=
  (frame r i hS D).comp (attach F v r i false χ m)

theorem edge_value (hS : MeasurableSet S) (D : RowSpace) (m : Space F v r {i})
    (f : Table.Map Flow.Family) :
    edge F v r i χ hS D m f (Bulk.point F T b a w y) =
      if site r y = i ∧ y ∈ S then
        D.val (N.slice a (attach F v r i false χ m f)) (Bulk.point F T b a w y)
      else 0 :=
  restrict_value (F := F) (T := T) (b := b) (r := r) (i := i)
    (a := a) (w := w) (y := y) hS (sectionMap measurable_fst D (attach F v r i false χ m f))

theorem edge_law (hS : MeasurableSet S) (D : RowSpace) (m : Space F v r {i})
    (hD : Bulk.Law F T u r b η D.val) (hv : v ≤ u) (hχ : θ.val ≤ χ.val) :
    Law F T u r b η θ (edge F v r i χ hS D m) := by
  refine ⟨((restrict_normal (r := r) (i := i) hS).comp
    (sectionMap_normal (measurable_fst : Measurable (Prod.fst : Place → Wide)) D)).comp
      (attach_normal (first := false) (χ := χ) m),?_⟩
  intro w X y hw hy a a' ha ha' hh f g he
  rw [edge_value,edge_value]
  by_cases h : site r y = i ∧ y ∈ S
  · rw [ite_eq_left h,ite_eq_left h]
    refine hD.agree hw hy ha ha' _ _ (fun z hz => ?_)
    rw [N.slice_apply,N.slice_apply]
    have hi : i ∈ insert (site r y) X := by
      rw [h.1]
      exact Finset.mem_insert_self _ _
    exact attach_agree m hz hv hi
      (hh.imp_right fun h => ⟨h.1.trans hχ,h.2.trans hχ⟩) f g he
  rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
