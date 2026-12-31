module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! Restrict the final menu graph to the actual inner cube.
This is the identity on all admissible assembled words. The
change of price comes after the words are assembled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}


open Letter.Period.Magnetic (N)
open Support (Space Fiber Carrier)
variable {v : ℝ} {θ : Wide} {p : Flow.Pattern}

open MeasureTheory

def restrictFamily (v : ℝ) (x : Local F u) : Flow.Family :=
  if Slot.ValidLocal F v x.val then x.val else Letter.Period.Magnetic.Placement.empty

def restrictLabel (v r : ℝ) (x : Local F u) : Fiber F v r {0} :=
  ⟨restrictFamily v x,Support.origin.mpr (by
    unfold restrictFamily
    split
    · assumption
    exact Letter.Period.Magnetic.Placement.valid_empty _ _)⟩

theorem measurable_restrict (v r : ℝ) :
    Measurable (restrictLabel (F := F) (u := u) v r) := by
  have hm : MeasurableSet {x : Local F u | Slot.ValidLocal F v x.val} :=
    measurable_subtypeVal (Slot.measurableSet_validLocal _ _)
  exact (measurable_subtypeVal.ite hm measurable_const).subtype_mk

def clip (v r : ℝ) : Mass F u →L[ℝ] Space F v r {0} :=
  N.reindex (restrictLabel v r) (measurable_restrict v r)

theorem norm_clip : ‖clip (F := F) (u := u) v r‖ ≤ 1 := N.norm_reindex_le _ _

theorem clip_point (r : ℝ) (x : Local F u) (hx : Slot.ValidLocal F v x.val) :
    clip v r (Slot.point θ x) = Support.point θ
      (⟨x.val,Support.origin.mpr hx⟩ : Fiber F v r {0}) := by
  rw [clip,Slot.point,map_smul,N.reindex_dirac]
  have he : restrictLabel v r x = (⟨x.val,Support.origin.mpr hx⟩ : Fiber F v r {0}) :=
    Subtype.ext (ite_eq_left hx)
  rw [he]
  rfl

def lower (F : Frame κ) (r : ℝ) (hv : v ≤ u) (hη : η.val ≤ θ.val) :
    Space F v r {0} →L[ℝ] Mass F u :=
  (Support.toSlot r).comp
    ((Start.includeCell F r hv (Finset.Subset.refl {0})).comp (Start.drop F v r {0} hη))

theorem lower_point (r : ℝ) (hv : v ≤ u) (hη : η.val ≤ θ.val) (x : Local F u)
    (hx : Slot.ValidLocal F v x.val) :
    lower F r hv hη (clip v r (Slot.point θ x)) = Slot.point η x := by
  rw [clip_point r x hx,lower,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Start.drop_point,Start.includeCell_point,Support.toSlot,Support.point,map_smul,N.reindex_dirac]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
