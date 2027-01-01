module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
import Mathlib.Tactic.Linarith

/-! Use the same similarity on local positions and units.
The spherical cost is compared with the Euclidean cost of the
already narrowed slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {a : Spacing} {M : Model F}

variable (h : Anchor v)

abbrev realize (ρ : Spacing) (w : Flow.Family) : Graph :=
  ⟨⟨w.1,fun i => Letter.Period.Magnetic.Placement.shift h.center ((w.2 i).scale ρ)⟩,
    fun _ => h.pole,fun _ => h.norm⟩

theorem measurable_realize (ρ : Spacing) : Measurable (realize h ρ) :=
  (Graph.measurable_single h.pole h.norm).comp
    (Letter.Period.Magnetic.Placement.measurable_place h.center ρ)

open Letter.Period.Magnetic.Placement (shift center_shift marks_shift first_shift last_shift)

variable (ρ : Spacing) (w : Flow.Family) (i : Fin w.1)

theorem center :
    ((realize h ρ w).word.2 i).center = ρ.val • (w.2 i).center + h.center := by
  change (Letter.Period.Magnetic.Placement.shift h.center ((w.2 i).scale ρ)).center = _
  rw [center_shift,Item.center_scale]

theorem cell : ((realize h ρ w).word.2 i).center = Patch.item h ρ (w.2 i).center :=
  (center h ρ w i).trans (add_comm _ _)

theorem marks : ((realize h ρ w).word.2 i).marks = (w.2 i).marks := by
  change (Letter.Period.Magnetic.Placement.shift h.center ((w.2 i).scale ρ)).marks = _
  rw [marks_shift,Item.marks_scale]

theorem initial : (realize h ρ w).initialScale i =
    Atlas.unit (ρ.val • (w.2 i).center + h.center) * (ρ.val*(w.2 i).first) := by
  rw [Graph.initialScale,center]
  change _ * (Letter.Period.Magnetic.Placement.shift h.center ((w.2 i).scale ρ)).first = _
  rw [first_shift,Item.first_scale]

theorem finalScale (B : ℝ) : (realize h ρ w).finalScale B i =
    Atlas.unit (Patch.item h ρ (w.2 i).center) * (ρ.val*(w.2 i).last B) := by
  rw [Graph.finalScale,cell]
  change _ * (Letter.Period.Magnetic.Placement.shift h.center ((w.2 i).scale ρ)).last B = _
  rw [last_shift,Item.last_scale]

variable {ρ w}

theorem gap_le (hr : ρ.val ≤ 1/4) (hs : 0 ≤ s) (hs' : s ≤ 1/8)
    (hk : 16*s ≤ ρ.val) (hw : ∀ i, radius (w.2 i).center ≤ 4) :
    (realize h ρ w).gap s ≤ 32^3 * gaps w.2 2 := by
  let p := fun i => (w.2 i).center
  have he (i) : 1/8 ≤ Atlas.unit (ρ.val • p i + h.center) := by
    rw [add_comm]
    exact (by norm_num : (1:ℝ)/8 ≤ 1/5).trans (Patch.near h hr (hw i))
  have hz : (realize h ρ w).point = Atlas.chart h.pole ∘ fun i => ρ.val • p i + h.center := by
    funext j
    change Atlas.chart h.pole ((realize h ρ w).word.2 j).center = _
    exact congrArg (Atlas.chart h.pole) (center h ρ w j)
  rw [Graph.gap,hz,show (realize h ρ w).initialScale =
    (fun i => Atlas.unit (ρ.val • p i + h.center)*(ρ.val*(w.2 i).first)) from
      funext (initial h ρ w)]
  exact scaled h.norm h.center he (fun i => (w.2 i).first_pos) hs hs' ρ.property hk

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
