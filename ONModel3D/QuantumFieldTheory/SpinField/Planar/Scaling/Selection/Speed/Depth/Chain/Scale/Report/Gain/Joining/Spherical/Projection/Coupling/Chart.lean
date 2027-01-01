module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Space

/-! Remove the low coordinate of the mixed component before entering
the oriented chart. Retain the regular slot and both spherical
components, so the inverse is defined on the entire carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration (Model)
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (push polarity)
open Slot (Mass Local)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u a δ : ℝ} {η : Wide} {ρ : Spacing}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {i : Cell n} {T : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)

local notation "σ" => (1/(n:ℝ))
local notation "W" => Carrier.Common (Mass F' u)

open Reflected (project)
open Projection.Carrier (enter leave)

def orient (i : Cell n) : W →L[ℝ] W :=
  (Reflected.change (Reflected.side i)).toContinuousLinearEquiv.toContinuousLinearMap

theorem orient_apply (i : Cell n) (v : W) :
    orient i v = ((v.1.1,Reflected.side i v.1.2),Reflected.side i v.2) := rfl

theorem orient_twice (i : Cell n) (v : W) : orient i (orient i v) = v :=
  Reflected.direction_twice i v

theorem orient_total (i : Cell n) (v : W) :
    Carrier.total (orient i v) = Reflected.side i (Carrier.total v) :=
  Reflected.change_total _ _

theorem orient_norm (i : Cell n) (v : W) : ‖orient i v‖ = ‖v‖ :=
  (Reflected.change (Reflected.side i)).norm_map v

theorem orient_spin (i : Cell n) (v : W) : orient i (spin v) = spin (orient i v) :=
  side_spin F' u n i v

def toFace (i : Cell n) : W →L[ℝ] W := (orient i).comp (leave S (P {i}))

def fromFace (i : Cell n) : W →L[ℝ] W := (enter S (P {i})).comp (orient i)

theorem toFace_fromFace (i : Cell n) (v : W) : toFace S P i (fromFace S P i v) = v := by
  rw [toFace,fromFace,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Carrier.leave_enter,orient_twice]

theorem fromFace_toFace (i : Cell n) (v : W) : fromFace S P i (toFace S P i v) = v := by
  rw [toFace,fromFace,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    orient_twice,Carrier.enter_leave]

theorem toFace_total (i : Cell n) (v : W) :
    Carrier.total (toFace S P i v) = Reflected.side i (Carrier.total v) :=
  orient_total i _

theorem fromFace_total (i : Cell n) (v : W) :
    Carrier.total (fromFace S P i v) = Reflected.side i (Carrier.total v) :=
  orient_total i _

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
