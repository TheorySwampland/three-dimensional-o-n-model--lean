module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Chart

/-! Coordinate changes intertwining spatial reflection and the
independent internal action commute with both face transitions.
Only the outer coordinate of the mixed part has to be checked. -/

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

local notation "turn" => Reflected.change Reflected.action

structure Natural (S : U →L[ℝ] Mass F' u)
    (P : Finset (Cell n) → N Graph →L[ℝ] U) : Prop where
  mirror : ∀ T z, P (T.image Cell.mirror) (Reflected.reflect z) = P T z
  sign : ∀ T z, push negative (S (P T z)) = S (P T (Polarity.neg z))

namespace Natural

variable {S P} (h : Natural S P) (i : Cell n) (v : Carrier.Common (Mass F' u))

include h

theorem toFace_mirror : toFace S P i.mirror (turn v) = toFace S P i v := by
  have he : P {i.mirror} (Reflected.reflect v.2) = P {i} v.2 := by
    simpa only [Finset.image_singleton] using h.mirror {i} v.2
  change ((v.1.1 + -(S (P {i.mirror} (Reflected.reflect v.2))),
    Reflected.side i.mirror (Reflected.reflect v.1.2)),
    Reflected.side i.mirror (Reflected.reflect v.2)) = _
  rw [he,Reflected.side_mirror,Reflected.side_mirror]
  rfl

theorem fromFace_mirror : fromFace S P i.mirror v = turn (fromFace S P i v) := by
  have he := congrArg (fromFace S P i.mirror) (h.toFace_mirror i (fromFace S P i v))
  rw [fromFace_toFace,toFace_fromFace] at he
  exact he.symm

theorem toFace_spin : toFace S P i (spin v) = spin (toFace S P i v) := by
  rw [toFace,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← orient_spin]
  refine congrArg (orient i) ?_
  change ((push negative v.1.1 + -(S (P {i} (Polarity.neg v.2))),
    Polarity.neg v.1.2),Polarity.neg v.2) =
    ((push negative (v.1.1 + -(S (P {i} v.2))),Polarity.neg v.1.2),Polarity.neg v.2)
  rw [map_add,map_neg,h.sign]

theorem fromFace_spin : fromFace S P i (spin v) = spin (fromFace S P i v) := by
  have he := congrArg (fromFace S P i) (h.toFace_spin i (fromFace S P i v))
  rw [fromFace_toFace,toFace_fromFace] at he
  exact he.symm

end Natural

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
