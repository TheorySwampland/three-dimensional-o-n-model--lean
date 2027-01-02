module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Hemisphere

/-! The signed section on all three coordinates is the genuine
sector projector. Its restriction also commutes with the spatial mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

open Slot (Mass)
open Mark.Orbit (push)
open Mark (negative)

variable {κ : Type} {F : Frame κ} {u : ℝ}
    (o : Projection.Section (Mass F u) W) (h : ε^2 = 1)

local notation "spin" => Coupling.spin.toContinuousLinearEquiv.toContinuousLinearMap

theorem simultaneous (s : Signed o (push negative) ε) :
    Signed (split o h) spin ε := by
  refine ⟨split_norm o h s.norm,fun x => ?_,fun x => ?_⟩
  · change Coupling.spin (frame o.push (axis h).push x) = ε • frame o.push (axis h).push x
    simp only [Coupling.spin_apply,frame_apply,s.fixed,(signed h).fixed]
    rfl
  change frame o.push (axis h).push (frame o.pull (axis h).pull x) =
    (2:ℝ)⁻¹ • (x + ε • Coupling.spin x)
  simp only [frame_apply,s.average,(signed h).average,shadow_apply,Coupling.spin_apply]
  rfl

theorem include_reflect (x : State W (sheet ε)) :
    (split o h).push (rotate (reversal ε) x) =
      Reflected.change Reflected.action ((split o h).push x) := rfl

theorem compress_reflect (x : Carrier.Common (Mass F u)) :
    (split o h).pull (Reflected.change Reflected.action x) =
      rotate (reversal ε) ((split o h).pull x) := by
  have he (y : N Graph) : (axis h).pull (Reflected.reflect y) =
      reversal ε ((axis h).pull y) := by
    apply Subtype.ext
    change shadow Polarity.neg ε (Reflected.reflect y) = Reflected.reflect (shadow Polarity.neg ε y)
    rw [shadow_apply,shadow_apply,map_smul,map_add,map_smul,Reflected.commute]
  change ((o.pull x.1.1,(axis h).pull (Reflected.reflect x.1.2)),(axis h).pull (Reflected.reflect x.2))
    = ((o.pull x.1.1,reversal ε ((axis h).pull x.1.2)),reversal ε ((axis h).pull x.2))
  rw [he,he]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
