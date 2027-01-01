module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reversal on arbitrary spherical measures is the measurable sign of the unmarked legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

def neg : N Graph →L[ℝ] N Graph :=
  N.push id (polarity negative ∘ Graph.word) measurable_id
    ((Mark.Orbit.measurable_polarity negative).comp Graph.measurable_word)
    zero_le_one fun g => (Mark.Orbit.abs_polarity negative g.word).le

theorem norm_neg : ‖neg‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem neg_dirac (g : Graph) :
    neg (N.dirac g) = polarity negative g.word • N.dirac g := by
  rw [neg,N.push_dirac]
  rfl

theorem neg_raw {κ : Type} {F : Frame κ} (M : Registration.Model F) (s : ℝ) (g : Graph) :
    neg (M.raw s g) = polarity negative g.word • M.raw s g := by
  rw [Registration.Model.raw,map_smul,neg_dirac,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
