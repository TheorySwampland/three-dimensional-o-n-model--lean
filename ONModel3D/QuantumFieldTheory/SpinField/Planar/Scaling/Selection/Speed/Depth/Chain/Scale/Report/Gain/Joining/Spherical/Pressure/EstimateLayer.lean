module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.ScalarField
import Mathlib.Tactic.Linarith

/-! Read pressure derivatives and the vacuum extraction criterion
from one and the same scalar field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

namespace ScalarField

variable (v : ScalarField g R C L)
include v

theorem activity : Activity g.G g.S v.a g.sign v.ι v.weight id R v.B C L g.count :=
  activity_of_local v.radius g.positive v.nonneg v.analytic v.ι v.contract v.restriction
    v.even v.zero v.smooth v.slope v.small v.volume v.occupied

theorem scalar {x : V} (hx : ‖x‖ ≤ R) :
    ∃ D, Transfer x g.sign (.id ℝ ℝ) (g.pressure v.a) D R C L :=
  v.activity.transfer hx

theorem at_real {x : V} (hx : ‖x‖ ≤ R+R) :
    Local g.G g.S id v.N v.d v.B (fun i => (v.a x i : ℂ)) := by
  have h : ‖x‖ ≤ 5*R := by linarith [v.radius]
  rw [← v.restriction x h]
  exact v.small _ ((Cauchy.apply_le _ v.contract _).trans h)

end ScalarField

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
