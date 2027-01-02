module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Neighborhood

/-! Duplicate one bounded array over every direction, or select the original array on one slice. Both maps have norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction

open Filter Metric
open scoped Classical Topology NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V I : Type} {C b D γ L s r K : ℝ} {M : ℕ}

set_option maxHeartbeats 900000

variable (E V I)

def duplicate : Sheet I E →L[ℝ] Sheet (V × I) E :=
  Bundle.linear (F := fun _ : V × I => E) (fun k => get (fun _ => E) k.2)
    zero_le_one (fun k => Bundle.get_norm k.2)

def select (v : V) : Sheet (V × I) E →L[ℝ] Sheet I E :=
  Bundle.linear (F := fun _ : I => E) (fun i => get (fun _ => E) (v,i))
    zero_le_one (fun i => Bundle.get_norm (v,i))

theorem duplicate_norm : ‖duplicate E V I‖ ≤ 1 := Bundle.norm_linear _ _ _
theorem select_norm (v : V) : ‖select E V I v‖ ≤ 1 := Bundle.norm_linear _ _ _

variable {E V I}

theorem lift_le (x : Hull (Sheet I E)) : ‖extend (duplicate E V I) x‖ ≤ ‖x‖ :=
  ((extend (duplicate E V I)).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((extend_norm _).trans (duplicate_norm E V I)))

theorem select_le (v : V) (x : Hull (Sheet (V × I) E)) :
    ‖extend (select E V I v) x‖ ≤ ‖x‖ :=
  ((extend (select E V I v)).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((extend_norm _).trans (select_norm E V I v)))

theorem project_linear (v : V) (T : E →L[ℝ] F) (x : Hull (Sheet I E)) :
    extend (select F V I v)
      (extend (repeatAlong id T) (extend (duplicate E V I) x)) =
      extend (repeatAlong id T) x := by
  apply coordinates <;> simp only [extend_real,extend_imag] <;>
    exact lp.ext (funext fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
