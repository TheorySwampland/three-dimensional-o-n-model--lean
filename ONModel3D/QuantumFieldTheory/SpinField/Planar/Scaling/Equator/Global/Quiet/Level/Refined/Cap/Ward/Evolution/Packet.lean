module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding
import Mathlib.Tactic.FunProp

/-! The second moment before reflection is unchanged by resizing,
inverting or rotating an exterior test. It bounds the physical
norm all along an admissible arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter MeasureTheory Set
open Scalar (Test)
open Cayley (Far transform joint)
open Real (exp)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ c θ r : ℝ} {d : Scalar.Law Q c Δ} {a : Test Q c}

def moment (a : Test Q c) : ℝ :=
  (Cayley.joint Q c (fun x _ => ((exp x)^2 : ℝ)) a.f a.f).re

theorem wave_le (a : Test Q c) : ‖a.wave‖^2 ≤ moment a := by
  unfold moment Cayley.joint
  simp only [integral_complex_ofReal,Complex.ofReal_re]
  exact project_norm_le a.finite

theorem resize_moment (d : Scalar.Law Q c Δ) (hr : 0 < r) :
    moment (a.resize d.scales hr) = moment a := by
  rw [moment,moment,Cayley.joint_resize d]

theorem transform_moment (d : Scalar.Law Q c Δ) : moment (transform d a) = moment a := by
  rw [moment,moment,Cayley.joint_invert d _ _ _ (by fun_prop)]

theorem turn_moment (d : Scalar.Law Q c Δ) (hθ : a.Good θ) :
    moment (a.turn d.tilts hθ) = moment a := by
  unfold moment Cayley.joint
  have he := (d.tilts θ).integral_comp (tiltField θ).measurableEmbedding
    (fun w => (((exp (Level.value c a.f w))^2:ℝ):ℂ))
  refine congrArg Complex.re (Eq.trans ?_ he)
  exact integral_congr_ae (.of_forall fun w => by
    change ((exp (Level.value c (a.rotated θ) w)^2:ℝ):ℂ) = _
    rw [a.rotated_value])

theorem pose_moment (d : Scalar.Law Q c Δ) (ha : Far a) :
    moment (Pose.turn d ha) = moment a :=
  (turn_moment d _).trans (transform_moment d)

open Selection.Letter.Packet.Field
open Planar.Recovery.Plane (space)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : Radial.System Q Δ} {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)

theorem sample_bound (ha : Far a) :
    ‖P.map (Channel.output s false ha)‖ ≤ Real.sqrt (moment a) := by
  rw [P.sample,j.norm_map,LinearIsometryEquiv.norm_map]
  exact Real.le_sqrt_of_sq_le ((wave_le _).trans_eq (pose_moment d ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
