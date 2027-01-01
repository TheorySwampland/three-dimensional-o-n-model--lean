module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.State

/-! A real projection after a single complex insertion equals the corresponding real insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def put (ha : 0 ≤ A) (i : Finset (Cell n)) : G →L[ℝ] Body n ha G :=
  (canvas n ha).inject ℝ (fun _ => G) i

theorem recover (ha : 0 ≤ A) (i : Finset (Cell n)) (v : G) :
    (lower n ha G).map ((canvas n ha).inject ℂ (fun _ => Hull G) i (embed G v)) =
      put ha i v := by
  have h := (canvas n ha).send_act ℂ ℝ (Canvas.form (fun _ => G)).get i (embed G v)
  refine h.trans ?_
  exact congrArg (put ha i) (Acceleration.Scalar.real_embed v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
