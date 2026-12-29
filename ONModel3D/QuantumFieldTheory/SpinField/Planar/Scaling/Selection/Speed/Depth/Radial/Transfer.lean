module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation

/-! Change the scale in the sampled equation using the same analytic
rows and insertions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer

open Asymptotics Filter
open Path.Series (Family)

variable {X V G D F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {o : V} {e : Chart.Equation o G D F}
  {l : Filter ℕ} {u w : ℕ → ℝ} {k : ℕ}
  {raw : Family ℕ X V} {d : Family ℕ X X} {R : Family ℕ X (X →L[ℝ] G)}

/-- Keep the measured rows and change the scale of their evaluation errors. -/
def sample (s : e.Sample l u raw d R) (hw : w =O[l] u) (hk : (fun n => u n ^ k) =O[l] w) :
    e.Sample l w raw d R where
  rows := s.rows
  lhs := s.lhs
  rhs := s.rhs
  bounded := s.bounded
  initial := s.initial
  system := evaluates s.system hw hk
  data := evaluates s.data hw hk
  residual := modulo s.residual hk
  insertion := close s.insertion hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer
end
