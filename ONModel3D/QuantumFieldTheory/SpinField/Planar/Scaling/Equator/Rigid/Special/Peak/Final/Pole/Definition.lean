module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit

/-! Read the magnetic derivative with a shrinking probability
test in moving coordinates. The phase average is over one cell
of the original lattice, in fixed unit coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame kernel)
open Source.Lattice (Window)
open Source.Insertion (driveTest)

namespace Pole

def sensor (h t : ℝ) (c y : Point 2) := kernel h (exp (-t) • (y+c))

def reading (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) :=
  let f := Single.field F w t s c;
  -F.mean f (F.field (driveTest F f (Single.length t s c) (sensor h t c)))

def H (F : Frame) (w : Window) (h t s : ℝ) :=
  ∫ z in Metric.closedBall (0:Point 2) (1/2), reading F w h t s (exp (-F.t) • z)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def value (s : Scene hν hS hp) (r : Rates) (L R : ℝ) (j : ℕ) (t a : ℝ) :=
  H (s.frame r L R j) (s.window r L R j) (exp (-(r.b_h*s.depth L R j))) t a

end Pole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
