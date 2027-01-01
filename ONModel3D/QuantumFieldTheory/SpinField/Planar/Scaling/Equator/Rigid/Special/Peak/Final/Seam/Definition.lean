module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Window

/-! Read both sides of an adjacent visit in their respective physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Source.Lattice (Window)
open Source.Motion (shiftTime atPoint)
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point)
open Peak (Sample)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def P (F : Frame) (w : Window) (t s : ℝ) :=
  exp (3*t) * Single.one F w t s 0

def k (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) :=
  exp (6*t) * Single.kernel F w.u (Single.window w 0) (Single.length t s 0) (-(exp t) • x)

def B (F : Frame) (w : Window) (n t s : ℝ) :=
  ∫ x, Source.Cap.window n (atPoint s x) * ∫ v in t..shiftTime t s x, k F w v s x

def value (s : Scene hν hS hp) (r : Rates) (L R : ℝ) (j : ℕ) (t a : ℝ) :=
  let F := s.frame r L R j
  let w := s.window r L R j
  P F w t a + B F w (r.b_x*s.depth L R j) t a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
