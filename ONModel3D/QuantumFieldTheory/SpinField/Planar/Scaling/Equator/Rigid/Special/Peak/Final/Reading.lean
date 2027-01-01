module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Visit

/-! The chart and its response use the same time index,
scalar observable, logarithmic cutoffs and probe width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Insertion (Frame)
open Selection.Observation.Estimate.Discrete (vector signal)
open Selection.Speed (spacing)

structure Rates where
  b : ℝ
  b₄ : ℝ
  b₂ : ℝ
  b_f : ℝ
  b_h : ℝ
  b_x : ℝ
  C : ℝ

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable (s : Scene hν hS hp) (r : Rates)

abbrev vectors (t : ℝ) := vector (spacing t) (s.R.V t)

def depth (L R : ℝ) (j : ℕ) := scale s.initial.A.β L R j

def window (L R : ℝ) (j : ℕ) :=
  Source.Lattice.Window.shrink r.b₂ r.b r.b₄ r.b_f r.C (s.depth L R j)

def frame (L R : ℝ) (j : ℕ) : Frame :=
  ⟨ν,j,(s.window r L R j).v^2,s.initial.X L R j,s.vectors j⟩

def diff (L R : ℝ) (j : ℕ) :=
  Source.Lattice.raw (s.frame r L R j) (s.window r L R j)
    (s.depth L R j) r.b_x r.b_h

def Valid (z : Sample) :=
  z.ν ∈ Ioc (0:ℝ) 1 ∧ 0 ≤ z.L ∧ ∀ t ∈ Icc z.L z.R, series ν S p t ∈ s.O

def size (z : Sample) :=
  Peak.amplitude (Selection.Observation.Estimate.Discrete.signal s.R.V) s.R.t₀ s.initial.A.β z.ν z.L z.R z.j

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
