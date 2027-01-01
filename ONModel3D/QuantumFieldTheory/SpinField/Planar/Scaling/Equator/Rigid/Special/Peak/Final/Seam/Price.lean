module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition

/-! Curvature bounds for the scalar insertion and the
endpoint shift. Both retain one power of the size of the
observed correction, on twice the working band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Real Set Stress.Fixed

namespace Seam

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def Priced (C x : ℝ) (f : ℝ → ℝ) :=
  ∃ a b : ℝ, |a| ≤ C ∧ |b| ≤ C ∧
    (∀ s ∈ Icc (exp (-x)) 1, |f s - (a+b*s)| ≤ C*s^(7/4:ℝ)) ∧
    ∀ s ∈ Icc 1 (exp x), |f s| ≤ C*s

def Pressure (s : Scene hν hS hp) :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ t ∈ Icc (0:ℝ) 1, Priced (C*s.size z) (2*(γ*M)) (P F w t)

def Delay (s : Scene hν hS hp) :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    Priced (C*s.size z) (2*(γ*M)) (B F w (r.b_x*M) 0)

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
