module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Target

/-! Control the exchanged integrand in the current magnetic unit, including its full displacement in time. -/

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

def Wide (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ C₀ →
    ∃ K ≥ (1:ℝ), s.Late fun z =>
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      let w := s.window r z.L z.R z.j
      ∀ σ > (0:ℝ), ∀ x : Point 2, 1 ≤ ‖x‖ → ∀ v ∈ Icc (0:ℝ) (4*r.b_x*M),
        |k F w v σ x| ≤ K * s.size z * (1+σ) * exp (v/32) *
          (1+σ*Source.quadratic x)^(-(9/4:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
