module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit

/-! Uniform angular truncation on compact positive curvature intervals.
The chord threshold is independent of the annular threshold, so the smooth
sensor can be removed after choosing the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Set Filter Real Stress.Fixed
open Source.Lattice (probe)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def Annulus (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ r : Rates, s.Room r δ C₀ → ∀ K ≥ (1:ℝ), ∀ η > (0:ℝ),
    ∀ᶠ n in (atTop : Filter ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), ∀ z, s.Valid z →
      (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc K⁻¹ K, ∀ ε > (0:ℝ),
        let M := s.depth z.L z.R z.j
        let F := s.frame r z.L z.R z.j
        let w := s.window r z.L z.R z.j
        let h := exp (-(r.b_h*M))
        |probe F w t σ ε (r.b_x*M) h - probe F w t σ ε n h| ≤ η*s.size z^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
