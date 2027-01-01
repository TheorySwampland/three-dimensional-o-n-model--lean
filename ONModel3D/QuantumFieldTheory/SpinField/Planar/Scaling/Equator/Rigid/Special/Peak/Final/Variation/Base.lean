module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Fixed

/-! The zeroth-order estimates at the large optical radius supply both
residuals at the same exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def BaseAt (s : Scene hν hS hp) (B : ℝ) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ δ₀ ∈ Ioc (0:ℝ) (δ/10^12),
    ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ₀ C₀ →
    ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ η > (0:ℝ),
    ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      let M := s.depth z.L z.R z.j
      let E := exp (8*δ*r.b₂*M)
      Ward.Estimate (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) B E M (K/E)

def Base (s : Scene hν hS hp) := ∀ B > (0:ℝ), BaseAt s B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
