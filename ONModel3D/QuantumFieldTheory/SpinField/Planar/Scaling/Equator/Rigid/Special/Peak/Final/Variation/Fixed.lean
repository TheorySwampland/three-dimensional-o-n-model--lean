module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Statement

/-! Fix the differentiation scale relative to the larger Ward test window. -/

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

def Fixed (s : Scene hν hS hp) :=
  ∀ B > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∃ δ₀ ∈ Ioc (0:ℝ) (δ/10^12),
    ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ₀ C₀ →
    ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ η > (0:ℝ),
    ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      let M := s.depth z.L z.R z.j
      let D := exp (δ*r.b₂/10^6*M)
      let E := exp (8*δ*r.b₂*M)
      Estimate (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) B D E M (K/D)

theorem Fixed.general {s : Scene hν hS hp} (h : Fixed s) : General s := by
  intro B hB
  obtain ⟨δ,hδ,δ₀,hδ₀,C,hC,h⟩ := h B hB
  refine ⟨δ,hδ,δ₀,hδ₀,C,hC,fun r hr => ?_⟩
  obtain ⟨K,hK,h⟩ := h r hr
  exact ⟨K,hK,_,le_rfl,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
