module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight

/-! On a compact set of geometric data the full response of a
small central gate has vanishing normalized size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def SmallEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2))
    (K η R N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ρ L c x, Range B ρ L c x (r.b_f*M/100) →
      B ∈ Icc K⁻¹ K → K⁻¹ ≤ ρ → L ≤ K → ‖c‖ ≤ K → ‖x‖ ≤ K →
      ∀ ω g, Shape B ρ L c ω → Test B x g →
      ∀ J, Suitable F B c J → (∀ y, J y ≠ 0 → ‖F.position y‖ ≤ R⁻¹) →
      ∀ i, |readWeighted F w ω g J i| ≤ η*(s.size z)^2

def SmallGate (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ r : Rates, s.Room r δ C₀ → ∀ K ≥ (1:ℝ), ∀ η > (0:ℝ),
      ∃ R ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), SmallEstimate s r O K η R N ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
