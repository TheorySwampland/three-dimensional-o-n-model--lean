module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field

/-! # Moment and separation estimates for a weak limit of pin observations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

open StatisticalMechanics NonGaussian
variable {s q : ℕ → ℕ}

theorem separatedTilts (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) :
    SeparatedTilts μ := by
  intro f g hf hg hp hr hd
  obtain ⟨D, _, hb⟩ := separated_exp hν ht h hs hq hl hf hg hp hr hd
  exact ⟨D, fun t h₀ => hb t t h₀ h₀⟩

/-- The only model assumptions are the free critical state and the uniform
cylindrical twist bound. The law may be any subsequential limit. -/
theorem limit_estimates (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) :
    OrderedPhase.Wick.HasLocalMoment μ ∧ SeparatedTilts μ := by
  obtain ⟨C, _, hb⟩ := Thin.field_bounds hν ht
  have h : Law.Control ν C := ⟨hb, fun s _ => Thin.halfTurn hν s⟩
  exact ⟨localMoment h hs hq hl, separatedTilts hν ht h hs hq hl⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
