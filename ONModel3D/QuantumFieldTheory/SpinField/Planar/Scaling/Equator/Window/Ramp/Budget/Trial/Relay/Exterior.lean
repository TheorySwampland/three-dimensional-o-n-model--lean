module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy

/-! An ambient free state for the parent update. In a finite volume the
spins used for extending the configuration outside the graph are
arbitrary and play no role in the local comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)

variable {η : ProbabilityMeasure (SpinConfiguration 2)} {U V Λ : Finset Site}

def FreeExterior (η : ProbabilityMeasure (SpinConfiguration 2)) (V : Finset Site) : Prop :=
  IsFreeBoundaryState betaChi η ∨
    ∃ (Λ : Finset Site) (σ : SpinConfiguration 2), V ⊆ Λ ∧ η = volumeLaw betaChi Λ 0 σ

theorem FreeExterior.full (h : IsFreeBoundaryState betaChi η) (V : Finset Site) :
    FreeExterior η V := Or.inl h

theorem FreeExterior.finite (h : V ⊆ Λ) (σ : SpinConfiguration 2) :
    FreeExterior (volumeLaw betaChi Λ 0 σ) V := Or.inr ⟨Λ, σ, h, rfl⟩

theorem FreeExterior.mono (h : FreeExterior η V) (hu : U ⊆ V) : FreeExterior η U := by
  rcases h with h | ⟨Λ, σ, hΛ, rfl⟩
  · exact .full h U
  exact .finite (hu.trans hΛ) σ

theorem FreeExterior.region (h : FreeExterior η V) (hu : neighborhood U ⊆ V) :
    InRegion betaChi U η := by
  rcases h with h | ⟨Λ, σ, hΛ, rfl⟩
  · exact inRegion_of_gibbs (free_isGibbs h) U
  exact Density.in_region σ (hu.trans hΛ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
