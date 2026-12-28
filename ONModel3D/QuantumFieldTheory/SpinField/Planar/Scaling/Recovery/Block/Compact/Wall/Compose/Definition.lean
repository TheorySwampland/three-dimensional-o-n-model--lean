module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Projection

/-! A density from an inner observation to the surrounding exterior.
Its second argument depends only on the separating layer, even though
the test function may inspect all exterior sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open Cell (information)
local notation "Ω" => SpinConfiguration 2

structure Edge (ν : ProbabilityMeasure Ω) (A D : Finset Site) (K : Ω × Ω → ℝ) : Prop where
  joint : Joint ν.toMeasure (information (A : Set Site)) (information (D : Set Site)ᶜ) K
  continuous : Continuous K
  left : ∀ τ, DependsOn (fun σ => K (σ,τ)) (A : Set Site)
  right : ∀ σ, DependsOn (fun τ => K (σ,τ)) ((neighborhood D \ D : Finset Site) : Set Site)
  row : ∀ σ, (∫ τ, K (σ,τ) ∂ν.toMeasure) = 1
  column : ∀ τ, (∫ σ, K (σ,τ) ∂ν.toMeasure) = 1

theorem exists_edge {ν : ProbabilityMeasure Ω} {A D : Finset Site}
    (hν : IsFreeBoundaryState betaChi ν) (h : A ⊆ D) : ∃ K, Edge ν A D K := by
  obtain ⟨K,hK,hc,ha,hb,h₁,h₂⟩ := kernel hν h
  exact ⟨K,hK,hc,ha,hb,h₁,h₂⟩

theorem information_mono {A B : Set Site} (h : A ⊆ B) : information A ≤ information B := by
  rw [Cell.information_eq, Cell.information_eq]
  exact CenterPlane.observed_mono h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
end
