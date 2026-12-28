module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Increment

/-!
# Moment and symmetry data of the rooted mesh change
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open Displacement

/-- The moment bounds before using the gains for even and odd readings. -/
structure RootMoments (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (W : Site → Observable) (H : ℝ) : Prop where
  readings : ∀ u ∈ box r, InBox ν r (W u)
  invariant : ∀ u ∈ box r, ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2,
    ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = O (σ x).val) → W u τ = W u σ
  centered : ∀ u ∈ box r, (∫ σ, W u σ ∂ν.toMeasure) = 0
  odd : ∀ i : Fin 3, ∀ σ, Root.first r W i (σ ∘ Neg.neg) = -Root.first r W i σ
  sixth : ∀ i : Fin 3, MemLp (Root.first r W i) 6 (freeCube (2 * r)).toMeasure
  odd_bound : (∑ i : Fin 3, (eLpNorm (Root.first r W i) 6
    (freeCube (2 * r)).toMeasure).toReal) ≤ H * r
  even_bound : (∑ u ∈ box r, prediction (W u) r) ≤ H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
