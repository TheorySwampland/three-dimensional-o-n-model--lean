module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Branch

/-!
# Reach and agreement during the block exploration

The initial roots cover the outer four layers. A tree is stopped as
soon as it has made n tests, so every inspected block is within eight
times n of its own root. The target lies strictly beyond this range.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

structure Guard (V₀ O A : Finset Site) (n : ℕ) : Prop where
  disjoint : Disjoint V₀ O
  shell : ∀ v ∈ V₀, ∀ u ∉ V₀, ‖u-v‖ ≤ 4 → u ∈ O
  inside : A ⊆ V₀
  distant : ∀ u ∈ A, ∀ o ∈ O, 8 * (n : ℝ) + 4 < ‖u-o‖


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
