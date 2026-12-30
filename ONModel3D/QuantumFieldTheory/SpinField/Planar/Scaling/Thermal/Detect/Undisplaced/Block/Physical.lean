module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product

/-! Separated marks of a grid have a product bound in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root


open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block
open Stress.Fixed.Construction.Mesh.Root.Block

open NonGaussian

theorem physical (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → ∀ {I : Type} [Fintype I]
      (N : Nets) (ω : Nets.Sample) (b : Bool) (w : Point 2)
      (j : I → Nets.Label) (A : Site → Finset I)
      (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun v u => 64 < ‖v-u‖) →
      0 < N.D → N.length b * N.D ≤ width L →
      (∀ v ∈ S, ∀ i ∈ A v, Near c L v (N.point ω (j i))) →
      ∀ (F : Site → Input I → Observable) (ξ : ℝ),
      (∀ v ∈ S, Measurable (Function.uncurry (F v))) →
      (∀ v ∈ S, ∀ η σ, F v η σ ∈ Set.Icc (0:ℝ) 1) →
      (∀ v ∈ S, ∀ η, DependsOn (F v η)
        (move (center c L v) (box (5 * width L)) : Set Site)) →
      (∀ v ∈ S, Uses N b w j (A v) (F v)) →
      (∀ v ∈ S, (∫ σ, ∫ η, F v η σ ∂Height.uniform.prod (Grid.noise I)
        ∂(law β (center c L v) (5 * width L)).toMeasure) ≤ ξ) →
      (∫ σ, ∫ η, ∏ v ∈ S, F v η σ ∂Height.uniform.prod (Grid.noise I) ∂ν.toMeasure)
        ≤ (C * ξ) ^ S.card := by
  obtain ⟨C,hC,h⟩ := marked_all ht
  refine ⟨C,hC,?_⟩
  intro β ν hν I _ N ω b w j A L c S hS hD hs hn F ξ hf hr hd hu he
  exact h β ν hν _ L c S hS F ξ ⟨hf,hr,hd,independent N ω b w j A hS hD hs hn hf hu,he⟩

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
