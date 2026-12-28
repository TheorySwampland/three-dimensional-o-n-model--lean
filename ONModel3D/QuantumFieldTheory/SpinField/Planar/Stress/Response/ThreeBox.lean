module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Integrability

/-! The separated three-box estimate used to transfer a prediction to a
pair of magnetic probes. The same radius and bound work for every center,
cubic permutation and choice of magnetic components on the compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology

def ThreeBox (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) : Prop :=
  ∀ L : Set (Config 2 3), IsCompact L → (∀ y ∈ L, Function.Injective y) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Fin 3 → Site, position (mesh n) ∘ x ∈ L →
        ∀ (p : Part) (X : Observable), IntegrableProbe p X →
          DependsOn X (box (⌊ρ * n⌋₊ - 1) : Set Site) →
            ∀ (k : Fin 3) (l : Fin 2 → Fin 2),
              |∫ σ, X ((QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) ∘
                signedPermutation (facePermutation k) (direction ∘ fun _ => true)) *
                  spinWord z (mesh n) l (Fin.tail x) σ ∂ν.toMeasure| ≤
                C * prediction X ⌊ρ * n⌋₊

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
