module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Definition

/-!
# The Cartesian first term for a separated odd word

The exterior tuple comes first in each reading, matching the
order in the real radial inner product.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

def Leading (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), _root_.Odd n →
    Function.Injective (Fin.cons 0 x) → ∃ a : Fin 2 → ℝ,
    ∀ (m : ℕ) (k : Fin m → Fin 2) (y : Config 2 m), Function.Injective (Fin.cons 0 y) →
    Tendsto (fun s : ℝ => s ^ (((n:ℝ)-1) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) (𝓝[>] 0)
      (𝓝 (∑ i : Fin 2, a i *
        K (m+1) (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => 0))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
