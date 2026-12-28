module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-!
# Finite polarization tests for a physical insertion
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor

open Insertion.Radial (Index color dir)
open ContactGrid (spinWord)
open scoped InnerProductSpace

variable {m J : ℕ} {a : ℕ → Spacing} {R : ℕ → ℕ+} {t : ℝ}
    {p : Point 2 × Config 2 m} {q : ℕ → Site × (Fin m → Site)}

/-- Matrix units test every entry, without any symmetry condition. -/
def basis (i : Fin 3 × Fin 3) : Tensor :=
  Matrix.single i.1 i.2 1

theorem sum_basis (A : Tensor) :
    ∑ i : Fin 3 × Fin 3, A i.1 i.2 • basis i = A := by
  ext i j
  simp [basis, Matrix.smul_single, Matrix.sum_apply, Matrix.single_apply,
    Fintype.sum_prod_type, ite_and]

theorem sample_basis (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (b : Spacing) (r : ℕ+) (A : Tensor) (l : Fin m → Fin 2)
    (w : Site × (Fin m → Site)) :
    sample ν Δ B z b r A l w =
      ∑ i : Fin 3 × Fin 3, A i.1 i.2 * sample ν Δ B z b r (basis i) l w := by
  have he : IsLinearMap ℝ (fun A => sample ν Δ B z b r A l w) := by
    constructor
    · intro A D
      simp only [sample_eq, Insertion.Radial.coefficient, weight_add, mul_add, add_mul,
        Finset.sum_add_distrib]
    · intro c A
      simp only [sample_eq, Insertion.Radial.coefficient, weight_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  let L := he.mk' _
  change L A = ∑ i : Fin 3 × Fin 3, A i.1 i.2 • L (basis i)
  calc
    _ = L (∑ i : Fin 3 × Fin 3, A i.1 i.2 • basis i) := congrArg L (sum_basis A).symm
    _ = _ := by simp only [map_sum, map_smul]

theorem single_basis (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2) (hd : Function.Injective (Fin.cons p.1 p.2)) :
    Shear.single K Δ B A l p =
      ∑ i : Fin 3 × Fin 3, A i.1 i.2 * Shear.single K Δ B (basis i) l p := by
  refine tendsto_nhds_unique (Shear.single_of_scaling hν hS h A B l hd) ?_
  refine (tendsto_finsetSum Finset.univ (fun i _ =>
    (Shear.single_of_scaling hν hS h (basis i) B l hd).const_mul (A i.1 i.2))).congr fun t => ?_
  let L := splitLinear (magneticExtension K) Δ B t p.1 (.inl ∘ l) p.2
  change ∑ i : Fin 3 × Fin 3, A i.1 i.2 • L (basis i) = L A
  simp only [← map_smul, ← map_sum, sum_basis]


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
