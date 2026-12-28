module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Result

/-!
# Recovering the contact insertion from the separated stress kernel

The only normalization input here is a nonzero magnetic shear.
The contact limit, charge, two- and three-point constants and
positivity follow at that same shear.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}

theorem tensor_of_separated_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Conservation.Smooth G) (he : Conservation.Permutes G)
    (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hp : HasPointSplitting G Δ B)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    IsConformalStressTensor μ K Δ B G (magneticInsertion K Δ B) := by
  have hG := Inversion.isConformal_of_splitting hν hS h hm hc he hr hg hp
  exact tensor_of_splitting h hm hG hp (insertion_of_point_splitting hν hS h hm hG hp)
    (ward_of_shear_limit hν hS h hm hG hp hB hl)

/-- The scalar parameter can be read directly from the four-spin kernel. -/
theorem tensor_of_separated_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Conservation.Smooth G) (he : Conservation.Permutes G)
    (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hp : HasPointSplitting G Δ (sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)))
    (hB : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) ≠ 0) :
    ∃ B : ℝ, IsConformalStressTensor μ K Δ B G (magneticInsertion K Δ B) :=
  ⟨_, tensor_of_separated_shear hν hS h hm hc he hr hg hp hB (Shear.square_tendsto hν hS h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
