module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single

/-!
# Weak spin-two identities for the magnetic stress state

The proof tests the radial vector against arbitrary magnetic states.
It requires the scaling limit and uses no mesh prediction estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M₁ : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2} {Δ B : ℝ}
    {n : ℕ} {x : Config 2 n} {A : Tensor}

theorem covariance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ) (B : ℝ) :
    Covariant K₀ Δ B where
  similar hA l hx Q b r hQ hr := Shear.single_similar hν hS h B hA l hx Q b r hQ hr
  invert hA l hx hx0 hy0 := Shear.single_invert hν hS h B hA l hx hx0 hy0

theorem weak_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ) (B : ℝ) :
    WeakTensor (magneticExtension K₀) Δ (tensor K₀ Δ B) where
  dilation _ l _ hx := tensor_dilation hν hS h B l hx
  primary _ l _ hx := tensor_primary hν hS h (covariance hν hS h B) l hx
  rotation _ l _ hx := tensor_rotation hν hS h (covariance hν hS h B) l hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
