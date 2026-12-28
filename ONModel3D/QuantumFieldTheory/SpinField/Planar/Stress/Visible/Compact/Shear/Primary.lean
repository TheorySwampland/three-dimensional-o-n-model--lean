module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Stage

/-!
# The stress annihilates the radial translation descendants

On a small translation of the radial word the exterior primary
weights cancel exactly against the change of magnetic size. The
derivative of this constant pairing vanishes.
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

theorem inverse_pairing (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hx : Good x) :
    ⟪Shear.stressState (magneticExtension K₀) Δ B A, state (magneticExtension K₀) Δ l x⟫ =
      radialFactor Δ x * Shear.single K₀ Δ B A l (0,inversion ∘ x) := by
  rw [single_inverse hν hS h A B l hx]
  exact (inv_mul_cancel_left₀ (size_pos Δ hx).ne' _).symm

theorem step_constant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (hc : Covariant K₀ Δ B) (hA : A.IsSymm) (l : Fin n → Fin 2) (hx : Good x)
    {i : Fin 3} {t : ℝ} (hy : Good (step x i t)) :
    ⟪Shear.stressState (magneticExtension K₀) Δ B A,
      state (magneticExtension K₀) Δ l (step x i t)⟫ =
      ⟪Shear.stressState (magneticExtension K₀) Δ B A, state (magneticExtension K₀) Δ l x⟫ := by
  have hu := hc.move_origin hA l (inverse_distinct hy) (Chart.step_den_pos hx hy)
  have he : Chart.move i t ∘ (inversion ∘ step x i t) = inversion ∘ x :=
    funext (Chart.step_move hy)
  rw [he] at hu
  rw [inverse_pairing hν hS h A B l hy, inverse_pairing hν hS h A B l hx, hu,
    ← Chart.step_factor hx hy Δ]
  simp only [Function.comp_apply]
  ring

theorem tensor_primary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (hc : Covariant K₀ Δ B) (l : Fin n → Fin 2) (hx : Good x) (a b i : Fin 3) :
    ⟪tensor K₀ Δ B a b, P (magneticExtension K₀) Δ l x i⟫ = 0 := by
  have hh := magneticExtension_conformal hν hS h
  have hd := (hasDerivAt_const (0:ℝ) (tensor K₀ Δ B a b)).inner ℝ (step_state hh l hx i)
  rw [inner_zero_left, add_zero] at hd
  refine hd.unique ((hasDerivAt_const (0:ℝ)
    ⟪tensor K₀ Δ B a b, state (magneticExtension K₀) Δ l x⟫).congr_of_eventuallyEq ?_)
  filter_upwards [Chart.step_good hx i] with t ht
  exact step_constant hν hS h hc (part_symmetric a b) l hx ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
