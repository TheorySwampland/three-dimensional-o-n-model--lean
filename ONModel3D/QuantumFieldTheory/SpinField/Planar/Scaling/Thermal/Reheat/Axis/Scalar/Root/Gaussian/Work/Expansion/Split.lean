module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Expansion.Contraction

/-! Split the full thermal response into strain, quadratic correction and remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Construction.Response
open Response.Root (Scale displacement measurable_displacement displacement_le)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential full linearArray correctionArray plan velocity velocity_trace)

variable {β : ℝ} {ν : Grid.Law} {k n : ℕ} {h d C : ℝ} {A : Potential}

theorem full_expansion (s : Scale n d h) (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hv : Flux.Regular (Flux.field (velocity A)) C) (x : Site) :
    full ν W H k n h (depth d h) A x =
      linearArray ν W H k d A h n x +
      correctionArray ν W H k d A Flux.quadratic h n x +
      correctionArray ν W H k d A Flux.remainder h n x := by
  let o := position (mesh n) x
  obtain ⟨B,hB,hp⟩ := Gaussian.valid W ν H (n*h) (by linarith only [hk] : 1 ≤ (k:ℝ)) s.depth
  have he := (plan hp one_pos hB s.depth s.spacing
    (measurable_displacement H n) (displacement_le H s.positive s.length) s.small hv o).2
      (n*h) ((k:ℝ)^3)
  dsimp only at he
  unfold full
  dsimp only
  rw [he,smul_add,smul_add]
  congr 2
  funext σ
  rw [linearArray, Mesh.physical, contraction_smul_right]
  exact congrArg ((n:ℝ)^3 * ·)
    (Work.contraction_net hν W H hk s.depth
      (strain_symm _ o) (velocity_trace A o) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes
end
