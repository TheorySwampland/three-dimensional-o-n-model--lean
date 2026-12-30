module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Definition
import Mathlib.Tactic.Ring

/-! The reflection of a divergence free stream. Its strain is the reflected
strain with the signs of the two components. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open QFTInfra.Foundation MeasureTheory
open Stress (strain)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open scoped Matrix

private def flipMap : Point 2 →L[ℝ] Point 2 := (Matrix.mulVecLin timeFlip).toContinuousLinearMap

private theorem flip_axis (i : Fin 3) :
    timeFlip *ᵥ (Pi.single i 1 : Point 2) = timeSign i • Pi.single i 1 := by
  funext l
  fin_cases i <;> fin_cases l <;> simp [timeFlip,timeSign,Matrix.mulVec_diagonal]

theorem timeFlip_twice (x : Point 2) : timeFlip *ᵥ (timeFlip *ᵥ x) = x := by
  funext i
  fin_cases i <;> simp [timeFlip,Matrix.mulVec_diagonal]

theorem timeSign_sq (i : Fin 3) : timeSign i * timeSign i = 1 := by
  unfold timeSign
  split_ifs <;> norm_num

private theorem fderiv_flip {f g : Point 2 → ℝ} (hg : Differentiable ℝ g) (c : ℝ)
    (hf : ∀ y, f y = c * g (timeFlip *ᵥ y)) (y : Point 2) (i : Fin 3) :
    fderiv ℝ f y (Pi.single i 1) = c * (timeSign i * fderiv ℝ g (timeFlip *ᵥ y) (Pi.single i 1)) := by
  have h : HasFDerivAt f (c • (fderiv ℝ g (timeFlip *ᵥ y)).comp flipMap) y := by
    rw [show f = fun y => c * g (flipMap y) from funext hf]
    exact ((hg (flipMap y)).hasFDerivAt.comp y flipMap.hasFDerivAt).const_mul c
  rw [h.fderiv]
  change c * fderiv ℝ g (timeFlip *ᵥ y) (timeFlip *ᵥ Pi.single i 1) = _
  rw [flip_axis,map_smul,smul_eq_mul]

/-- The stream potential of the reflected motion. -/
@[expose] def reflected (P : Potential) : Potential := fun i j =>
  (timeSign i * timeSign j) • Collision.Mirror.reflect 0 (P i j)

theorem reflected_apply (P : Potential) (i j : Fin 3) (y : Point 2) :
    reflected P i j y = timeSign i * timeSign j * P i j (timeFlip *ᵥ y) := by
  rw [timeFlip_point]
  rfl

theorem velocity_reflected (P : Potential) (i : Fin 3) (y : Point 2) :
    velocity (reflected P) i y = timeSign i * velocity P i (timeFlip *ᵥ y) := by
  have h (i j l : Fin 3) : fderiv ℝ (reflected P i j) y (Pi.single l 1) =
      timeSign i * timeSign j * (timeSign l * fderiv ℝ (P i j) (timeFlip *ᵥ y) (Pi.single l 1)) :=
    fderiv_flip (P i j).differentiable _ (reflected_apply P i j) y l
  rw [velocity_apply,velocity_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h,h]
  linear_combination (timeSign i * (fderiv ℝ (P i j) (timeFlip *ᵥ y) (Pi.single j 1) -
    fderiv ℝ (P j i) (timeFlip *ᵥ y) (Pi.single j 1))) * timeSign_sq j

theorem strain_reflected (P : Potential) (x : Point 2) (i j : Fin 3) :
    strain (velocity (reflected P)) (timeFlip *ᵥ x) i j =
      timeSign i * timeSign j * strain (velocity P) x i j := by
  have h (i l : Fin 3) : fderiv ℝ (velocity (reflected P) i) (timeFlip *ᵥ x) (Pi.single l 1) =
      timeSign i * (timeSign l * fderiv ℝ (velocity P i) x (Pi.single l 1)) := by
    have h₁ := fderiv_flip (velocity P i).differentiable _ (velocity_reflected P i) (timeFlip *ᵥ x) l
    rwa [timeFlip_twice] at h₁
  simp only [strain,Matrix.of_apply,h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
