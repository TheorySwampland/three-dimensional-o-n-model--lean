module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-!
# Relating both cubic polarizations to a single magnetic pair

An orthogonal change of frame takes either unit face diagonal to the
first axis. It takes the shear polarization to half the diagonal one,
with its sign fixed by the choice of face diagonal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

namespace Start
open Geometry Inversion Matrix ScalarStressKernel
open StressTensor.Primary (move)

def axisFrame (s : Bool) : Tensor :=
  let u := (Real.sqrt 2)⁻¹
  let v := (direction s : ℝ) * u
  !![u, v, 0; u, -v, 0; 0, 0, 1]

theorem axisFrame_orthogonal (s : Bool) : (axisFrame s).transpose * axisFrame s = 1 := by
  have he : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [axisFrame, direction, Matrix.mul_apply, Fin.sum_univ_three, one_apply, he]

theorem axisFrame_diagonal (s : Bool) :
    axisFrame s *ᵥ unitDiagonal s = rayPoint .diagonal := by
  have he : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext i
  cases s <;> fin_cases i <;>
    norm_num [axisFrame, unitDiagonal, direction, rayPoint, ray, mulVec, dotProduct,
      Fin.sum_univ_three, he]

theorem axisFrame_shear (s : Bool) :
    axisFrame s * polarization .shear * (axisFrame s).transpose =
      ((direction s : ℝ) / 2) • polarization .diagonal := by
  have he : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [axisFrame, direction, polarization, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals ring_nf
  all_goals norm_num [← inv_pow, he, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
