module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Template
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The two cubic components of the lattice stress template

The normalization is computed once at spacing `1/R`. The same symmetric
traceless matrix gives all polarizations at the chosen width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

theorem CubicTensor.smul {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T) (a : ℝ) :
    CubicTensor (fun σ => a • T σ) := by
  intro σ π s i j
  simp only [Matrix.smul_apply, smul_eq_mul, h σ π s]
  ring

/-- The coefficient of the fixed face tensor, including the two magnetic units. -/
def templateScale (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) : ℝ :=
  let a := inverseWidth R
  let h := Real.sqrt 2 * a.val * R.val
  (-(R.val : ℝ)⁻¹ ^ 3) *
    ((-(3 * Δ) / (8 * Real.pi * B)) * ((2 * h) ^ (2 * Δ - 3) / 2) * (z a).val ^ 2)

/-- Fixed observable with all matrix entries retained. -/
def templateTensor (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (σ : SpinConfiguration 2) : Tensor :=
  templateScale Δ B z R • Face.tensor R.val σ

theorem templateTensor_cubic (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) :
    CubicTensor (templateTensor Δ B z R) :=
  (Face.tensor_cubic R.val).smul _

theorem templateTensor_symmetric (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (σ : SpinConfiguration 2) : (templateTensor Δ B z R σ).IsSymm :=
  (Face.tensor_symmetric _ _).smul _

theorem templateTensor_traceless (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (σ : SpinConfiguration 2) : (templateTensor Δ B z R σ).trace = 0 := by
  rw [templateTensor, Matrix.trace_smul, Face.tensor_traceless, smul_zero]

/-- The matrix realizes exactly the frozen observable for every symmetric test. -/
theorem template_eq_contraction (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (A : Tensor) (hA : A.IsSymm) :
    template Δ B z R A = fun σ => contraction A (templateTensor Δ B z R σ) := by
  funext σ
  have hs (a : ℝ) (D : Tensor) : contraction A (a • D) = a * contraction A D := by
    simp only [contraction, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [templateTensor, hs, Face.contraction_tensor _ _ _ hA]
  simp only [template, stress, templateScale, Face.pair, zero_add, zero_sub, mul_assoc]

/-- The lattice projector fixes each of the two prescribed polarizations. -/
theorem project_template (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (c : Part) :
    project c (template Δ B z R (polarization c)) = template Δ B z R (polarization c) := by
  rw [template_eq_contraction Δ B z R _ (polarization_symm c)]
  exact (templateTensor_cubic Δ B z R).project c

/-- At every strictly positive integer width, each fixed template is an admissible probe. -/
theorem admissible_template (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (c : Part) :
    Admissible c (template Δ B z R (polarization c)) :=
  admissible_template_of_project Δ B z R c (project_template Δ B z R c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
