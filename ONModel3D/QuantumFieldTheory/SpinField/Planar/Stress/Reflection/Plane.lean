module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# The time reflection of a fixed stress reading

The two cubic projections commute with orthogonal signed permutations.
Taking the symmetric part allows arbitrary real matrix labels in the
continuum reflection test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

namespace Mirror

/-- The continuum frame used in the reflected half of a product. -/
def frame : Tensor := QFTInfra.CFT.reflection (axis (0 : Axis 2))

private def signs : Fin 3 → Bool := ![false, true, true]

private theorem frame_eq : frame = cubeMatrix (Equiv.refl _) signs := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, QFTInfra.CFT.reflection, axis, radius, Pi.single_apply, cubeMatrix, signs,
      direction, Matrix.vecMulVec_apply, Matrix.one_apply, Fin.sum_univ_three]

theorem frame_mulVec (x : Point 2) (i : Fin 3) :
    frame.mulVec x i = if i = 0 then -x i else x i := by
  rw [frame_eq]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, cubeMatrix, signs, direction]

theorem frame_injective : Function.Injective frame.mulVec := by
  intro x y h
  funext i
  have hi := congrFun h i
  by_cases h0 : i = 0 <;> simpa only [frame_mulVec, h0, ite_true, ite_false, neg_inj] using hi

theorem frame_continuous : Continuous frame.mulVec :=
  continuous_const.matrix_mulVec continuous_id

private theorem site_eq : axisReflection 0 0 =
    signedPermutation (Equiv.refl _) (direction ∘ signs) := by
  funext x i
  fin_cases i <;> simp [axisReflection, signedPermutation, direction, signs]

theorem position_reflect (a : Spacing) (x : Site) :
    position a (axisReflection 0 0 x) = frame.mulVec (position a x) := by
  funext i
  rw [frame_mulVec]
  by_cases h : i = 0 <;> simp [position, axisReflection, h]

theorem translate_reflect (x : Site) (σ : SpinConfiguration 2) :
    QFTInfra.Lattice.MaximalCorrelation.translate x (σ ∘ axisReflection 0 0) =
    (QFTInfra.Lattice.MaximalCorrelation.translate (axisReflection 0 0 x) σ) ∘
      axisReflection 0 0 := by
  funext y
  change σ (axisReflection 0 0 (x + y)) = σ (axisReflection 0 0 x + axisReflection 0 0 y)
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [axisReflection, h, add_comm]


/-- The normal and off-diagonal constituents transform independently. -/
theorem component_cube (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (A : Tensor) (c : Part) :
    component (cubeMatrix π s * A * (cubeMatrix π s).transpose) c =
      cubeMatrix π s * component A c * (cubeMatrix π s).transpose := by
  ext i j
  rw [cubeMatrix_conjugate]
  by_cases he : i = j
  · subst j
    cases c <;> simp [component, cubeMatrix_conjugate]
  · cases c <;> simp [component, he, π.injective.ne he, cubeMatrix_conjugate]

theorem symmetricPart_transform (Q A : Tensor) :
    Splitting.symmetricPart (Q * A * Q.transpose) =
      Q * Splitting.symmetricPart A * Q.transpose := by
  simp only [Splitting.symmetricPart, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem readPart_rotate (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (hA : A.IsSymm) (c : Part) (W : Width)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :
    readPart Δ B z D a k A c W (σ ∘ signedPermutation π (direction ∘ s)) =
      readPart Δ B z D a k (cubeMatrix π s * A * (cubeMatrix π s).transpose) c W σ := by
  cases W <;> simp only [readPart, Pi.smul_apply, component_cube,
    template_rotate Δ B z _ _ (component_symm hA c)]

theorem readTensor_rotate (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (hA : A.IsSymm) (W : Part → Width)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :
    readTensor Δ B z D a k A W (σ ∘ signedPermutation π (direction ∘ s)) =
      readTensor Δ B z D a k (cubeMatrix π s * A * (cubeMatrix π s).transpose) W σ := by
  simp only [readTensor, Pi.add_apply, readPart_rotate Δ B z D a k A hA]

theorem readTensor_reflect (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) (σ : SpinConfiguration 2) :
    readTensor Δ B z D a k (Splitting.symmetricPart A) W (σ ∘ axisReflection 0 0) =
      readTensor Δ B z D a k (Splitting.symmetricPart (frame * A * frame.transpose)) W σ := by
  rw [site_eq, symmetricPart_transform, frame_eq]
  exact readTensor_rotate Δ B z D a k _ (Splitting.symmetricPart_symm A) _ _ _ _

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
