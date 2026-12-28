module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Turn

/-!
# Rotation generator on a symmetric matrix component

The commutator differentiates the polarization in the moving frame.
Both matrix indices contribute the same vector representation.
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

private theorem single_pair (a b i j : Fin 3) :
    (Matrix.single a b 1 : Tensor) * Matrix.single i j 1 =
      if b = i then Matrix.single a j 1 else 0 := by
  by_cases h : b = i
  · subst i
    simp [Matrix.single_mul_single_same]
  rw [ite_eq_right h, Matrix.single_mul_single_of_ne _ _ _ _ h]

private theorem right_mul (a b i j : Fin 3) :
    (Matrix.single a b 1 : Tensor) * Motion.J i j =
      (if b = i then Matrix.single a j 1 else 0) -
      (if b = j then Matrix.single a i 1 else 0) := by
  rw [Motion.J, mul_sub, single_pair, single_pair]

private theorem left_mul (a b i j : Fin 3) :
    Motion.J i j * (Matrix.single a b 1 : Tensor) =
      (if a = j then Matrix.single i b 1 else 0) -
      (if a = i then Matrix.single j b 1 else 0) := by
  simp only [Motion.J, sub_mul, single_pair, eq_comm]

theorem commutator (a b i j : Fin 3) :
    part a b * Motion.J i j - Motion.J i j * part a b =
      ((if a = i then part j b else 0) - (if a = j then part i b else 0)) +
      ((if b = i then part a j else 0) - (if b = j then part a i else 0)) := by
  simp only [part, Splitting.symmetricPart, Matrix.transpose_single, smul_mul_assoc,
    mul_smul_comm, add_mul, mul_add, right_mul, left_mul]
  split_ifs <;> simp only [smul_sub, smul_add, smul_zero] <;> abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
