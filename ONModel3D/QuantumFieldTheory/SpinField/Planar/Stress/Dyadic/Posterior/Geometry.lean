module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Spatial inversion changes the translation signs and preserves the angular signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Matrix
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.LatticeMaximalCorrelation renaming signedPermutation → legacyPerm

/-- The sign at a translation or an axial rotation under central inversion. -/
def parity (b : Axis) : ℝ := if b.1 = 0 then -1 else 1

theorem parity_sq (b : Axis) : parity b * parity b = 1 := by
  unfold parity
  split <;> norm_num

private theorem cube_negative :
    cubeMatrix (Equiv.refl _) (fun _ => false) = -(1 : Tensor) := by
  ext i j
  by_cases h : i = j <;> simp [cubeMatrix, direction, h]

private theorem parity_sign (b : Axis) :
    Mesh.Chain.sign (Equiv.refl _) (fun _ => false) b = parity b := by
  unfold Mesh.Chain.sign parity
  rw [cube_negative, det_neg, det_one]
  split <;> norm_num [direction]

theorem weight_reflect (n : ℕ) (A : Tensor) (x : Fin n → Point 2) (b : Fin n → Axis) :
    Mesh.Chain.weight n A (fun j => -x j) b =
      (∏ j, parity (b j)) * Mesh.Chain.weight n A x b := by
  have h := Mesh.Chain.weight_cubic n A x b (Equiv.refl _) (fun _ => false)
  have he : Mesh.Chain.relabel (Equiv.refl _) ∘ b = b := rfl
  simpa only [cube_negative, neg_mul, one_mul, transpose_neg, transpose_one, mul_neg, mul_one,
    neg_neg, neg_mulVec, one_mulVec, he, parity_sign] using h

def shift (u : Site) : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 where
  toFun := moveSpin u
  invFun := moveSpin (-u)
  left_inv σ := by funext x; simp [moveSpin]
  right_inv σ := by funext x; simp [moveSpin]
  measurable_toFun := Measurable.of_eval fun x => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun x => measurable_pi_apply _

def reflect : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 where
  toFun σ := σ ∘ Neg.neg
  invFun σ := σ ∘ Neg.neg
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp
  measurable_toFun := Measurable.of_eval fun x => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun x => measurable_pi_apply _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem shift_preserving (hν : IsFreeBoundaryState betaChi ν) (u : Site) :
    MeasurePreserving (shift u) ν.toMeasure ν.toMeasure :=
  (Threshold.reflected hν).1.stationary u

theorem reflect_preserving (hν : IsFreeBoundaryState betaChi ν) :
    MeasurePreserving reflect ν.toMeasure ν.toMeasure := by
  have he : legacyPerm (Equiv.refl _) (fun _ => -1) = Neg.neg := by
    funext x i
    simp [legacyPerm]
  have hp := (Threshold.reflected hν).1.cubic (Equiv.refl _) (fun _ => -1) (fun _ => .inr rfl)
  rw [he] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
