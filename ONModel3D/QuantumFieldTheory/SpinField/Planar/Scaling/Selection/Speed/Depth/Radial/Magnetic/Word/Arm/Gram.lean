module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Template
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Use the adjugate and the formal reciprocal of the Gram determinant.
Invertibility is required only at degree zero, and the inverse entries
remain graded in the input direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Module Meet.Weight WordJet PowerSeries Finset
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {A : X → Matrix I I Direction}

/-- Inversion uses scalar power series throughout. -/
def inverse (B : Matrix I I Direction) := (B.det)⁻¹ • B.adjugate

theorem inverse_spec (B : Matrix I I Direction) (U : Matrix I I ℝ)
    (h : U * B.map (coeff 0) = 1) : B * inverse B = 1 := by
  have hh : (B.map (coeff 0)).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det h
    rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at he
    exact zero_ne_one he
  have hn : constantCoeff B.det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    simpa only [coeff_zero_eq_constantCoeff] using hh
  rw [inverse,mul_smul_comm,Matrix.mul_adjugate,smul_smul,
    PowerSeries.inv_mul_cancel _ hn,one_smul]

namespace Graded

theorem determinant (h : ∀ i j, Graded (fun x => A x i j)) :
    Graded (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  refine Graded.sum fun σ _ => ?_
  have hc : Graded (fun _ : X => ((Equiv.Perm.sign σ : ℤ) : Direction)) := by
    simpa only [map_intCast] using (constant (X := X) ((Equiv.Perm.sign σ : ℤ) : ℝ))
  exact hc.mul (Graded.prod fun i _ => h _ i)

theorem adjugate (h : ∀ i j, Graded (fun x => A x i j)) (i j : I) :
    Graded (fun x => (A x).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine determinant (A := fun x => (A x).updateRow j (Pi.single i 1)) fun u v => ?_
  by_cases hu : u = j
  · subst u
    by_cases hv : v = i
    · simp only [Matrix.updateRow_self,hv,Pi.single_eq_same]
      exact one
    simp only [Matrix.updateRow_self,Pi.single_eq_of_ne hv]
    exact zero
  simp only [Matrix.updateRow_ne hu]
  exact h u v

theorem inverse (h : ∀ i j, Graded (fun x => A x i j)) (i j : I) :
    Graded (fun x => Arm.inverse (A x) i j) := by
  simp only [Arm.inverse,Matrix.smul_apply,smul_eq_mul]
  exact (determinant h).inv.mul (adjugate h i j)

end Graded

/-- Every direction shares the same initial inverse. -/
theorem inverse_all (h : ∀ i j, Graded (fun x => A x i j)) (U : Matrix I I ℝ)
    (hU : U * (A 0).map (coeff 0) = 1) (x : X) :
    A x * inverse (A x) = 1 := by
  have he : (A x).map (coeff 0) = (A 0).map (coeff 0) := by
    ext i j
    simp only [Matrix.map_apply,coeff_zero_eq_constantCoeff_apply]
    exact (h i j).fixed x
  exact inverse_spec (A x) U (by rw [he]; exact hU)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
