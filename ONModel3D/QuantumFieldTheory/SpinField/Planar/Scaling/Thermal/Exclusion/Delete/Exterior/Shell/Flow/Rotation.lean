module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Kernel

/-! At a finite parameter the special conformal map has an explicit
orthogonal frame. Compute its action and the squared radius of the
image using the two original reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff
open Critical.Interaction hiding radius

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

theorem unit (j : Fin 3) : axis (d := 2) j ⬝ᵥ axis j = 1 := by
  rw [← radius_sq,Chart.radius_axis,one_pow]

theorem evaluate (x : Point 2) (j : Fin 3) : x ⬝ᵥ axis j = x j := by simp [axis]

theorem evaluate' (x : Point 2) (j : Fin 3) : axis j ⬝ᵥ x = x j :=
  (dotProduct_comm _ _).trans (evaluate x j)

theorem rotation (h : 0 < Chart.den j s x) :
    (Chart.rotor j s x).transpose * Chart.rotor j s x = 1 := by
  have hn : Chart.normal j s x ≠ 0 := by
    intro he
    rw [← Chart.normal_sq,he] at h
    simp [radius] at h
  rw [Chart.rotor,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (Stress.reflection (Chart.normal j s x)).transpose,reflection_orthogonal hn,
    Matrix.one_mul,reflection_orthogonal (Chart.axis_ne _)]

theorem rotate (j : Fin 3) (s : ℝ) (x w : Point 2) :
    (Chart.rotor j s x) *ᵥ w =
      w - (2*w j) • axis j -
        (2 / Chart.den j s x * (s*(x ⬝ᵥ w) - w j)) • Chart.normal j s x := by
  rw [Chart.rotor,← mulVec_mulVec,Chart.axis_reflection,reflection_apply,Chart.normal_sq]
  have he : Chart.normal j s x ⬝ᵥ (w - (2*w j) • axis j) = s*(x ⬝ᵥ w) - w j := by
    simp only [Chart.normal,add_dotProduct,sub_dotProduct,smul_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,evaluate,evaluate',show axis (d := 2) j j = 1 by simp [axis]]
    ring
  rw [he]

theorem radius_move (h : 0 < Chart.den j s x) :
    radius (Chart.move j s x)^2 = radius x^2 / Chart.den j s x := by
  rw [Chart.move,radius_sq,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,unit,evaluate,evaluate',
    ← radius_sq]
  field_simp
  unfold Chart.den
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
