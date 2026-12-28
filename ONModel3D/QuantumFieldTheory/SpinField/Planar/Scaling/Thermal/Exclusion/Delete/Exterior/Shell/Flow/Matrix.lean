module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Covector

/-! The two transported vectors form exactly the matrix of the
insertion kernel. The scalar change of clock is already included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {S : Finset (Point 2)}

def direction (S : Finset (Point 2)) (ρ t : ℝ) (x : Point 2) : Point 2 :=
  fun j => fderiv ℝ (coefficient S ρ t) x (axis j)

def carried (S : Finset (Point 2)) (ρ t : ℝ) (x : Point 2) : Point 2 :=
  fun j => Shell.normal S ρ t x (axis j)

theorem adjoint (Q : Stress.Tensor) (D : Point 2 →L[ℝ] ℝ) (j : Fin 3) :
    (Q.transpose *ᵥ (fun i => D (axis i))) j = D (Q *ᵥ axis j) := by
  rw [← Stress.ward_directional D (Q *ᵥ axis j),axis,mulVec_single_one]
  rfl

variable (h : Ready ρ t)
include h

theorem Ready.direction (hx : x ∈ region (Point 2)) (S : Finset (Point 2)) :
    carried S ρ t x =
      (weight ρ t x * (scale ρ t x)⁻¹) •
        ((frame ρ t x).transpose *ᵥ Flow.direction S ρ t (chart ρ t x)) := by
  funext i
  unfold Flow.direction
  rw [carried,h.normal hx,Pi.smul_apply,smul_eq_mul,
    adjoint,map_smul,smul_eq_mul,mul_assoc]

theorem Ready.rotated (hx : x ∈ region (Point 2)) (S : Finset (Point 2)) :
    frame ρ t x * vecMulVec (velocity ρ x) (carried S ρ t x) * (frame ρ t x).transpose =
      weight ρ t x • vecMulVec (velocity ρ (chart ρ t x))
        (Flow.direction S ρ t (chart ρ t x)) := by
  have he := mul_eq_one_comm.mp (frame_orthogonal (h.scale_pos hx))
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose,h.direction hx,mulVec_smul,
    mulVec_mulVec,he,one_mulVec,vecMulVec_smul,← push (h.scale_pos hx),
    smul_vecMulVec,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
