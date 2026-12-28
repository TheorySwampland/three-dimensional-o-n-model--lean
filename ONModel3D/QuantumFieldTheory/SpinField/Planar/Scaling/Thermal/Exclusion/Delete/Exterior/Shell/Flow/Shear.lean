module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Trace

/-! Differentiate the actual smooth field on physical space. The
Killing part drops out against a symmetric traceless reading. Only
the derivative of the corrected coefficient remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff
open Stress (Tensor)
open Stress.Fixed (contraction contraction_trace_adjustment)
open Stress.WardFlux.Single (Killing)

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {S : Finset (Point 2)} {Q : Tensor}

theorem velocity_smooth (ρ : ℝ) : ContDiff ℝ ∞ (velocity ρ) :=
  (special_smooth 2).const_smul ρ⁻¹

theorem killing (ρ : ℝ) : Killing (velocity ρ) :=
  (Killing.special 2).smul (special_smooth 2) ρ⁻¹

variable (h : Ready ρ t)
include h

theorem Ready.entry (S : Finset (Point 2)) (x : Point 2) (i j : Fin 3) :
    jac (field S ρ t) x i j = velocity ρ x i * Flow.direction S ρ t x j +
      coefficient S ρ t x * jac (velocity ρ) x i j := by
  have hd := (h.coefficient_smooth S).differentiable (by simp) x
  have hv := (contDiff_pi.mp (velocity_smooth ρ) i).differentiable (by simp) x
  change fderiv ℝ (fun z => coefficient S ρ t z * velocity ρ z i) x (axis j) = _
  rw [fderiv_fun_mul hd hv,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    add_comm]
  rfl

theorem Ready.strain_pair (hs : Q.IsSymm) (ht : Q.trace = 0)
    (S : Finset (Point 2)) (x : Point 2) :
    contraction Q (shear (field S ρ t) x) =
      contraction Q (vecMulVec (velocity ρ x) (Flow.direction S ρ t x)) := by
  rw [shear_pair hs ht]
  have he (a b : Fin 3) :
      Q a b * (coefficient S ρ t x * jac (velocity ρ) x a b) =
      coefficient S ρ t x * (Q a b * jac (velocity ρ) x a b) := mul_left_comm ..
  simp only [h.entry,mul_add,he,Finset.sum_add_distrib,← Finset.mul_sum,
    killing_zero hs ht (killing ρ),mul_zero,add_zero,contraction,vecMulVec_apply]

theorem Ready.strain_zero (hs : Q.IsSymm) (ht : Q.trace = 0) (S : Finset (Point 2))
    (hx : x ∉ region (Point 2)) :
    contraction Q (shear (field S ρ t) (total (t*ρ⁻¹) x)) = 0 := by
  rw [h.strain_pair hs ht]
  simp [Flow.direction,h.flat hx,contraction,vecMulVec_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
