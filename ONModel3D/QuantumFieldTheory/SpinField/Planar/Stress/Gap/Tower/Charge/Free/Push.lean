module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Flow

/-! # Position and weight velocities of a single transformed magnetic leg -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open WardFlux (specialField jac jac_special jac_id specialFrame)
open WardFlux.Single (Killing)
open Tier.Ward.Velocity (D K center)

local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

theorem turn_basis (i : Fin 3) :
    turn p₀ (basis i) = if i = 2 then p₀ else -basis i := by
  rw [Tier.turn_formula (basis_unit _),basis_inner]
  by_cases hi : i = 2
  · subst i
    simp
  simp [hi,Ne.symm hi]

theorem point_quadratic (x : Space) (i : Fin 3) :
    point (quadratic x (basis i)) = specialField (point x) i := by
  have he := congrFun (Velocity.special_basis i) (point x)
  change -point (quadratic (point.symm (point x)) (basis i)) = -specialField (point x) i at he
  rw [ContinuousLinearEquiv.symm_apply_apply,neg_inj] at he
  exact he

theorem push_basis (x : Space) (i : Fin 3) :
    point (quadratic (x-p₀) (turn p₀ (basis i))) = translation i (point x) := by
  rw [turn_basis,translation]
  split
  · rw [point_quadratic,map_sub,point_axis,Pi.neg_apply,center_apply,Velocity.field,neg_neg]
  have he (v b : Space) : quadratic v (-b) = -quadratic v b := by
    simp only [quadratic,inner_neg_right,mul_neg,neg_smul,smul_neg]
    abel
  rw [he,map_neg,point_quadratic,map_sub,point_axis,center_apply]
  rfl

theorem jac_K (i : Fin 3) (x : Point 2) (k : Fin 3) :
    jac (K i).field x k k = -(2 * x i) := by
  simp only [Velocity.field,jac,Pi.neg_apply,fderiv_fun_neg,neg_apply]
  change -jac (fun w => specialField w i) x k k = _
  simp only [jac_special,specialFrame,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,ite_true]
  ring

theorem jac_center (V : Point 2 → Point 2) (x : Point 2) (k : Fin 3) :
    jac (center p₀ V) x k k = jac V (x-e₂) k k := by
  simp only [jac,center_apply]
  rw [fderiv_comp_sub (f := fun w => V w k)]

theorem inner_basis (x : Space) (i : Fin 3) : ⟪x,basis i⟫_ℝ = (point x) i := by
  rw [real_inner_comm,Tier.basis,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem rate_basis (x : Space) (i k : Fin 3) :
    2 * ⟪x-p₀,turn p₀ (basis i)⟫_ℝ = jac (translation i) (point x) k k := by
  rw [turn_basis,translation]
  split
  · have hd : ContDiff ℝ ∞ (center p₀ (K 2).field) := (K 2).shifted_smooth e₂
    rw [inner_basis,map_sub,point_axis,← neg_one_smul ℝ,Killing.jac_smul hd,jac_center,jac_K]
    ring
  rw [inner_neg_right,inner_basis,map_sub,point_axis,jac_center,jac_K,mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
