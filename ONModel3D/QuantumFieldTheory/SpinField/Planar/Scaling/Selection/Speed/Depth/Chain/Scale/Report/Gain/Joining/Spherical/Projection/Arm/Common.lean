module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
import Mathlib.Tactic.Positivity

/-! Use the same ambient measure space before and after the arm.
On a valid atom the uncompensated transfer keeps the original
graph and adds exactly the requested outer spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F} {τ : ℝ} {u : I → Space} {q : J → Space} {x : I} {y : J}

variable (c : Conditions M τ) (h : Step M (u x) (q y) s r a n)

def applyTo : N Graph →L[ℝ] M.support q r {y} :=
  (advance c h).comp (M.restrict u s {x})

theorem apply_bound : ‖applyTo c h‖ ≤ budget M τ n :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (M.restrict_bound _ _ _)).trans (bound c h))

theorem apply_raw (z : M.Label u s {x}) :
    applyTo c h (M.raw s z.val) = τ^(n+1) • M.atom (target h z) := by
  rw [applyTo,ContinuousLinearMap.comp_apply,M.restrict_raw u s {x} z,advance_atom]

def direct : N Graph →L[ℝ] N Graph :=
  (τ⁻¹)^(n+1) • (M.forget q r {y}).comp (applyTo c h)

include c in
theorem budget_le : budget M τ n ≤ budget M τ 0 := by
  unfold budget
  rw [pow_zero,mul_one]
  have hp := c.pos
  have hh := M.cost_pos
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by norm_num)))

theorem direct_bound :
    ‖direct c h‖ ≤ budget M τ 0 * (τ⁻¹)^(n+1) := by
  have hp := c.pos
  refine (norm_smul_le ((τ⁻¹)^(n+1)) ((M.forget q r {y}).comp (applyTo c h))).trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (τ⁻¹)^(n+1)),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (M.forget_bound _ _ _)).trans
      ((apply_bound c h).trans (budget_le c)))

theorem direct_raw (z : M.Label u s {x}) :
    direct c h (M.raw s z.val) = M.raw r (grow (u x) h.view a n z.val) := by
  rw [direct,_root_.smul_apply,ContinuousLinearMap.comp_apply,apply_raw c h z,
    map_smul,smul_smul,← mul_pow,inv_mul_cancel₀ c.pos.ne',one_pow,one_smul,
    Model.forget_atom]
  rfl

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
