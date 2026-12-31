module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Mass

/-! Averaging both coordinates over signed color permutations is a projection of norm at most one on weighted measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (Mass)

variable {κ : Type} {F : Frame κ} {u : ℝ}
local notation "G" => Signed (Fin 2)
local notation "Y" => Fin 2 → Mass F u

def action (g : G) : Y →L[ℝ] Y :=
  ContinuousLinearMap.pi fun i =>
    g.sign i • ((push (F := F) (u := u) g⁻¹).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Mass F u) (g.perm i)))

theorem action_apply (g : G) (x : Y) (i : Fin 2) :
    action g x i = g.sign i • push g⁻¹ (x (g.perm i)) := rfl

theorem action_mul (g h : G) (x : Y) : action g (action h x) = action (h*g) x := by
  funext i
  rw [action_apply,action_apply,action_apply,map_smul,smul_smul,push_mul,sign_mul,mul_inv_rev]
  rfl

theorem action_norm (g : G) : ‖action (F := F) (u := u) g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  rw [action_apply,norm_smul,Real.norm_eq_abs,abs_sign,one_mul]
  exact ((push g⁻¹).le_of_opNorm_le_of_le (push_norm g⁻¹) (norm_le_pi_norm x _)).trans_eq
    (one_mul _)

def project : Y →L[ℝ] Y :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, action (F := F) (u := u) g

theorem project_apply (x : Y) : project x = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, action g x := by
  rw [project,_root_.smul_apply,_root_.sum_apply]

theorem project_norm : ‖project (F := F) (u := u)‖ ≤ 1 := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [project,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => action_norm i)) (inv_pos.mpr hp).le) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']

theorem fixed (g : G) (x : Y) : action g (project x) = project x := by
  rw [project_apply,map_smul,map_sum]
  refine congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_)
  exact action_mul g h x

theorem idempotent (x : Y) : project (project x) = project x := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [project_apply]
  simp only [fixed,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
