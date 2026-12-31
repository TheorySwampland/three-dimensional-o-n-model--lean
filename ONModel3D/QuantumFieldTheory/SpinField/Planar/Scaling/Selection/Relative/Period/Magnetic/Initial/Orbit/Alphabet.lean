module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Line

/-! The signed internal average on the alphabet intertwines the
two-color projection used by the magnetic replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit

open Network Network.Flow Finset
open Slot (Mass point)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Signed Group3 bits)
open Mark.Orbit (push push_norm push_mul)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u : ℝ}
    (ρ : Group3 →* Equiv.Perm A)
local notation "G" => Signed (Fin 2)
local notation "Y" => (A → Mass F u)

def action (g : G) : Y →L[ℝ] Y :=
  ContinuousLinearMap.pi fun a => (push g⁻¹).comp (ContinuousLinearMap.proj (ρ (1,g) a))

omit [Fintype A] in
theorem action_apply (g : G) (x : Y) (a : A) :
    action ρ g x a = push g⁻¹ (x (ρ (1,g) a)) := rfl

omit [Fintype A] in
theorem action_mul (g h : G) (x : Y) :
    action ρ g (action ρ h x) = action ρ (h*g) x := by
  funext a
  rw [action_apply,action_apply,action_apply,push_mul,mul_inv_rev]
  have he : (1,h*g) = ((1,h) : Group3) * (1,g) := by simp
  rw [he,map_mul]
  rfl

theorem action_norm (g : G) : ‖action (F := F) (u := u) ρ g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun a =>
    ((push g⁻¹).le_of_opNorm_le_of_le (push_norm g⁻¹) (norm_le_pi_norm x (ρ (1,g) a))).trans_eq
      (one_mul _)

def project : Y →L[ℝ] Y := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, action (F := F) (u := u) ρ g

omit [Fintype A] in
theorem project_apply (x : Y) :
    project ρ x = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, action ρ g x := by
  rw [project,_root_.smul_apply,_root_.sum_apply]

theorem project_norm : ‖project (F := F) (u := u) ρ‖ ≤ 1 := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [project,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => action_norm ρ i)) (inv_pos.mpr hp).le) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']

omit [Fintype A] in
theorem fixed (g : G) (x : Y) : action ρ g (project ρ x) = project ρ x := by
  rw [project_apply,map_smul,map_sum]
  refine congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_)
  exact action_mul ρ g h x

theorem mean {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) :
    (Fintype.card G : ℝ)⁻¹ • (∑ _ : G, x) = x := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

omit [Fintype A] in
theorem idempotent (x : Y) : project ρ (project ρ x) = project ρ x := by
  rw [project_apply]
  simp_rw [fixed]
  exact mean _

theorem colors_action (g : G) (x : A × Tag.Bits → Mass F u) :
    Report.colors Tag.mark (action (bits ρ) g x) =
      Mark.Orbit.action g (Report.colors Tag.mark x) := by
  funext i
  rw [Report.colors_apply,Mark.Orbit.action_apply,Report.colors_apply,map_sum,smul_sum,
    ← ((bits ρ) (1,g)).symm.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  have he : Tag.mark i (((bits ρ) (1,g)).symm b) = g.sign i * Tag.mark (g.perm i) b :=
    Recovery.Letter.Restart.Symmetry.mark (ρ (1,g)) g i b
  rw [action_apply,Equiv.apply_symm_apply,he,map_smul,smul_smul]

theorem colors_project (x : A × Tag.Bits → Mass F u) :
    Report.colors Tag.mark (project (bits ρ) x) = Mark.Orbit.project (Report.colors Tag.mark x) := by
  rw [project_apply,map_smul,map_sum,Mark.Orbit.project_apply]
  simp_rw [colors_action]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit
end
