module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Count
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum every attached geometry at a fixed order before using its time factor. The convergence rate does not depend on the full experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary

open Finset
open Joining.Precision.Partition (free free_disjoint)
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {X Y Z L A B C D U W : Finset Site} {m n : ℕ}

variable {a θ ρ z M K : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hl : ρ ≤ 1) (ht : θ ≤ ρ)

open Shield.Frontier.Letter (site_budget)
open Real (exp)
variable {d : ℕ}

theorem regions_price (d : ℕ) (Z W : Finset Site)
    (hz : 0 ≤ z) (hs : exp (2*z*(box d).card) ≤ 2) :
    (∑ U ∈ regions d Z W, z^U.card) ≤ exp (2*z*(box d).card*Z.card) :=
  site_budget hz hs (fun i _ => near_card d i)
    ((first_card d Z).trans_eq (Nat.mul_comm _ _))

include ha hθ hρ hl ht in
theorem summed (W Z : Finset Site) (d n : ℕ)
    (hs : exp (2*(2*(a*ρ))*(box d).card) ≤ 2) :
    (∑ U ∈ regions d Z W, ∑ A ∈ limited U n, a^U.card * θ^(U \ A).card) ≤
      (ρ⁻¹)^n * exp (2*(2*(a*ρ))*(box d).card*Z.card) := by
  refine (sum_le_sum fun U _ => pay_choices ha hθ hρ hl ht U n).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (regions_price d Z W (by positivity) hs) (by positivity)

theorem small_rate (d : ℕ) (a : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ exp (2*(2*(a*ρ))*(box d).card) ≤ 2 := by
  obtain ⟨x,hx,h₁,he⟩ := Translation.Attach.charge_radius (box d).card
  let M := max 1 (2*a)
  have hm : 1 ≤ M := le_max_left ..
  have hm' := zero_lt_one.trans_le hm
  refine ⟨x/M,div_pos hx hm',(div_le_one hm').mpr (h₁.trans hm),?_⟩
  have h₃ : 2*(a*(x/M)) ≤ x := by
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hm',mul_comm x M]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hx.le
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by norm_num)) (Nat.cast_nonneg _))).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
