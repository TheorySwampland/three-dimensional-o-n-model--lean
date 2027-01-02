module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay each old active letter by its small norm and each new position by one order. Summing the possible splits costs a factor two per site. -/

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

include ha hθ hρ hl ht in
theorem pay_split (h : A ∈ limited U n) :
    a^U.card * θ^(U \ A).card ≤ (ρ⁻¹)^n * (a*ρ)^U.card := by
  obtain ⟨hA,hN⟩ := mem_limited.mp h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ ht _) (pow_nonneg ha _)).trans ?_
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos hρ n),mul_assoc,← pow_add,mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hl ?_) (pow_nonneg ha _)
  exact (card_sdiff_add_card_eq_card hA).symm.trans_le (Nat.add_le_add_left hN _)

include ha hθ hρ hl ht in
theorem pay_choices (U : Finset Site) (n : ℕ) :
    (∑ A ∈ limited U n, a^U.card * θ^(U \ A).card) ≤
      (ρ⁻¹)^n * (2*(a*ρ))^U.card := by
  refine (sum_le_sum fun _ h => pay_split ha hθ hρ hl ht h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (limited U n).card ≤ 2^U.card :=
    (card_le_card (filter_subset _ _)).trans_eq (card_powerset _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
    (by positivity : 0 ≤ (ρ⁻¹)^n * (a*ρ)^U.card)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow (2:ℝ)]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
