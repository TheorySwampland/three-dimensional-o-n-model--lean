module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Delete
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price of a deleted collar depends only on its cardinality. In particular no unexamined part of the observation volume appears after normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open scoped Classical

variable {V R D A : Finset Site} {C ρ Z : ℝ} {f : Finset Site → ℝ}

def Paid (f : Finset Site → ℝ) (V R : Finset Site) (Z C ρ : ℝ) : Prop :=
  ∀ X ⊆ V \ R, |difference f (V \ X) X / Z| ≤ C * ρ^X.card

theorem Paid.erase (h : Paid f V R Z C ρ) (ha : A ⊆ V \ R) (hd : D ⊆ V \ R)
    (he : Disjoint A D) :
    |difference f (V \ (A ∪ D)) A / Z| ≤ C * ρ^A.card * (1+ρ)^D.card := by
  rw [delete f (hd.trans sdiff_subset) he,sum_div]
  have hp : (1+ρ)^D.card = ∑ Y ∈ D.powerset, ρ^Y.card := by
    simpa only [prod_const] using prod_one_add (s := D) (f := fun _ => ρ)
  rw [hp,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun Y hY => ?_)
  rw [mul_div_assoc,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hy := mem_powerset.mp hY
  exact (h _ (union_subset ha (hy.trans hd))).trans_eq (by
    rw [card_union_of_disjoint (he.mono_right hy),pow_add,mul_assoc])

theorem Paid.bound (h : Paid f V R Z C ρ) (ha : A ⊆ V \ R) (hd : D ⊆ V \ R)
    (he : Disjoint A D) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    |difference f (V \ (A ∪ D)) A / Z| ≤ C * ρ^A.card * 2^D.card := by
  refine (h.erase ha hd he).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (by positivity) ((add_le_add_right hρ' 1).trans_eq one_add_one_eq_two) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
