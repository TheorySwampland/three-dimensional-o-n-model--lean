module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translation difference summed over a finite box leaves only
sites next to its boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset
open Critical (mem_box_norm)
open scoped Classical

theorem shift_sum (U : Finset Site) (e : Site) (g : Site → ℝ) {B : ℝ}
    (h₁ : ∀ u ∈ U, u-e ∉ U → |g u| ≤ B) (h₂ : ∀ u, u ∉ U → u-e ∈ U → |g u| ≤ B) (hB : 0 ≤ B) :
    |∑ u ∈ U, (g (u+e)-g u)| ≤ 2*U.card*B := by
  let V := U.map (addRightEmbedding e)
  have hV (u : Site) : u ∈ V ↔ u-e ∈ U := by
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      change v+e-e ∈ U
      rwa [add_sub_cancel_right]
    · intro hu
      exact mem_map.mpr ⟨u-e,hu,sub_add_cancel _ _⟩
  have hs : ∑ u ∈ U, (g (u+e)-g u) = ∑ u ∈ V \ U, g u-∑ u ∈ U \ V, g u := by
    rw [sum_sdiff_sub_sum_sdiff,sum_sub_distrib,sum_map]
    rfl
  have ha : |∑ u ∈ V \ U, g u| ≤ U.card*B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun u hu => ?_).trans ?_)
    · obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
      exact h₂ u hu₂ ((hV u).mp hu₁)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hB
      exact (card_le_card sdiff_subset).trans_eq (card_map _)
  have hb : |∑ u ∈ U \ V, g u| ≤ U.card*B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun u hu => ?_).trans ?_)
    · obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
      exact h₁ u hu₁ fun h => hu₂ ((hV u).mpr h)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hB
  rw [hs]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- Both boundary layers of a unit shift are at almost full distance. -/
theorem shift_boundary {n : ℕ} {u e : Site} (he : ‖e‖ ≤ 1)
    (h : (u ∈ box n ∧ u-e ∉ box n) ∨ (u ∉ box n ∧ u-e ∈ box n)) :
    (n:ℝ) < ‖u‖+1 ∧ ‖u‖ ≤ (n:ℝ)+1 := by
  have h₁ : ‖u-e‖ ≤ ‖u‖+1 := (norm_sub_le _ _).trans (add_le_add le_rfl he)
  have h₂ : ‖u‖ ≤ ‖u-e‖+1 := by
    have := norm_add_le (u-e) e
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add le_rfl he)
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · have h₃ := lt_of_not_ge fun x => h' (mem_box_norm.mpr x)
    have h₄ := mem_box_norm.mp h
    exact ⟨h₃.trans_le h₁,h₄.trans (le_add_of_nonneg_right zero_le_one)⟩
  · have h₃ := lt_of_not_ge fun x => h (mem_box_norm.mpr x)
    have h₄ := mem_box_norm.mp h'
    exact ⟨h₃.trans (lt_add_one _),h₂.trans (add_le_add h₄ le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
