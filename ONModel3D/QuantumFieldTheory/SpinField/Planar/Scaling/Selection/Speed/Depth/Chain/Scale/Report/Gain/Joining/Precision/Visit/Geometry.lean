module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
import Mathlib.Tactic.Linarith

/-! Composing two physical layouts retains both the boundary
of each parent and the strict separation of all contained items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)

def position (i : Fin n) (j : Fin k) :=
  L.center i + (L.scale i).val • H.center j

def size (i : Fin n) (j : Fin k) := L.scale i * H.scale j

theorem displacement (i : Fin n) (j : Fin k) :
    ‖position L H i j - L.center i‖ + (size L H i j).val*q ≤ (L.scale i).val*u := by
  change ‖L.center i + _ - L.center i‖ + (L.scale i).val*(H.scale j).val*q ≤ _
  rw [add_sub_cancel_left,norm_smul_of_nonneg (L.scale i).property.le,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (H.inside j) (L.scale i).property.le

theorem contained (i : Fin n) (j : Fin k) :
    ‖position L H i j‖ + (size L H i j).val*q ≤ v := by
  have ht := norm_sub_norm_le (position L H i j) (L.center i)
  linarith only [ht,displacement L H i j,L.inside i]

theorem separated {i a : Fin n} {j b : Fin k} (hne : (i,j) ≠ (a,b)) :
    (size L H i j).val*q + (size L H a b).val*q ≤ ‖position L H i j - position L H a b‖ := by
  by_cases hi : i = a
  · subst a
    have hj : j ≠ b := fun he => hne (by rw [he])
    change (L.scale i).val*(H.scale j).val*q +
      (L.scale i).val*(H.scale b).val*q ≤ ‖L.center i + _ - (L.center i + _)‖
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul_of_nonneg (L.scale i).property.le,
      mul_assoc,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (H.apart j b hj) (L.scale i).property.le
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (L.center i) (position L H i j) (L.center a)
  rw [norm_sub_rev (L.center i) (position L H i j)] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (position L H i j) (position L H a b) (L.center a)
  linarith only [h₁,h₂,L.apart i a hi,displacement L H i j,displacement L H a b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
