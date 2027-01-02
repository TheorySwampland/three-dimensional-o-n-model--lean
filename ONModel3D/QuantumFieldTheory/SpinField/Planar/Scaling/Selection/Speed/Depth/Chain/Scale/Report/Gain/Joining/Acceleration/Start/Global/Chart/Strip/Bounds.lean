module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment

/-! Truncating a marked chain only enlarges its inner hole and reduces its outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000


theorem marked_last (B : Spacing) (h : 0 < t.marks) :
    t.last B.val = t.first * B.val^(t.marks-1) := by
  cases t with
  | inl x => exact (Nat.lt_irrefl 0 h).elim
  | inr x => rfl

theorem marked_hole (D : ℝ) (h : 0 < t.marks) : t.hole D = t.first / D := by
  cases t with
  | inl x => exact (Nat.lt_irrefl 0 h).elim
  | inr x => rfl

theorem fragment (hD : 0 ≤ D) (hB : 1 ≤ B.val) (ha : a < b) (hb : b ≤ t.marks) :
    Room.Fragment D B.val (part B t a b) t := by
  have ht := lt_of_lt_of_le (Nat.zero_lt_of_lt ha) hb
  have h₁ := le_mul_of_one_le_right t.first_pos.le (one_le_pow₀ (n := a) hB)
  refine ⟨center ..,(first B t a b).symm ▸ h₁,?_,?_,⟨a,first ..⟩,?_,fun _ => ht⟩
  · rw [last B t ha,marked_last B ht]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hB (Nat.sub_le_sub_right hb _)) t.first_pos.le
  · rw [hole,marked_hole _ ht]
    exact div_le_div_of_nonneg_right h₁ hD
  rw [marks B t ha]
  intro h
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
