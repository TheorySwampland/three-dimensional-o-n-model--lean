module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Layer

/-! Turn a pointwise reading into a terminal continuous multilinear
map on the actual supported measure spaces. It has norm at most one,
including for an empty family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Flow
open Acceleration.Support (Fiber Space)
open Shield.Frontier.Letter (Register)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {n : ℕ} {P : Fin n → Finset Site} {η : Wide}

def totalPrice (F : Frame κ) (u r : ℝ) (P : Fin n → Finset Site) (η : Wide)
    (y : ∀ i, Fiber F u r (P i)) := ∏ i, Slot.price F η.val (y i).val

theorem totalPrice_pos (y : ∀ i, Fiber F u r (P i)) :
    0 < totalPrice F u r P η y := Finset.prod_pos fun _ _ => Slot.price_pos _ _ _

theorem measurable_totalPrice : Measurable (totalPrice F u r P η) :=
  Finset.measurable_fun_prod _ fun i _ => (Slot.measurable_price _ _).comp
    (measurable_subtypeVal.comp (measurable_pi_apply i))

def operator (R : Read (totalPrice F u r P η)) :
    ContinuousMultilinearMap ℝ (fun i => Space F u r (P i)) ℝ :=
  joint (w := fun i (w : Fiber F u r (P i)) => Slot.price F η.val w.val)
    (fun i => Acceleration.Support.unit F u r (P i)) R

theorem operator_norm (R : Read (totalPrice F u r P η)) : ‖operator R‖ ≤ 1 :=
  joint_norm (w := fun i (w : Fiber F u r (P i)) => Slot.price F η.val w.val) _ R

theorem operator_point (R : Read (totalPrice F u r P η)) (y : ∀ i, Fiber F u r (P i)) :
    operator R (fun i => Acceleration.Support.point η (y i)) = R.value y :=
  joint_point (w := fun i (w : Fiber F u r (P i)) => Slot.price F η.val w.val) _ R y

theorem operator_layer {X : Type} {T : Register X} {m L : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (R : Read (totalPrice F u r P η)) (z : ∀ i, Space F u r (P i))
    (hb : ∏ i, ‖z i‖ ≤ B) : Layer B L m v m T (operator R z) (operator R z) := by
  refine Layer.done ?_
  rw [← Real.norm_eq_abs]
  exact ((operator R).le_opNorm z).trans ((mul_le_of_le_one_left
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (operator_norm R)).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
