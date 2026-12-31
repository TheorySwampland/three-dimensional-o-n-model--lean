module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Unused
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product

/-! Attach a joint parent-letter kernel to the actual graph
assembly in a registered component. Summing its output gives the
same graph assembly as the unlabelled update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Network Network.Flow
open Acceleration.Support (Space Fiber point)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u v r s : ℝ} {n : ℕ}
    {P : Fin n → Finset Site} {Y : Finset Site}
    (L : Acceleration.Support.Layout F u v r s P Y) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (d : ∀ i, Activity A (Space F u r (P i)) (P i))
    (K : (∀ i, ↥(P i) → A) → Law (↥Y → A))

def transmit (L : Acceleration.Support.Layout F u v r s P Y) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (d : ∀ i, Activity A (Space F u r (P i)) (P i))
    (K : (∀ i, ↥(P i) → A) → Law (↥Y → A)) : Activity A (Space F v s Y) Y :=
  combine (L.product η hA hu) d K

theorem transmit_sum :
    ∑ y, transmit L η hA hu d K y = L.product η hA hu (fun i => ∑ x, d i x) :=
  combine_sum _ d K

theorem transmit_cost :
    Activity.size (transmit L η hA hu d K) ≤ L.cost η.val * ∏ i, Activity.size (d i) :=
  (combine_cost _ d K).trans (mul_le_mul_of_nonneg_right (L.norm_product_le η hA hu)
    (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem transmit_point (z : ∀ i, Fiber F u r (P i))
    (hd : ∀ i, ∑ x, d i x = point η (z i)) :
    ∑ y, transmit L η hA hu d K y = point η (L.assemble z) := by
  rw [transmit_sum,funext hd]
  exact L.product_point η hA hu z

theorem transmit_unused (i : Fin n) (hk : ∀ x y, (∀ j, j ≠ i → x j = y j) → K x = K y)
    (hz : ∑ x, d i x = 0) : transmit L η hA hu d K = 0 :=
  unused _ d K i hk hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
