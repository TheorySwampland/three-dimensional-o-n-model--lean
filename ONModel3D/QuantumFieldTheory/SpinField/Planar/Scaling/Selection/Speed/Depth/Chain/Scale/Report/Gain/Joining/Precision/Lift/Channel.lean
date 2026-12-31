module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Transmit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Series
import Mathlib.Tactic.Positivity

/-! Use the actual corrected channel on each parent in a component.
A change costs the number of parent sites times the common row
error. It does not cost the number of their joint words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Network Network.Flow Reference
open Acceleration.Support (Space)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Terminal (rule)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u v r s : ℝ} {n m M : ℕ}
    {P : Fin n → Finset Site} {Y : Finset Site}
    (L : Acceleration.Support.Layout F u v r s P Y) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (d : ∀ i, Activity A (Space F u r (P i)) (P i))
    (W : (∀ i, ↥(P i) → A) → ↥Y → Word A m)
    {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {D : ℝ} (z : Calibration.Series β hc M D)

def emit (W : (∀ i, ↥(P i) → A) → ↥Y → Word A m) (q : Word A m → Law A)
    (x : ∀ i, ↥(P i) → A) := Law.array fun y => q (W x y)

theorem emit_error (hD : 0 ≤ D) (j : ℕ) :
    Activity.size (transmit L η hA hu d (emit W (rule (z.interior j) 0)) -
      transmit L η hA hu d (emit W (rule hc 0))) ≤
        (Y.card * (D*(((width m:ℝ)^M)⁻¹)^j)) * (L.cost η.val * ∏ i, Activity.size (d i)) := by
  have hr : 0 ≤ (Y.card:ℝ) * (D*(((width m:ℝ)^M)⁻¹)^j) := by positivity
  have he (x) : ∑ y, |(emit W (rule (z.interior j) 0) x).mass y -
      (emit W (rule hc 0) x).mass y| ≤ Y.card * (D*(((width m:ℝ)^M)⁻¹)^j) := by
    rw [← Fintype.card_coe]
    exact Joining.Projection.array_diff (fun a => z.rows j (W x a))
  exact (combine_change (L.product η hA hu) d _ _ hr he).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L.norm_product_le η hA hu)
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
