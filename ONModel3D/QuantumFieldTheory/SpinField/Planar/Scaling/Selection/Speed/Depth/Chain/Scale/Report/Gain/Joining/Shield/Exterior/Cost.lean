module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Reserve
import Mathlib.Tactic.Positivity

/-! A single derivative spends one increment of width. The count can be chosen from the charged region, independent of all untracked positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)
open Acceleration.Start (damp_loss factor factor_one damp_bound cost_nonneg)
variable {δ : ℝ} {n i : ℕ} {a b : Band η θ}

theorem cost_at (hD : D.Natural) {f g : Table.Map W}
    (ha : ∀ w, damp F (b.val.val-a.val.val) (D.graph w) * f w = g w)
    (hd : 0 < δ) (hn : 0 < n) (hx : X.card ≤ n)
    (hw : δ/n ≤ b.val.val-a.val.val) (w : W) :
    ‖N.eval W (D.run b i w) g‖ ≤ n * factor B δ ^ (i+1) * ‖f‖ := by
  have hh : a.val.val ≤ b.val.val :=
    sub_nonneg.mp ((div_nonneg hd.le (Nat.cast_nonneg n)).trans hw)
  have hp : 0 ≤ damp F (b.val.val-a.val.val) (D.graph w) := (Real.exp_pos _).le
  rw [hD a b a.property.1 hh b.property.2 i w f g ha,norm_mul,Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (N.norm_pair _ _) hp).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hq : damp F (b.val.val-a.val.val) (D.graph w) ≤ damp F (δ/n) (D.graph w) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw) (cost_nonneg ..))
  exact (mul_le_mul hq (D.cost _ a.property.1.le a.property.2 i w)
    (norm_nonneg _) (hp.trans hq)).trans (damp_loss D.one hd hn hx _ _ i)

theorem step_cost (hD : D.Natural) (x : space D)
    (hd : 0 < δ) (hn : 0 < n) (hx : X.card ≤ n)
    (hw : δ/n ≤ b.val.val-a.val.val) (i : ℕ) :
    ‖valueAt D b (step D hD i x)‖ ≤ n * factor B δ ^ (i+1) * ‖valueAt D a x‖ := by
  have hp : 0 ≤ factor B δ := zero_le_one.trans (factor_one D.one hd)
  refine (Table.norm_le (by positivity)).mpr fun w => ?_
  rw [step_at]
  exact cost_at D hD (x.property a b (sub_nonneg.mp
    ((div_nonneg hd.le (Nat.cast_nonneg n)).trans hw))) hd hn hx hw w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
