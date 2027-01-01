module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Scale

/-! Pull the actual scalar table back to a finite support with the same diagram and a changed price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ}
    {η a : Wide} {r u c : ℝ} {X : Finset Site}

open Real (exp)

def factor (η a : Wide) (w : Fiber G u r X) :=
  G.diagram.level η w.val / Slot.price G (max η.val a.val) w.val

theorem factor_measurable (η a : Wide) :
    Measurable (factor (G := G) (u := u) (r := r) (X := X) η a) :=
  (G.diagram.measurable_level.comp (measurable_const.prodMk measurable_subtypeVal)).div
    ((Slot.measurable_price G _).comp measurable_subtypeVal)

theorem factor_bound (hf : 1 ≤ G.protect) (hu : u ≤ 1)
    (η a : Wide) (w : Fiber G u r X) :
    |factor η a w| ≤ exp (η.val * overhead G r X) := by
  rw [factor,abs_of_pos (div_pos (G.diagram.level_pos ..) (Slot.price_pos ..)),
    div_le_iff₀ (Slot.price_pos ..)]
  change G.diagram.amp w.val * exp (η.val * expense G.ratio.val w.val.2) ≤
    _ * (G.diagram.amp w.val * exp (max η.val a.val * Slot.size G w.val))
  rw [mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (G.diagram.pos _).le
  refine (mul_le_mul_of_nonneg_left (expense_le hf hu w) η.nonneg).trans ?_
  rw [mul_add,add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_nonneg ..))

def change (hf : 1 ≤ G.protect) (hu : u ≤ 1) (r : ℝ) (X : Finset Site) (η a : Wide) :
    Table.Map Flow.Family →L[ℝ] Table.Map (Fiber G u r X) :=
  N.pull Subtype.val (factor η a) measurable_subtypeVal (factor_measurable η a)
    (Real.exp_pos _).le (factor_bound hf hu η a)

theorem change_value (hf : 1 ≤ G.protect) (hu : u ≤ 1)
    (ha : η.val ≤ a.val) (z : Table.Map Flow.Family) (w : Fiber G u r X) :
    Slot.price G a.val w.val * change hf hu r X η a z w =
      G.diagram.level η w.val * z w.val := by
  rw [change,N.pull_apply,factor,max_eq_right ha,← mul_assoc,
    mul_div_cancel₀ _ (Slot.price_pos ..).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
