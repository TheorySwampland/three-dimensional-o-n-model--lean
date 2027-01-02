module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Tuple

/-! Lift an actual test of an active graph to the frozen letters. The price of the test may be below the common price of the letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Carrier)
open Acceleration.Start (damp damp_bound measurable_damp price_damp)
open Acceleration.Start.Local (clip measurable_clip)
open Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
  (extra measurable_extra extra_bound)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u r : ℝ} {X : Finset Site} {β χ : Wide}
    (V : Finset Site) (v : ℝ) (hβ : β.val ≤ χ.val) (w : Fiber G u r X)

set_option maxHeartbeats 800000

def frozenLift : Table.Map (Fiber G u r X) →L[ℝ] Table.Map (Frozen G v r V) :=
  (N.pull (fun y => clip G u r X (join w.val y)) (extra χ w.val)
    ((measurable_clip ..).comp (join_measurable.comp (measurable_const.prodMk measurable_id)))
    (measurable_extra χ w.val) (mul_nonneg (Slot.price_pos ..).le (Real.exp_pos _).le)
    (extra_bound χ w.val)).comp
      (N.pull id (fun z : Fiber G u r X => damp G (χ.val-β.val) z.val)
        measurable_id ((measurable_damp ..).comp measurable_subtypeVal) zero_le_one
        (fun _ => damp_bound _ (sub_nonneg.mpr hβ) _))

variable {V v}

theorem frozenLift_apply (T : Table.Map (Fiber G u r X))
    (y : Frozen G v r V) (hy : Carrier G u r X (join w.val y)) :
    frozenPrice χ y * frozenLift V v hβ w T y =
      Slot.price G β.val (join w.val y) * T ⟨join w.val y,hy⟩ := by
  rw [frozenLift,ContinuousLinearMap.comp_apply,N.pull_apply,N.pull_apply,clip,
    dite_eq_left hy,extra,← mul_assoc,mul_div_cancel₀ _ (frozenPrice_pos χ y).ne']
  change Slot.price G χ.val (join w.val y) *
    (damp G (χ.val-β.val) (join w.val y) * T ⟨_,hy⟩) = _
  rw [← mul_assoc,price_damp,sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
