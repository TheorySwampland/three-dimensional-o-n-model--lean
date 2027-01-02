module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Carrier

/-! A common bound for the ratio of the joined graph price to the product of all passive prices, without any degree-dependent choice of aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y W : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
open Precision.Seed (Bare)
open Acceleration.Start (Channel damp damp_loss measurable_damp factor factor_one price_damp)
open Slot (price price_pos)
variable {η θ : Wide} {B : ℝ} (D : Bare F u r X η θ B)
    (ha : η.val ≤ a.val) (ha' : a.val ≤ θ.val) (hχ : a.val < χ.val)
set_option maxHeartbeats 900000
open Translation.Reversal.Monomial (Frozen frozen frozenPrice frozenPrice_pos
  join join_carrier join_nodes join_measurable)
open Scaling.Selection.Letter.Period.Magnetic.Placement (price_stack)
variable (w : Fiber F u r X) (f : Table.Map (Fiber F u r X))
    (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hd : Disjoint Y V) (hX : Y ∪ V ⊆ X) (hw : Carrier F u r Y w.val)

def extra (χ : Wide) (w : Flow.Family) (y : Frozen F v r V) :=
  Slot.price F χ.val (Translation.Reversal.Monomial.join w y) / frozenPrice χ y

theorem measurable_extra (χ : Wide) (w : Flow.Family) :
    Measurable (extra (F := F) (v := v) (r := r) (V := V) χ w) := by
  unfold extra frozenPrice
  refine Measurable.div ?_ (Finset.measurable_fun_prod _ fun i _ =>
    (Slot.measurable_price F χ.val).comp (measurable_subtypeVal.comp (measurable_pi_apply i)))
  exact (Slot.measurable_price F χ.val).comp
    (join_measurable.comp (measurable_const.prodMk measurable_id))

theorem extra_bound (χ : Wide) (w : Flow.Family) (y : Frozen F v r V) :
    |extra χ w y| ≤ Slot.price F χ.val w * Real.exp χ.val := by
  rw [extra,abs_of_pos (div_pos (Slot.price_pos ..) (frozenPrice_pos ..)),
    div_le_iff₀ (frozenPrice_pos ..),mul_assoc]
  exact (Slot.price_join F χ.nonneg w _).trans
    (mul_le_mul_of_nonneg_left (price_stack F χ.nonneg _) (Slot.price_pos ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
