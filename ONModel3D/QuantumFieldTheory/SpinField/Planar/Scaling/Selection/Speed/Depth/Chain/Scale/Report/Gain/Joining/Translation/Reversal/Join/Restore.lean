module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Tuple

/-! Recover the full insertion graph at the trial price on every actual frozen tuple, including the empty tuple and derivative order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open Acceleration.Start.Local (clip)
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

theorem response_value (j : ℕ) :
    Slot.price F χ.val w.val * (responseChannel D ha ha' hχ j).testTable
      (N.pre Prod.snd measurable_snd f) w =
      Slot.price F a.val w.val * N.eval _ (D.run a j w) (N.pre Prod.snd measurable_snd f) := by
  change Slot.price F χ.val w.val *
    N.eval _ (damp F (χ.val-a.val) w.val • D.run a j w) _ = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,← mul_assoc,price_damp,sub_sub_cancel]

theorem joint_value (j : ℕ) (y : Frozen F v r V)
    (hy : Carrier F u r X (Translation.Reversal.Monomial.join w.val y)) :
    frozenPrice χ y * jointResponse D ha ha' w f V v χ hχ j y =
      Slot.price F a.val (Translation.Reversal.Monomial.join w.val y) *
        N.eval _ (D.run a j ⟨join w.val y,hy⟩) (N.pre Prod.snd measurable_snd f) := by
  rw [jointResponse,tuple_weight,clip,dite_eq_left hy]
  exact response_value D ha ha' hχ ⟨_,hy⟩ f j

theorem joint_zero (y : Frozen F v r V) (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hd : Disjoint Y V) (hX : Y ∪ V ⊆ X) (hw : Carrier F u r Y w.val) :
    frozenPrice χ y * jointResponse D ha ha' w f V v χ hχ 0 y =
      Slot.price F a.val (Translation.Reversal.Monomial.join w.val y) *
        N.eval _ (D.run a 0 ⟨join w.val y,join_carrier hr hu hg hd hX hw y⟩)
          (N.pre Prod.snd measurable_snd f) :=
  joint_value D ha ha' hχ w f 0 y (join_carrier hr hu hg hd hX hw y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
