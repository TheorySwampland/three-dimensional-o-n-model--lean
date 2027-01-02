module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Placement

/-! Use a single, bounded test of the unassigned tuple for the entire weighted old graph and for its derivative. -/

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

def tupleTest (V : Finset Site) (v : ℝ) (χ : Wide) (w : Fiber F u r X)
    (g : Table.Map (Fiber F u r X)) : Table.Map (Frozen F v r V) :=
  N.pull (fun y => clip F u r X (Translation.Reversal.Monomial.join w.val y)) (extra χ w.val)
    ((Acceleration.Start.Local.measurable_clip ..).comp
      (join_measurable.comp (measurable_const.prodMk measurable_id)))
    (measurable_extra χ w.val) (mul_nonneg (Slot.price_pos ..).le (Real.exp_pos _).le)
    (extra_bound χ w.val) g

theorem tuple_weight (y : Frozen F v r V) :
    frozenPrice χ y * tupleTest V v χ w f y =
      Slot.price F χ.val (Translation.Reversal.Monomial.join w.val y) * f (clip F u r X (Translation.Reversal.Monomial.join w.val y)) := by
  rw [tupleTest,N.pull_apply,extra,← mul_assoc,mul_div_cancel₀ _
    (frozenPrice_pos χ y).ne']

def jointResponse (V : Finset Site) (v : ℝ) (χ : Wide)
    (hχ : a.val < χ.val) (j : ℕ) :=
  tupleTest V v χ w ((responseChannel D ha ha' hχ j).testTable
    (N.pre Prod.snd measurable_snd f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
