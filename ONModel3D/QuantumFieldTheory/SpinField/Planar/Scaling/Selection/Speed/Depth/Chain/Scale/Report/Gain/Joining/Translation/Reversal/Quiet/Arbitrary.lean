module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Common

/-! Compare the complete insertion on two domains containing the recorded support. Neither inclusion needs an additional collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
variable {V : Finset Site} (hv : X ⊆ V) (hy : X ⊆ Y)

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem settled_together (hD : MeasurableSet D) :
    Together I Z hv hy (settled A h hs hb hw hD V) (settled A h hs hb hw hD Y) :=
  ((onLegs_retain A h hs hw hv hy).together.add
    (across_bulk hb hD A.stage.bulk
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
      (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one).together).add
    (correction_retain A hw hv hy).together

theorem program_restrict :
    Activation.Record.Scope (record (program A h hs hb hw R E hC hτ V))
      (shrink (program A h hs hb hw R E hC hτ Y) hy) tracked tracked (nest hv) X := by
  refine only_new_bulk _ _ (fun S => settled_together A h hs hb hw hv hy
    (R.measurable S none)) ?_
  intro S i z
  exact across_bulk hb (R.measurable S (some i)) (E z i).expansion hτ (E z i).law hw hC

theorem program_common {a : Wide} (ha : a₀.val < a.val) (ht : a.val < θ.val) :
    Activation.Record.Scope ((record (program A h hs hb hw R E hC hτ V)).tighten ha ht)
      ((shrink (program A h hs hb hw R E hC hτ Y) hy).tighten ha ht)
      tracked tracked (nest hv) X :=
  (program_restrict A h hs hb hw R E hC hτ hv hy).tighten ha ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
