module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Region

/-! Pair the true sample against the actual unmarked finite record. Only the derivative on nonempty diagrams remains to be checked when a chart boundary is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Network.Volume (Space)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ}
    {E : Set (Flow.Family × Space)}

open Acceleration.Start.Transfer.RealArc (Stage column matrix sampled)
open Acceleration.Start.Transfer

variable {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

open Acceleration.Start.Transfer.RealArc (Rates)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)

open Route
open scoped NNReal

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (R : Decision I) {C₁ : ℝ} {τ : ℝ≥0} (J : Z → I → Input G T u r b η C₁ τ 0)
    (hC : 1 ≤ C₁) (hτ : 0 < τ)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1) (X : Finset Site)

local notation "D₀" => Trace.body A h hs hb hw R J hC hτ X
local notation "T₀" => unmarked hf hu r X I Z η g y
local notation "K₀" => Acceleration.Start.Transfer.amount c

variable [IsEmpty I]

theorem bare_answers (ha : η.val ≤ a.val) (w : Label.State I Z G u r X) :
    Answers (fun j => (D₀).record.run a j w) (T₀ a) (Slot.price G a.val w.2.val)
      (K₀ w.2.val) 0
      (fun s => Seam.Full.response e S v b (R.cell w.1.seen none) s a w.2 (fun _ => V₀ s)) := by
  have he : w.1.seenᶜ = ∅ := eq_empty_of_forall_notMem fun i => isEmptyElim i
  filter_upwards [A.forward h hs hb hw (R.measurable w.1.seen none),
    unmarked_value e hf hu r X I Z] with z hz hs'
  let P : Table.Map (Site × Fiber G u r X) :=
    N.pre Prod.snd measurable_snd (Patch.slice w.1 (T₀ a (0+z)))
  have hp (y : Site × Fiber G u r X) :
      Slot.price G a.val y.2.val * P y = K₀ y.2.val * V₀ (0+z) y.2.val := by
    have he₀ : P y = T₀ a (0+z) (w.1,y.2) :=
      (N.pre_apply Prod.snd measurable_snd (Patch.slice w.1 (T₀ a (0+z))) y).trans
        (N.pre_apply (Prod.mk w.1) (measurable_const.prodMk measurable_id) (T₀ a (0+z)) y.2)
    have h₀ := hs' a ha (w.1,y.2)
    rw [← zero_add z] at h₀
    exact (congrArg (Slot.price G a.val y.2.val * ·) he₀).trans h₀
  have hh := hz ha w.2 P (fun _ => V₀ (0+z)) hp
  unfold RootPair at hh
  refine hh.congr_fun fun j => ?_
  rw [Route.Body.record,Patch.total_eval,he,sum_empty,add_zero]
  rfl

omit [IsEmpty I] in
theorem vacant_deriv (w : Fiber G u r X) (hv : w.val.1 = 0)
    (s : ℝ) (E : Set (Flow.Family × Space)) (a : Wide) :
    HasDerivAt (fun z => V₀ z w.val)
      (Seam.Full.response e S v b E s a w (fun _ => V₀ s)) s := by
  have he : w = Acceleration.Support.unit G u r X :=
    Subtype.ext (Network.Flow.Joint.Density.vacant_eq hv)
  have hr (s : ℝ) : V₀ s (Acceleration.Support.unit G u r X).val = 1 := by
    rw [Acceleration.Start.Contact.raw,Flow.value,
      ite_eq_left (show (Acceleration.Support.unit G u r X).val.1 = 0 from rfl)]
  rw [he,response_vacant]
  simpa only [hr] using (hasDerivAt_const s (1:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
