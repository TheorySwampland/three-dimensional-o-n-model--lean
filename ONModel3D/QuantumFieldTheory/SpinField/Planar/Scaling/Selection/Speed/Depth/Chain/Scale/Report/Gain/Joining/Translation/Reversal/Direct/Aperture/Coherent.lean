module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Paired

/-! Taylor uniqueness identifies the two real insertion kernels with their full address. The budget constants at the two apertures may differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Filter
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
    (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Calibration.Parent.Seed.Shell (shell atSite)
open Slot (price price_pos)
open Residue (Expands)
variable {a : Wide}
variable {u₁ : ℝ} {M₁ : Rates} {m₂ : ℝ}
    (A₁ : Seam.Full e s hK hc v u₁ r M₁ m₂ 0)
    (hs₁ : Acceleration.Start.Contact.Setup G T u₁)
    (hb₁ : Bulk.Size G u₁ r b) (hu : u₁ ≤ u)

theorem settled_run (hD : MeasurableSet D) (ha : a₀.val ≤ a.val)
    (j : ℕ) (w : Fiber G u₁ r X) :
    (settled A h hs hb hw hD X).run a j (wide hu w) =
      N.reindex (insert hu) (measurable_insert hu) ((settled A₁ h hs₁ hb₁ hw hD X).run a j w) := by
  refine N.ext fun f => ?_
  rw [N.eval_reindex]
  let V := values G a c f
  have hd := paired A h hs hb hw hD ha (wide hu w) f V (values_read f hc)
  have hl := paired A₁ h hs₁ hb₁ hw hD ha w
    (N.pre (insert hu) (measurable_insert hu) f) V (fun p => by
      rw [N.pre_apply]
      exact values_read f hc (insert hu p))
  have he := congrFun (hd.unique hl (Filter.EventuallyEq.of_eq (physical_wide hu w V))) j
  exact mul_left_cancel₀ (Slot.price_pos G a.val w.val).ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
