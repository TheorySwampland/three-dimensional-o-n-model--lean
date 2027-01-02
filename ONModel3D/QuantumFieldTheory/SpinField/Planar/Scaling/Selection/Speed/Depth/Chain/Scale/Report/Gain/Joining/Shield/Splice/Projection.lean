module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Payment

/-! Constant site tests recover the unlabelled insertion and retain its exact product prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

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

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Filter
open Acceleration.Start.Local (region)
open Network.Flow.Mark.Tree (nodes)
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {U : Finset Site}
  {P : Table.Map (Site × Fiber G u r X)} {Q : Table.Map (Site × Fiber G u r U)}
  {k δ : ℝ} {o' : Flow.Family} {D' : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (site)
open Network.Volume (Space)
open Transfer.Bulk (display)
open Transfer (amount)
variable {p : Flow.Family} {S : Set Space} {Y₀ : Site → Values}
variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)

variable {f : Table.Map (Fiber G u r U)}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem held_fixed (i : Site) (f : Table.Map (Fiber G u r U)) :
    held i (fixed f) = fixed f := by
  refine Table.ext fun ⟨x,y⟩ => ?_
  rw [held_apply,fixed_apply,fixed_apply]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem Stage.measured {s₀ r' : ℝ} {B C : Finset Site} {w z : Flow.Family}
    (H : Splice.Stage G u r X U w z p s₀ r' B C)
    (hf₀ : Fit G) (hc : 1 ≤ c)
    (hQ : Symmetric a (fixed f)) {g : Table.Map (Fiber G u r X)}
    (hP : HasPrice a c p (fixed g) (Component.net c a (fixed f))) :
    Splice.Test s₀ r' B C a p (fixed g) (fixed f) := by
  have hh := H.test (i := 0) hf₀ hc hQ (f := g) (fun y => by
    rw [← fixed_apply g 0 y]
    exact hP (0,y))
  rwa [held_fixed] at hh

theorem release (hD : MeasurableSet D) (a : Wide) (j : ℕ)
    (f : Table.Map (Fiber G u r X)) (w : Fiber G u r X) :
    Component.value (A.bare h hs hb hw hD X) a j (fixed f) w =
      Contribution.old A h hs hw 0 a j (fixed f) w +
      Component.value (Trace.volumeRow A h hs hb hw hD X) a j (fixed f) w := by
  rw [← Contribution.release]
  exact congrArg (Slot.price G a.val w.val * ·)
    (Address.E_forget A h hs hb hw 0 hD X a j w f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
