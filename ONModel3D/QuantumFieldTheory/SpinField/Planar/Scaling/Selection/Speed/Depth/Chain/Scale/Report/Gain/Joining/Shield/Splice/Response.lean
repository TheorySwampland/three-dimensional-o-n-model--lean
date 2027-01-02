module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Adjusted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.ResponseTest

/-! First arrival at an unvisited cell is the exact difference of the joint physical insertion and the old restricted insertion. The explicit derivative of the letter is counted outside this term. -/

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
    (A : Seam.Full e s hK hc v u r M m₁ 0)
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
variable (hS : Intrinsic.Sample e T 0 ℓ) (ha : a₀.val ≤ a.val)
variable {v₀ : ℝ} {i : Site} {χ : Wide}
    (hχ : θ.val < χ.val) (hu : r/2 ≤ u) (hg : u+v₀ < r)
    (hgap : G.protect*b ≤ Cell.margin r u v₀)

include h hs hb hw hS ha hχ hu hg hgap

set_option maxHeartbeats 1800000 in
theorem response (hθ : a.val ≤ θ.val) (hu' : u ≤ 2*r/3)
    (hi : i ∉ Y) (hY : Y ⊆ U) (hi' : i ∈ U)
    (w : Fiber G u r U) (hw' : Carrier G u r Y w.val)
    (hshort : Splice.Short G r w.val)
    (z : Fiber G v₀ r {i}) (wz : Fiber G u r U) (hwz : wz.val = Flow.join w.val z.val)
    (hD : MeasurableSet S) (hs₀ : region r {i} ⊆ S)
    (f : Table.Map (Site × Fiber G u r U)) (hf : Symmetric a f)
    (k : ℕ) :
    Slot.price G χ.val z.val * Band.responseTest A h hs hb hw hχ hu hg a i w f k z +
      Component.value (A.bare h hs hb hw
        (region_measurable (hD.diff (Local.region_measurable r {i}))) U)
        a k (fixed (Band.probe a χ f z)) w =
      Component.value (A.bare h hs hb hw (region_measurable hD) U) a k (held i f) wz := by
  have h₁ : Symmetric a (fixed (single i f)) := by
    rw [single_held]
    exact symmetric_held hf i
  let p := Band.enlarge G r i (Band.passive_le hu hg) z
  have h₂ : Carrier G v₀ r {i} p.val := z.property
  have h₃ : wz.val = Flow.join w.val p.val := hwz
  have he := transfer A h hs hb hw hS ha hg hgap hi hY hi' hw' h₂ h₃ hu' hshort hD hs₀
    h₁ (front_test hc hi' w) (probe_test hc hi' (hθ.trans hχ.le) (Band.passive_le hu hg) z) k
  have hn := A.natural h hs hb hw (Band.innerRegion_measurable r u v₀ i) {i}
  have hp := exact_front (Q := f) hc hi' _ hn ha hθ w p k
  rw [Band.responseTest_at,← single_held,he]
  refine congrArg₂ (· + ·) ?_ rfl
  exact congrArg₂ (· + ·) hp rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
