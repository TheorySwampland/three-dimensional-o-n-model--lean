module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Matched

/-! Every region disjoint from the core acts on the old graph alone. This applies to the boundary layer and to arbitrary restrictions outside the arriving site. -/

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
variable {x₀ : Site} {v₀ : ℝ} {v' : Fiber G u r {x₀}} {w' z' : Fiber G u r U}
    (hg : u+v₀ < r) (hgap : G.protect * b ≤ Cell.margin r u v₀)
    (hi : x₀ ∉ Y) (hY : Y ⊆ U) (hi' : x₀ ∈ U)
    (hw' : Carrier G u r Y w'.val) (hp : Carrier G v₀ r {x₀} v'.val)
    (hz' : z'.val = Flow.join w'.val v'.val)
    (hQ : Symmetric a Q)

include h hs hb hw hS ha hg hgap hi hY hi' hw' hp hz' hQ

theorem outer {P : Table.Map (Site × Fiber G u r U)}
    (hP : HasPrice a c v'.val P (Component.net c a Q))
    (hD : MeasurableSet S) (hD' : ∀ y ∈ S, y ∉ Cell.core r u v₀ x₀) (j : ℕ) :
    Component.value (Trace.volumeRow A h hs hb hw (region_measurable hD) U) a j Q z' =
      Component.value (Trace.volumeRow A h hs hb hw (region_measurable hD) U) a j P w' := by
  have H := Cell.partition hb.spacing (Cell.room hs.fit hb).le hg hi hY hi'
  refine matched A h hs hb hw hS ha hD (fun _ _ => Iff.rfl) w' z'
    (by rw [hz',Transfer.amount_join]) hP (net_pay hc a Q) ?_ j
  intro R hR q D L y hy hx
  rw [hz']
  exact (Cell.outer_distance hp hg hgap (hD' y hy)).read h hs hb hw'
    (Region.remote H hp) H.left H.fst (hp.enlarge H.right H.snd)
    (Cell.together H hw' hp) (Network.Flow.Mark.Tree.nodes_join ..) hx hR (hQ.net hs.fit c _) q D L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
