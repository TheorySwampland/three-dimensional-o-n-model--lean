module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Matched

/-! The entire core channel transfers to the new letter. The output is an actual measured coefficient on its original single-site support. -/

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

theorem inner
    {P : Table.Map (Site × Fiber G u r {x₀})}
    (hP : HasPrice a c w'.val P (Component.net c a Q)) (j : ℕ) :
    Component.value (Trace.volumeRow A h hs hb hw
      (region_measurable (Cell.measurable_core r u v₀ x₀)) U) a j Q z' =
    Component.value (Trace.volumeRow A h hs hb hw
      (region_measurable (Cell.measurable_core r u v₀ x₀)) {x₀}) a j P v' := by
  have hu := (Cell.room hs.fit hb).le
  refine matched A h hs hb hw hS ha (Cell.measurable_core r u v₀ x₀)
    (fun y hy => ⟨fun _ => Cell.subset_region hb.spacing hu hg (mem_singleton_self x₀) hy,
      fun _ => Cell.subset_region hb.spacing hu hg hi' hy⟩) v' z'
    (by rw [hz',Transfer.amount_join,mul_comm]) hP (net_pay hc a Q) ?_ j
  intro R hR q D L y hy _
  rw [hz']
  exact Cell.core_display h hs hb hg hgap hi hY hi' hw' hp hR (hQ.net hs.fit c _) q D L hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
