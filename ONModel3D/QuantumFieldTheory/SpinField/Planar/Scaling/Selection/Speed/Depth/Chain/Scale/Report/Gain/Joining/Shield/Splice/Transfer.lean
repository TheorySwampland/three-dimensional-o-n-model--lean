module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Parts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At every order the measured joint insertion is the sum of three actual contributions. These are the confined fresh-letter operation, the remaining part of its cell and the earlier region. -/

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

include h hs hb hw hS ha hg hgap hi hY hi' hw' hp hz'

set_option maxHeartbeats 1800000 in
theorem transfer (hu' : u ≤ 2*r/3) (hshort : Splice.Short G r w'.val)
    (hD : MeasurableSet S) (hi₀ : region r {x₀} ⊆ S)
    {f : Table.Map (Fiber G u r U)} {g₁ : Table.Map (Fiber G u r {x₀})}
    {g₂ : Table.Map (Fiber G u r U)}
    (hQ₀ : Symmetric a (fixed f))
    (h₁ : HasPrice a c w'.val (fixed g₁) (Component.net c a (fixed f)))
    (h₂ : HasPrice a c v'.val (fixed g₂) (Component.net c a (fixed f))) (j : ℕ) :
    Component.value (A.bare h hs hb hw (region_measurable hD) U) a j (fixed f) z' =
      Component.value (A.bare h hs hb hw
        (region_measurable (Cell.measurable_core r u v₀ x₀)) {x₀}) a j (fixed g₁) v' +
      Component.value (Trace.volumeRow A h hs hb hw
        (region_measurable (boundary_measurable r x₀ (Cell.measurable_core r u v₀ x₀))) U)
        a j (fixed g₂) w' +
      Component.value (A.bare h hs hb hw
        (region_measurable (hD.diff (Local.region_measurable r {x₀}))) U) a j (fixed g₂) w' := by
  have hu := (Cell.room hs.fit hb).le
  have H := narrow_stage hb.spacing hu hu' hg hi hY hi' hw' hshort hp
  have H' := active_stage hb.spacing hu hg hi hY hi' hw' hp
  rw [← hz'] at H H'
  have hm := Cell.measurable_core r u v₀ x₀
  have hi₁ := Cell.subset_region hb.spacing hu hg (mem_singleton_self x₀)
  have he : ∀ y ∈ S \ region r {x₀}, y ∉ Cell.core r u v₀ x₀ :=
    fun _ hy hh => hy.2 (hi₁ hh)
  rw [release,release,release,
    old_add A h hs hw hS ha v' w' z' H (H.measured hs.fit hc hQ₀ h₁) H'
      (H'.measured hs.fit hc hQ₀ h₂),
    parts A h hs hb hw ha hD hm hi₀ hi₁,
    inner A h hs hb hw hS ha hg hgap hi hY hi' hw' hp hz' hQ₀ h₁,
    outer A h hs hb hw hS ha hg hgap hi hY hi' hw' hp hz' hQ₀ h₂
      (boundary_measurable r x₀ hm) (fun _ h => h.2),
    outer A h hs hb hw hS ha hg hgap hi hY hi' hw' hp hz' hQ₀ h₂
      (hD.diff (Local.region_measurable r {x₀})) he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
