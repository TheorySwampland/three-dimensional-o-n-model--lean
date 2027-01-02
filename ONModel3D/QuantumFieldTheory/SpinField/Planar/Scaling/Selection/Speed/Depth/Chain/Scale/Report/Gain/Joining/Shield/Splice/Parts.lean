module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Split

/-! The pointwise split into a fresh core, its boundary annulus and the previously permitted region also splits the measured operation. -/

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

def boundary (r : ℝ) (i : Site) (S : Set Space) := {y | site r y = i ∧ y ∉ S}

theorem boundary_eq (r : ℝ) (i : Site) (S : Set Space) :
    boundary r i S = region r {i} \ S := by
  ext y
  change site r y = i ∧ y ∉ S ↔ site r y ∈ ({i} : Finset Site) ∧ y ∉ S
  rw [mem_singleton]

theorem boundary_measurable (r : ℝ) (i : Site) (hm : MeasurableSet S) :
    MeasurableSet (boundary r i S) := by
  rw [boundary_eq]
  exact (Local.region_measurable ..).diff hm

variable {i : Site} {R : Set Space}

include h hs hb hw ha

theorem parts (hR : MeasurableSet R) (hS : MeasurableSet S)
    (hi : region r {i} ⊆ R) (hi' : S ⊆ region r {i})
    (w : Fiber G u r U) (Q : Table.Map (Site × Fiber G u r U)) (j : ℕ) :
    Component.value (Trace.volumeRow A h hs hb hw (region_measurable hR) U) a j Q w =
      Component.value (Trace.volumeRow A h hs hb hw (region_measurable hS) U) a j Q w +
      Component.value (Trace.volumeRow A h hs hb hw
        (region_measurable (boundary_measurable r i hS)) U) a j Q w +
      Component.value (Trace.volumeRow A h hs hb hw
        (region_measurable (hR.diff (Local.region_measurable r {i}))) U) a j Q w := by
  have hi₀ := Local.region_measurable r {i}
  rw [volume_split A h hs hb hw ha hR hi₀ (hR.diff hi₀)
    (by exact (Set.union_sdiff_cancel hi).symm) (Set.disjoint_sdiff_right) w Q j]
  rw [volume_split A h hs hb hw ha hi₀ hS (boundary_measurable r i hS)
    (by rw [boundary_eq]; exact (Set.union_sdiff_cancel hi').symm)
    (by rw [boundary_eq]; exact Set.disjoint_sdiff_right) w Q j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
