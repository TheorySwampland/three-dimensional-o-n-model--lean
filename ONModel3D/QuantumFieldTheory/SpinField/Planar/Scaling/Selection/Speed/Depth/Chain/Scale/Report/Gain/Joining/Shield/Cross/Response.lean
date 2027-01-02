module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.ResponseTest

/-! Attaching an untouched letter at another site commutes with the entire first-hit response, including the boundary part of the old bulk integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross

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
variable {i₁ : Site}

include h hs hb hw hS ha hχ hu hg hgap

set_option maxHeartbeats 2000000 in
theorem exchange (hθ : a.val ≤ θ.val)
    (hi : i ∈ U) (hj : i₁ ∈ U) (hij : i ≠ i₁)
    (hy : i₁ ∉ Y) (hY : Y ⊆ U)
    (w : Fiber G u r U) (hw' : Carrier G u r Y w.val)
    (y₁ : Fiber G v₀ r {i₁}) (w' : Fiber G u r U) (he : w'.val = Flow.join w.val y₁.val)
    (f : Table.Map (Fiber G u r U)) (hf : Symmetric a (Splice.fixed f))
    (k : ℕ) (z : Fiber G v₀ r {i}) :
    Band.responseTest A h hs hb hw hχ hu hg a i w' (Splice.fixed f) k z =
      Band.responseTest A h hs hb hw hχ hu hg a i w
        (Splice.fixed (Band.probe a χ (Splice.fixed f) y₁)) k z := by
  have hv := Band.passive_le hu hg
  have hp : FreePair G.protect G.ratio.val w.val y₁.val :=
    (Cell.partition hb.spacing hu hg hy hY hj).free ⟨w.val,hw'⟩ y₁
  have ht : FreePair G.protect G.ratio.val z.val y₁.val :=
    (Cell.partition hb.spacing hu hg (show i₁ ∉ ({i} : Finset Site) from
      by simpa only [mem_singleton] using hij.symm) (singleton_subset_iff.mpr hi) hj).free
      ⟨z.val,z.property.enlarge hv (Subset.refl _)⟩ y₁
  have hd := hθ.trans hχ.le
  have hb₁ := boundary_test hc hs.fit hd hv hi hj y₁ hf z ht
  have hs₁ := probe_symmetric hc hs.fit hd hv hi z hf
  have hm := Splice.boundary_measurable r i (Cell.measurable_core r u v₀ i)
  have hz : ∀ y ∈ Splice.boundary r i (Cell.core r u v₀ i), y ∉ Cell.core r u v₀ i₁ :=
    fun _ hy h₁ => hij (hy.1.symm.trans (Cell.site_eq hb.spacing hu hg h₁))
  have H := Splice.outer A h hs hb hw hS ha hg hgap hy hY hj hw'
    (v' := Band.enlarge G r i₁ hv y₁) y₁.property (z' := w') he hs₁ hb₁ hm hz k
  apply mul_left_cancel₀ (Slot.price_pos G χ.val z.val).ne'
  rw [Band.responseTest_at,Band.responseTest_at]
  refine congrArg₂ (· + ·) ?_ H
  rw [he,front_exchange hc hs.fit hd hv hi hj y₁ hf hθ w.property hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end
