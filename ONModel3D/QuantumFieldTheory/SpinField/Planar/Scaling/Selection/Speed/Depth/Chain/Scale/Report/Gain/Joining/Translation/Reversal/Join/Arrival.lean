module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Available

/-! Separate the first cell of an ordered tuple. The later letters are frozen into the test of that first insertion before forming any average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow Network.Flow.Room Filter MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Rates)
open Acceleration.Start
open Acceleration.Start.Local (site region)
open Acceleration.Support (Space Fiber Carrier point)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Mark.Tree (nodes)
open scoped NNReal Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η a θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e s hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)
    {X V Y : Finset Site} {ℓ : Filter ℝ} [ℓ.NeBot]
    (hS : Intrinsic.Sample e T 0 ℓ) (ha : η.val ≤ a.val)
    (hχ : θ.val < χ.val) (hu : r/2 ≤ u) (hg : u+v < r)
    (hgap : G.protect*b ≤ Cell.margin r u v)
    (hθ : a.val ≤ θ.val) (hV : V ⊆ X) (hy : Y ⊆ X)
    {w : Fiber G u r X} (h₀ : Carrier G u r Y w.val)
    {i j : ↥V} {l : List ↥V} {f : Table.Map (Fiber G u r X)}

local notation "Obs" => Table.Map (Fiber G u r X)
local notation "hit" => Band.responseTest A h hs hb hw hχ hu hg a
set_option maxHeartbeats 1400000

variable (hu' : u ≤ 2*r/3) (hshort : ∀ z : Fiber G u r X, Short G r z.val)
    (p : ∀ i : ↥V, Fiber G v r {i.val}) {S : Set Network.Volume.Space}

include hS ha hgap hθ hV hy h₀ hu' hshort in
theorem first_cell (hd : Disjoint Y (named (i::l))) (hn : (i::l).Nodup)
    (hD : MeasurableSet S) (hL : region r (named (i::l)) ⊆ S)
    (hf : Symmetric a (fixed f)) (k : ℕ) :
    Component.value (A.bare h hs hb hw (region_measurable hD) X) a k
      (fixed f) (install p w (i::l)) =
    Slot.price G χ.val (p i).val *
      hit i.val w (fixed (collect a χ (fun j => point χ (p j)) l f)) k (p i) +
    Component.value (A.bare h hs hb hw
      (region_measurable (hD.diff (Local.region_measurable r {i.val}))) X) a k
        (fixed (testPoint a χ (p i) f)) (install p w l) := by
  have ht := tail_disjoint hd
  obtain ⟨hni,hnt⟩ := List.nodup_cons.mp hn
  have he := response A h hs hb hw hS ha hχ hu hg hgap hθ hu'
    (absent hd hn) (union_site hV hy l) (hV i.property)
    (install p w l) (install_carrier p hb.spacing hu hg hV ht hy h₀ hnt)
    (hshort _) (p i) (install p w (i::l))
    (install_cons p hb.spacing hu hg hV hy h₀ hd hn) hD (open_head hL) (fixed f) hf k
  rw [held_fixed,response_installed A h hs hb hw hS ha hχ hu hg hgap hθ hV hy h₀
    p ht hnt hni hf k] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
