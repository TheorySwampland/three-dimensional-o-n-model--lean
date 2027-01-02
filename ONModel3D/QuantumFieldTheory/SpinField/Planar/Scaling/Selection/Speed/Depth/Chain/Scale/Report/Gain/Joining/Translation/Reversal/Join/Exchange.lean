module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Response

/-! Pass every other untouched letter through a genuine first arrival. This keeps the same graph test for the entire response, including the edge integral. -/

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

include hS ha hgap hθ hV hy h₀ in
theorem response_installed
    (p : ∀ i : ↥V, Fiber G v r {i.val})
    (hd : Disjoint Y (named l)) (hn : l.Nodup) (hi : i ∉ l)
    (hf : Symmetric a (fixed f)) (k : ℕ) :
    hit i.val (install p w l) (fixed f) k (p i) =
      hit i.val w (fixed (collect a χ (fun j => point χ (p j)) l f)) k (p i) := by
  induction l generalizing f with
  | nil => rfl
  | cons j t ih =>
    have hij : i.val ≠ j.val := fun he => hi (List.mem_cons.mpr (.inl (Subtype.ext he)))
    have ht := tail_disjoint hd
    have hn' := (List.nodup_cons.mp hn).2
    have he := Cross.exchange A h hs hb hw hS ha hχ hu hg hgap hθ
      (hV i.property) (hV j.property) hij (absent hd hn) (union_site hV hy t)
      (install p w t) (install_carrier p hb.spacing hu hg hV ht hy h₀ hn') (p j)
      (install p w (j::t)) (install_cons p hb.spacing hu hg hV hy h₀ hd hn) f hf k (p i)
    rw [collect_cons,load_point]
    exact he.trans (ih ht hn' (fun h' => hi (List.mem_cons_of_mem _ h'))
      (point_symmetric hf (hθ.trans hχ.le) (Band.passive_le hu hg) (hV j.property) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
