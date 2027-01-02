module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed

/-! Each contribution is tested in every incoming letter independently. Its own site uses the first-arrival test and each other site uses the remaining ordinary measure. -/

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

local notation "firstHit" => arrival A h hs hb hw (a := a) hχ hu hg

theorem arrival_tested (U : (∀ i : ↥V, Space G v r {i.val})) (i j : ↥V) (hj : j ∈ l) (hn : l.Nodup)
    (w : Fiber G u r X) (f : Obs) (k : ℕ) :
    Tested (fun z => firstHit w (Function.update U j z) l f k i) := by
  by_cases hij : i = j
  · subst j
    simp only [arrival,Function.update_self,collect_absent U a χ hn.not_mem_erase]
    exact ⟨_,fun _ => rfl⟩
  obtain ⟨μ,hμ⟩ := response_measure A h hs hb hw (a := a) hχ hu hg w (U i) k
  simp only [arrival,Function.update_of_ne hij,hμ]
  exact collect_tested U a χ j (hn.mem_erase_iff.mpr ⟨Ne.symm hij,hj⟩)
    (hn.erase i) μ f

theorem ordinary_tested (U : (∀ i : ↥V, Space G v r {i.val})) (i : ↥V) (hi : i ∈ l) (hn : l.Nodup)
    (a χ : Wide) (w : Fiber G u r X) (f : Obs) (k : ℕ) :
    Tested (fun z =>
      Component.value (A.bare h hs hb hw ((Cell.choose r V).measurable ∅ none) X)
        a k (fixed (collect a χ (Function.update U i z) l f)) w) := by
  let D₀ := A.bare h hs hb hw ((Cell.choose r V).measurable ∅ none) X
  let μ := N.reindex Prod.snd measurable_snd (D₀.run a k w)
  have ht := (collect_tested U a χ i hi hn μ f).mul (Slot.price G a.val w.val)
  unfold μ at ht
  simp only [N.eval_reindex] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
