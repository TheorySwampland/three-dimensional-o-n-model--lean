module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.ArrivalSum

/-! Iterate the one-cell identity on a finite list without repetition. Every step cuts the selected cell out of the remaining measurable set of positions. -/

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

local notation "firstHit" => arrival A h hs hb hw (a := a) hχ hu hg
local notation "pts" => fun i => point χ (p i)
local notation "row" => A.bare h hs hb hw

theorem row_congr {D E : Set (Flow.Family × Network.Volume.Space)}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (he : D = E) :
    row hD X = row hE X := by
  subst E
  rfl

include hS ha hgap hθ hV hy h₀ hu' hshort in
theorem sweep_points (hd : Disjoint Y (named l)) (hn : l.Nodup)
    (hD : MeasurableSet S) (hL : region r (named l) ⊆ S)
    (hf : Symmetric a (fixed f)) (k : ℕ) :
    Component.value (row (region_measurable hD) X) a k (fixed f) (install p w l) =
      (∑ j ∈ l.toFinset, firstHit w pts l f k j) +
      Component.value (row (region_measurable (hD.diff (Local.region_measurable r (named l)))) X)
        a k (fixed (collect a χ pts l f)) w := by
  induction l generalizing S f with
  | nil =>
    have he : S \ region r (named ([] : List ↥V)) = S := by
      simp [region,named_nil]
    rw [row_congr A h hs hb hw (region_measurable (hD.diff (Local.region_measurable r (named ([] : List ↥V)))))
      (region_measurable hD)
      (congrArg regionSet he)]
    rw [List.toFinset_nil,sum_empty,zero_add]
    rfl
  | cons i l ih =>
    have ht := point_symmetric hf (hθ.trans hχ.le) (Band.passive_le hu hg) (hV i.property) (p i)
    have hd' := hD.diff (Local.region_measurable r {i.val})
    have he := ih (tail_disjoint hd) (List.nodup_cons.mp hn).2 hd' (open_tail hL hn) ht
    rw [first_cell A h hs hb hw hS ha hχ hu hg hgap hθ hV hy h₀ hu' hshort p hd hn hD hL hf k,
      he,arrival_cons A h hs hb hw (a := a) hχ hu hg pts i l hn w f k,
      arrival_point,collect_cons,load_point,add_assoc,
      row_congr A h hs hb hw (region_measurable (hD.diff (Local.region_measurable r (named (i::l)))))
        (region_measurable (hd'.diff (Local.region_measurable r (named l))))
        (congrArg regionSet (removed_cell r i l S))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
