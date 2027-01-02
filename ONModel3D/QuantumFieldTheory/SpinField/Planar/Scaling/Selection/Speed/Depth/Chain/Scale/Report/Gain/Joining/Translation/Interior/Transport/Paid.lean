module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.AtPoint

/-! At a point input, every still pending letter may be installed before the all-region row. Removing those cells leaves precisely the ordinary row for the current label. -/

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

local notation "firstHit" => arrival A h hs hb hw (a := a) hχ hu hg
local notation "row" => A.bare h hs hb hw

variable {β : Wide} {S : Finset ↥V}
local notation "pendingRow" => row (Decision.measurable (Cell.choose r V) S none) X
local notation "work" => pending S

include hS ha hgap hθ hV hy h₀ hu' hshort in
theorem paid_sweep (hd : Disjoint Y (named work)) (hf : Symmetric a (fixed f))
    (k : ℕ) (P : Obs) (hβ : β.val ≤ χ.val)
    (hP : ∀ z : Fiber G u r X, Slot.price G β.val z.val * P z =
      Component.value (row MeasurableSet.univ X) a k (fixed f) z)
    (p : ∀ i : ↥V, Fiber G v r {i.val}) :
    let U := fun i => point χ (p i)
    Slot.price G β.val w.val * collect β χ U work P w =
      Component.value pendingRow a k (fixed (collect a χ U work f)) w +
      ∑ i ∈ (work).toFinset, firstHit w U work f k i := by
  intro U
  have hn := pending_unique S
  have hs₀ := sweep_points A h hs hb hw hS ha hχ hu hg hgap hθ hV hy h₀ hu' hshort
    p hd hn MeasurableSet.univ (Set.subset_univ _) hf k
  have h₁ : regionSet (Set.univ : Set Network.Volume.Space) = Set.univ := rfl
  rw [row_congr A h hs hb hw (region_measurable MeasurableSet.univ) MeasurableSet.univ h₁,
    row_congr A h hs hb hw (region_measurable
      (MeasurableSet.univ.diff (Local.region_measurable r (named work))))
      (Decision.measurable (Cell.choose r V) S none) (pending_region r S)] at hs₀
  exact (paid_install p hb.spacing hu hg hV hd hy h₀ hβ hn P).trans
    ((hP _).trans (hs₀.trans (add_comm ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
