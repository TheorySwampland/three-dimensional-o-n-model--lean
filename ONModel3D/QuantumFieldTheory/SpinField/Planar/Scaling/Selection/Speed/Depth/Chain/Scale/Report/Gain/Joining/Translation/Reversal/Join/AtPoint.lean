module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Point

/-! Move from the ordered proof to the canonical frozen tensor. The measured insertion is independent of the order only after testing with restored symmetric values. -/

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

open Translation.Reversal.Monomial (frozen frozen_value frozenOrder join join_carrier)

include hS ha in
theorem row_symmetric (hf : Symmetric a (fixed f))
    (w z : Fiber G u r X) (he : nodes w.val = nodes z.val) (k : ℕ) :
    Component.value (row MeasurableSet.univ X) a k (fixed f) w =
      Component.value (row MeasurableSet.univ X) a k (fixed f) z := by
  have ht := Contribution.symmetric A h hs hb hw hS ha (δ := 0) hf w z he k
  simp only [Component.value,fixed,Address.E_forget] at ht
  exact ht


include hS ha hgap hθ hV hy h₀ hu' hshort in
theorem joint_point (hd : Disjoint Y V) (hf : Symmetric a (fixed f)) (k : ℕ) :
    N.eval _ (frozen pts)
        (jointResponse (row MeasurableSet.univ X) ha hθ w f V v χ (hθ.trans_lt hχ) k) =
      Component.value (row ((Cell.choose r V).measurable ∅ none) X) a k
        (fixed (collect a χ pts (univ : Finset ↥V).toList f)) w +
      ∑ i : ↥V, firstHit w pts (univ : Finset ↥V).toList f k i := by
  have he := sweep_points A h hs hb hw hS ha hχ hu hg hgap hθ hV hy h₀ hu' hshort p
    (l := (univ : Finset ↥V).toList) (by rw [named_all]; exact hd) (Finset.nodup_toList _)
    MeasurableSet.univ (Set.subset_univ _) hf k
  have hd' := join_carrier hb.spacing hu hg hd (union_subset hy hV) h₀ (frozenOrder p)
  rw [frozen_value,joint_value _ _ _ _ _ _ k _ hd']
  have h₁ : regionSet (Set.univ : Set Network.Volume.Space) = Set.univ := rfl
  have h₂ := (congrArg (fun U => regionSet (Set.univ \ region r U))
    (named_all V)).trans (ordinary_region r V)
  rw [row_congr A h hs hb hw (region_measurable MeasurableSet.univ) MeasurableSet.univ h₁,
    row_congr A h hs hb hw (region_measurable
      (MeasurableSet.univ.diff (Local.region_measurable r (named (univ : Finset ↥V).toList))))
      ((Cell.choose r V).measurable ∅ none) h₂,
    Finset.toList_toFinset] at he
  exact (row_symmetric A h hs hb hw hS ha hf ⟨_,hd'⟩ _
    (install_all p hb.spacing hu hg hV hy h₀ hd).symm k).trans (he.trans (add_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
