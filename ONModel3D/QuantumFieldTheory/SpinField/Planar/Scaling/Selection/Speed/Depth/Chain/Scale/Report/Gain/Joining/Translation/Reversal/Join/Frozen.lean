module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.AtPoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Tested

/-! Sum all first-hit responses and the ordinary remainder against arbitrary normal frozen letters. The result is the original measured joint insertion on the same active chart. -/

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

open Translation.Reversal.Monomial (frozen frozen_tested frozen_ext)

include hS ha hgap hθ hV hy h₀ hu' hshort in
theorem frozen_response (hd : Disjoint Y V) (hf : Symmetric a (fixed f))
    (k : ℕ) (U : (∀ i : ↥V, Space G v r {i.val})) :
    N.eval _ (frozen U)
        (jointResponse (row MeasurableSet.univ X) ha hθ w f V v χ (hθ.trans_lt hχ) k) =
      Component.value (row ((Cell.choose r V).measurable ∅ none) X) a k
        (fixed (collect a χ U (univ : Finset ↥V).toList f)) w +
      ∑ i : ↥V, firstHit w U (univ : Finset ↥V).toList f k i := by
  let L := jointResponse (row MeasurableSet.univ X) ha hθ w f V v χ (hθ.trans_lt hχ) k
  let D₀ := row ((Cell.choose r V).measurable ∅ none) X
  let P := fun U : (∀ i : ↥V, Space G v r {i.val}) => N.eval _ (frozen U) L
  let Q := fun U : (∀ i : ↥V, Space G v r {i.val}) =>
    Component.value D₀ a k (fixed (collect a χ U (univ : Finset ↥V).toList f)) w +
      ∑ i : ↥V, firstHit w U (univ : Finset ↥V).toList f k i
  refine congrFun (frozen_ext (f := P) (g := Q) χ (fun _ i => frozen_tested L i) ?_ ?_) U
  · intro U j
    have hj : j ∈ (univ : Finset ↥V).toList := by simp
    have hn := Finset.nodup_toList (univ : Finset ↥V)
    exact (ordinary_tested A h hs hb hw U j hj hn a χ w f k).add
      (Tested.sum univ (P := fun i z => firstHit w (Function.update U j z) (univ : Finset ↥V).toList f k i)
        fun i => arrival_tested A h hs hb hw hχ hu hg U i j hj hn w f k)
  exact fun p => joint_point A h hs hb hw hS ha hχ hu hg hgap hθ hV hy h₀ hu'
    hshort p hd hf k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
