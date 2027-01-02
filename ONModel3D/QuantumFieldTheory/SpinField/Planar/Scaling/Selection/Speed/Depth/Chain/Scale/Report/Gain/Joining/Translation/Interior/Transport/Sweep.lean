module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Subset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Remaining

/-! Commute an insertion of any order past all the still pending measured letters. The input and output prices may be different. -/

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

theorem pending_tested (U : (∀ i : ↥V, Space G v r {i.val}))
    (i : ↥V) (hi : i ∈ pending S) (a χ : Wide) (w : Fiber G u r X) (f : Obs) (k : ℕ) :
    Tested (fun z => Component.value pendingRow a k
      (fixed (collect a χ (Function.update U i z) work f)) w) := by
  let μ := N.reindex Prod.snd measurable_snd ((pendingRow).run a k w)
  have ht := (collect_tested U a χ i hi (pending_unique S) μ f).mul (Slot.price G a.val w.val)
  unfold μ at ht
  simp only [N.eval_reindex] at ht
  exact ht

include hS ha hgap hθ hV hy h₀ hu' hshort in
set_option maxHeartbeats 2300000 in
theorem collect_row (hd : Disjoint Y (named work)) (hf : Symmetric a (fixed f))
    (k : ℕ) (P : Obs) (hβ : β.val ≤ χ.val)
    (hP : ∀ z : Fiber G u r X, Slot.price G β.val z.val * P z =
      Component.value (row MeasurableSet.univ X) a k (fixed f) z)
    (U : (∀ i : ↥V, Space G v r {i.val})) :
    Slot.price G β.val w.val * collect β χ U work P w =
      Component.value pendingRow a k (fixed (collect a χ U work f)) w +
      ∑ i ∈ (work).toFinset, firstHit w U work f k i := by
  let f₀ := fun z : (∀ i : ↥V, Space G v r {i.val}) => Slot.price G β.val w.val * collect β χ z work P w
  let f₁ := fun z : (∀ i : ↥V, Space G v r {i.val}) =>
    Component.value pendingRow a k (fixed (collect a χ z work f)) w +
    ∑ i ∈ (work).toFinset, firstHit w z work f k i
  have hn := pending_unique S
  refine subset_ext (P := f₀) (Q := f₁) χ work ?_ ?_ ?_
    (paid_sweep A h hs hb hw hS ha hχ hu hg hgap hθ hV hy h₀ hu' hshort hd hf k P hβ hP) U
  · intro z i hi
    exact (collect_tested z β χ i hi hn (N.dirac w) P).mul (Slot.price G β.val w.val)
  · intro z i hi
    exact (pending_tested A h hs hb hw (S := S) z i hi a χ w f k).add
      (Tested.sum (work).toFinset (P := fun j m => firstHit w (Function.update z i m) work f k j)
        fun j => arrival_tested A h hs hb hw hχ hu hg z j i hi hn w f k)
  intro z z' he
  have h₁ := collect_congr (u := u) (X := X) a χ z z' he
  have h₂ := collect_congr (u := u) (X := X) β χ z z' he
  refine ⟨by unfold f₀; rw [h₂],?_⟩
  unfold f₁
  rw [h₁]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have h₃ := collect_congr (u := u) (X := X) (l := (work).erase i) a χ z z'
    (fun j hj => he j (List.mem_of_mem_erase hj))
  rw [arrival,arrival,h₃,he i (List.mem_toFinset.mp hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
