module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.ResponseTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Sample

/-! Enumerate the possible first arrivals with the original charges. A selected letter is erased from the tuple acting on its own test. -/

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

def arrival (w : Fiber G u r X) (U : (∀ i : ↥V, Space G v r {i.val})) (l : List ↥V) (f : Obs) (k : ℕ) (i : ↥V) :=
  N.eval _ (U i) (hit i.val w (fixed (collect a χ U (l.erase i) f)) k)

local notation "firstHit" => arrival A h hs hb hw (a := a) hχ hu hg

theorem arrival_point (p : ∀ i : ↥V, Fiber G v r {i.val}) (i : ↥V)
    (l : List ↥V) (w : Fiber G u r X) (f : Obs) (k : ℕ) :
    firstHit w (fun j => point χ (p j)) (i::l) f k i =
      Slot.price G χ.val (p i).val *
        hit i.val w (fixed (collect a χ (fun j => point χ (p j)) l f)) k (p i) := by
  rw [arrival,List.erase_cons_head]
  rw [point]
  rw [map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]

theorem arrival_cons (U : (∀ i : ↥V, Space G v r {i.val})) (i : ↥V) (l : List ↥V)
    (hn : (i::l).Nodup) (w : Fiber G u r X) (f : Obs) (k : ℕ) :
    (∑ j ∈ (i::l).toFinset, firstHit w U (i::l) f k j) =
      firstHit w U (i::l) f k i +
        ∑ j ∈ l.toFinset, firstHit w U l (loadLetter a χ (U i) f) k j := by
  have hi := (List.nodup_cons.mp hn).1
  rw [List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp hi)]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have hj' : i ≠ j := fun he => hi (he.symm ▸ List.mem_toFinset.mp hj)
  rw [arrival,arrival,List.erase_cons_tail (show ¬(i == j) by simpa using hj'),collect_cons]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
