module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Combined

/-! The first-order insertion comparison at a genuinely passive carrier and the corresponding reindexing law at any active input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge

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
    (A : Seam.Full e s hK hc v u r M m₁ t)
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
variable {i : Item} {w z : Flow.Family} {m l n : ℕ}
open Precision.Circuit.Board (RoomFor)
open Slot (price price_pos)
open Translation.Reversal
open Network.Flow.Mark.Tree (nodes_join)
variable (hS : Intrinsic.Sample e T t ℓ)
include h hs hb hw hS
local notation "E" => Address.E A h hs hb hw δ MeasurableSet.univ

theorem symmetric_visit (ha : a₀.val ≤ a.val) (j : ℕ) (f : Table.Map (Mark G u r U))
    (hf : Passive.Legal X a f) (w z : Mark G u r U)
    (he : w.1 = z.1) (hn : nodes w.2.val = nodes z.2.val) :
    Slot.price G a.val w.2.val * N.eval _ ((E U).visit a j w) f =
      Slot.price G a.val z.2.val * N.eval _ ((E U).visit a j z) f := by
  rw [value,value,he]
  exact Contribution.symmetric A h hs hb hw hS ha (symmetric hf z.1) w.2 z.2 hn j

theorem compatible (hδ : u+δ ≤ r) (R : RoomFor r u δ u X Y U) (hd : Disjoint X Y) :
    Passive.Compatible R (E X) (E U) := by
  refine ⟨fun _ ha _ => symmetric_visit A h hs hb hw hS ha,?_⟩
  intro a ha _ j f hf w y
  have h₁ := (passive R hf w.1 y).matched R hs.fit hb.spacing hδ hf
  rw [union_empty] at h₁
  have he : nodes (R.joined (w.2,y)).val = nodes w.2.val ∪ nodes y.val := nodes_join ..
  have h₂ (i) (hi : i ∈ nodes y.val) :
      ∀ z, test w.1 f (Address.report G u δ r U i,z) = 0 := by
    have hr := Address.passive hs.fit hb.spacing hδ R.snd R.right y.property hi
    exact suppressed hf w.1 (R.snd hr) (disjoint_left.mp hd.symm hr)
  have h₃ := Contribution.active A h hs hb hw hS ha h₁ w.2 (R.joined (w.2,y)) he h₂
    (fun _ hi ho => suppressed hf w.1 hi ho) j
  rw [N.eval_product]
  apply ratio R a w.2 y
  rw [value,Bare.visit,N.eval_reindex]
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge
end
