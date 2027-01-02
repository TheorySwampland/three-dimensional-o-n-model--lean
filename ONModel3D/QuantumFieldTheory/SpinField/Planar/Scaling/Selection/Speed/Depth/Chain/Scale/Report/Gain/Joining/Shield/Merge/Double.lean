module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Active

/-! On separated active components the actual one-step law is the sum of the two insertions, with the price of the untouched component restored on each side. -/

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

theorem double (hδ : u+δ ≤ r) (R : RoomFor r u u u X Y (X ∪ Y)) (hd : Disjoint X Y) :
    Passive.Double R (E X) (E Y) (E (X ∪ Y)) := by
  refine ⟨fun _ ha _ => symmetric_visit A h hs hb hw hS ha,?_⟩
  intro a ha _ j f hf w hw' y hy
  have h₁ := (left R hf w hw' y hy).matched R hs.fit hb.spacing hδ hf
  have h₂ := (right R hf w hw' y hy).matched R.swap hs.fit hb.spacing hδ hf
  rw [union_comm y.1 w.1] at h₂
  have he : nodes (R.joined (w.2,y.2)).val = nodes w.2.val ∪ nodes y.2.val := nodes_join ..
  have hu : ∀ i ∈ X ∪ Y, i ∈ X ↔ i ∉ Y :=
    fun i hi => ⟨fun hx => disjoint_left.mp hd hx,fun hn => (mem_union.mp hi).resolve_right hn⟩
  have h₃ := Contribution.combine A h hs hb hw hS ha w.2 y.2 (R.joined (w.2,y.2))
    h₁ h₂ he hu j
  rw [right_dirac,N.eval_product]
  apply ratio_add R a w.2 y.2
  rw [value,value,Bare.visit,N.eval_reindex]
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge
end
