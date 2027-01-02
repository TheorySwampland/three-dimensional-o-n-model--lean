module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Region

/-! The full physical insertion on unlabelled carriers, with one passive component or with two independent active components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution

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
open Occurrence (position number)
open Address (report)
open Transfer.RealArc

variable {j : ℕ}

variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)
include h hs hb hw hS ha

local notation "E" => Address.E A h hs hb hw δ MeasurableSet.univ

theorem active (H : Match δ a o' k P Q)
    (w : Fiber G u r X) (z : Fiber G u r U)
    (he : nodes z.val = nodes w.val ∪ nodes o')
    (hn : ∀ i ∈ nodes o', ∀ v, Q (Address.report G u δ r U i,v) = 0)
    (hz : ∀ y ∈ U, y ∉ X → ∀ v, Q (y,v) = 0) (j : ℕ) :
    Component.value (E U) a j Q z = k * Component.value (E X) a j P w := by
  rw [release,release,mul_add,single A h hs hw hS ha δ H w z he hn,
    one_volume A h hs hb hw hS ha H w z he hz]

theorem symmetric (H : Symmetric a P)
    (w z : Fiber G u r X) (he : nodes w.val = nodes z.val) (j : ℕ) :
    Component.value (E X) a j P w = Component.value (E X) a j P z := by
  have hm := active A h hs hb hw hS ha (H.same δ) z w (by rw [empty_nodes,union_empty,he])
    (by rw [empty_nodes]; exact fun _ hi => (notMem_empty _ hi).elim)
    (fun _ hi hn => (hn hi).elim) j
  rwa [one_mul] at hm

theorem combine {k' : ℝ} {R : Table.Map (Site × Fiber G u r Y)}
    (w : Fiber G u r X) (v' : Fiber G u r Y) (z : Fiber G u r U)
    (H : Match δ a v'.val k P Q) (H' : Match δ a w.val k' R Q)
    (he : nodes z.val = nodes w.val ∪ nodes v'.val)
    (hu : ∀ i ∈ U, i ∈ X ↔ i ∉ Y) (j : ℕ) :
    Component.value (E U) a j Q z =
      k * Component.value (E X) a j P w + k' * Component.value (E Y) a j R v' := by
  rw [release,release,release,pair A h hs hw hS ha δ w v' z H H' he,
    two_volumes A h hs hb hw hS ha w v' z H H' he hu,mul_add k,mul_add k']
  exact add_add_add_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution
end
