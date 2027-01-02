module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Coefficient

/-! The inserted position either belongs to one of two active components or is killed when it lands in the passive region. -/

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

theorem one_volume (H : Match δ a o' k P Q)
    (w : Fiber G u r X) (z : Fiber G u r U)
    (he : nodes z.val = nodes w.val ∪ nodes o')
    (hz : ∀ y ∈ U, y ∉ X → ∀ v, Q (y,v) = 0) (j : ℕ) :
    Component.value (volumeRow A h hs hb hw MeasurableSet.univ U) a j Q z =
    k * Component.value (volumeRow A h hs hb hw MeasurableSet.univ X) a j P w := by
  have hr := NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small)
  have hv := Region.restrict hb MeasurableSet.univ A.stage.bulk hr
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one ha j z
    (X := X) (Q := Q) (P := Q) (fun p hp => by
      by_cases hy : p.1 ∈ X
      · rw [ite_eq_left hy]
      rw [ite_eq_right hy]
      exact hz p.1 hp hy p.2)
  refine (congrArg (Slot.price G a.val z.val * ·) hv).trans ?_
  exact Region.coefficient A h hs hb hw hS.punctured (hS.natural u r U) ha j H w z he
    MeasurableSet.univ MeasurableSet.univ (fun _ _ => Iff.rfl)

theorem two_volumes {k' : ℝ} {R : Table.Map (Site × Fiber G u r Y)}
    (w : Fiber G u r X) (v' : Fiber G u r Y) (z : Fiber G u r U)
    (H : Match δ a v'.val k P Q) (H' : Match δ a w.val k' R Q)
    (he : nodes z.val = nodes w.val ∪ nodes v'.val)
    (hu : ∀ i ∈ U, i ∈ X ↔ i ∉ Y) (j : ℕ) :
    Component.value (volumeRow A h hs hb hw MeasurableSet.univ U) a j Q z =
    k * Component.value (volumeRow A h hs hb hw MeasurableSet.univ X) a j P w +
    k' * Component.value (volumeRow A h hs hb hw MeasurableSet.univ Y) a j R v' := by
  have hr := NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small)
  have hv := Region.partition hb MeasurableSet.univ A.stage.bulk hr
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one ha j z Q hu
  refine (congrArg (Slot.price G a.val z.val * ·) hv).trans ?_
  rw [mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Region.coefficient A h hs hb hw hS.punctured (hS.natural u r U) ha j H w z he
      MeasurableSet.univ MeasurableSet.univ (fun _ _ => Iff.rfl)
  exact Region.coefficient A h hs hb hw hS.punctured (hS.natural u r U) ha j H' v' z
    (he.trans (union_comm _ _)) MeasurableSet.univ MeasurableSet.univ (fun _ _ => Iff.rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution
end
