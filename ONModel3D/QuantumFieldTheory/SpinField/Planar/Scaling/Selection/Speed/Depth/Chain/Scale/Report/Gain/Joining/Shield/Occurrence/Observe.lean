module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Term

/-! Reindex the entire shell and seam readings by the old items and the intrinsic levels of their marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}
open Address
open Transfer.Shell (Root Operator)
open Filter
open scoped Topology
variable {a η θ : Wide} {t δ c B : ℝ} {s : NNReal} {ℓ : Filter ℝ} [ℓ.NeBot]
    {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}

theorem shells {E : ℝ → Operator}
    (e : Transfer.Shell.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Transfer.Shell.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (hf : Fit F) (δ : ℝ) (ha : η.val ≤ a.val) (n : ℕ)
    (w : Fiber F u r X) (P : Table.Map (Site × Fiber F u r X)) :
    Component.value (Address.shell δ e hs h hw hK X) a n P w =
      ∑ i ∈ points w.val, term δ a P w.val i (position w.val i) (e.z n) := by
  rw [Component.value,Address.shell_eval,Transfer.Shell.adjust,ite_eq_left ha,
    sum_point hf w.property.1,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [atPoint,leg (mem_filter.mp hi).1]
  rfl

theorem seams {E : ℝ → Operator}
    (e : Seam.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Seam.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (hf : Fit F) (δ : ℝ) (ha : η.val ≤ a.val) (n : ℕ)
    (w : Fiber F u r X) (P : Table.Map (Site × Fiber F u r X)) :
    Component.value (Address.seam δ e hs h hw hK X) a n P w =
      ∑ i ∈ nodes w.val, ∑ k ∈ range i.marks, term δ a P w.val i (number w.val i k) (e.z n) := by
  rw [Component.value,Address.seam_eval,Transfer.Shell.adjust,ite_eq_left ha,
    sum_mark hf w.property.1,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [atMark,slot_number hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
