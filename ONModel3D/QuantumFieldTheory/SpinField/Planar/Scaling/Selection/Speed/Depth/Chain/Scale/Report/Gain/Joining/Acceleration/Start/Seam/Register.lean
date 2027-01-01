module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index

/-! Register each mark at its old carrier. Finite support in the unbounded mark index suffices for measurability of the full sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer.Shell (target measurable_target test)

variable {B : Operator}

def mark (m : ℕ) (w : Fiber F u r X) := Start.Contact.cell F u r X (slot w.val m)

theorem measurable_mark (m : ℕ) : Measurable (mark (F := F) (u := u) (r := r) (X := X) m) :=
  (Start.Contact.measurable_cell F u r X).comp ((measurable_slot _).comp measurable_subtypeVal)

def register (h : Law F u r a₀ B) (a : Wide) (m : ℕ) (w : Fiber F u r X) :=
  N.reindex (target F u r X (mark m w)) (measurable_target ..)
    (h.normal.measure (a,m,w.val))

theorem register_eval (h : Law F u r a₀ B) (a : Wide) (m : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (register h a m w) f = B (test f (mark m w)) (a,m,w.val) := rfl

theorem register_meas (h : Law F u r a₀ B) (a : Wide) (m : ℕ)
    (f : Table.Map (Site × Fiber F u r X)) :
    Measurable (fun w => N.eval _ (register h a m w) f) := by
  have ht : Measurable (fun v : Fiber F u r X × Site =>
      B (test f v.2) (a,m,v.1.val)) :=
    measurable_from_prod_countable_left fun x =>
      (Table.measurable (B (test f x))).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_subtypeVal))
  exact ht.comp (measurable_id.prodMk (measurable_mark m))

theorem register_bound (h : Law F u r a₀ B) (a : Wide) (m : ℕ) (w : Fiber F u r X) :
    ‖register h a m w‖ ≤ ‖B‖ :=
  (N.reindex_bound _ _ _).trans (Transfer.row_bound B (a,m,w.val))

theorem measurable_sum {g : ℕ → Fiber F u r X → ℝ} (h : ∀ m, Measurable (g m)) :
    Measurable (fun w : Fiber F u r X => ∑ m ∈ markSet w.val, g m w) := by
  let f (m : ℕ) (w : Fiber F u r X) := if IsMark w.val m then g m w else 0
  have hm (m : ℕ) : Measurable (f m) := by
    have hi : MeasurableSet {w : Flow.Family | IsMark w m} :=
      ((Item.measurable_marks.comp (measurable_slot m)) measurableSet_Ioi).inter
        (measurableSet_le measurable_const (Item.measurable_height.comp (measurable_slot m)))
    exact Measurable.ite (measurable_subtypeVal hi) (h m) measurable_const
  refine measurable_of_tendsto_metrizable (f := fun n w => ∑ m ∈ Finset.range n, f m w)
    (fun n => Finset.measurable_fun_sum _ fun i _ => hm i) (tendsto_pi_nhds.mpr fun w => ?_)
  have he : HasSum (fun m => f m w) (∑ m ∈ markSet w.val, f m w) :=
    hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (fun h => hi (mem_markSet.mpr h))
  rw [show (∑ m ∈ markSet w.val, f m w) = ∑ m ∈ markSet w.val, g m w from
    Finset.sum_congr rfl fun i hi => ite_eq_left (mem_markSet.mp hi)] at he
  exact he.tendsto_sum_nat

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
