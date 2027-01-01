module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Arc

/-! Register each output at its old cell. The pushforward needs measurability only against individual Borel tests, even though the point mass is moving. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

open Start.Contact (cell PointRow)

def target (F : Frame κ) (u r : ℝ) (X : Finset Site) (x : Site) (w : Flow.Family) :=
  (x,Local.clip F u r X w)

theorem measurable_target (F : Frame κ) (u r : ℝ) (X : Finset Site) (x : Site) :
    Measurable (target F u r X x) :=
  measurable_const.prodMk (Local.measurable_clip ..)

def mark (m : ℕ) (w : Fiber F u r X) := Start.Contact.cell F u r X (leg w.val m)

theorem measurable_mark (m : ℕ) : Measurable (mark (F := F) (u := u) (r := r) (X := X) m) :=
  (Start.Contact.measurable_cell F u r X).comp ((measurable_slot _).comp measurable_subtypeVal)

def test (f : Table.Map (Site × Fiber F u r X)) (x : Site) :=
  N.pre (target F u r X x) (measurable_target ..) f

variable {B : Operator} {a₀ : Wide}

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
  (N.reindex_bound _ _ _).trans (row_bound B (a,m,w.val))

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
