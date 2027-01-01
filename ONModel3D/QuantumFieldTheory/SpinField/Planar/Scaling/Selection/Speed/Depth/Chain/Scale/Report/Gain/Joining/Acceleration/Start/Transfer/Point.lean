module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Register

/-! The normal shell kernel becomes a row by counting the old magnetic points. The old site already suffices for every length, so at most one site is registered. -/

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

open Start.Contact (PointRow)

variable {B : Operator} {a₀ : Wide}

def adjust (a₀ a : Wide) : Wide := if a₀.val ≤ a.val then a else a₀

theorem adjust_le (a₀ a : Wide) : a₀.val ≤ (adjust a₀ a).val := by
  unfold adjust
  split <;> first | assumption | exact le_rfl

theorem mark_mem (w : Fiber F u r X) (hm : IsPoint w.val m) : mark m w ∈ X := by
  let i : Fin w.val.1 := ⟨m,hm.1⟩
  have he : leg w.val m = w.val.2 i := slot_eq w.val i 0
  rw [mark,he]
  exact (Start.Contact.cell_inside w.property i).1

theorem test_eq (f : Table.Map (Site × Fiber F u r X)) (x : Site)
    (hv : Carrier F u r X v) : test f x v = f (x,⟨v,hv⟩) := by
  refine (N.pre_apply (target F u r X x) (measurable_target ..) f v).trans ?_
  rw [target,Local.clip,dite_eq_left hv]

def point (h : Law F u r a₀ B) (hB : ‖B‖ ≤ K) (a : Wide) (X : Finset Site) :
    PointRow F u r X K where
  run := register h (adjust a₀ a)
  test := register_meas h (adjust a₀ a)
  nonneg := (norm_nonneg _).trans hB
  bound m w _ := (register_bound h _ m w).trans hB
  located m w hm _ hy hw f hf := by
    rw [register_eval]
    refine h.vanish hw hm (adjust_le a₀ a) _ ?_
    intro v hv
    refine (test_eq f (mark m w) (hv.enlarge le_rfl hy)).trans ?_
    exact hf _ (mark_mem w hm) (hv.enlarge le_rfl (Finset.subset_insert ..))

theorem point_eval (h : Law F u r a₀ B) (hB : ‖B‖ ≤ K) (ha : a₀.val ≤ a.val)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((point h hB a X).row.run w) f =
      ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        B (test f (mark m w)) (a,m,w.val) else 0 := by
  refine ((point h hB a X).eval_all w f).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [PointRow.step]
  split
  · change N.eval _ (register h (adjust a₀ a) m w) f = _
    rw [adjust,ite_eq_left ha]
    rfl
  rw [map_zero,_root_.zero_apply]

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
