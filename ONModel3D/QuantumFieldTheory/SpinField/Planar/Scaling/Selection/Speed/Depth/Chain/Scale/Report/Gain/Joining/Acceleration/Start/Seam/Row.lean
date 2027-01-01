module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Register

/-! The charge per transition is bounded by the number of marks, including every mark in each retained chain. -/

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

open Transfer.Shell (adjust adjust_le test test_eq)

variable {B : Operator}

theorem mark_mem (w : Fiber F u r X) (hm : IsMark w.val m) : mark m w ∈ X := by
  obtain ⟨i,hi⟩ := slot_index hm
  rw [mark,hi]
  exact (Start.Contact.cell_inside w.property i).1

theorem budget (F : Frame κ) (X : Finset Site) (w : Flow.Family) :
    ((markSet w).card:ℝ) ≤ Local.budget F X w := by
  have hg : 0 ≤ gapRate F.ratio.val * gaps w.2 2 :=
    mul_nonneg (gapRate_pos _).le (Volume.nonneg ..)
  refine (Nat.cast_le.mpr (markSet_card w)).trans ?_
  rw [Local.budget,Slot.size]
  linarith only [hg,Nat.cast_nonneg X.card (α := ℝ),Nat.cast_nonneg w.1 (α := ℝ)]

def total (h : Law F u r a₀ B) (a : Wide) (w : Fiber F u r X) :=
  ∑ m ∈ markSet w.val, register h a m w

theorem total_eval (h : Law F u r a₀ B) (a : Wide) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (total h a w) f =
      ∑ m ∈ markSet w.val, N.eval _ (register h a m w) f :=
  map_sum ((ContinuousLinearMap.apply ℝ ℝ f).comp (N.eval _)) _ _

def row (h : Law F u r a₀ B) (hB : ‖B‖ ≤ K) (a : Wide) (X : Finset Site) :
    Local.Row F u r X K where
  run := total h (adjust a₀ a)
  test f := by
    simp only [total_eval]
    exact measurable_sum fun m => register_meas h _ m f
  nonneg := (norm_nonneg _).trans hB
  bound w := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => K)
      fun m _ => (register_bound h _ m w).trans hB).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (budget ..) ((norm_nonneg _).trans hB)
  located w _ hy hw f hf := by
    rw [total_eval]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [register_eval]
    refine h.vanish hw (mem_markSet.mp hm) (adjust_le a₀ a) _ ?_
    intro v hv
    refine (test_eq f (mark m w) (hv.enlarge le_rfl hy)).trans ?_
    exact hf _ (mark_mem w (mem_markSet.mp hm)) (hv.enlarge le_rfl (Finset.subset_insert ..))

theorem row_eval (h : Law F u r a₀ B) (hB : ‖B‖ ≤ K) (ha : a₀.val ≤ a.val)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((row h hB a X).run w) f =
      ∑ m ∈ markSet w.val, B (test f (mark m w)) (a,m,w.val) := by
  change N.eval _ (total h (adjust a₀ a) w) f = _
  rw [adjust,ite_eq_left ha,total_eval]
  rfl

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
