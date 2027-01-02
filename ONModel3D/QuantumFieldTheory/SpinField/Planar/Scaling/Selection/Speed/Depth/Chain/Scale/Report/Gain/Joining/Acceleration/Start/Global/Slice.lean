module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Grade

/-! Project normal spherical measures onto the actual set of activated cells. These projections recover every measure and kill all degrees below the support size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

open Activation (grade)
variable (A : Finset I)
local notation "T" => Surface.State I Z M m
local notation "P" => (fun w : Surface.State I Z M m => Finset.card (Activation.Label.seen (Prod.fst w)))

theorem seen_measurable : MeasurableSet {w : W | w.1.seen = A} :=
  measurable_fst (show MeasurableSet {y : Activation.Label I Z | y.seen = A} from trivial)

def slice : N W →L[ℝ] N W :=
  N.push id (fun w => if w.1.seen = A then (1:ℝ) else 0)
    measurable_id (Measurable.ite (seen_measurable A) measurable_const measurable_const)
    zero_le_one (fun _ => by split <;> norm_num)

theorem slice_bound : ‖slice (M := M) (Z := Z) (m := m) A‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem slice_atom (w : W) :
    slice A (N.dirac w) = if w.1.seen = A then N.dirac w else 0 := by
  rw [slice,N.push_dirac,id_eq]
  split <;> simp

theorem slice_total [Fintype I] (x : N W) : ∑ A : Finset I, slice A x = x := by
  apply N.ext
  intro f
  rw [map_sum,_root_.sum_apply]
  simp only [slice,N.eval_push,← map_sum]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [← Table.eval_apply w,map_sum]
  simp only [Table.eval_apply,N.pull_apply,id_eq]
  simp

theorem slice_zero {x : N W} (hx : x ∈ Activation.grade (P) n) (hn : n < A.card) : slice A x = 0 := by
  apply N.ext
  intro f
  rw [map_zero,_root_.zero_apply,slice,N.eval_push]
  refine hx _ fun w hw => ?_
  have hh : w.1.seen ≠ A := fun h => hn.not_ge (h ▸ hw)
  rw [N.pull_apply,ite_eq_right hh,zero_mul]

variable {K : Kernel I Z M m} (h : Bound η θ h₀ B K)
    (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

theorem below (ho : (h.operation n).Local (Activation.grade (P)))
    (hx : ∀ l, x l ∈ Activation.grade (P) l) (hn : n < A.card) :
    slice A (h.reverse x t n) = 0 :=
  slice_zero A (h.reverse_mem x t (P) ho hx) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
