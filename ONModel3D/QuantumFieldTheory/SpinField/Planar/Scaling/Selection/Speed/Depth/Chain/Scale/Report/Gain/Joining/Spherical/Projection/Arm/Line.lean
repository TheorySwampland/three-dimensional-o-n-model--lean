module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Line
import Mathlib.Tactic.Positivity

/-! The post-arm readouts form a bounded causal Laurent stream.
Only the first n readings enter a fixed finite-horizon calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

open Slot (Line)

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def entry (n : ℕ) (A : E →L[ℝ] V) : E →L[ℝ] Line V :=
  (Slot.Line.move ((n:ℤ)+1) A).comp Slot.Line.atom

theorem entry_apply (n : ℕ) (A : E →L[ℝ] V) (x : E) (j : ℤ) :
    entry n A x j = if j = (n:ℤ)+1 then A x else 0 := by
  rw [entry,ContinuousLinearMap.comp_apply,Slot.Line.move_apply,Slot.Line.atom_apply]
  simp only [sub_eq_zero]
  split
  · rfl
  exact map_zero _

theorem entry_bound (n : ℕ) (A : E →L[ℝ] V) : ‖entry n A‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) Slot.Line.atom_norm).trans (Slot.Line.move_norm _ _))

variable (A : Fin n → E →L[ℝ] V)

def readings : E →L[ℝ] Line V := ∑ i, entry i.val (A i)

theorem readings_before (x : E) (j : ℤ) (hj : j ≤ 0) : readings A x j = 0 := by
  rw [readings,_root_.sum_apply]
  change BoundedContinuousFunction.evalCLM ℝ j _ = _
  rw [map_sum]
  refine sum_eq_zero fun i _ => ?_
  change entry i.val (A i) x j = _
  rw [entry_apply,ite_eq_right (by omega)]

theorem readings_at (x : E) (i : Fin n) : readings A x ((i.val:ℤ)+1) = A i x := by
  rw [readings,_root_.sum_apply]
  change BoundedContinuousFunction.evalCLM ℝ ((i.val:ℤ)+1) _ = _
  rw [map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · change entry i.val (A i) x _ = _
    rw [entry_apply,ite_eq_left rfl]
  intro j _ hji
  change entry j.val (A j) x _ = _
  rw [entry_apply,ite_eq_right (by omega)]

theorem readings_bound : ‖readings A‖ ≤ ∑ i, ‖A i‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ => entry_bound ..)

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
