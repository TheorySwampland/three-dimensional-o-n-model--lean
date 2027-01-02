module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! All magnetic letters replacing a marked endpoint stay inside the radius of its sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

theorem bundle {ι : Type} {s : Finset ι} {a : ι → Mark.Space ℝ}
    (ha : ∀ i ∈ s, a i ∈ supported c r) :
    ∏ i ∈ s, a i ∈ supported c r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_mem (ha i (Finset.mem_insert_self _ _))
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

theorem apart {z : Point 2} {a : ℝ} (hz : r + a < ‖z - c‖)
    {i : Leg} (hi : ‖i.1-z‖ ≤ a) : Outside c r i := by
  have h := norm_sub_le_norm_sub_add_norm_sub z i.1 c
  rw [norm_sub_rev z i.1] at h
  exact lt_of_lt_of_le (show r < ‖i.1-c‖ by linarith only [h,hz,hi])
    (Collision.norm_le_radius _)

theorem front (s : Mark.Book κ) (q : Sphere) (k : κ)
    (hq : r + q.2.val < ‖q.1-c‖) : s.front ℝ q k ∈ supported c r := by
  rw [Book.front]
  refine (supported c r).sum_mem fun a _ => (supported c r).smul_mem _ ?_
  refine bundle fun i _ => token_mem (apart hq ?_)
  change ‖(q.1 + q.2.val • a.val.val.point i) - q.1‖ ≤ q.2.val
  rw [add_sub_cancel_left,norm_smul_of_nonneg q.2.property.le]
  exact mul_le_of_le_one_right q.2.property.le
    ((Current.Multiple.norm_le_radius _).trans ((a.val.property i).2.le.trans
      (s.small.trans (by norm_num))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
