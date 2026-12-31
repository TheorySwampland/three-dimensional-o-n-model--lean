module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Append

/-! The background product has unit letter sum. Appending its
sum only enlarges the support, also for non-atomic measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

namespace Append

variable (η : Wide) (hr : 0 < r) (hu : r/2 ≤ u) (hy : Y ⊆ X)

def extend (ν : Space F (r/2) r (X \ Y)) :
    Space F (r/2) r Y →L[ℝ] Space F u r X :=
  (move η hr hu hy).comp (N.right ν)

theorem extend_bound (ν : Space F (r/2) r (X \ Y)) :
    ‖extend η hr hu hy ν‖ ≤ ‖ν‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (move_bound _ _ _ _)).trans (N.norm_right_le _ _))

theorem extend_sum {A : Type} [Fintype A] (ν : A → Space F (r/2) r (X \ Y))
    (μ : Space F (r/2) r Y) :
    ∑ a, extend η hr hu hy (ν a) μ = extend η hr hu hy (∑ a, ν a) μ := by
  change ∑ a, move η hr hu hy (N.product μ (ν a)) =
    move η hr hu hy (N.product μ (∑ a, ν a))
  rw [map_sum,map_sum]

theorem join_unit (w : Flow.Family) :
    Flow.join w Letter.Period.Magnetic.Placement.empty = w := by
  change (⟨w.1,Fin.append w.2 Fin.elim0⟩ : Flow.Family) = w
  rw [Fin.append_elim0]
  rfl

theorem extend_unit (μ : Space F (r/2) r Y) :
    extend η hr hu hy (point η (unit F (r/2) r (X \ Y))) μ = includeCell F r hu hy μ := by
  let z := unit F (r/2) r (X \ Y)
  change move η hr hu hy (N.product μ (point η z)) = _
  apply N.ext
  intro f
  rw [move,N.eval_push,N.eval_product,includeCell,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.average_apply,point,map_smul,_root_.smul_apply,smul_eq_mul,
    N.eval_dirac,N.slice_apply,N.pull_apply,N.pre_apply]
  have he : append hr hu hy (w,z) = (⟨w.val,w.property.enlarge hu hy⟩ : Fiber F u r X) :=
    Subtype.ext (join_unit w.val)
  rw [he,← mul_assoc]
  have he' : Slot.price F η.val z.val * ratio (X := X) (Y := Y) η (w,z) = 1 := by
    change Slot.price F η.val z.val * (Slot.price F η.val (Flow.join w.val z.val) /
      (Slot.price F η.val w.val * Slot.price F η.val z.val)) = _
    rw [show Flow.join w.val z.val = w.val from join_unit _,← mul_div_assoc,
      mul_comm,div_self (mul_pos (price_pos _ _ _) (price_pos _ _ _)).ne']
  rw [he',one_mul]

end Append

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
