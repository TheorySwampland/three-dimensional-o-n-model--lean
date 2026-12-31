module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Token

/-! Separate the exact support by projection. The projection reads only the graph and discards all labels on the selected summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


def full (w : Token F u r X) : ℝ := if tag w = X then 1 else 0

theorem measurable_full : Measurable (full (F := F) (u := u) (r := r) (X := X)) :=
  Measurable.ite (measurable_tag (measurableSet_singleton _)) measurable_const measurable_const

theorem full_bound (w : Token F u r X) : |full w| ≤ 1 := by
  unfold full
  split <;> norm_num

def select (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    N (Token F u r X) →L[ℝ] Space F u r X :=
  N.push chart full measurable_chart measurable_full zero_le_one full_bound

theorem select_bound : ‖select F u r X‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem select_deposit (μ : Space F u r X) :
    select F u r X (deposit F u r (Finset.Subset.refl X) μ) = μ := by
  apply N.ext
  intro f
  rw [select,N.eval_push,deposit,N.eval_reindex]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun x => ?_
  rw [N.pre_apply,N.pull_apply,full,ite_eq_left (show tag (entry (Finset.Subset.refl X) x) = X from rfl),one_mul]
  rfl

theorem select_zero {μ : N (Token F u r X)} (hm : μ ∈ grade F u r X l) (hl : l < X.card) :
    select F u r X μ = 0 := by
  apply N.ext
  intro f
  rw [select,N.eval_push,map_zero,_root_.zero_apply]
  apply hm
  intro w hw
  have h : tag w ≠ X := fun he => hl.not_ge (he ▸ hw)
  rw [N.pull_apply,full,ite_eq_right h,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
