module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Response

/-! On the joint table only the longer period carries a strong price. Projection to the ordinary table is an injective contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Joint
open Chart (Majorant)

variable {κ κ' : Type} {F : Frame κ} {H : Frame κ'} {o : F.Tables} {p : H.Tables}
    (t : Gain H p)

def project (F : Frame κ) : Space F H →L[ℝ] Space F H :=
  pair.comp (left.prod (t.down.comp right))

theorem project_left (x : Space F H) : left (t.project F x) = left x := left_pair _

theorem project_right (x : Space F H) : right (t.project F x) = t.down (right x) := right_pair _

theorem project_base (o : F.Tables) (u : ℝ) :
    t.project F (Joint.base F H o t.sheet u) = Joint.base F H o p u := by
  apply Joint.ext
  · rw [t.project_left,Joint.base,Joint.base,left_pair,left_pair]
  rw [t.project_right,Joint.base,Joint.base,right_pair,right_pair]
  exact t.down_slice u

theorem project_widen {u v : ℝ} (hu : u ≤ v) (x : Space F H) :
    t.project F (widen F H u v x) = widen F H u v (t.project F x) := by
  apply Joint.ext
  · rw [t.project_left,left_widen,left_widen,t.project_left]
  rw [t.project_right,right_widen,right_widen,t.project_right,t.down_widen hu]

theorem project_injective (F : Frame κ) : Function.Injective (t.project F) := by
  intro x y he
  apply Joint.ext
  · simpa only [t.project_left] using congrArg (fun z : Space F H => left z) he
  apply t.down_injective
  simpa only [t.project_right] using congrArg (fun z : Space F H => right z) he

theorem project_le (x : Space F H) : ‖t.project F x‖ ≤ ‖x‖ := by
  refine (Table.norm_le (norm_nonneg x)).mpr ?_
  rintro (i|i)
  · rw [← left_apply,t.project_left]
    exact (Table.norm_eval_le (left x) i).trans (left_le x)
  rw [← right_apply,t.project_right]
  exact (Table.norm_eval_le _ i).trans (((t.down.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) t.down_norm)).trans (right_le x))

theorem project_ball {x : Space F H} {u a : ℝ}
    (hx : x ∈ Metric.ball (Joint.base F H o t.sheet u) a) :
    t.project F x ∈ Metric.ball (Joint.base F H o p u) a := by
  rw [Metric.mem_ball,dist_eq_norm] at hx ⊢
  rw [← t.project_base o u,← map_sub]
  exact (t.project_le _).trans_lt hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
