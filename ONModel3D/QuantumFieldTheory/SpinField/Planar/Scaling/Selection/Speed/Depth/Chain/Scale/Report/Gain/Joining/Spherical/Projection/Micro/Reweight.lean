module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Injected

/-! Return from the larger graph norm to the original one without changing the word.
This contraction has a bounded pullback on scalar tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Filter Finset Real
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u s Δ : ℝ}

variable {C : ℝ} {η θ : Wide} (hC : F.cost ≤ C) (hθ : η.val ≤ θ.val)

def discount (F : Frame κ) (C : ℝ) (η θ : Wide) (w : Local F u) :=
  tariff F F.cost η.val w.val / tariff F C θ.val w.val

theorem measurable_discount :
    Measurable (discount (u := u) F C η θ) :=
  ((measurable_tariff F F.cost η.val).comp measurable_subtypeVal).div
    ((measurable_tariff F C θ.val).comp measurable_subtypeVal)

private theorem tariff_pos (h : 0 < C) (w : Family) :
    0 < tariff F C θ.val w := mul_pos (pow_pos h _) (exp_pos _)

include hC hθ in
theorem discount_le (w : Local F u) : |discount F C η θ w| ≤ 1 := by
  have hg : 0 ≤ gaps w.val.2 2 := Volume.nonneg _ _ _
  have hn : 0 ≤ Slot.size F w.val := by
    unfold Slot.size
    exact add_nonneg (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (mul_nonneg (gapRate_pos _).le hg)
  have hd := tariff_pos (F := F) (θ := θ) (F.cost_pos.trans_le hC) w.val
  rw [discount,abs_of_pos (div_pos (tariff_pos F.cost_pos w.val) hd),
    div_le_iff₀ hd,one_mul]
  exact mul_le_mul (pow_le_pow_left₀ F.cost_pos.le hC _)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ hn)) (exp_pos _).le
      (pow_pos (F.cost_pos.trans_le hC) _).le

def reweight : Mass F u →L[ℝ] Mass F u :=
  N.push id (discount F C η θ) measurable_id measurable_discount zero_le_one
    (discount_le hC hθ)

theorem reweight_bound : ‖reweight (u := u) hC hθ‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem reweight_copy (w : Local F u) (hw : Plain w.val) :
    reweight hC hθ (copy C θ.val w) = point η w := by
  rw [← plain_copy η w hw,reweight,copy,copy,map_smul,N.push_dirac,smul_smul,
    discount,mul_div_cancel₀ _ (tariff_pos (F.cost_pos.trans_le hC) _).ne']
  rfl

theorem reweight_test (L : Table.Map (Local F u)) :
    ∃ P : Table.Map (Local F u), ∀ y, N.eval _ (reweight hC hθ y) L = N.eval _ y P :=
  ⟨N.pull id (discount F C η θ) measurable_id measurable_discount zero_le_one
    (discount_le hC hθ) L,fun _ => rfl⟩

open Mark (negative)
open Mark.Orbit (push)

theorem reweight_negative (x : Mass F u) :
    push negative (reweight hC hθ x) = reweight hC hθ (push negative x) := by
  apply N.ext
  intro L
  rw [Mark.Orbit.eval_push,reweight,N.eval_push,N.eval_push,Mark.Orbit.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  simp only [N.pull_apply,Mark.Orbit.pull_at,id_eq,Coordinate.turn_neg]
  rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
