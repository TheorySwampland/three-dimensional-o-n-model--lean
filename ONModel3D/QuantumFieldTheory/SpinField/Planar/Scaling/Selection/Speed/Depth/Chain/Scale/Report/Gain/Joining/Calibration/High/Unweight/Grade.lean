module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Tilt a local measure by the inverse mark weight. Every normal
measure is a norm limit of measures of this form, with a common
cutoff usable on any finite collection of inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot Filter Letter.Period.Magnetic
open scoped Topology

variable {κ : Type} {F : Frame κ} {u a : ℝ} (ha : 1 ≤ a)

abbrev depth (w : Local F u) := count w.val.2

theorem measurable_depth : Measurable (depth : Local F u → ℕ) :=
  (measurable_family (fun _ => measurable_count) :
    Measurable (fun x : Family => count x.2)).comp measurable_subtypeVal

include ha in
theorem mark_bound (w : Local F u) : |(a⁻¹)^depth w| ≤ 1 := by
  have hp := one_pos.trans_le ha
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)

include ha in
theorem cut_bound (n : ℕ) (w : Local F u) : |a^min n (depth w)| ≤ a^n := by
  have hp := one_pos.trans_le ha
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ ha (min_le_left _ _)

def tilt : Mass F u →L[ℝ] Mass F u :=
  N.push id (fun w => (a⁻¹)^depth w) measurable_id
    ((measurable_marks a⁻¹).comp measurable_subtypeVal) zero_le_one (mark_bound ha)

def cutoff (n : ℕ) : Mass F u →L[ℝ] Mass F u :=
  N.push id (fun w => a^min n (depth w)) measurable_id
    ((measurable_from_nat (f := fun j => a^min n j)).comp measurable_depth)
    (pow_nonneg (zero_le_one.trans ha) _) (cut_bound ha n)

theorem tilt_point (η : Wide) (w : Local F u) :
    tilt ha (point η w) = atom a η w := by
  rw [point,map_smul,tilt,N.push_dirac,atom,point,smul_comm]
  rfl

theorem tested_tilt (L : Table.Map (Local F u)) :
    Initial.Tested (fun x => N.eval _ (tilt ha x) L) := by
  unfold tilt
  simp only [N.eval_push]
  exact ⟨_,fun _ => rfl⟩

theorem tilt_limit (μ : Mass F u) : Tendsto (fun n => tilt ha (cutoff ha n μ)) atTop (𝓝 μ) := by
  let P := fun n => (N.pull id (fun w : Local F u => a^min n (depth w)) measurable_id
    ((measurable_from_nat (f := fun j => a^min n j)).comp measurable_depth)
    (pow_nonneg (zero_le_one.trans ha) _) (cut_bound ha n)).comp
    (N.pull id (fun w => (a⁻¹)^depth w) measurable_id
      ((measurable_marks a⁻¹).comp measurable_subtypeVal) zero_le_one (mark_bound ha))
  have hp := one_pos.trans_le ha
  have he (n : ℕ) (f : Table.Map (Local F u)) (w : Local F u) :
      P n f w = a^min n (depth w) / a^depth w * f w := by
    change a^min n (depth w) * ((a⁻¹)^depth w * f w) = _
    rw [inv_pow,div_eq_mul_inv,mul_assoc]
  refine recover_norm P (fun n f => ?_) (fun w => ?_) μ _ (fun _ _ => rfl)
  · refine (Table.norm_le (norm_nonneg f)).mpr fun w => ?_
    rw [he,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ ha (min_le_right _ _)))).trans
      (Table.norm_eval_le f w)
  filter_upwards [eventually_ge_atTop (depth w)] with n hn f
  refine (he n f w).trans ?_
  rw [min_eq_right hn,div_self (by positivity),one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
