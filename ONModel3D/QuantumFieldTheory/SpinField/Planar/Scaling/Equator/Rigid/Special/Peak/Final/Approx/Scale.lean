module

import Mathlib.Tactic.Abel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Input
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the varying width at the fixed microscopic point.
After this dilation the test belongs to a compact family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

theorem origin_mem : origin ∈ suitable := by
  simp only [origin,suitable,mem_prod,mem_Icc,mem_closedBall,dist_zero_right,norm_zero]
  norm_num

theorem origin_eq (p : Point 2) : Source.Motion.form origin p = kernel 1 p := by
  simp only [Source.Motion.form,origin,one_pow,one_mul,one_smul]
  rw [localKernel_eq (by norm_num) (by simp [denominator,Source.quadratic,QFTInfra.Foundation.radius])]
  simp [path,denominator,Source.quadratic,QFTInfra.Foundation.radius]

namespace Data

variable (d : Data A h F b q)

include d

theorem rescale (z p : Point 2) :
    (h*b z)^3 * sample F b q h (z-(h*b z) • p) z = fiber F b q h z p := by
  let y := z-(h*b z) • p
  have hv : (h*b y)⁻¹ * (h*b z) = b z / b y := by
    have hp := d.positive
    have hy := d.regular y
    field_simp
  unfold sample fiber
  dsimp only [Source.Motion.form,input]
  rw [sub_sub_cancel,smul_smul,hv,one_mul,← mul_assoc,← mul_assoc,← mul_pow,mul_comm _ ((h*b y)⁻¹),hv]

theorem near (he : fiber F b q h z p ≠ 0 ∨ central F z p ≠ 0) :
    let y := z-(h*b z) • p
    nearby F y ∧ nearby F z ∧ ‖y-z‖ ≤ 12*h*A := by
  rcases he with he|he
  · rw [← d.rescale] at he
    have hv := right_ne_zero_of_mul he
    have hf := right_ne_zero_of_mul hv
    have hl := (d.support hv).2.1
    exact ⟨⟨_,_,hf,by simp⟩,⟨_,_,hf,by rw [norm_sub_rev]; exact hl.trans d.close⟩,hl⟩
  have hz' : nearby F z := ⟨_,_,right_ne_zero_of_mul he,by simp⟩
  have hh : ‖p‖ ≤ 1 := (lt_of_not_ge fun ha => (left_ne_zero_of_mul he)
    (Equator.Quiet.Profile.Insertion.kernel_zero one_pos ha)).le
  intro y
  have hl : ‖y-z‖ ≤ h*A := by
    rw [show y-z = -((h*b z) • p) by unfold y; abel,norm_neg,norm_smul,
      Real.norm_of_nonneg (mul_pos d.positive (d.regular z)).le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (d.upper z hz') d.positive.le)
      hh (norm_nonneg _) (mul_nonneg d.positive.le d.radius.le) |>.trans_eq (mul_one _)
  have hd : ‖y-z‖ ≤ 12*h*A := by linarith only [hl,norm_nonneg (y-z)]
  exact ⟨⟨z,z,right_ne_zero_of_mul he,hd.trans d.close⟩,hz',hd⟩

end Data

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
