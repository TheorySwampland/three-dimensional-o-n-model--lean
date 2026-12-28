module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Support

/-! Outside the fixed transition shell the corrected parameter agrees
with the original constant value. This support estimate is independent
of the positions and number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {x y z : E}

theorem base_inner (hy : ‖y‖ ≤ 60) : base y = 0 := by
  have hh : y ∈ Metric.closedBall (0:E) (inner E).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hy
  rw [base,(inner E).one_of_mem_closedBall hh,sub_self]

theorem base_outer (hy : 70 ≤ ‖y‖) : base y = 1 := by
  have hh : (inner E).rOut ≤ dist y (0:E) := by
    rw [dist_zero_right]
    exact hy
  rw [base,(inner E).zero_of_le_dist hh,sub_zero]

theorem base_outside (h : ‖y‖ ≤ 59 ∨ 71 ≤ ‖y‖) (S : Finset E) :
    cutoff S y = base y := by
  unfold cutoff
  rw [Finset.sum_eq_zero,add_zero]
  intro x _
  by_cases he : (1/8:ℝ)*radius S x ≤ dist y x
  · rw [correction,mask_far he,zero_mul]
  have hr : radius S x ≤ 1 := gap_le_one ..
  have ht := abs_norm_sub_norm_le y x
  rw [← dist_eq_norm,abs_le] at ht
  have hh : base x = base y := by
    rcases h with h|h
    · rw [base_inner (by linarith : ‖x‖ ≤ 60),base_inner (by linarith : ‖y‖ ≤ 60)]
    rw [base_outer (by linarith : 70 ≤ ‖x‖),base_outer (by linarith : 70 ≤ ‖y‖)]
  rw [correction,hh,sub_self,mul_zero]

theorem inside (h : ‖y‖ ≤ 59) (S : Finset E) : cutoff S y = 0 :=
  (base_outside (.inl h) S).trans (base_inner (by linarith))

theorem outside (h : 71 ≤ ‖y‖) (S : Finset E) : cutoff S y = 1 :=
  (base_outside (.inr h) S).trans (base_outer (by linarith))

def region (E : Type*) [NormedAddCommGroup E] : Set E := {y | 55 < ‖y‖ ∧ ‖y‖ < 75}

theorem gradient_outside (h : y ∉ region E) (S : Finset E) :
    fderiv ℝ (cutoff S) y = 0 := by
  by_cases hy : ‖y‖ < 59
  · have he : cutoff S =ᶠ[𝓝 y] fun _ => 0 :=
      ((continuous_norm.tendsto y).eventually_lt_const hy).mono fun _ hz =>
        inside (le_of_lt hz) S
    rw [he.fderiv_eq,fderiv_const_apply]
  have hb : 71 < ‖y‖ := lt_of_lt_of_le (by norm_num : (71:ℝ)<75)
    (le_of_not_gt (fun hh => h ⟨by linarith,hh⟩))
  have he : cutoff S =ᶠ[𝓝 y] fun _ => 1 :=
    ((continuous_norm.tendsto y).eventually_const_lt hb).mono fun _ hz =>
      outside (le_of_lt hz) S
  rw [he.fderiv_eq,fderiv_const_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
