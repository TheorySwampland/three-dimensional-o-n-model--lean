module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Physical

/-! Physical coordinates in the translating stress shell. The
source moves by the prescribed signed amount while all points beyond
seventy shell units remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open QFTInfra.Foundation QFTInfra.CFT
open Delete.Exterior.Shell (base base_inner base_outer base_smooth axis_le Control control)
open scoped Topology

variable {o v y z : Point 2} {r t A : ℝ}

def travel (o : Point 2) (r t : ℝ) (y : Point 2) :=
  o + r • y + (t * (1 - base y)) • axis (d := 2) 2

theorem origin (o : Point 2) (r t : ℝ) :
    travel o r t 0 = o + t • axis (d := 2) 2 := by
  simp [travel,base_inner (show ‖(0:Point 2)‖ ≤ 60 by simp)]

theorem stationary (o : Point 2) (r t : ℝ) (hy : 70 ≤ ‖y‖) :
    travel o r t y = o + r • y := by simp [travel,base_outer hy]

theorem travel_continuous (o : Point 2) (r t : ℝ) : Continuous (travel o r t) := by
  unfold travel
  exact ((continuous_const (y := o)).add
    ((continuous_const (y := r)).smul continuous_id)).add
    (((continuous_const (y := t)).mul
      ((continuous_const (y := (1:ℝ))).sub base_smooth.continuous)).smul
        (continuous_const (y := axis (d := 2) 2)))

theorem stable (h : Control (Point 2) A) (hr : 0 < r) (ht : |t| * A ≤ r/2)
    (o y z : Point 2) : (r/2) * dist y z ≤ dist (travel o r t y) (travel o r t z) := by
  have hv : ‖(t * (base z - base y)) • axis (d := 2) 2‖ ≤ r/2 * dist y z := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_sub_comm]
    refine (mul_le_of_le_one_right (by positivity) (axis_le _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (h.base y z) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht dist_nonneg
  have he : travel o r t y - travel o r t z =
      r • (y-z) + (t * (base z - base y)) • axis (d := 2) 2 := by
    unfold travel
    rw [add_sub_add_comm,add_sub_add_left_eq_sub,← smul_sub,← sub_smul,← mul_sub]
    rw [show (1-base y)-(1-base z) = base z - base y by ring]
  rw [dist_eq_norm (travel o r t y),he]
  have hn := norm_sub_le (r • (y-z) + (t * (base z - base y)) • axis (d := 2) 2)
    ((t * (base z - base y)) • axis (d := 2) 2)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr.le,← dist_eq_norm] at hn
  linarith only [hn,hv]

theorem near_origin (hr : 0 < r) (ht : |t| ≤ r) (o : Point 2) (hy : ‖y‖ ≤ 75) :
    dist (travel o r t y) o ≤ 76*r := by
  have hu : |1-base y| ≤ 1 := by
    rw [base,sub_sub_cancel]
    exact (abs_of_nonneg (Delete.Exterior.Shell.inner _).nonneg).trans_le
      (Delete.Exterior.Shell.inner _).le_one
  rw [travel,dist_eq_norm,add_right_comm,add_assoc,add_sub_cancel_left]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,Real.norm_eq_abs,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (by positivity) (axis_le _)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hu).trans ht))
    (mul_le_mul_of_nonneg_left hy hr.le)).trans_eq ?_
  ring

theorem travel_radius (hr : 0 < r) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ t ∈ Metric.ball (0:ℝ) δ, |t| ≤ r ∧
      ∀ o y z : Point 2, r/2 * dist y z ≤ dist (travel o r t y) (travel o r t z) := by
  obtain ⟨B,hB⟩ := control (Point 2)
  have hb := hB.nonneg
  refine ⟨min 1 (min r (r/2/(B+1))),by positivity,min_le_left ..,?_⟩
  intro t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp ht).2
  exact ⟨h₁.le,stable hB hr ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)).trans ((lt_div_iff₀ (by positivity)).mp h₂).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
