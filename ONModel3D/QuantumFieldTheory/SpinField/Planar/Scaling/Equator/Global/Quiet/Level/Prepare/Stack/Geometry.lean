module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Mirror
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The normal coordinate of a rotating half plane has derivative equal
to minus the radial coordinate. The resulting angular weight has mass one
at points further from the initial plane than the slab thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack

open Critical Filter MeasureTheory Set Real
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Margin (slabTime slabTime_mass slabTime_nonneg)
open Rigid.Special.Axis.Reading (event)
open scoped Topology Matrix

/-- Signed normal displacement from the plane at angle θ. -/
def offset (θ : ℝ) (x : Point 2) : ℝ := (tiltMatrix (-θ) *ᵥ x) 0

/-- Planar coordinates of the projection to the rotating plane. -/
def foot (θ : ℝ) (x : Point 2) : Plane := (event (tiltMatrix (-θ) *ᵥ x)).2

theorem offset_eq (θ : ℝ) (x : Point 2) : offset θ x = cos θ * x 0 - sin θ * x 2 := by
  rw [offset,tiltMatrix_zero,cos_neg,sin_neg,neg_mul,sub_eq_add_neg]

theorem foot_zero (θ : ℝ) (x : Point 2) : foot θ x 0 = x 1 :=
  tiltMatrix_one (-θ) x

theorem foot_one (θ : ℝ) (x : Point 2) : foot θ x 1 = sin θ * x 0 + cos θ * x 2 := by
  change (tiltMatrix (-θ) *ᵥ x) 2 = _
  rw [tiltMatrix_two,sin_neg,neg_neg,cos_neg]

theorem offset_continuous : Continuous fun p : ℝ × Point 2 => offset p.1 p.2 := by
  simp only [offset_eq]
  fun_prop

theorem foot_continuous : Continuous fun p : ℝ × Point 2 => foot p.1 p.2 := by
  have ht : Continuous fun p : ℝ × Point 2 => tiltMatrix (-p.1) *ᵥ p.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [tiltMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> fun_prop
  exact (event.continuous.comp ht).snd

theorem undo (θ : ℝ) (x : Point 2) :
    tiltMatrix θ *ᵥ (tiltMatrix (-θ) *ᵥ x) = x := by
  rw [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,Matrix.one_mulVec]

theorem project_zero (θ : ℝ) (x : Point 2) :
    x 0 - leafPoint θ (foot θ x) 0 = cos θ * offset θ x := by
  have he := congrFun (undo θ x) 0
  rw [tiltMatrix_zero] at he
  rw [leafPoint_zero]
  exact sub_eq_iff_eq_add.mpr he.symm

theorem project_two (θ : ℝ) (x : Point 2) :
    x 2 - leafPoint θ (foot θ x) 2 = -sin θ * offset θ x := by
  have he := congrFun (undo θ x) 2
  rw [tiltMatrix_two] at he
  rw [leafPoint_two]
  exact sub_eq_iff_eq_add.mpr he.symm

theorem dist_le_offset (θ : ℝ) (x : Point 2) :
    dist x (leafPoint θ (foot θ x)) ≤ |offset θ x| := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  fin_cases i
  · change |x 0 - leafPoint θ (foot θ x) 0| ≤ _
    rw [project_zero,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  · change |x 1 - leafPoint θ (foot θ x) 1| ≤ _
    rw [leafPoint,tiltMatrix_one,event_symm_one,foot_zero,sub_self,abs_zero]
    exact abs_nonneg _
  · change |x 2 - leafPoint θ (foot θ x) 2| ≤ _
    rw [project_two,abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

theorem offset_derivative (θ : ℝ) (x : Point 2) :
    HasDerivAt (fun a => offset a x) (-(foot θ x 1)) θ := by
  simp only [offset_eq,foot_one]
  convert ((hasDerivAt_cos θ).mul_const (x 0)).sub ((hasDerivAt_sin θ).mul_const (x 2)) using 1
  ring

/-- The angular weight of a thin time window. -/
def kernel (m : ℕ) (θ : ℝ) (x : Point 2) : ℝ := slabTime m (offset θ x) * foot θ x 1

theorem kernel_continuous (m : ℕ) (x : Point 2) : Continuous (fun θ => kernel m θ x) := by
  have hc : Continuous (fun θ => offset θ x) := by simp only [offset_eq]; fun_prop
  have hp : Continuous (fun θ => foot θ x 1) := by simp only [foot_one]; fun_prop
  exact ((slabTime_continuous m).comp hc).mul hp

variable {m : ℕ} {δ θ : ℝ} {x : Point 2}

theorem kernel_mass (h : tsupport (slabTime m) ⊆ Metric.ball 0 δ) (hx : δ ≤ x 0) :
    (∫ θ in 0..π, kernel m θ x) = 1 := by
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f' := fun θ => -(foot θ x 1)) (fun θ _ => offset_derivative θ x)
    (by simp only [foot_one]; fun_prop) (slabTime_continuous m)
  have hs : Function.support (slabTime m) ⊆ Ioc (-(x 0)) (x 0) := by
    intro s hs
    have ha := h (subset_tsupport _ hs)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha
    have hb := abs_lt.mp (ha.trans_le hx)
    exact ⟨hb.1,hb.2.le⟩
  rw [show offset 0 x = x 0 by simp [offset_eq],show offset π x = -(x 0) by simp [offset_eq],
    intervalIntegral.integral_symm (-(x 0)) (x 0),intervalIntegral.integral_eq_integral_of_support_subset hs,
    slabTime_mass] at he
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,neg_inj] at he
  exact he

theorem kernel_nonneg (h : tsupport (slabTime m) ⊆ Metric.ball 0 δ) (hx : δ ≤ x 0)
    (hθ : θ ∈ Icc 0 π) : 0 ≤ kernel m θ x := by
  by_cases hz : slabTime m (offset θ x) = 0
  · rw [kernel,hz,zero_mul]
  have ha := h (subset_tsupport _ hz)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha
  have hb : cos θ * offset θ x < x 0 := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans_lt (ha.trans_le hx)
  rw [← project_zero,leafPoint_zero,sub_lt_self_iff] at hb
  exact mul_nonneg (slabTime_nonneg m _)
    (pos_of_mul_pos_right hb (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack
