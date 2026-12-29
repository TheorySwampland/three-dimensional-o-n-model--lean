module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Polar clipping of the two contact arms. The linear clip at twice the
angle is contained in this clip, which itself stays off the diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Polar

open Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {r v l : ℝ} {z : ℂ}

def left (r v l : ℝ) := Arm.Slot.front r v ∩ {z : ℂ | Real.sin l * ‖z‖ ≤ -z.re}

def right (r v l : ℝ) := Arm.Slot.back r v ∩ {z : ℂ | Real.sin l * ‖z‖ ≤ z.re}

theorem window_left (r v l : ℝ) : Sweep.Window (left r v l) :=
  ⟨(Arm.Slot.window_front r v).measurable.inter
    (measurableSet_le (measurable_const.mul measurable_norm) Complex.continuous_re.measurable.neg),
    (Arm.Slot.window_front r v).bounded.subset inter_subset_left⟩

theorem window_right (r v l : ℝ) : Sweep.Window (right r v l) :=
  ⟨(Arm.Slot.window_back r v).measurable.inter
    (measurableSet_le (measurable_const.mul measurable_norm) Complex.continuous_re.measurable),
    (Arm.Slot.window_back r v).bounded.subset inter_subset_left⟩

private theorem offset (hl : 0 ≤ l) (hu : l ≤ 1/2) (hy : |z.im| < r)
    (hx : 2*l*r ≤ |z.re|) : Real.sin l * ‖z‖ ≤ |z.re| := by
  have h := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add le_rfl hy.le)
  refine (mul_le_mul (Real.sin_le hl) h (norm_nonneg _) hl).trans ?_
  linarith only [hx,mul_le_mul_of_nonneg_right hu (abs_nonneg z.re)]

theorem left_sub (hr : 0 < r) (hl : 0 ≤ l) (hu : l ≤ 1/2) (v : ℝ) :
    Arm.Slot.left r v (2*l) ⊆ left r v l := by
  intro z hz
  have h : 2*l*r ≤ -z.re := le_neg.mpr hz.2
  refine ⟨hz.1,?_⟩
  have ho := offset hl hu hz.1.1.1 (h.trans (neg_le_abs _))
  rwa [abs_of_nonpos (by linarith only [h,mul_nonneg (mul_nonneg zero_le_two hl) hr.le]
    : z.re ≤ 0)] at ho

theorem right_sub (hr : 0 < r) (hl : 0 ≤ l) (hu : l ≤ 1/2) (v : ℝ) :
    Arm.Slot.right r v (2*l) ⊆ right r v l := by
  intro z hz
  have h : 2*l*r ≤ z.re := hz.2
  have ho := offset hl hu hz.1.1.1 (h.trans (le_abs_self _))
  rw [abs_of_nonneg ((mul_nonneg (mul_nonneg zero_le_two hl) hr.le).trans h)] at ho
  exact ⟨hz.1,ho⟩

private theorem outside (hl : 0 ≤ l) (hu : l ≤ 1/2) (hz : z ∉ Arm.Slot.D r) :
    Real.sin l * r ≤ Real.sin l * ‖z‖ := by
  rw [Arm.Slot.D,tube_singleton] at hz
  simp only [Complex.ofReal_zero,Metric.mem_ball,dist_zero_right,not_lt] at hz
  exact mul_le_mul_of_nonneg_left hz (Real.sin_nonneg_of_nonneg_of_le_pi hl
    (hu.trans (by linarith only [Real.two_le_pi])))

theorem left_far (_hr : 0 < r) (hl : 0 ≤ l) (hu : l ≤ 1/2) (h : z ∈ left r v l) :
    Real.sin l*r ≤ -z.re := (outside hl hu h.1.2).trans h.2

theorem right_far (_hr : 0 < r) (hl : 0 ≤ l) (hu : l ≤ 1/2) (h : z ∈ right r v l) :
    Real.sin l*r ≤ z.re := (outside hl hu h.1.2).trans h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Polar
end
