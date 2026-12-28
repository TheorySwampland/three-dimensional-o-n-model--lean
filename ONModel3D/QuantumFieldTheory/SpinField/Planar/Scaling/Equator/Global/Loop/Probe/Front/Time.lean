module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Definition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! Keep the upper straight edge fixed and move the lower edge with
the radius. A site below the fixed line then has one entry time in
the increasing family of rounded tubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)

variable {L r s t : ℝ} {z : ℂ}

/-- Horizontal distance to the interval of centers. -/
def span (L x : ℝ) := max 0 (max x (-(2*L) - x))

def time (L : ℝ) (z : ℂ) := (span L z.re ^ 2 + z.im^2) / (-(2*z.im))

theorem span_nonneg (L x : ℝ) : 0 ≤ span L x := le_max_left ..

theorem time_measurable (L : ℝ) : Measurable (time L) := by
  unfold time span
  fun_prop

theorem time_lt (hr : 0 < r) (L : ℝ) :
    z ∈ tube' r L ↔ z.im < 0 ∧ time L z < r := by
  have ht : (z + (r:ℂ)*Complex.I).re = z.re := by simp
  have hu : (z + (r:ℂ)*Complex.I).im = z.im + r := by simp
  rw [tube',mem_ofPred_eq,mem_tube,ht,hu,zero_add]
  have he : (|z.im+r| < r ∧ -(2*L)-chord r (z.im+r) < z.re ∧ z.re < chord r (z.im+r)) ↔
      |z.im+r| < r ∧ span L z.re < chord r (z.im+r) := by
    rw [span,max_lt_iff,max_lt_iff]
    constructor
    · rintro ⟨hy,hx,hx'⟩
      exact ⟨hy,chord_pos hy,hx',by linarith only [hx]⟩
    rintro ⟨hy,_,hx,hx'⟩
    exact ⟨hy,by linarith only [hx'],hx⟩
  rw [he,chord,Real.lt_sqrt (span_nonneg L _),time]
  constructor
  · rintro ⟨hy,hx⟩
    have h : z.im < 0 := by linarith only [(abs_lt.mp hy).2]
    exact ⟨h,(div_lt_iff₀ (by linarith : 0 < -(2*z.im))).mpr (by linarith only [hx])⟩
  rintro ⟨hy,hx⟩
  rw [div_lt_iff₀ (by linarith : 0 < -(2*z.im))] at hx
  exact ⟨by rw [← sq_lt_sq₀ (abs_nonneg _) hr.le,sq_abs]; linarith only [hx,sq_nonneg (span L z.re)],
    by linarith only [hx]⟩

def point (r φ : ℝ) : ℂ := Complex.mk (r*sin φ) (r*(cos φ-1))

theorem cos_below {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : cos φ < 1 := by
  rw [← cos_zero]
  exact strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ (Ioo_subset_Icc_self hφ) hφ.1

theorem point_re (hr : 0 < r) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : 0 < (point r φ).re :=
  mul_pos hr (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)

theorem point_im (hr : 0 < r) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : (point r φ).im < 0 :=
  mul_neg_of_pos_of_neg hr (sub_neg.mpr (cos_below hφ))

theorem time_point (hL : 0 ≤ L) (hr : 0 < r) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    time L (point r φ) = r := by
  have hx := point_re hr hφ
  have hy := point_im hr hφ
  have he : span L (point r φ).re = (point r φ).re := by
    rw [span,max_eq_left (by linarith only [hx,hL] :
      -(2*L) - (point r φ).re ≤ (point r φ).re),max_eq_right hx.le]
  rw [time,he,div_eq_iff (by linarith only [hy] : -(2*(point r φ).im) ≠ 0)]
  change (r*sin φ)^2 + (r*(cos φ-1))^2 = r * (-(2*(r*(cos φ-1))))
  linear_combination r^2 * sin_sq_add_cos_sq φ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
