module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fourfold comparison with an integrable loss

The original split pays its error on the original parameter interval.
On the central half, the two turns already dominate the equal pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Quarter

open MeasureTheory Set Potential.Slide

variable {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {b D : ℝ}

private theorem side (hb : 0 < b)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u v, b*t ≤ u → b*(1-t) ≤ v → u ≤ 4*b → v ≤ 4*b →
      G t ≤ F u v)
    {s t : ℝ} (hs₀ : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hl : t ≤ 4*s) (hr : 1-t ≤ 4*(1-s)) : G t ≤ splitForce F (4*b) s := by
  refine hs t ht _ _ ?_ ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hl hb.le]
  · linarith only [mul_le_mul_of_nonneg_left hr hb.le]
  · exact mul_le_of_le_one_right (by positivity) hs₀.2
  · exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hs₀.1)

theorem comparison (hb : 0 < b) (hi : IntervalIntegrable (splitForce F (4*b)) volume 0 1)
    (hg : IntervalIntegrable G volume 0 1)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u v, b*t ≤ u → b*(1-t) ≤ v → u ≤ 4*b → v ≤ 4*b →
      G t ≤ F u v)
    (hm : ∀ u v, b ≤ u → b ≤ v → u ≤ 4*b → v ≤ 4*b → D ≤ F u v) :
    D + (∫ t in (0:ℝ)..1, G t) ≤ 2 * mean F (4*b) := by
  have hj {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (splitForce F (4*b)) volume x y := by
    apply hi.mono_set
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hx hy
  have hl : IntervalIntegrable (fun s => G (4*s)) volume 0 (1/4) := by
    simpa only [zero_div] using hg.comp_mul_left (c := 4)
  have hr : IntervalIntegrable (fun s => G (4*s-3)) volume (3/4) 1 := by
    convert! (hg.comp_sub_right 3).comp_mul_left (c := 4) using 1 <;> norm_num
  have h₁ : (1/4:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h₃ : (3/4:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have lo := hj (left_mem_Icc.mpr zero_le_one) h₁
  have mid := hj h₁ h₃
  have up := hj h₃ (right_mem_Icc.mpr zero_le_one)
  have left := intervalIntegral.integral_mono_on_of_le_Ioo h₁.1 hl lo (by
    intro s h
    exact side hb hs ⟨h.1.le,h.2.le.trans h₁.2⟩
      ⟨by linarith only [h.1],by linarith only [h.2]⟩ le_rfl (by linarith))
  have right := intervalIntegral.integral_mono_on_of_le_Ioo h₃.2 hr up (by
    intro s h
    exact side hb hs ⟨h₃.1.trans h.1.le,h.2.le⟩
      ⟨by linarith only [h.1],by linarith only [h.2]⟩ (by linarith) (by linarith))
  have center := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ) ≤ 3/4)
    (intervalIntegrable_const (c := D)) mid (by
      intro s h
      refine hm _ _ ?_ ?_ ?_ ?_
      · linarith only [mul_le_mul_of_nonneg_left h.1 hb.le]
      · linarith only [mul_le_mul_of_nonneg_left h.2 hb.le]
      · exact mul_le_of_le_one_right (by positivity) (h.2.trans h₃.2)
      · exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (h₁.1.trans h.1)))
  rw [intervalIntegral.integral_comp_mul_left G (by norm_num : (4:ℝ) ≠ 0)] at left
  rw [intervalIntegral.integral_comp_mul_sub G (by norm_num : (4:ℝ) ≠ 0)] at right
  rw [intervalIntegral.integral_const,smul_eq_mul] at center
  norm_num [smul_eq_mul] at left right
  unfold mean
  linarith only [left,center,right,intervalIntegral.integral_add_adjacent_intervals lo mid,
    intervalIntegral.integral_add_adjacent_intervals (lo.trans mid) up]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Quarter
end
