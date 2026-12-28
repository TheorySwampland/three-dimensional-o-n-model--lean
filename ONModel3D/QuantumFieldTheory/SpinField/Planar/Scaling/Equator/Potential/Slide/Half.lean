module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Gap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite error bounds for the primitive interpolation and integrated
same-sign work on a compact radius window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {F g : ℝ → ℝ → ℝ} {B u b d x y t : ℝ} {a : ℕ}

/-- Integral over the first half of the split-angle parameter. -/
def half (F : ℝ → ℝ → ℝ) (u : ℝ) :=
  ∫ s in (0 : ℝ)..(1 / 2), splitForce F u s

/-- Each half is bounded by one half of the equal-angle endpoint.
Using both sides avoids approximating either integral separately. -/
theorem Ordered.half_error (h : Ordered F B) (hu : u ∈ Ioc 0 B) :
    |2 * half F u - mean F u| ≤ F u u - mean F u := by
  have hi := h.integrable _ hu
  have hp : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have h₁ : IntervalIntegrable (splitForce F u) volume 0 (1 / 2) := by
    apply hi.mono_set
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hp
  have h₂ : IntervalIntegrable (splitForce F u) volume (1 / 2) 1 := by
    apply hi.mono_set
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hp (right_mem_Icc.mpr zero_le_one)
  have hl := intervalIntegral.integral_mono_on hp.1 h₁
    (intervalIntegrable_const (c := F u u)) (fun s hs =>
      h.upper hu s ⟨hs.1, hs.2.trans hp.2⟩)
  have hr := intervalIntegral.integral_mono_on hp.2 h₂
    (intervalIntegrable_const (c := F u u)) (fun s hs =>
      h.upper hu s ⟨hp.1.trans hs.1, hs.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hr
  unfold half mean
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  exact abs_le.mpr ⟨by linarith only [he, hr], by linarith only [hl]⟩

/-- Difference between the sliding primitive and the isolated one,
after normalizing by b. The common endpoint contribution cancels. -/
def offset (F : ℝ → ℝ → ℝ) (b d : ℝ) :=
  d * (2 * half F (2 * b) - mean F b)

theorem Secant.offset_le (h : Secant F g B t x y d)
    (hx : x ∈ band a) (hy : y ∈ band a) (hb : 0 < b) (hB : 8 * b ≤ B) :
    |offset F b d| ≤ jump g a b t / 2 + jump g a (2 * b) t + jump g a (4 * b) t := by
  have hp := mul_pos zero_lt_two hb
  have h₂ : 2 * b ≤ B := by linarith only [hB, hb]
  have hgap := h.force_error hx hy hp (by linarith only [hB])
  rw [show 2 * (2 * b) = 4 * b by ring] at hgap
  have hhalf := h.force.half_error ⟨hp, h₂⟩
  have hi : |d * (2 * half F (2 * b) - mean F (2 * b))| ≤
      jump g a (2 * b) t + jump g a (4 * b) t := by
    rw [abs_mul] at hgap ⊢
    exact (mul_le_mul_of_nonneg_left (hhalf.trans (le_abs_self _)) (abs_nonneg _)).trans hgap
  have hj := change_le h.order (fun _ hu => h.integrable _ hu a) hx hy hb h₂
  rw [← h.adjacent hx hy hb h₂] at hj
  unfold offset
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hi).1, (abs_le.mp hj).1],
    by linarith only [(abs_le.mp hi).2, (abs_le.mp hj).2]⟩

/-- Work is the difference of the normalized primitives at the two
endpoints. This controls it by three jumps even when the fixed second
radius lies inside the interval. -/
theorem work_le {F' : ℝ → ℝ → ℝ} {x' d' w : ℝ}
    (h : Secant F g B t x y d) (h' : Secant F' g B t x' y d')
    (hx : x ∈ band a) (hx' : x' ∈ band a) (hy : y ∈ band a)
    (hb : 0 < b) (hB : 8 * b ≤ B)
    (he : w = offset F b d - offset F' b d') :
    |w| ≤ jump g a b t + 2 * jump g a (2 * b) t + 2 * jump g a (4 * b) t := by
  rw [he]
  refine (abs_sub _ _).trans ?_
  linarith only [h.offset_le hx hy hb hB, h'.offset_le hx' hy hb hB]

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
