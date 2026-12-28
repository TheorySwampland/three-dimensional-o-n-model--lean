module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A finite comparison of split-angle and equal-angle forces by
rescaling the two outer quarters of a fourfold aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

/-- Distribute a fixed total turn between the two arcs. -/
def splitForce (F : ℝ → ℝ → ℝ) (u s : ℝ) := F (u * s) (u * (1 - s))

def mean (F : ℝ → ℝ → ℝ) (u : ℝ) := ∫ s in (0 : ℝ)..1, splitForce F u s

/-- At fixed radii each of the two turns increases the force. -/
structure Ordered (F : ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  mono : ∀ x y u v, 0 ≤ x → x ≤ u → u ≤ B → 0 ≤ y → y ≤ v → v ≤ B → F x y ≤ F u v
  integrable : ∀ b ∈ Ioc 0 B, IntervalIntegrable (splitForce F b) volume 0 1

variable {F : ℝ → ℝ → ℝ} {B b : ℝ}

namespace Ordered

theorem upper (h : Ordered F B) (hb : b ∈ Ioc 0 B) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    splitForce F b s ≤ F b b :=
  h.mono _ _ _ _ (mul_nonneg hb.1.le hs.1) (mul_le_of_le_one_right hb.1.le hs.2) hb.2
    (mul_nonneg hb.1.le (sub_nonneg.mpr hs.2))
    (mul_le_of_le_one_right hb.1.le (sub_le_self _ hs.1)) hb.2

theorem mean_le (h : Ordered F B) (hb : b ∈ Ioc 0 B) : mean F b ≤ F b b := by
  have hc := intervalIntegral.integral_mono_on zero_le_one (h.integrable _ hb)
    (intervalIntegrable_const (c := F b b)) (h.upper hb)
  simpa only [mean, intervalIntegral.integral_const, sub_zero, one_smul] using hc

private theorem side (h : Ordered F B) (hb : 0 < b) (hB : 4 * b ≤ B)
    {s v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hl : v ≤ 4 * s) (hr : 1 - v ≤ 4 * (1 - s)) :
    splitForce F b v ≤ splitForce F (4 * b) s := by
  refine h.mono _ _ _ _ (mul_nonneg hb.le hv.1) ?_ ?_
    (mul_nonneg hb.le (sub_nonneg.mpr hv.2)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hl hb.le]
  · exact (mul_le_of_le_one_right (by positivity) hs.2).trans hB
  · linarith only [mul_le_mul_of_nonneg_left hr hb.le]
  · exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hs.1)).trans hB

private theorem core (h : Ordered F B) (hb : 0 < b) (hB : 4 * b ≤ B)
    {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    F b b ≤ splitForce F (4 * b) s := by
  refine h.mono _ _ _ _ hb.le ?_ ?_ hb.le ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hs.1 hb.le]
  · exact (mul_le_of_le_one_right (by positivity) (by linarith only [hs.2])).trans hB
  · linarith only [mul_le_mul_of_nonneg_left hs.2 hb.le]
  · exact (mul_le_of_le_one_right (by positivity) (by linarith only [hs.1])).trans hB

/-- On the middle half of the fourfold turn both component turns
dominate b. On each outer quarter they dominate the entire original
split after rescaling that quarter onto [0,1]. Thus two adjacent
doublings suffice, with no information at smaller angles. -/
theorem fourfold (h : Ordered F B) (hb : 0 < b) (hB : 4 * b ≤ B) :
    0 ≤ F b b - mean F b ∧ F b b - mean F b ≤ 2 * (mean F (4 * b) - mean F b) := by
  have hm : b ∈ Ioc 0 B := ⟨hb, by linarith only [hb, hB]⟩
  have hf := h.integrable _ hm
  have h₄ := h.integrable (4 * b) ⟨by positivity, hB⟩
  have hi {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable (splitForce F (4 * b)) volume x y := by
    apply h₄.mono_set
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hx hy
  have hl : IntervalIntegrable (fun s => splitForce F b (4 * s)) volume 0 (1 / 4) := by
    simpa only [zero_div] using hf.comp_mul_left (c := 4)
  have hr : IntervalIntegrable (fun s => splitForce F b (4 * s - 3)) volume (3 / 4) 1 := by
    convert! (hf.comp_sub_right 3).comp_mul_left (c := 4) using 1 <;> norm_num
  have hq : (1 / 4 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hp : (3 / 4 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have lo := hi (left_mem_Icc.mpr zero_le_one) hq
  have mid := hi hq hp
  have up := hi hp (right_mem_Icc.mpr zero_le_one)
  have left := intervalIntegral.integral_mono_on hq.1 hl lo (by
    intro s hs
    rcases hs with ⟨h₁, h₂⟩
    exact h.side hb hB ⟨h₁, h₂.trans hq.2⟩ ⟨by linarith, by linarith⟩ le_rfl (by linarith))
  have right := intervalIntegral.integral_mono_on hp.2 hr up (by
    intro s hs
    rcases hs with ⟨h₁, h₂⟩
    exact h.side hb hB ⟨hp.1.trans h₁, h₂⟩ ⟨by linarith, by linarith⟩
      (by linarith) (by linarith))
  have center := intervalIntegral.integral_mono_on (by norm_num : (1/4 : ℝ) ≤ 3/4)
    (intervalIntegrable_const (c := F b b)) mid (fun _ hs => h.core hb hB hs)
  rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (4 : ℝ) ≠ 0)] at left
  rw [intervalIntegral.integral_comp_mul_sub _ (by norm_num : (4 : ℝ) ≠ 0)] at right
  rw [intervalIntegral.integral_const, smul_eq_mul] at center
  norm_num [smul_eq_mul] at left right
  refine ⟨sub_nonneg.mpr (h.mean_le hm), ?_⟩
  unfold mean
  linarith only [left, center, right,
    intervalIntegral.integral_add_adjacent_intervals lo mid,
    intervalIntegral.integral_add_adjacent_intervals (lo.trans mid) up]

end Ordered

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
