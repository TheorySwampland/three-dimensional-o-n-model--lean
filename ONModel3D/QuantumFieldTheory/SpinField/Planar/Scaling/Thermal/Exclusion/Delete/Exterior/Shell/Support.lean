module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Mask
public import Mathlib.Tactic.Push

/-! The correction supports of distinct stress labels are disjoint.
On each protected ball the corrected parameter is constant at the
prescribed value of that label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {x y z : E}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem separated (hx : x ∈ S) (hz : z ∈ S) (hne : z ≠ x)
    (h : dist y x ≤ (1/8:ℝ)*radius S x) :
    (1/8:ℝ)*radius S z < dist y z := by
  have hr := radius_le hz hne
  have hr' := radius_le hx hne.symm
  rw [dist_comm z x] at hr'
  have ht := dist_triangle x y z
  rw [dist_comm x y] at ht
  linarith [radius_pos S x]

theorem cutoff_single (hx : x ∈ S) (h : dist y x ≤ (1/8:ℝ)*radius S x) :
    cutoff S y = base y + correction S x y := by
  unfold cutoff
  rw [Finset.sum_eq_single_of_mem x hx]
  intro z hz hne
  rw [correction,mask_far (separated hx hz hne h).le,zero_mul]

theorem cutoff_near (hx : x ∈ S) (h : dist y x ≤ fraction * radius S x) :
    cutoff S y = base x := by
  have ht := mul_le_mul_of_nonneg_right (by norm_num [fraction] : fraction ≤ (1/8:ℝ))
    (radius_pos S x).le
  rw [cutoff_single hx (h.trans ht),correction,mask_near h,one_mul]
  linarith

theorem cutoff_constant (hx : x ∈ S) (h : dist y x < fraction * radius S x) :
    cutoff S =ᶠ[𝓝 y] fun _ => base x := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr h)] with z hz
  exact cutoff_near hx (Metric.mem_ball.mp hz).le

theorem cutoff_zero (h : ¬ Admits fraction S y) :
    fderiv ℝ (cutoff S) y = 0 := by
  unfold Admits at h
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  rw [(cutoff_constant hx h).fderiv_eq,fderiv_const_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
