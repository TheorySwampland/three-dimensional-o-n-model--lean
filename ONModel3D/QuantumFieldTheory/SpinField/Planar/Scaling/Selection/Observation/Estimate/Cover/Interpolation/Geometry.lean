module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Shape
import Mathlib.Tactic.Linarith

/-! A single weight is active in a quarter-cell neighborhood of
each sampling point. Deeper inside a flat region, all stencils
of the active weights stay in that same region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

variable {a : Spacing} {p : Point 2} {M H : ℕ} {x y z : Site}

theorem point_norm (a : Spacing) (z : Site) : ‖point a z‖ = a.val * ‖z‖ :=
  norm_sample_site a z

theorem point_sub (a : Spacing) (x y : Site) :
    ‖point a x - point a y‖ = a.val * ‖x-y‖ := by
  rw [← dist_eq_norm,← dist_eq_norm]
  exact dist_sample_site a x y

theorem point_apart (a : Spacing) (h : x ≠ y) : a.val ≤ ‖point a x - point a y‖ := by
  rw [point_sub]
  refine le_mul_of_one_le_right a.property.le ?_
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (norm_le_pi_norm (x-y) i)
  rw [Int.norm_eq_abs,Pi.sub_apply]
  exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hi)))

theorem weight_other (h : x ≠ y) (hp : ‖p - point a y‖ ≤ a.val/4) :
    weight a x p = 0 := by
  apply weight_zero
  have ht := (point_apart a h).trans (norm_sub_le_norm_sub_add_norm_sub _ p _)
  rw [norm_sub_rev (point a x)] at ht
  linarith only [ht,hp]

theorem inside (hz : z ∈ box (M/4)) (ho : 8*H ≤ M)
    (hp : ‖p - point a z‖ ≤ 3*(a.val*H)/4) :
    ‖p‖ ≤ a.val * M := by
  have hh : 8*(H:ℝ) ≤ M := by exact_mod_cast ho
  have hb : 4*‖z‖ ≤ (M:ℝ) :=
    (mul_le_mul_of_nonneg_left (mem_box_norm.mp hz) (by norm_num : (0:ℝ) ≤ 4)).trans
      (by exact_mod_cast (show 4*(M/4) ≤ M by omega))
  have ht := norm_le_norm_sub_add p (point a z)
  rw [point_norm] at ht
  linarith only [ht,hp,mul_le_mul_of_nonneg_left hh a.property.le,
    mul_le_mul_of_nonneg_left hb a.property.le,mul_nonneg a.property.le
      (Nat.cast_nonneg (α := ℝ) M)]

theorem active_stencil (hH : 16 ≤ H) (hp : ‖p - point a z‖ ≤ 3*(a.val*H)/4)
    (hw : weight a x p ≠ 0) (hy : y - x ∈ box 3) :
    y - z ∈ box H := by
  have hh : (16:ℝ) ≤ H := by exact_mod_cast hH
  have hb : ‖y-x‖ ≤ 3 := by simpa only [Nat.cast_ofNat] using mem_box_norm.mp hy
  have ht := norm_sub_le_norm_sub_add_norm_sub (point a x) p (point a z)
  rw [point_sub,norm_sub_rev (point a x)] at ht
  rw [mem_box_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub y x z).trans ?_
  apply le_of_mul_le_mul_left _ a.property
  linarith only [mul_le_mul_of_nonneg_left hh a.property.le,hp,weight_radius hw,
    mul_le_mul_of_nonneg_left hb a.property.le,ht,show 0 < a.val from a.property]

theorem inner_neighborhood (hH : 16 ≤ H) (hp : ‖p - point a z‖ ≤ a.val * H / 2) :
    ∀ᶠ q in 𝓝 p, ‖q - point a z‖ ≤ 3*(a.val*H)/4 := by
  have ha : 0 < a.val := a.property
  have ht : 0 < H := by omega
  have hl : ‖p - point a z‖ < 3*(a.val*H)/4 := by
    linarith only [hp,show 0 < a.val * H by positivity]
  have hc : Continuous (fun q : Point 2 => ‖q - point a z‖) := by fun_prop
  exact ((hc.tendsto p).eventually_lt_const hl).mono fun _ hh => hh.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
