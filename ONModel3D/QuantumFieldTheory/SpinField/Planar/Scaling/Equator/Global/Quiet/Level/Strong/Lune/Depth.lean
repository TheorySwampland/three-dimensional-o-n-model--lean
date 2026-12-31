module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Chart
import Mathlib.Tactic.Linarith

/-! Use radial distance to the two circles for the depth,
and the real coordinate for the cut. At fixed latitude center
the radial depth increases at every planar point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Latitude (belt widths)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius radius_pos radius_strict)
open Physical (thickness)
open scoped Pointwise

variable {θ r s t e b w h l a : ℝ} {z : ℝ × ℝ} {x y : ℂ}

open Strong.Opening (Rising)

def depth (z : ℝ × ℝ) (x : ℂ) := min (‖x‖-innerRadius z) (outerRadius z-‖x‖)

theorem depth_pos : 0 < depth z x ↔ x ∈ annulus z := by
  rw [depth,lt_min_iff,sub_pos,sub_pos,annulus_mem]

theorem depth_eq (z : ℝ × ℝ) : annulus z = {x | 0 < depth z x} :=
  Set.ext fun _ => depth_pos.symm

theorem depth_bound (hz : z ∈ patch) (h : 0 ≤ depth z x) : ‖x‖ ≤ 48 := by
  have h' := (le_min_iff.mp h).2
  linarith only [h',upper_bound hz]

theorem depth_lip (z : ℝ × ℝ) : LipschitzWith 1 (depth z) := by
  have hn : LipschitzWith 1 (fun x : ℂ => ‖x‖) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq,dist_eq_norm]
    simpa using abs_norm_sub_norm_le x y
  have hh : LipschitzWith 1 (fun x : ℂ => outerRadius z - ‖x‖) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,← Real.dist_eq]
    exact hn.dist_le_mul x y
  unfold depth
  simpa only [max_self] using (Strong.Opening.lip_shift hn (innerRadius z)).min hh

theorem rises (ht : θ ∈ belt) : Rising widths (fun r => depth (θ,r)) where
  continuous _ _ := (depth_lip _).continuous
  bounded r _ := by
    rw [← depth_eq,Refined.Table.annulus]
    exact isBounded_ball.subset sdiff_subset
  grows r hr s hs h x := by
    unfold depth
    exact lt_min ((min_le_left _ _).trans_lt (sub_lt_sub_left (lower_strict ht hr hs h) _))
      ((min_le_right _ _).trans_lt (sub_lt_sub_right (upper_strict ht hr hs h) _))

theorem horizontal : LipschitzWith 1 Complex.re := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [Real.dist_eq,← Complex.sub_re,dist_eq_norm]
  simpa using Complex.abs_re_le_norm (x-y)

theorem regular (hw : 0 < w) (hx : |x.re| ≤ w) :
    x ∈ closure {y : ℂ | |y.re| < w} := by
  rcases lt_or_eq_of_le hx with h|h
  · exact subset_closure h
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let d := min (ε/2) (w/2)
  have hd : 0 < d := lt_min (half_pos hε) (half_pos hw)
  have hl : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hu : d < w := (min_le_right _ _).trans_lt (half_lt_self hw)
  rcases (abs_eq hw.le).mp h with h|h
  · refine ⟨x-d,show |(x-d).re| < w from ?_,?_⟩
    · rw [Complex.sub_re,Complex.ofReal_re,h,abs_of_pos (sub_pos.mpr hu)]
      exact sub_lt_self _ hd
    rw [dist_eq_norm,sub_sub_cancel,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact hl
  refine ⟨x+d,show |(x+d).re| < w from ?_,?_⟩
  · rw [Complex.add_re,Complex.ofReal_re,h,abs_of_neg (by linarith only [hu] : -w+d < 0)]
    linarith only [hd]
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hd.le]
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
