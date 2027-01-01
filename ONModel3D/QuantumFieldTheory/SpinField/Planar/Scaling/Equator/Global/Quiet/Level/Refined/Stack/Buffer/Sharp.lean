module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Band
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quantitative decrease of the supporting slope on the full working band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Real Biarc
open Bow.Fan (Chart Steady Wide radialSize)
open Latitude (widths)
open Portal (pitch Tight above)
open Pencil (Band depth)
open scoped RealInnerProductSpace

variable {a u v r s j t m θ : ℝ}

private theorem rise (hu : Band u) (hv : Band v) (he : u < v) :
    85/100*(v-u) ≤ sin v-sin u := by
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope sin _ he continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  have h : Band t := ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩
  exact (mul_le_mul_of_nonneg_right h.cos_range.1 (sub_pos.mpr he).le).trans_eq
    ((eq_div_iff (sub_pos.mpr he).ne').mp hd)

private theorem depth_range (ha : a ∈ Ioc 0 (1/100:ℝ)) (hu : Band u) :
    depth a u ∈ Icc (44/100) (53/100) ∧ depth a u^2 = sin u^2-a^2 := by
  have hh := pow_le_pow_left₀ ha.1.le ha.2 2
  have hs := pow_le_pow_left₀ (by norm_num) hu.sin_range.1 2
  have hp : 0 ≤ depth a u := sqrt_nonneg _
  have hd : depth a u^2 = sin u^2-a^2 := sq_sqrt (by linarith only [hh,hs])
  refine ⟨⟨(sq_le_sq₀ (by norm_num) hp).mp (by linarith only [hd,hh,hs]),?_⟩,hd⟩
  exact (sqrt_le_sqrt (sub_le_self _ (sq_nonneg a))).trans
    ((sqrt_sq (by linarith only [hu.sin_range.1] : 0 ≤ sin u)).le.trans hu.sin_range.2)

theorem sharp (ha : a ∈ Ioc 0 (1/100:ℝ)) (hu : u ∈ Icc (48/100:ℝ) (53/100))
    (hv : v ∈ Icc (48/100:ℝ) (53/100)) (he : u < v) :
    v-u ≤ pitch a u - pitch a v := by
  change Band u at hu
  change Band v at hv
  obtain ⟨h₁,e₁⟩ := depth_range ha hu
  obtain ⟨h₂,e₂⟩ := depth_range ha hv
  have hp : 0 < depth a u := lt_of_lt_of_le (by norm_num) h₁.1
  have hq : 0 < depth a v := lt_of_lt_of_le (by norm_num) h₂.1
  have hd := sub_pos.mpr he
  have hy : 7/10*(v-u) ≤ depth a v-depth a u := by
    apply le_of_mul_le_mul_right _ (add_pos hq hp)
    have hs := mul_le_mul (rise hu hv he) (add_le_add hv.sin_range.1 hu.sin_range.1)
      (by norm_num) (by linarith only [hd,rise hu hv he])
    have ht := mul_le_mul_of_nonneg_left (add_le_add h₂.2 h₁.2)
      (show 0 ≤ 7/10*(v-u) by positivity)
    linarith only [hs,ht,e₁,e₂,hd]
  have hc := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ u by linarith only [hu.1])
    (show v ≤ π by linarith only [hv.2,pi_gt_three]) he.le
  have hi := mul_le_mul hv.cos_range.1 hy (by positivity)
    (by linarith only [hv.cos_range.1])
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul h₁.2 h₂.2 hq.le (by norm_num)) hd.le
  change v-u ≤ cos u/depth a u - cos v/depth a v
  field_simp
  linarith only [hi,hj,mul_le_mul_of_nonneg_right hc hq.le,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
