module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Circle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coefficients of a moving cap drift slowly while its threshold decreases at a definite rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

theorem loss_difference (ha : Small a) (hu : Band u) (hv : Band v) :
    |loss a u-loss a v| ≤ 8*a^2*|u-v| := by
  have he : (loss a u-loss a v)*(depth a u + depth a v) =
      -(loss a u + loss a v)*(sin u-sin v) := by
    unfold loss
    linarith only [ha.depth_sq hu,ha.depth_sq hv]
  have hp : 1/2 ≤ depth a u+depth a v := by
    linarith only [(ha.depth_bounds hu).1,(ha.depth_bounds hv).1]
  have hh := congrArg abs he
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (add_nonneg (ha.loss_bounds hu).1
    (ha.loss_bounds hv).1),abs_of_nonneg (by linarith only [hp] :
      0 ≤ depth a u+depth a v)] at hh
  have hx := mul_le_mul (add_le_add (ha.loss_bounds hu).2 (ha.loss_bounds hv).2)
    (abs_sin_sub_sin_le u v) (abs_nonneg _) (by positivity)
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hp (abs_nonneg (loss a u-loss a v))]

private theorem scaled_difference (ha : Small a) (hu : Band u) (hv : Band v)
    (he : u-r = v-s) {f : ℝ → ℝ} (hf : |f r| ≤ 1) (hfs : |f r-f s| ≤ |r-s|) :
    |loss a u*f r-loss a v*f s| ≤ (1/10000)*|r-s| := by
  have hl := loss_difference ha hu hv
  rw [show u-v = r-s by linarith only [he]] at hl
  have ht := abs_add_le ((loss a u-loss a v)*f r) (loss a v*(f r-f s))
  rw [show (loss a u-loss a v)*f r + loss a v*(f r-f s) = loss a u*f r-loss a v*f s by ring,
    abs_mul,abs_mul,abs_of_nonneg (ha.loss_bounds hv).1] at ht
  linarith only [ht,mul_le_mul hl hf (abs_nonneg _) (by positivity),
    mul_le_mul (ha.loss_bounds hv).2 hfs (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right ha.squared (abs_nonneg (r-s)),abs_nonneg (r-s)]

theorem cosine_difference (hu : Band u) (hv : Band v) (he : u < v) :
    cos u-cos v ∈ Icc (45/100*(v-u)) (53/100*(v-u)) := by
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope cos _ he continuous_cos.continuousOn
    (fun x _ => hasDerivAt_cos x)
  have h : Band t := ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩
  have hm := (eq_div_iff (sub_pos.mpr he).ne').mp hd
  constructor <;> linarith only [hm,
    mul_le_mul_of_nonneg_right h.sin_range.1 (sub_pos.mpr he).le,
    mul_le_mul_of_nonneg_right h.sin_range.2 (sub_pos.mpr he).le]

theorem variation (d : Plane a r u) (e : Plane a s v) (he : u-r = v-s) (hr : r < s) :
    |axis a r u-axis a s v| ≤ 1/10000*(s-r) ∧
    |tilt a r u-tilt a s v| ≤ 1/10000*(s-r) ∧
    44/100*(s-r) ≤ floorAt a u-floorAt a v := by
  have h₁ := scaled_difference d.small d.angle e.angle he
    (abs_sin_le_one r) (abs_sin_sub_sin_le r s)
  have h₂ := scaled_difference d.small d.angle e.angle he
    (abs_cos_le_one r) (abs_cos_sub_cos_le r s)
  rw [abs_of_neg (sub_neg.mpr hr),neg_sub] at h₁ h₂
  rw [axis_eq,axis_eq,tilt_eq,tilt_eq,he,sub_sub_sub_cancel_left,add_sub_add_left_eq_sub,
    abs_sub_comm (loss a v * sin s)]
  have hd : u < v := by linarith only [he,hr]
  have hu := (cosine_difference d.angle e.angle hd).1
  rw [show v-u = s-r by linarith only [he]] at hu
  refine ⟨h₁,h₂,?_⟩
  unfold floorAt
  linarith only [mul_le_mul d.small.level_bounds.1 hu (by linarith only [hr])
    (by linarith only [d.small.level_bounds.1]),hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
