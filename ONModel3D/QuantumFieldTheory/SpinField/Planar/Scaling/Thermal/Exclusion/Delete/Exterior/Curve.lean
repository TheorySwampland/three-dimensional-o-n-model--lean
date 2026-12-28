module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Riesz

/-! The scalar heat transformation at one external point gives
an explicit inverted curve. At infinity it stays in a compact
neighborhood of the unit-time point, uniformly in the probe radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)

variable {P : Fiber} [CompleteSpace P.E] {ξ : ℝ → P.E}
    {T : ℝ → P.E →L[ℝ] P.E} {d b s t y : ℝ}

structure Curve (P : Fiber) [CompleteSpace P.E] (ξ : ℝ → P.E)
    (T : ℝ → P.E →L[ℝ] P.E) (d : ℝ) : Prop where
  unit : ContinuousAt ξ 1
  pull : ∀ t > (0:ℝ), ∀ a > (0:ℝ),
    adjoint (T t) (ξ a) = ((2*t)^d * (a+2*t)^(-(2*d))) • ξ (a/(a+2*t))

def curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : ℝ → E)
    (d b u : ℝ) := ((2*b)^d * (1+b*u)^(-(2*d))) • ξ ((1-b*u)/(1+b*u))

theorem Curve.normalized (h : Curve P ξ T d) (hb : 0 < b) (hs : 0 < s) (hy : b*s < y) :
    adjoint (T (b*s)) (y^(2*d) • ξ (y-b*s)) = s^d • curve ξ d b (s/y) := by
  have ht := mul_pos hb hs
  have hp := ht.trans hy
  have hl : 0 < 1 + b*(s/y) := by positivity
  have he : (y-b*s)/(y-b*s+2*(b*s)) = (1-b*(s/y))/(1+b*(s/y)) := by
    have h' : 0 < y-b*s+2*(b*s) := by linarith
    field_simp
    ring
  rw [map_smul,h.pull _ ht _ (sub_pos.mpr hy),he,curve,smul_smul,smul_smul,
    show y-b*s+2*(b*s) = y*(1+b*(s/y)) by field_simp; ring,
    show 2*(b*s) = s*(2*b) by ring,Real.mul_rpow hs.le (by positivity),
    Real.mul_rpow hp.le hl.le,Real.rpow_neg hp.le]
  congr 1
  field_simp

theorem Curve.limit (h : Curve P ξ T d) (b : ℝ) :
    ContinuousAt (curve ξ d b) 0 := by
  have h₁ : Tendsto (fun u : ℝ => 1+b*u) (𝓝 0) (𝓝 1) := by
    simpa only [mul_zero,add_zero] using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_mul b |>.const_add 1
  have h₂ : Tendsto (fun u : ℝ => 1-b*u) (𝓝 0) (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_mul b |>.const_sub 1
  have hr := h₂.div h₁ one_ne_zero
  rw [div_one] at hr
  unfold ContinuousAt curve
  simp only [mul_zero,add_zero,sub_zero,div_one]
  exact ((h₁.rpow_const (Or.inl one_ne_zero)).const_mul _).smul (h.unit.tendsto.comp hr)

theorem Curve.converges (h : Curve P ξ T d) (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun y : ℝ => adjoint (T (b*s)) (y^(2*d) • ξ (y-b*s))) atTop
      (𝓝 (s^d • curve ξ d b 0)) := by
  have hr : Tendsto (fun y : ℝ => s/y) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul s
  refine (((h.limit b).tendsto.comp hr).const_smul (s^d)).congr' ?_
  filter_upwards [eventually_gt_atTop (b*s)] with y hy
  exact (h.normalized hb hs hy).symm

theorem Curve.bound (h : Curve P ξ T d) (hb : 0 < b) :
    ∃ B > (0:ℝ), ∃ L > b, ∀ s > (0:ℝ), ∀ y : ℝ, L*s < y →
      ‖adjoint (T (b*s)) (y^(2*d) • ξ (y-b*s))‖ ≤ B * s^d := by
  have ht := ((h.limit b).tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))).norm
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually_le_const (lt_add_one _))
  refine ⟨‖curve ξ d b 0‖+1,by positivity,max R (b+1),
    lt_max_of_lt_right (lt_add_one _),fun s hs y hy => ?_⟩
  have h₁ := (lt_max_of_lt_right (lt_add_one b) : b < max R (b+1))
  have h₂ := hR (y/s) ((le_max_left _ _).trans ((lt_div_iff₀ hs).mpr hy).le)
  rw [h.normalized hb hs ((mul_lt_mul_of_pos_right h₁ hs).trans hy),
    norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos hs _).le,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs _).le
  simpa only [Function.comp_apply,inv_div] using h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
