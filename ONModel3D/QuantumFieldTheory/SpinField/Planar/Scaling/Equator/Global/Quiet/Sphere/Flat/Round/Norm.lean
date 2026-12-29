module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! On a ball the covariance form scales by the volume factor for
two integration variables and the homogeneity of the two-point kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Set Metric Real
open QFTInfra.Foundation (Point radius)
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {c Δ R : ℝ}

private def ballWindow (R : ℝ) : Point 2 → ℝ :=
  (closedBall (0:Point 2) (2*R)).indicator (fun _ => 1)

private def ballKernel (Δ R : ℝ) : Point 2 × Point 2 → ℝ :=
  Probe.product Δ (ballWindow R) (ballWindow R)

private theorem kernel_nonneg (Δ : ℝ) (x y : Point 2) : 0 ≤ Collision.powerKernel Δ x y :=
  rpow_nonneg (sqrt_nonneg _) _

private theorem ballKernel_nonneg (Δ R : ℝ) (x : Point 2 × Point 2) : 0 ≤ ballKernel Δ R x := by
  have hw (u : Point 2) : 0 ≤ ballWindow R u := indicator_nonneg (fun _ _ => zero_le_one) u
  exact mul_nonneg (mul_nonneg (kernel_nonneg Δ x.1 x.2) (hw x.1)) (hw x.2)

private theorem ballKernel_integrable (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (R : ℝ) :
    Integrable (ballKernel Δ R) := by
  let K := closedBall (0:Point 2) (2*R)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hm : Measurable (ballWindow R) := measurable_const.indicator hK.measurableSet
  have hi : Integrable (ballWindow R) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have he := Collision.integrable_envelope_of (f := ballWindow R) (g := ballWindow R)
    (p := 2*Δ) (by linarith only [hΔ.1]) (by linarith only [hΔ.2]) hi hi hm hm (C := 1)
    (fun y => by by_cases hy : y ∈ K <;> simp [ballWindow, K, hy])
  refine he.mono' (Measurable.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
  · unfold ballKernel Probe.product Collision.powerKernel
    rw [show Critical.Interaction.radius = (radius : Point 2 → ℝ) from rfl]
    have hk := Stress.Geometry.continuous_radius.measurable.comp (measurable_fst.sub measurable_snd :
      Measurable fun x : Point 2 × Point 2 => x.1-x.2)
    exact ((hk.pow_const _).mul (hm.comp measurable_fst)).mul (hm.comp measurable_snd)
  · rw [Real.norm_eq_abs,abs_of_nonneg (ballKernel_nonneg Δ R x)]
    have hw (u : Point 2) : 0 ≤ ballWindow R u := indicator_nonneg (fun _ _ => zero_le_one) u
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (kernel_le hΔ.1 x.1 x.2) (hw x.1)) (hw x.2)

private theorem ballKernel_dilate (hR : 0 < R) (x : Point 2 × Point 2) :
    ballKernel Δ R (R • x) = R^(-2*Δ) * ballKernel Δ 1 x := by
  have hc (u : Point 2) :
      R • u ∈ closedBall (0:Point 2) (2*R) ↔ u ∈ closedBall (0:Point 2) (2*1) := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
      mem_closedBall,dist_zero_right,mul_one,mul_comm (2:ℝ) R]
    exact mul_le_mul_iff_right₀ hR
  have hw (u : Point 2) : ballWindow R (R • u) = ballWindow 1 u := by
    unfold ballWindow
    by_cases h : u ∈ closedBall (0:Point 2) (2*1)
    · rw [indicator_of_mem ((hc u).mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (mt (hc u).mp h),indicator_of_notMem h]
  have hk (u v : Point 2) : Collision.powerKernel Δ (R • u) (R • v) =
      R^(-2*Δ)*Collision.powerKernel Δ u v := by
    rw [Collision.powerKernel,Collision.powerKernel,← smul_sub,
      Stress.Geometry.interaction_radius (R • (u-v)),Stress.Geometry.radius_smul hR.le,
      Real.mul_rpow hR.le (show 0 ≤ radius (u-v) from sqrt_nonneg _)]
    rfl
  change (Collision.powerKernel Δ (R • x.1) (R • x.2) * ballWindow R (R • x.1) *
    ballWindow R (R • x.2)) = _
  rw [hk,hw,hw,ballKernel,Probe.product]
  ring

private theorem ballKernel_scale (hR : 0 < R) :
    (∫ x, ballKernel Δ R x) = R^(2*(3-Δ)) * ∫ x, ballKernel Δ 1 x := by
  have hd : Module.finrank ℝ (Point 2 × Point 2) = 6 := by
    rw [Module.finrank_prod]
    simp [Point]
  let _ : (volume : Measure (Point 2 × Point 2)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2 × Point 2))
    (ballKernel Δ R) R (hR := hR.le)
  rw [hd,smul_eq_mul] at h
  calc
    _ = R^6 * ((R^6)⁻¹ * ∫ x, ballKernel Δ R x) := by
      rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 6 hR.ne'),one_mul]
    _ = R^6 * (R^(-2*Δ) * ∫ x, ballKernel Δ 1 x) := by
      rw [← h]
      simp_rw [ballKernel_dilate hR,integral_const_mul]
    _ = _ := by
      rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hR]
      congr 2
      norm_num
      ring

theorem valued_ball (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R B : ℝ}, 0 < R → 0 ≤ B → ∀ q : RealTest,
      (∀ x, ‖q x‖ ≤ B * (closedBall (0:Point 2) (2*R)).indicator (fun _ => 1) x) →
      ‖Probe.valued hu q‖ ≤ C * R^(3-Δ) * B := by
  let J := ∫ x, ballKernel Δ 1 x
  have hJ : 0 ≤ J := integral_nonneg (ballKernel_nonneg Δ 1)
  refine ⟨sqrt J,sqrt_nonneg _,fun {R B} hR hB q hq => ?_⟩
  have ha (x : Point 2 × Point 2) : ‖Probe.product Δ q q x‖ ≤ B^2*ballKernel Δ R x := by
    have hk := kernel_nonneg Δ x.1 x.2
    have he (u : Point 2) : 0 ≤ B*ballWindow R u := (norm_nonneg _).trans (hq u)
    calc
      _ = Collision.powerKernel Δ x.1 x.2 * ‖q x.1‖ * ‖q x.2‖ := by
        rw [Probe.product,norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg hk]
      _ ≤ Collision.powerKernel Δ x.1 x.2 * (B*ballWindow R x.1) * (B*ballWindow R x.2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hq _) hk) (hq _)
          (norm_nonneg _) (mul_nonneg hk (he _))
      _ = _ := by unfold ballKernel Probe.product; ring
  have hb : Integrable (fun x => B^2*ballKernel Δ R x) :=
    (ballKernel_integrable hΔ R).const_mul _
  have hc : Integrable (Probe.product Δ q q) := by
    refine hb.mono' (Measurable.aestronglyMeasurable ?_) (.of_forall ha)
    unfold Probe.product Collision.powerKernel
    rw [show Critical.Interaction.radius = (radius : Point 2 → ℝ) from rfl]
    have hk := Stress.Geometry.continuous_radius.measurable.comp (measurable_fst.sub measurable_snd :
      Measurable fun x : Point 2 × Point 2 => x.1-x.2)
    exact ((hk.pow_const _).mul (q.continuous.measurable.comp measurable_fst)).mul
      (q.continuous.measurable.comp measurable_snd)
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
  rw [← real_inner_self_eq_norm_sq,Probe.valued_inner]
  calc
    _ ≤ ∫ x, B^2*ballKernel Δ R x := integral_mono hc hb fun x =>
      (le_abs_self _).trans (ha x)
    _ = (sqrt J * R^(3-Δ) * B)^2 := by
      rw [integral_const_mul,ballKernel_scale hR,
        show 2*(3-Δ) = (3-Δ)*(2:ℝ) by ring, Real.rpow_mul hR.le, Real.rpow_two,
        mul_pow,mul_pow,sq_sqrt hJ]
      ring

theorem valued_radius (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R B : ℝ}, 0 < R → 0 ≤ B → ∀ q : RealTest,
      (∀ x, ‖q x‖ ≤ B * {x : Point 2 | radius x ≤ 2*R}.indicator (fun _ => 1) x) →
      ‖Probe.valued hu q‖ ≤ C * R^(3-Δ) * B := by
  obtain ⟨C,hC,h⟩ := valued_ball hu hΔ
  refine ⟨C,hC,fun {R B} hR hB q hq => h hR hB q fun x => (hq x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hB
  have hs : {x : Point 2 | radius x ≤ 2*R} ⊆ closedBall (0:Point 2) (2*R) := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    exact (Collision.norm_le_radius y).trans hy
  by_cases hrad : radius x ≤ 2*R
  · rw [indicator_of_mem hrad,indicator_of_mem (hs hrad)]
  · rw [indicator_of_notMem hrad]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
