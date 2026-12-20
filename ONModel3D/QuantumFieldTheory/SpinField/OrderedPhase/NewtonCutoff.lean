/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team

SPDX-License-Identifier: Apache-2.0
Adapted from lean-dojo/PDEAtlas, commit 31093401370ba22116568624ad96f6999631386e,
PDE/Analysis/Calculus/EuclideanBall.lean, lines 69–406 and 434–453.
The ball is centered at the origin of real Euclidean three-space. The
coordinate derivatives and ball integrals use NewtonSpace. Both scalar
derivative calculations use Mathlib in place of the upstream CAS tactic.
-/

module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Integration by parts with the square of the positive part of
`a - ‖x‖²`. Differentiating in `a` gives the radial cutoff identity.
The derivative in the radius is obtained by setting `a = r²`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton

open Filter MeasureTheory Set
open scoped Topology

private def sqPosPart (s : ℝ) : ℝ :=
  if 0 < s then s ^ 2 else 0

private theorem sqPosPart_eq (s : ℝ) :
    sqPosPart s = (max s 0) ^ 2 := by
  by_cases hs : 0 < s
  · simp [sqPosPart, hs, max_eq_left hs.le]
  · have hs' : s ≤ 0 := le_of_not_gt hs
    simp [sqPosPart, hs, max_eq_right hs']

private theorem hasDerivAt_sqPosPart (s : ℝ) :
    HasDerivAt sqPosPart (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hevent : sqPosPart =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with z hz
      have hzlt : z < 0 := Set.mem_Iio.mp hz
      simp [sqPosPart, not_lt.mpr hzlt.le]
    have h := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hevent
    simpa [max_eq_right hs.le] using h
  · rw [show 2 * max (0 : ℝ) 0 = 0 by simp,
      hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine Filter.tendsto_congr' ?_ |>.mpr tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzlt : z < 0 := Set.mem_Iio.mp hz
      simp [_root_.slope, sqPosPart, not_lt.mpr hzlt.le]
    · refine Filter.tendsto_congr' ?_ |>.mpr
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzgt : 0 < z := Set.mem_Ioi.mp hz
      simp [_root_.slope, sqPosPart, hzgt, hzgt.ne', pow_two]
  · have hevent : sqPosPart =ᶠ[𝓝 s] fun z ↦ z ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs] with z hz
      have hzgt : 0 < z := Set.mem_Ioi.mp hz
      simp [sqPosPart, hzgt]
    have h := (hasDerivAt_pow 2 s).congr_of_eventuallyEq hevent
    simpa [max_eq_left hs.le, pow_one, mul_comm] using h

private theorem contDiff_sqPosPart :
    ContDiff ℝ 1 sqPosPart := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_sqPosPart s).differentiableAt, ?_⟩
  have hderiv : deriv sqPosPart = fun s ↦ 2 * max s 0 := by
    funext s
    exact (hasDerivAt_sqPosPart s).deriv
  rw [hderiv]
  fun_prop

private def quadraticBallCutoff (a : ℝ) (x : Space) : ℝ :=
  sqPosPart (a - ‖x‖ ^ 2)

private theorem contDiff_quadraticBallCutoff (a : ℝ) :
    ContDiff ℝ 1 (quadraticBallCutoff a) := by
  apply contDiff_sqPosPart.comp
  exact contDiff_const.sub (contDiff_id.norm_sq ℝ)

private theorem outside_cutoff {x : Space} {a : ℝ} (ha : 0 ≤ a)
    (hx : x ∉ Metric.closedBall (0 : Space) (a + 1)) : a ≤ ‖x‖ ^ 2 := by
  rw [Metric.mem_closedBall, not_le, dist_zero_right] at hx
  nlinarith

private theorem hasCompactSupport_quadraticBallCutoff {a : ℝ} (ha : 0 ≤ a) :
    HasCompactSupport (quadraticBallCutoff a) :=
  .intro (isCompact_closedBall 0 (a + 1)) fun _ hx ↦ by
    simp [quadraticBallCutoff, sqPosPart, not_lt.mpr (sub_nonpos.mpr (outside_cutoff ha hx))]

private theorem hasCompactSupport_ballPosPart {a : ℝ} (ha : 0 ≤ a) :
    HasCompactSupport (fun x : Space ↦ max (a - ‖x‖ ^ 2) 0) :=
  .intro (isCompact_closedBall 0 (a + 1)) fun _ hx ↦
    max_eq_right (sub_nonpos.mpr (outside_cutoff ha hx))

private theorem fderiv_quadraticBallCutoff_apply (a : ℝ) (x v : Space) :
    fderiv ℝ (quadraticBallCutoff a) x v =
      -4 * max (a - ‖x‖ ^ 2) 0 * inner ℝ x v := by
  let q : Space → ℝ := fun y ↦ a - ‖y‖ ^ 2
  have hq := (hasFDerivAt_const (x := x) a).sub (hasFDerivAt_id x).norm_sq
  have hs := hasDerivAt_sqPosPart (q x)
  have hfd := (hs.hasFDerivAt.comp x hq).fderiv
  rw [show quadraticBallCutoff a = sqPosPart ∘ q by rfl, hfd]
  simp [ContinuousLinearMap.comp_apply, q]
  ring

private theorem quadraticBallCutoff_integral_partial
    (F : Space → ℝ) (hF : ContDiff ℝ 1 F) {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) :
    (∫ x, quadraticBallCutoff a x * slope F i x) =
      4 * ∫ x, max (a - ‖x‖ ^ 2) 0 * (F x * x i) := by
  let w := quadraticBallCutoff a
  have hw : ContDiff ℝ 1 w := contDiff_quadraticBallCutoff a
  have hwSupp : HasCompactSupport w := hasCompactSupport_quadraticBallCutoff ha
  have hDF : Continuous (fun x ↦ fderiv ℝ F x (axis i)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDw : Continuous (fun x ↦ fderiv ℝ w x (axis i)) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hibp : (∫ x, quadraticBallCutoff a x * slope F i x) =
      -∫ x, fderiv ℝ w x (axis i) * F x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
      (f := w) (g := F) (v := axis i)
      ((hDw.mul hF.continuous).integrable_of_hasCompactSupport
        (hwSupp.fderiv_apply ℝ (axis i)).mul_right)
      ((hw.continuous.mul hDF).integrable_of_hasCompactSupport hwSupp.mul_right)
      ((hw.continuous.mul hF.continuous).integrable_of_hasCompactSupport hwSupp.mul_right)
      (fun _ _ ↦ hw.differentiable (by norm_num) |>.differentiableAt)
      (fun _ _ ↦ hF.differentiable (by norm_num) |>.differentiableAt)
  rw [hibp, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [fderiv_quadraticBallCutoff_apply a x (axis i)]
  simp [axis, EuclideanSpace.inner_single_right]
  ring

private theorem hasDerivAt_max_sub_zero_of_ne
    {a q : ℝ} (h : a ≠ q) :
    HasDerivAt (fun b : ℝ ↦ max (b - q) 0)
      (if q < a then 1 else 0) a := by
  rcases h.lt_or_gt with hlt | hgt
  · have heq : (fun b : ℝ ↦ max (b - q) 0) =ᶠ[𝓝 a] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with b hb
      exact max_eq_right (sub_nonpos.mpr hb.le)
    simpa [not_lt.mpr hlt.le] using (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq heq
  · have heq : (fun b : ℝ ↦ max (b - q) 0) =ᶠ[𝓝 a] fun b ↦ b - q := by
      filter_upwards [Ioi_mem_nhds hgt] with b hb
      exact max_eq_left (sub_nonneg.mpr hb.le)
    simpa [hgt] using ((hasDerivAt_id a).sub_const q).congr_of_eventuallyEq heq

private theorem hasDerivAt_integral_posPart_mul
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (q G : α → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hG : Integrable G μ) {a : ℝ}
    (hlevel : μ {x | q x = a} = 0) :
    HasDerivAt
      (fun b ↦ ∫ x, max (b - q x) 0 * G x ∂μ)
      (∫ x in {x | q x < a}, G x ∂μ) a := by
  let F : ℝ → α → ℝ := fun b x ↦ max (b - q x) 0 * G x
  have hsublevel : MeasurableSet {x | q x < a} := measurableSet_lt hq measurable_const
  have hFmeas : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (F b) μ := .of_forall fun b ↦
    ((measurable_const.sub hq).max measurable_const).aestronglyMeasurable.mul
      hG.aestronglyMeasurable
  -- `b ↦ (b - q)⁺ G` is `|G|`-Lipschitz, and differentiable off the null level set `q = a`
  have hlip : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs ‖G x‖) (F · x) Set.univ :=
    .of_forall fun x ↦ LipschitzOnWith.of_dist_le_mul fun b _ d _ ↦ by
      have h := abs_max_sub_max_le_abs (b - q x) (d - q x) 0
      rw [sub_sub_sub_cancel_right] at h
      simp only [F, Real.dist_eq, Real.coe_nnabs, abs_norm]
      rw [← sub_mul, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ x ∂μ, HasDerivAt (F · x) (Set.indicator {x | q x < a} G x) a := by
    filter_upwards [compl_mem_ae_iff.mpr hlevel] with x hx
    have hne : q x ≠ a := by simpa using hx
    change HasDerivAt (fun b ↦ max (b - q x) 0 * G x) (if q x < a then G x else 0) a
    simpa only [ite_mul, one_mul, zero_mul] using
      (hasDerivAt_max_sub_zero_of_ne hne.symm).mul_const (G x)
  have hFa : Integrable (F a) μ := (hG.norm.const_mul (max a 0)).mono' hFmeas.self_of_nhds
    (.of_forall fun x ↦ by
      simpa only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_right (a - q x) 0)] using
        mul_le_mul_of_nonneg_right (max_le_max (sub_le_self a (hq0 x)) le_rfl) (norm_nonneg (G x)))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (bound := fun x ↦ ‖G x‖)
    (F := F) (s := Set.univ) univ_mem hFmeas hFa
    (hG.aestronglyMeasurable.indicator hsublevel) hlip hG.norm hdiff
  simpa [F, MeasureTheory.integral_indicator, hsublevel] using hderiv.2

private theorem hasDerivAt_integral_sqPosPart_mul
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (q G : α → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hG : Integrable G μ) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt
      (fun b ↦ ∫ x, sqPosPart (b - q x) * G x ∂μ)
      (∫ x, 2 * max (a - q x) 0 * G x ∂μ) a := by
  let F : ℝ → α → ℝ := fun b x ↦ sqPosPart (b - q x) * G x
  let F' : ℝ → α → ℝ := fun b x ↦ 2 * max (b - q x) 0 * G x
  have hFmeas : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (F b) μ := .of_forall fun b ↦
    (contDiff_sqPosPart.continuous.measurable.comp
      (measurable_const.sub hq)).aestronglyMeasurable.mul hG.aestronglyMeasurable
  have hFa : Integrable (F a) μ := (hG.norm.const_mul (a ^ 2)).mono' hFmeas.self_of_nhds
    (.of_forall fun x ↦ by
      have hsq : max (a - q x) 0 ^ 2 ≤ a ^ 2 :=
        (sq_le_sq₀ (le_max_right _ _) ha).mpr (max_le (sub_le_self a (hq0 x)) ha)
      simpa only [F, sqPosPart_eq, norm_mul, Real.norm_eq_abs, abs_pow,
        abs_of_nonneg (le_max_right (a - q x) 0)] using
        mul_le_mul_of_nonneg_right hsq (norm_nonneg (G x)))
  -- on `b ∈ (a - 1, a + 1)` the derivative is dominated by `2 (a + 1) |G|`
  have hnorm : ∀ᵐ x ∂μ, ∀ b ∈ Set.Ioo (a - 1) (a + 1), ‖F' b x‖ ≤ 2 * (a + 1) * ‖G x‖ :=
    .of_forall fun x b hb ↦ by
      have hmax : max (b - q x) 0 ≤ a + 1 :=
        max_le ((sub_le_self b (hq0 x)).trans hb.2.le) (by linarith)
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * max (b - q x) 0)]
      gcongr
  have hdiff : ∀ᵐ x ∂μ, ∀ b ∈ Set.Ioo (a - 1) (a + 1), HasDerivAt (F · x) (F' b x) b :=
    .of_forall fun x b _ ↦ by
      have hinner : HasDerivAt (fun z : ℝ ↦ z - q x) 1 b := by
        exact (hasDerivAt_id' b).sub_const (q x)
      simpa [F, F', mul_assoc] using
        ((hasDerivAt_sqPosPart (b - q x)).comp b hinner).mul_const (G x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (Ioo_mem_nhds (by linarith : a - 1 < a) (by linarith : a < a + 1)) hFmeas hFa
    ((((measurable_const.sub hq).max measurable_const).const_mul 2).aestronglyMeasurable.mul
      hG.aestronglyMeasurable) hnorm (hG.norm.const_mul _) hdiff).2

theorem continuous_divField {F : Fin 3 → Space → ℝ} (hF : ∀ i, ContDiff ℝ 1 (F i)) :
    Continuous (divField F) :=
  continuous_finsetSum _ fun i _ ↦
    ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem quadraticBallCutoff_integral_divField
    (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i)) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, quadraticBallCutoff a x * divField F x) =
      4 * ∫ x, max (a - ‖x‖ ^ 2) 0 * ∑ i : Fin 3, F i x * x i := by
  have hterm (i : Fin 3) : Integrable (fun x ↦ quadraticBallCutoff a x * slope (F i) i x) :=
    ((contDiff_quadraticBallCutoff a).continuous.mul
      (((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (hasCompactSupport_quadraticBallCutoff ha).mul_right
  have hradialTerm (i : Fin 3) :
      Integrable (fun x ↦ max (a - ‖x‖ ^ 2) 0 * (F i x * x i)) :=
    (by fun_prop : Continuous fun x ↦ max (a - ‖x‖ ^ 2) 0 * (F i x * x i)
      ).integrable_of_hasCompactSupport (hasCompactSupport_ballPosPart ha).mul_right
  simp_rw [divField, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hterm i, integral_finsetSum _ fun i _ ↦ hradialTerm i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ quadraticBallCutoff_integral_partial (F i) (hF i) ha i

/-- A fixed compact ball suffices for all nearby cutoff parameters. -/
private theorem setIntegral_closedBall_eq_integral {r b : ℝ} (hr : 0 < r)
    (hb : b < (r + 1) ^ 2) {g : ℝ → ℝ} (hg : ∀ t ≤ 0, g t = 0) (H : Space → ℝ) :
    ∫ x in Metric.closedBall (0 : Space) (r + 1), g (b - ‖x‖ ^ 2) * H x =
      ∫ x, g (b - ‖x‖ ^ 2) * H x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [Metric.mem_closedBall, not_le, dist_zero_right] at hx
    rw [hg _ (by nlinarith), zero_mul]

private theorem restrict_closedBall_sphere_null {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space).restrict (Metric.closedBall 0 (r + 1))
      {x : Space | ‖x‖ ^ 2 = r ^ 2} = 0 := by
  have hset : {x : Space | ‖x‖ ^ 2 = r ^ 2} = Metric.sphere 0 r := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    exact sq_eq_sq₀ (norm_nonneg x) hr.le
  rw [hset]
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans
    (Measure.addHaar_sphere (μ := (volume : Measure Space)) 0 r).le)

private theorem setIntegral_sublevel_eq_ballIntegral (G : Space → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : Space | ‖x‖ ^ 2 < r ^ 2}, G x
      ∂(volume : Measure Space).restrict (Metric.closedBall 0 (r + 1))) =
        ballIntegral G r := by
  have hset : {x : Space | ‖x‖ ^ 2 < r ^ 2} = Metric.ball 0 r := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    exact sq_lt_sq₀ (norm_nonneg x) hr.le
  rw [hset, Measure.restrict_restrict_of_subset
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))]
  rfl

private theorem quadraticBallCutoff_restrict_eventually
    (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i)) {r : ℝ} (hr : 0 < r) :
    (fun b ↦ ∫ x in Metric.closedBall (0 : Space) (r + 1),
      sqPosPart (b - ‖x‖ ^ 2) * divField F x) =ᶠ[𝓝 (r ^ 2)]
    fun b ↦ 4 * ∫ x in Metric.closedBall (0 : Space) (r + 1),
      max (b - ‖x‖ ^ 2) 0 * ∑ i : Fin 3, F i x * x i := by
  filter_upwards [Ioo_mem_nhds (by positivity : (0 : ℝ) < r ^ 2)
    (by nlinarith : r ^ 2 < (r + 1) ^ 2)] with b hb
  rw [setIntegral_closedBall_eq_integral hr hb.2 (g := sqPosPart)
      (fun t ht ↦ by simp [sqPosPart, not_lt.mpr ht]),
    setIntegral_closedBall_eq_integral hr hb.2 (g := (max · 0)) (fun t ht ↦ max_eq_right ht)]
  exact quadraticBallCutoff_integral_divField F hF hb.1.le

/-- The radial pairing obtained by differentiating the squared cutoff formula. -/
theorem ball_cutoff (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : ℝ} (hr : 0 < r) :
    (∫ x : Space, max (r ^ 2 - ‖x‖ ^ 2) 0 * divField F x) =
      2 * ballIntegral (fun x ↦ ∑ i, F i x * x i) r := by
  have hK := isCompact_closedBall (0 : Space) (r + 1)
  have hq : Measurable fun x : Space ↦ ‖x‖ ^ 2 := by fun_prop
  have hH : Continuous fun x ↦ ∑ i : Fin 3, F i x * x i := by fun_prop
  have hderiv := ((hasDerivAt_integral_sqPosPart_mul _ _ _ hq (fun x ↦ sq_nonneg ‖x‖)
    ((continuous_divField hF).continuousOn.integrableOn_compact hK)
    (sq_nonneg r)).congr_of_eventuallyEq
      (quadraticBallCutoff_restrict_eventually F hF hr).symm).unique
    ((hasDerivAt_integral_posPart_mul _ _ _ hq (fun x ↦ sq_nonneg ‖x‖)
      (hH.continuousOn.integrableOn_compact hK) (restrict_closedBall_sphere_null hr)).const_mul 4)
  rw [setIntegral_sublevel_eq_ballIntegral _ hr] at hderiv
  simp only [mul_assoc, integral_const_mul] at hderiv
  rw [setIntegral_closedBall_eq_integral hr (by nlinarith) (g := (max · 0))
    (fun t ht ↦ max_eq_right ht)] at hderiv
  linarith

/-- The derivative of the positive-part integral with respect to the radius. -/
theorem hasDerivAt_cutoff {G : Space → ℝ} (hG : Continuous G) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ ∫ x : Space, max (s ^ 2 - ‖x‖ ^ 2) 0 * G x)
      (2 * r * ballIntegral G r) r := by
  have hsquare : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hcomposed := (hasDerivAt_integral_posPart_mul _ (fun x : Space ↦ ‖x‖ ^ 2) G
    (by fun_prop) (fun x ↦ sq_nonneg ‖x‖)
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall 0 (r + 1)))
    (restrict_closedBall_sphere_null hr)).comp (h := fun s : ℝ ↦ s ^ 2) r hsquare
  rw [setIntegral_sublevel_eq_ballIntegral G hr] at hcomposed
  refine (hcomposed.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr (by linarith : r < r + 1)] with s hs
  exact (setIntegral_closedBall_eq_integral hr (by nlinarith [hs.1, hs.2])
    (g := (max · 0)) (fun t ht ↦ max_eq_right ht) G).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton
end
