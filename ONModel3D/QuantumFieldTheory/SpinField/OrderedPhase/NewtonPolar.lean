/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
SPDX-License-Identifier: Apache-2.0

Modified for this project from lean-dojo/PDEAtlas at
31093401370ba22116568624ad96f6999631386e, in PDE/Analysis/
  Geometry/EuclideanBall.lean
  Integration/Polar.lean
  Integration/EuclideanBall.lean
  Calculus/EuclideanBall.lean
License https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/LICENSE

Specialized to real functions in dimension three, with balls centered at
the origin and the unnormalized angular integral. The radial integral uses
the ordinary interval notation. The proofs use Mathlib alone.
-/
module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Polar integration and differentiation in the radius for the Newton kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton

open Filter MeasureTheory Set
open scoped Topology

theorem sphere_area : (volume : Measure Space).toSphere.real univ = 4 * Real.pi := by
  have hΓ : Real.Gamma (3 / 2 + 1) = 3 * √Real.pi / 4 := by
    rw [Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),Real.Gamma_one_half_eq]
    ring
  have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Measure.toSphere_real_apply_univ,measureReal_def,EuclideanSpace.volume_ball]
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul,
    Nat.cast_ofNat,hΓ,ENNReal.toReal_ofReal (by positivity : 0 ≤ √Real.pi ^ 3 / (3 * √Real.pi / 4))]
  rw [pow_succ,Real.sq_sqrt Real.pi_nonneg]
  field_simp

theorem continuous_angular {u : Space → ℝ} (hu : Continuous u) : Continuous (angular u) := by
  unfold angular
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Space).toSphere)
    (f := fun (s : ℝ) (ω : Sphere) => u (s • (ω : Space)))
    (hu.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))) isCompact_univ

/-- The Jacobian is included in the radial measure before applying Fubini. -/
theorem integral_polar (u : Space → ℝ) (hu : Integrable u) :
    (∫ x, u x) = ∫ s in Ioi (0 : ℝ), s ^ 2 * angular u s := by
  let H (z : Sphere × Ioi (0 : ℝ)) := u (z.2.val • (z.1 : Space))
  have hp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have he := (homeomorphUnitSphereProd Space).measurableEmbedding
  have hc : H ∘ homeomorphUnitSphereProd Space =
      u ∘ (Subtype.val : ({(0 : Space)}ᶜ : Set Space) → Space) := by
    funext x
    simp [H,homeomorphUnitSphereProd_apply_fst_coe,homeomorphUnitSphereProd_apply_snd_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr x.property)]
  have hi : Integrable H ((volume : Measure Space).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := (hp.integrable_comp_emb he (g := H)).mp (by
      rw [hc]
      exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hu.integrableOn)
    simpa only [Space,finrank_euclideanSpace,Fintype.card_fin] using h
  calc
    (∫ x, u x) = ∫ z, H z ∂(volume : Measure Space).toSphere.prod (Measure.volumeIoiPow 2) := by
      have h := hp.integral_comp he H
      change (∫ x, (H ∘ homeomorphUnitSphereProd Space) x ∂_) = _ at h
      rw [hc] at h
      simpa only [Function.comp_apply,integral_subtype_comap (measurableSet_singleton _).compl u,
        restrict_compl_singleton,Space,finrank_euclideanSpace,Fintype.card_fin] using h
    _ = ∫ s : Ioi (0 : ℝ), angular u s.val ∂Measure.volumeIoiPow 2 := integral_prod_symm H hi
    _ = _ := by
      simp only [Measure.volumeIoiPow,ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const 2).real_toNNReal),
        integral_subtype_comap measurableSet_Ioi fun s => Real.toNNReal (s ^ 2) • angular u s]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by
        rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg s),smul_eq_mul]

/-- Truncating the integrand to a ball restricts the radial variable to `(0,r)`. -/
theorem polar_ball (u : Space → ℝ) {r : ℝ} (hr : 0 < r) (hu : IntegrableOn u (Metric.ball 0 r)) :
    ballIntegral u r = ∫ s in (0 : ℝ)..r, s ^ 2 * angular u s := by
  let g := (Metric.ball (0 : Space) r).indicator u
  have hg : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr hu
  have he : EqOn (fun s => s ^ 2 * angular g s)
      ((Iio r).indicator fun s => s ^ 2 * angular u s) (Ioi (0 : ℝ)) := by
    intro s hs
    have hm (ω : Sphere) : s • (ω : Space) ∈ Metric.ball (0 : Space) r ↔ s < r := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_coe,mul_one,
        Real.norm_of_nonneg (mem_Ioi.mp hs).le]
    by_cases h : s < r
    · rw [indicator_of_mem (mem_Iio.mpr h)]
      exact congrArg (s ^ 2 * ·) (integral_congr_ae
        (.of_forall fun ω : Sphere => indicator_of_mem ((hm ω).mpr h) u))
    · rw [indicator_of_notMem (mt mem_Iio.mp h)]
      have hn (ω : Sphere) : g (s • (ω : Space)) = 0 := indicator_of_notMem (mt (hm ω).mp h) u
      simp [angular,hn]
  rw [ballIntegral,← integral_indicator measurableSet_ball,integral_polar g hg,
    setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio,intervalIntegral.integral_of_le hr.le]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

theorem hasDerivAt_ballIntegral {u : Space → ℝ} (hu : Continuous u) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ballIntegral u) (r ^ 2 * angular u r) r := by
  have hc : Continuous fun s => s ^ 2 * angular u s :=
    (continuous_id.pow 2).mul (continuous_angular hu)
  refine (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact polar_ball u hs ((hu.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton
end
