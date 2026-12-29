module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Transport

/-! The translated separation factor tends to one on every fixed support.
A common bound permits passage through the magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation
open QFTInfra.Foundation Pulse


open Collision (norm_le_radius)

theorem center_radius : radius centerPoint = 1 := by
  have hh : centerPoint = Pi.single 1 (1:ℝ) := by
    funext i
    simp [centerPoint,endSite,Pi.single_apply]
  rw [hh]
  simp [radius,Pi.single_apply]

theorem shifted_limit (u : Plane) (e : ℝ) :
    Tendsto (fun m => distancePower e ((mesh m).val • u - anchor)) atTop (𝓝 1) := by
  have ht (i : Fin 2) : Tendsto (fun m => radius (((mesh m).val • u - anchor) i))
      atTop (𝓝 1) := by
    have hh := (mesh_tendsto.smul_const (u i)).sub_const centerPoint
    have hf := (continuous_radius.tendsto _).comp hh
    rw [zero_smul,zero_sub,radius_neg,center_radius] at hf
    exact hf
  have ht' := (ht 0).mul (ht 1)
  rw [one_mul] at ht'
  simpa only [distancePower,Real.one_rpow,inv_one] using
    (ht'.rpow_const (p := e) (Or.inl one_ne_zero)).inv₀ (by rw [Real.one_rpow]; exact one_ne_zero)

theorem shifted_lower (hh : H.Inside) {u : Plane} (hu : density H u ≠ 0) (m : ℕ) (i : Fin 2) :
    1/2 ≤ radius (((mesh m).val • u - anchor) i) := by
  have hp : 1 ≤ ‖centerPoint‖ := by
    simpa [centerPoint,endSite] using norm_le_pi_norm centerPoint 1
  have hu' : ‖u i‖ ≤ 1/16 := by
    by_contra! hy
    have hz := hh _ hy
    fin_cases i
    · exact (mul_ne_zero_iff.mp hu).1 hz.1
    exact (mul_ne_zero_iff.mp hu).2 hz.2
  have hs : (mesh m).val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : ‖(mesh m).val • u i‖ ≤ 1/16 := by
    rw [norm_smul,Real.norm_of_nonneg (mesh m).property.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hu'
  have hz := norm_le_norm_sub_add centerPoint ((mesh m).val • u i)
  rw [norm_sub_rev] at hz
  have hr := (norm_le_radius ((mesh m).val • u i - centerPoint)).trans_eq (interaction_radius _)
  exact le_trans (by linarith only [ht,hz,hp] : 1/2 ≤ ‖(mesh m).val • u i - centerPoint‖) hr

theorem shifted_integral (ha : Active H) (hh : H.Inside) (he : 0 < e) :
    Tendsto (fun m => ∫ u, distancePower e ((mesh m).val • u - anchor) * weight Δ e H u)
      atTop (𝓝 (∫ u, weight Δ e H u)) := by
  let c := ((1/2:ℝ)*(1/2:ℝ))^e
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hi := (weight_integrable ha Δ e).norm.const_mul c⁻¹
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun m => ?_)
    (Eventually.of_forall fun m => ?_) hi ?_
  · refine AEStronglyMeasurable.mul ?_ (weight_continuous ha _ _).aestronglyMeasurable
    unfold distancePower radius
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun u => ?_
    rw [norm_mul]
    by_cases hu : density H u = 0
    · simp only [weight,hu,zero_mul,norm_zero,mul_zero,le_rfl]
    have hl := mul_le_mul (shifted_lower hh hu m 0) (shifted_lower hh hu m 1)
      (by norm_num : (0:ℝ) ≤ 1/2) (Real.sqrt_nonneg _)
    have ht := Real.rpow_le_rpow (by norm_num) hl he.le
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [distancePower,Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans ht))]
    exact inv_anti₀ hc ht
  exact Eventually.of_forall fun u => by
    simpa only [one_mul] using (shifted_limit u e).mul_const (weight Δ e H u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
