module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A locally integrable current with prescribed fluxes through spheres. A
gradient of a radial function reads all fluxes about one center, weighted by
the derivative of its profile. No regularity of the current is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory Filter
open OrderedPhase.Newton (Space Sphere angular ballIntegral)
open Stress.Geometry
open scoped Topology ContDiff

variable {m : ℕ} {J : Fin 3 → Point 2 → ℝ} {x : Config 2 m} {δ : Fin m → ℝ}

/-- The negative outward flux through every regular sphere is the sum of the
enclosed charges. The sphere is read by radial projection of a ball. -/
structure HasSphereFlux (J : Fin 3 → Point 2 → ℝ) (x : Config 2 m) (δ : Fin m → ℝ) :
    Prop where
  integrable : ∀ i, LocallyIntegrable (J i)
  flux : ∀ (c : Point 2) (r : ℝ), 0 < r → (∀ k, radius (x k - c) ≠ r) →
    let density := fun y : Point 2 =>
      ∑ i, ((radius y)⁻¹ • y) i * J i (c + r • ((radius y)⁻¹ • y))
    IntegrableOn density {y | radius y < r} ∧
      -(3 / r) * (∫ y in {y | radius y < r}, density y) =
        ∑ k, if radius (x k - c) < r then δ k else 0

private theorem flat : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding

private theorem flat_radius (q : Space) : radius q.ofLp = ‖q‖ := by
  simp [radius, EuclideanSpace.norm_eq]

private theorem radius_ray (w : Sphere) {t : ℝ} (ht : 0 < t) :
    radius (t • (w : Space)).ofLp = t := by
  rw [flat_radius, norm_smul, OrderedPhase.Newton.norm_coe, mul_one, Real.norm_of_nonneg ht.le]

/-- The current contracted with the displacement from a center. -/
def radialPart (J : Fin 3 → Point 2 → ℝ) (c : Point 2) (q : Space) : ℝ :=
  ∑ i, q i * J i (c + q.ofLp)

theorem sphere_flux (hJ : HasSphereFlux J x δ) (c : Point 2) {s : ℝ} (hs : 0 < s)
    (hr : ∀ k, radius (x k - c) ≠ s) :
    s * angular (radialPart J c) s = -∑ k, if radius (x k - c) < s then δ k else 0 := by
  obtain ⟨hi, he⟩ := hJ.flux c s hs hr
  let D : Point 2 → ℝ := fun y =>
    ∑ i, ((radius y)⁻¹ • y) i * J i (c + s • ((radius y)⁻¹ • y))
  let u : Space → ℝ := fun q => D q.ofLp
  have hset : WithLp.ofLp ⁻¹' {y : Point 2 | radius y < s} = Metric.ball (0 : Space) s := by
    ext q
    rw [Set.mem_preimage, Set.mem_ofPred_eq, flat_radius, mem_ball_zero_iff]
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hu : IntegrableOn u (Metric.ball 0 s) := by
    have h := (hm.integrableOn_comp_preimage flat (f := D)).mpr hi
    rwa [hset] at h
  have hb : (∫ y in {y : Point 2 | radius y < s}, D y) = ballIntegral u s := by
    have h := hm.setIntegral_preimage_emb flat D {y : Point 2 | radius y < s}
    rw [hset] at h
    exact h.symm
  have ha (t : ℝ) (ht : 0 < t) : angular u t = s⁻¹ * angular (radialPart J c) s := by
    rw [angular, angular, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hN : (radius (t • (w : Space)).ofLp)⁻¹ • (t • (w : Space)).ofLp =
        (w : Space).ofLp := by
      rw [radius_ray w ht, WithLp.ofLp_smul, inv_smul_smul₀ ht.ne']
    change (∑ i, ((radius (t • (w : Space)).ofLp)⁻¹ • (t • (w : Space)).ofLp) i *
      J i (c + s • ((radius (t • (w : Space)).ofLp)⁻¹ • (t • (w : Space)).ofLp))) =
      s⁻¹ * ∑ i, (s * (w : Space).ofLp i) * J i (c + s • (w : Space).ofLp)
    rw [hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, inv_mul_cancel_left₀ hs.ne']
  have hp : ballIntegral u s = s ^ 3 / 3 * (s⁻¹ * angular (radialPart J c) s) := by
    rw [OrderedPhase.Newton.polar_ball u hs hu]
    have hc : (∫ t in (0 : ℝ)..s, t ^ 2 * angular u t) =
        ∫ t in (0 : ℝ)..s, t ^ 2 * (s⁻¹ * angular (radialPart J c) s) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hs.le] at ht
      rw [ha t ht.1]
    rw [hc, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  change -(3 / s) * (∫ y in {y : Point 2 | radius y < s}, D y) = _ at he
  rw [← he, hb, hp]
  field_simp

private theorem deriv_zero {θ : ℝ → ℝ} {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) {t : ℝ}
    (ht : T < t) : deriv θ t = 0 := by
  have h : θ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact hT s hs.le
  rw [h.deriv_eq, deriv_const]

/-- The coefficient of one component in the gradient of a radial function. -/
def capSlope (θ : ℝ → ℝ) (i : Fin 3) (y : Point 2) : ℝ :=
  deriv θ (radius y ^ 2) * (2 * y i)

theorem capSlope_continuous {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (i : Fin 3) :
    Continuous (capSlope θ i) := by
  have hd := hθ.continuous_deriv le_rfl
  have hr : Continuous (radius : Point 2 → ℝ) := continuous_radius
  unfold capSlope
  fun_prop

theorem radius_ge (y : Point 2) : ‖y‖ ≤ radius y := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => y j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem far_of_norm {T : ℝ} {y : Point 2} (hy : |T| + 1 < ‖y‖) : T < radius y ^ 2 := by
  have h := hy.trans_le (radius_ge y)
  have h₀ := le_abs_self T
  have h₁ := abs_nonneg T
  nlinarith

theorem capSlope_compact {θ : ℝ → ℝ} {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) (i : Fin 3) :
    HasCompactSupport (capSlope θ i) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (|T| + 1)) fun y hy => ?_
  by_contra h
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hy (by rw [capSlope, deriv_zero hT (far_of_norm h), zero_mul])

theorem cap_integrable (hJ : HasSphereFlux J x δ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) (c : Point 2) (i : Fin 3) :
    Integrable fun p => capSlope θ i (p - c) * J i p := by
  have hc : HasCompactSupport fun p => capSlope θ i (p - c) :=
    (capSlope_compact hT i).comp_homeomorph (Homeomorph.subRight c)
  exact (hJ.integrable i).integrable_smul_left_of_hasCompactSupport
    ((capSlope_continuous hθ i).comp (continuous_id.sub continuous_const)) hc

/-- A radial gradient integrates to the values of its potential at the charges. -/
theorem cap_flux (hJ : HasSphereFlux J x δ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) (c : Point 2) :
    (∫ p, ∑ i, capSlope θ i (p - c) * J i p) = ∑ k, δ k * θ (radius (x k - c) ^ 2) := by
  let F : Point 2 → ℝ := fun p => ∑ i, capSlope θ i (p - c) * J i p
  have hF : Integrable F := integrable_finsetSum _ fun i _ => cap_integrable hJ hθ hT c i
  let U : Space → ℝ := fun q => F (c + q.ofLp)
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hU : Integrable U :=
    (hm.integrable_comp_emb flat (g := fun y => F (c + y))).mpr (hF.comp_add_left c)
  have hs : (∫ p, F p) = ∫ q, U q := by
    rw [← integral_add_left_eq_self F c]
    exact (hm.integral_comp flat fun y => F (c + y)).symm
  let η : ℝ → ℝ := fun s => θ (s ^ 2)
  have hη : ContDiff ℝ 1 η := hθ.comp (contDiff_id.pow 2)
  have hη' (s : ℝ) : deriv η s = deriv θ (s ^ 2) * (2 * s) := by
    have h := (hθ.differentiable one_ne_zero (s ^ 2)).hasDerivAt.comp s (hasDerivAt_pow 2 s)
    refine (HasDerivAt.congr_deriv (f := η) h ?_).deriv
    norm_num
  have hηc : HasCompactSupport η := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(|T| + 1)) (b := |T| + 1)) fun s hy => ?_
    by_contra h
    refine hy (hT _ ?_)
    have h₁ : |T| + 1 < |s| := by
      by_contra hn
      exact h (abs_le.mp (not_lt.mp hn))
    have h₂ := le_abs_self T
    have h₃ := abs_nonneg T
    nlinarith [sq_abs s]
  have ha (s : ℝ) (h₀ : 0 < s) :
      s ^ 2 * angular U s = deriv η s * (s * angular (radialPart J c) s) := by
    have he : angular U s = 2 * deriv θ (s ^ 2) * angular (radialPart J c) s := by
      rw [angular, angular, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w => ?_)
      change (∑ i, capSlope θ i (c + (s • (w : Space)).ofLp - c) *
        J i (c + (s • (w : Space)).ofLp)) = 2 * deriv θ (s ^ 2) *
          ∑ i, (s • (w : Space)).ofLp i * J i (c + (s • (w : Space)).ofLp)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_sub_cancel_left, capSlope, radius_ray w h₀]
      ring
    rw [he, hη']
    ring
  let d (k : Fin m) := radius (x k - c)
  have hd (k : Fin m) : 0 ≤ d k := Real.sqrt_nonneg _
  have hterm (k : Fin m) : (fun s => (if d k < s then δ k else 0) * deriv η s) =
      (Set.Ioi (d k)).indicator fun s => δ k * deriv η s := by
    funext s
    by_cases h : d k < s <;> simp [h]
  have hi : Integrable (deriv η) :=
    (hη.continuous_deriv le_rfl).integrable_of_hasCompactSupport hηc.deriv
  change (∫ p, F p) = _
  rw [hs, OrderedPhase.Newton.integral_polar U hU]
  calc
    _ = ∫ s in Set.Ioi (0 : ℝ), -∑ k, (if d k < s then δ k else 0) * deriv η s := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [ae_all_iff.mpr fun k => Measure.ae_ne volume (d k)] with s hn h₀
      rw [ha s h₀, sphere_flux hJ c h₀ fun k => (hn k).symm, mul_neg, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    _ = _ := by
      rw [integral_neg, integral_finsetSum, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
          max_eq_right (hd k), integral_const_mul, hηc.integral_Ioi_deriv_eq hη]
        simp only [η, d]
        ring
      · intro k _
        rw [hterm]
        exact ((hi.const_mul (δ k)).indicator measurableSet_Ioi).integrableOn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
