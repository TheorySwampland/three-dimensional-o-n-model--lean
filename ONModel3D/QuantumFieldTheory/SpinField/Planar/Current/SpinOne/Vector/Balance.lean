module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Flux
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Flux balance of a conserved current

A current is differentiable and conserved away from finitely many
points. A combination of radial caps that vanishes near every point has
zero integral against it. This moves the flux from one sphere to small
spheres around the enclosed points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress.Geometry
open OrderedPhase.Newton (angular)
open Current.Insertion (radialPart slope capSlope)
open scoped Topology ContDiff

variable {n : ℕ} {J : Fin 3 → Point 2 → ℝ} {x : Config 2 n} {c : Point 2} {r s : ℝ}

/-- A conserved current with isolated insertions. -/
structure Conserved (J : Fin 3 → Point 2 → ℝ) (x : Config 2 n) : Prop where
  smooth : ∀ i p, (∀ k, p ≠ x k) → ContDiffAt ℝ 1 (J i) p
  divergence : ∀ p, (∀ k, p ≠ x k) → ∑ i, fderiv ℝ (J i) p (axis i) = 0

/-- The negative outward flux in angular form. -/
def sphereFlux (J : Fin 3 → Point 2 → ℝ) (c : Point 2) (r : ℝ) : ℝ :=
  -(r * angular (radialPart J c) r)

/-- The integral of the current against the gradient of a cap. -/
def capFlux (J : Fin 3 → Point 2 → ℝ) (c : Point 2) (θ : ℝ → ℝ) : ℝ :=
  ∫ p, ∑ i, capSlope θ i (p - c) * J i p

/-- An angle vanishing near all insertions gives nothing. -/
theorem Conserved.angle_zero (hJ : Conserved J x) {ξ : Point 2 → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) (hz : ∀ k, ξ =ᶠ[𝓝 (x k)] fun _ => 0) :
    (∫ p, ∑ i, slope ξ i p * J i p) = 0 := by
  let F (i : Fin 3) (p : Point 2) : ℝ := ξ p * J i p
  have hnear (i : Fin 3) (k : Fin n) : F i =ᶠ[𝓝 (x k)] fun _ => 0 :=
    (hz k).mono fun p hp => by simp only [F, hp, zero_mul]
  have hF (i : Fin 3) : ContDiff ℝ 1 (F i) := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : ∃ k, p = x k
    · obtain ⟨k, rfl⟩ := hp
      exact contDiffAt_const.congr_of_eventuallyEq (hnear i k)
    · exact (hξ.of_le (by simp)).contDiffAt.mul (hJ.smooth i p fun k hk => hp ⟨k, hk⟩)
  have hFc (i : Fin 3) : HasCompactSupport (F i) := hc.mul_right
  have hd (i : Fin 3) : Integrable fun p => fderiv ℝ (F i) p (axis i) :=
    (((hF i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hFc i).fderiv_apply ℝ _)
  have h₀ (i : Fin 3) : (∫ p, fderiv ℝ (F i) p (axis i)) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : Point 2 => (1 : ℝ)) (g := F i) (v := axis i) (by simp) (by simpa using hd i)
      (by simpa using (hF i).continuous.integrable_of_hasCompactSupport (hFc i))
      (fun _ _ => differentiableAt_const _) (fun _ _ => (hF i).differentiable one_ne_zero _)
    simpa using h
  have he : ∀ᵐ p : Point 2, ∑ i, slope ξ i p * J i p = ∑ i, fderiv ℝ (F i) p (axis i) := by
    filter_upwards [ae_all_iff.mpr fun k => Measure.ae_ne volume (x k)] with p hp
    have hdiv := hJ.divergence p hp
    have ht (i : Fin 3) : fderiv ℝ (F i) p (axis i) =
        slope ξ i p * J i p + ξ p * fderiv ℝ (J i) p (axis i) := by
      have h := ((hξ.differentiable (by simp) p).hasFDerivAt.mul
        ((hJ.smooth i p hp).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      change fderiv ℝ (F i) p = _ at h
      rw [h]
      change ξ p * fderiv ℝ (J i) p (axis i) + J i p * fderiv ℝ ξ p (axis i) = _
      rw [Current.Insertion.slope, axis]
      ring
    simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, add_zero]
  rw [integral_congr_ae he, integral_finsetSum _ fun i _ => hd i]
  exact Finset.sum_eq_zero fun i _ => h₀ i

/-- The continuity needed on a shell without insertions. -/
theorem Conserved.shell (hJ : Conserved J x) {w : ℝ}
    (hw : ∀ k, w < |radius (x k - c) - r|) (i : Fin 3) :
    ContinuousOn (J i) (shellSet c r w) := fun p hp =>
  (hJ.smooth i p fun k hk => (hw k).not_ge (by rw [← hk]; exact hp)).continuousAt.continuousWithinAt

private theorem cap_integrable (hJ : Conserved J x) {v : ℝ} (hv : 0 ≤ v) (hv' : v < r)
    (hd : ∀ k, v < |radius (x k - c) - r|) {θ : ℝ → ℝ} (hθ : IsCap r v θ) (i : Fin 3) :
    Integrable fun p => capSlope θ i (p - c) * J i p := by
  have hcs := (Current.Insertion.capSlope_continuous (hθ.smooth.of_le (by simp)) i).comp
    (continuous_id.sub (continuous_const (y := c)))
  refine ((hcs.continuousOn.mul (hJ.shell hd i)).integrableOn_compact
    (shellSet_compact c r v)).integrable_of_forall_notMem_eq_zero fun p hp => ?_
  have h₀ := cap_gradient hv hv' hθ i (c := c) (not_le.mp hp)
  rw [slope_capAngle hθ.smooth] at h₀
  change capSlope θ i (p - c) * _ = 0
  rw [h₀, zero_mul]

/-- One sphere together with a cap that avoids all insertions. -/
structure Rim (x : Config 2 n) where
  center : Point 2
  radius : ℝ
  width : ℝ
  profile : ℝ → ℝ
  width_pos : 0 < width
  width_lt : width < radius
  clear : ∀ k, width < |QFTInfra.Foundation.radius (x k - center) - radius|
  cap : IsCap radius width profile

/-- A signed family of caps that cancels near all insertions. -/
theorem Conserved.rims (hJ : Conserved J x) {ι : Type} [Fintype ι] (a : ι → Rim x) (e : ι → ℝ)
    (hz : ∀ k, (∑ m, e m * if QFTInfra.Foundation.radius (x k - (a m).center) < (a m).radius
      then 1 else 0) = 0) :
    ∑ m, e m * capFlux J (a m).center (a m).profile = 0 := by
  let ξ : Point 2 → ℝ := fun p => ∑ m, e m * capAngle (a m).profile (a m).center p
  have hs : ContDiff ℝ ∞ ξ := ContDiff.sum fun m _ =>
    contDiff_const.mul (capAngle_smooth (a m).cap.smooth (a m).center)
  have hpos (m : ι) : 0 < (a m).radius := (a m).width_pos.trans (a m).width_lt
  have hterm (m : ι) : HasCompactSupport fun p => e m * capAngle (a m).profile (a m).center p :=
    (capAngle_compact (a m).width_pos.le (hpos m) (a m).cap (a m).center).mul_left
  have hc : HasCompactSupport ξ := by
    have h : ξ = ∑ m, fun p => e m * capAngle (a m).profile (a m).center p := by
      funext p
      simp [ξ]
    rw [h]
    exact HasCompactSupport.finset_sum fun m _ => hterm m
  have hnear (k : Fin n) : ξ =ᶠ[𝓝 (x k)] fun _ => 0 := by
    have hm (m : ι) : ∀ᶠ p in 𝓝 (x k), capAngle (a m).profile (a m).center p =
        if QFTInfra.Foundation.radius (x k - (a m).center) < (a m).radius then 1 else 0 := by
      have hcont : Continuous fun p : Point 2 => QFTInfra.Foundation.radius (p - (a m).center) :=
        continuous_radius.comp (continuous_id.sub continuous_const)
      have hn (p : Point 2) : 0 ≤ QFTInfra.Foundation.radius (p - (a m).center) :=
        Real.sqrt_nonneg _
      have hk := (a m).clear k
      split_ifs with hin
      · rw [abs_of_neg (sub_neg.mpr hin)] at hk
        filter_upwards [(hcont.tendsto (x k)).eventually_lt_const
          (show _ < (a m).radius - (a m).width by linarith)] with p hp
        exact (a m).cap.inner _ (pow_le_pow_left₀ (hn p) hp.le 2)
      · have hge := not_lt.mp hin
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hk
        filter_upwards [(hcont.tendsto (x k)).eventually_const_lt
          (show (a m).radius + (a m).width < _ by linarith)] with p hp
        exact (a m).cap.outer _ (pow_le_pow_left₀ (by linarith [hpos m, (a m).width_pos]) hp.le 2)
    filter_upwards [eventually_all.mpr hm] with p hp
    simp only [ξ, hp]
    exact hz k
  have h₀ := hJ.angle_zero hs hc hnear
  have hi (m : ι) (i : Fin 3) := cap_integrable hJ (a m).width_pos.le (a m).width_lt
    (a m).clear (a m).cap i
  have hsl (i : Fin 3) (p : Point 2) : slope ξ i p =
      ∑ m, e m * capSlope (a m).profile i (p - (a m).center) := by
    have hd (m : ι) := ((capAngle_smooth (a m).cap.smooth (a m).center).differentiable
      (by simp) p).hasFDerivAt.const_mul (e m)
    have h := (HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) => hd m).fderiv
    change fderiv ℝ ξ p = _ at h
    rw [Current.Insertion.slope, h, _root_.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [_root_.smul_apply, smul_eq_mul]
    exact congrArg (e m * ·) (slope_capAngle (a m).cap.smooth (a m).center i p)
  rw [← h₀]
  have he (p : Point 2) : (∑ i, slope ξ i p * J i p) =
      ∑ m, e m * ∑ i, capSlope (a m).profile i (p - (a m).center) * J i p := by
    simp only [hsl, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [he]
  rw [integral_finsetSum _ fun m _ => (integrable_finsetSum _ fun i _ => hi m i).const_mul (e m)]
  exact Finset.sum_congr rfl fun m _ => (integral_const_mul _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
