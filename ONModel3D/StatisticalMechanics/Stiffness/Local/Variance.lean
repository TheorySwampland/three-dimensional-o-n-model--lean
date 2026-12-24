module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Stable
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith

/-! The variance of a smooth function of the quadrant angles of a finite
ferromagnet in positive fields is at most the sum of the squared partial
derivatives weighted by the reciprocals of the smaller field at each site. The
constant does not depend on the couplings or on the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Gap (HasPartial)
open scoped Classical unitInterval Pointwise

variable {V : Type} [Fintype V] {J : V → V → ℝ} {ℓ r : V → ℝ}

/-- The normalization of the law of the angles. -/
def angleTotal (J : V → V → ℝ) (ℓ r : V → ℝ) : ℝ := ∫ t in quadrants V, angleWeight J ℓ r t

/-- The law of the quadrant angles. The signs are summed out. -/
def angleLaw (J : V → V → ℝ) (ℓ r : V → ℝ) : Measure (V → ℝ) :=
  (volume.restrict (quadrants V)).withDensity fun t =>
    ENNReal.ofReal (angleWeight J ℓ r t / angleTotal J ℓ r)

omit [Fintype V] in
theorem isCompact_quadrants : IsCompact (quadrants V) := isCompact_Icc

theorem integrableOn_quadrants {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (quadrants V) := hf.continuousOn.integrableOn_compact isCompact_quadrants

/-- The integral over the quadrants in the coordinates of the unit cube. -/
theorem cubeIntegral_eq (f : (V → ℝ) → ℝ) :
    Gap.cubeIntegral (fun u => f ((Real.pi / 2) • u)) =
      ((Real.pi / 2) ^ Fintype.card V)⁻¹ * ∫ t in quadrants V, f t := by
  have h1 : MeasurePreserving (fun x : V → I => fun i => (x i).val) volume
      (volume.restrict (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1)) := by
    have h2 := measurePreserving_pi (fun _ : V => (volume : Measure I))
      (fun _ : V => (volume : Measure ℝ).restrict (Set.Icc 0 1)) (f := fun _ => Subtype.val)
      fun _ => measurePreserving_subtypeVal measurableSet_Icc
    rwa [← Measure.restrict_pi_pi] at h2
  have he : MeasurableEmbedding (fun x : V → I => fun i => (x i).val) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i))
      (fun x y h => funext fun i => Subtype.ext (congrFun h i))
      (Continuous.isClosedMap (continuous_pi fun i =>
        continuous_subtypeVal.comp (continuous_apply i)))).measurableEmbedding
  have hs : (Real.pi / 2) • (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) = quadrants V := by
    have hp : 0 < Real.pi / 2 := by positivity
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne']
    simp only [Set.mem_univ_pi, Pi.smul_apply, smul_eq_mul, Set.mem_Icc, quadrants, Pi.le_def,
      Pi.zero_apply, ← forall_and]
    refine forall_congr' fun i => and_congr ?_ ?_
    · rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr hp)]
    · rw [inv_mul_le_iff₀ hp, mul_one]
  rw [Gap.cubeIntegral, h1.integral_comp he fun t => f ((Real.pi / 2) • t),
    Measure.setIntegral_comp_smul_of_pos _ _ _ (by positivity), hs, smul_eq_mul]
  simp

omit [Fintype V] in
theorem partial_rescale {Φ Φ' : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ Φ' i) (θ : ℝ) :
    HasPartial (fun u => Φ (θ • u)) (fun u => θ * Φ' (θ • u)) i := fun u => by
  have h1 : HasDerivAt (fun s : ℝ => θ * s) θ (u i) := by
    simpa using (hasDerivAt_id' (u i)).const_mul θ
  have h2 := (h (θ • u)).comp (u i) h1
  have e (s : ℝ) : θ • Function.update u i s = Function.update (θ • u) i (θ * s) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [e]
  exact h2.congr_deriv (mul_comm _ _)

/-- The angle weight in the coordinates of the unit cube. -/
theorem drift_angle (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i) :
    Gap.Drift (fun u => Real.log (angleWeight J ℓ r ((Real.pi / 2) • u)))
      (fun u => torque J ℓ r ((Real.pi / 2) • u))
      (fun i u => (Real.pi / 2)⁻¹ * (firstMean J ℓ ((Real.pi / 2) • u) i *
        secondMean J r ((Real.pi / 2) • u) i))
      (fun i u => fluxSlope J ℓ r i ((Real.pi / 2) • u))
      (fun i u => Real.pi / 2 * torqueSlope J ℓ r i ((Real.pi / 2) • u))
      (fun i => (Real.pi / 2)⁻¹ ^ 2 * (min (ℓ i) (r i))⁻¹) := by
  set θ := Real.pi / 2
  have hθ : 0 < θ := by positivity
  have hℓ' (i : V) := (hℓ i).le
  have hr' (i : V) := (hr i).le
  have hs : Continuous fun u : V → ℝ => θ • u := continuous_const_smul θ
  have hcube {u : V → ℝ} (hu : u ∈ Set.Icc (0 : V → ℝ) 1) : θ • u ∈ quadrants V :=
    ⟨fun i => mul_nonneg hθ.le (hu.1 i), fun i => mul_le_of_le_one_right hθ.le (hu.2 i)⟩
  have hw (u : V → ℝ) : Real.exp (Real.log (angleWeight J ℓ r (θ • u))) =
      angleWeight J ℓ r (θ • u) := Real.exp_log (angleWeight_pos _ _ _ _)
  refine
    { contW := ((continuous_angleWeight J ℓ r).comp hs).log fun _ => (angleWeight_pos _ _ _ _).ne'
      contT := (continuous_torque J ℓ r).comp hs
      contv := fun i => continuous_const.mul (((continuous_firstMean J ℓ i).comp hs).mul
        ((continuous_secondMean J r i).comp hs))
      contD := fun i => (continuous_fluxSlope J ℓ r i).comp hs
      contS := fun i => continuous_const.mul ((continuous_torqueSlope J ℓ r i).comp hs)
      supermodular := fun s hs t ht => ?_
      flux := fun i => ?_
      slope := fun i => partial_rescale (hasPartial_torque J ℓ r i) θ
      divergence := fun t _ => ?_
      pos := fun i => mul_pos (by positivity) (inv_pos.mpr (lt_min (hℓ i) (hr i)))
      nonneg := fun i t ht => mul_nonneg (by positivity)
        (mul_nonneg (firstMean_nonneg hJ hℓ' (hcube ht) i) (secondMean_nonneg hJ hr' (hcube ht) i))
      face := fun i t ht h => ?_
      inner := fun i t ht h0 h1 => ?_
      bound := fun i t ht => ?_ }
  · have h1 := angleWeight_lattice hJ hℓ' hr' (hcube hs) (hcube ht)
    have e1 : θ • s ⊓ θ • t = θ • (s ⊓ t) := funext fun i => (mul_min_of_nonneg _ _ hθ.le).symm
    have e2 : θ • s ⊔ θ • t = θ • (s ⊔ t) := funext fun i => (mul_max_of_nonneg _ _ hθ.le).symm
    rw [e1, e2] at h1
    have h2 := Real.log_le_log (mul_pos (angleWeight_pos _ _ _ _) (angleWeight_pos _ _ _ _)) h1
    rwa [Real.log_mul (angleWeight_pos _ _ _ _).ne' (angleWeight_pos _ _ _ _).ne',
      Real.log_mul (angleWeight_pos _ _ _ _).ne' (angleWeight_pos _ _ _ _).ne'] at h2
  · have h1 := partial_const_mul θ⁻¹ (partial_rescale (hasPartial_flux J ℓ r i) θ)
    have e1 : (fun u => Real.exp (Real.log (angleWeight J ℓ r (θ • u))) *
        (θ⁻¹ * (firstMean J ℓ (θ • u) i * secondMean J r (θ • u) i))) =
        fun u => θ⁻¹ * flux J ℓ r i (θ • u) := by
      funext u
      rw [hw, flux_eq]
      ring
    have e2 : (fun u => fluxSlope J ℓ r i (θ • u)) =
        fun u => θ⁻¹ * (θ * fluxSlope J ℓ r i (θ • u)) := by
      funext u
      rw [inv_mul_cancel_left₀ hθ.ne']
    rw [e1, e2]
    exact h1
  · rw [hw]
    exact sum_fluxSlope J ℓ r _
  · have hz (K : V → V → ℝ) (m a : V → ℝ) (ha : a i = 0) :
        mean (scaled K a) (scaledField m a) i = 0 := by
      have h1 := covariance_identity (scaled K a) (scaledField m a) i i
      have h2 := mean_self_split (scaled K a) (scaledField m a) i
      have h3 (b : Bool) : removedField (scaled K a) (scaledField m a) i b =
          removedField (scaled K a) (scaledField m a) i true := by
        funext j
        simp [removedField, scaled, ha]
      rw [h2, pinPart, pinPart, h3 false]
      simp [scaledField, ha]
    rcases h with h | h
    · have : sines (θ • t) i = 0 := by simp [sines, h]
      simp only [secondMean, hz J r _ this, mul_zero]
    · have : cosines (θ • t) i = 0 := by simp [cosines, h, θ]
      simp only [firstMean, hz J ℓ _ this, zero_mul, mul_zero]
  · have ht' := hcube ht
    have h2 : θ * t i < θ := mul_lt_of_lt_one_right hθ h1
    have h3 : 0 < θ * t i := mul_pos hθ h0
    refine mul_pos (inv_pos.mpr hθ) (mul_pos ?_ ?_)
    · refine mean_scaled_pos hJ hℓ' (cosines_nonneg ht') (mul_pos (hℓ i) ?_)
      exact Real.cos_pos_of_mem_Ioo ⟨by
        change -θ < θ * t i
        linarith, h2⟩
    · refine mean_scaled_pos hJ hr' (sines_nonneg ht') (mul_pos (hr i) ?_)
      exact Real.sin_pos_of_pos_of_lt_pi h3 (h2.trans (by simp only [θ]; linarith [Real.pi_pos]))
  · have h1 := le_torqueSlope hJ hℓ' hr' (hcube ht) i
    have hd : 0 < min (ℓ i) (r i) := lt_min (hℓ i) (hr i)
    rw [← le_inv_mul_iff₀ hd] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hθ).le
    refine h2.trans_eq ?_
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
