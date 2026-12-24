module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Variance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.Linarith

/-! The Poincaré inequality for the quadrant angles of a finite ferromagnet of
two-component spins in positive fields. For spins of length `ρ_i` the constant
at `i` is the reciprocal of the smaller field times `ρ_i`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Gap (HasPartial)
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {ℓ r : V → ℝ}

theorem quadrants_nonempty (V : Type) : (quadrants V).Nonempty :=
  ⟨0, le_rfl, fun _ => by have := Real.pi_pos; simp; positivity⟩

theorem angleTotal_pos (J : V → V → ℝ) (ℓ r : V → ℝ) : 0 < angleTotal J ℓ r := by
  have h1 := cubeIntegral_eq (angleWeight J ℓ r)
  have h2 : 0 < Gap.cubeIntegral fun u => angleWeight J ℓ r ((Real.pi / 2) • u) :=
    Gap.cubeIntegral_pos ((continuous_angleWeight J ℓ r).comp (continuous_const_smul _))
      fun _ => angleWeight_pos _ _ _ _
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- Integrals with respect to the law of the angles. -/
theorem integral_angleLaw (J : V → V → ℝ) (ℓ r : V → ℝ) (f : (V → ℝ) → ℝ) :
    ∫ t, f t ∂angleLaw J ℓ r =
      (∫ t in quadrants V, angleWeight J ℓ r t * f t) / angleTotal J ℓ r := by
  have hZ := angleTotal_pos J ℓ r
  have hm : Measurable fun t => ENNReal.ofReal (angleWeight J ℓ r t / angleTotal J ℓ r) :=
    ((continuous_angleWeight J ℓ r).measurable.div_const _).ennreal_ofReal
  rw [angleLaw, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (angleWeight_pos _ _ _ _).le hZ.le), smul_eq_mul]
  ring

instance (J : V → V → ℝ) (ℓ r : V → ℝ) : IsProbabilityMeasure (angleLaw J ℓ r) := by
  have hZ := angleTotal_pos J ℓ r
  have hc : Continuous fun t => angleWeight J ℓ r t / angleTotal J ℓ r :=
    (continuous_angleWeight J ℓ r).div_const _
  constructor
  rw [angleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_quadrants hc)
      (ae_of_all _ fun t => div_nonneg (angleWeight_pos _ _ _ _).le hZ.le),
    integral_div, ← angleTotal, div_self hZ.ne', ENNReal.ofReal_one]

theorem memLp_angleLaw {f : (V → ℝ) → ℝ} (hf : Continuous f) (p : ENNReal) :
    MemLp f p (angleLaw J ℓ r) := by
  obtain ⟨M, hM⟩ := (isCompact_quadrants (V := V)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact (ae_restrict_iff' isCompact_quadrants.measurableSet).mpr (ae_of_all _ hM)

/-- The variance is bounded by the Dirichlet form with the reciprocal fields. -/
theorem variance_angle_le (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i)
    {F : (V → ℝ) → ℝ} {G : V → (V → ℝ) → ℝ} (hF : Continuous F) (hG : ∀ i, Continuous (G i))
    (hd : ∀ i, HasPartial F (G i) i) :
    Var[F; angleLaw J ℓ r] ≤
      ∑ i, (min (ℓ i) (r i))⁻¹ * ∫ t, G i t ^ 2 ∂angleLaw J ℓ r := by
  have hs : Continuous fun u : V → ℝ => (Real.pi / 2) • u := continuous_const_smul _
  have h1 := (drift_angle hJ hℓ hr).poincare (hF.comp hs)
    (G := fun i u => Real.pi / 2 * G i ((Real.pi / 2) • u))
    (fun i => continuous_const.mul ((hG i).comp hs))
    fun i => partial_rescale (hd i) (Real.pi / 2)
  have hw (u : V → ℝ) : Real.exp (Real.log (angleWeight J ℓ r ((Real.pi / 2) • u))) =
      angleWeight J ℓ r ((Real.pi / 2) • u) := Real.exp_log (angleWeight_pos _ _ _ _)
  simp only [hw, Function.comp_apply] at h1
  have hWc := continuous_angleWeight J ℓ r
  have e1 := cubeIntegral_eq fun t => angleWeight J ℓ r t * F t ^ 2
  have e2 := cubeIntegral_eq fun t => angleWeight J ℓ r t * F t
  have e3 := cubeIntegral_eq (angleWeight J ℓ r)
  have e4 := cubeIntegral_eq fun t => ∑ i, (min (ℓ i) (r i))⁻¹ * (angleWeight J ℓ r t * G i t ^ 2)
  have e5 : (fun u : V → ℝ => ∑ i, (Real.pi / 2)⁻¹ ^ 2 * (min (ℓ i) (r i))⁻¹ *
      (angleWeight J ℓ r ((Real.pi / 2) • u) * (Real.pi / 2 * G i ((Real.pi / 2) • u)) ^ 2)) =
      fun u => ∑ i, (min (ℓ i) (r i))⁻¹ *
        (angleWeight J ℓ r ((Real.pi / 2) • u) * G i ((Real.pi / 2) • u) ^ 2) := by
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.pi_pos.ne'
    field_simp
  rw [e5, e1, e2, e3, e4] at h1
  have hZ := angleTotal_pos J ℓ r
  set q : ℝ := ((Real.pi / 2) ^ Fintype.card V)⁻¹
  have hq : 0 < q := by positivity
  rw [variance_eq_sub (memLp_angleLaw hF 2)]
  simp only [Pi.pow_apply, integral_angleLaw]
  have e6 : (∫ t in quadrants V, ∑ i, (min (ℓ i) (r i))⁻¹ * (angleWeight J ℓ r t * G i t ^ 2)) =
      ∑ i, (min (ℓ i) (r i))⁻¹ * ∫ t in quadrants V, angleWeight J ℓ r t * G i t ^ 2 := by
    rw [integral_finsetSum _ fun i _ => ((integrableOn_quadrants
      (f := fun t => angleWeight J ℓ r t * G i t ^ 2)
      (hWc.mul ((hG i).pow 2))).const_mul _)]
    simp only [integral_const_mul]
  rw [e6] at h1
  change q * _ - (q * _) ^ 2 / (q * angleTotal J ℓ r) ≤ _ at h1
  set X := ∫ t in quadrants V, angleWeight J ℓ r t * F t ^ 2
  set Y := ∫ t in quadrants V, angleWeight J ℓ r t * F t
  have h2 : q * X - (q * Y) ^ 2 / (q * angleTotal J ℓ r) =
      q * angleTotal J ℓ r * (X / angleTotal J ℓ r - (Y / angleTotal J ℓ r) ^ 2) := by
    field_simp
  have h3 : q * ∑ i, (min (ℓ i) (r i))⁻¹ * ∫ t in quadrants V, angleWeight J ℓ r t * G i t ^ 2 =
      q * angleTotal J ℓ r * ∑ i, (min (ℓ i) (r i))⁻¹ *
        ((∫ t in quadrants V, angleWeight J ℓ r t * G i t ^ 2) / angleTotal J ℓ r) := by
    rw [mul_assoc, Finset.mul_sum (a := angleTotal J ℓ r)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [h2, h3] at h1
  exact le_of_mul_le_mul_left h1 (mul_pos hq hZ)

/-- The same bound in terms of the derivative of a smooth function. -/
theorem variance_angle_le_fderiv (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 < ℓ i)
    (hr : ∀ i, 0 < r i) {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    Var[F; angleLaw J ℓ r] ≤ ∑ i, (min (ℓ i) (r i))⁻¹ *
      ∫ t, fderiv ℝ F t (Pi.single i 1) ^ 2 ∂angleLaw J ℓ r := by
  refine variance_angle_le hJ hℓ hr hF.continuous
    (fun i => (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const) fun i t => ?_
  have h1 := (hF.differentiable one_ne_zero (Function.update t i (t i))).hasFDerivAt.comp_hasDerivAt
    (t i) (hasDerivAt_update t i (t i))
  rwa [Function.update_eq_self] at h1

/-- Spins of positive lengths `ρ_i`, as after conditioning on further
components. The fields are multiplied by the lengths. -/
theorem variance_radius_le (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i)
    {ρ : V → ℝ} (hρ : ∀ i, 0 < ρ i)
    {F : (V → ℝ) → ℝ} {G : V → (V → ℝ) → ℝ} (hF : Continuous F) (hG : ∀ i, Continuous (G i))
    (hd : ∀ i, HasPartial F (G i) i) :
    Var[F; angleLaw (scaled J ρ) (scaledField ℓ ρ) (scaledField r ρ)] ≤
      ∑ i, (min (ℓ i) (r i) * ρ i)⁻¹ *
        ∫ t, G i t ^ 2 ∂angleLaw (scaled J ρ) (scaledField ℓ ρ) (scaledField r ρ) := by
  have h1 := variance_angle_le (scaled_nonneg hJ fun i => (hρ i).le)
    (fun i => mul_pos (hℓ i) (hρ i)) (fun i => mul_pos (hr i) (hρ i)) hF hG hd
  refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [min_mul_of_nonneg _ _ (hρ i).le]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
