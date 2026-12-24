module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Kernel
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The conditional covariance and variance of one spin component at fixed
orthogonal projection. The expected conditional covariance of the heights is
below the one of their signs, and the expected conditional variance of a sum
is bounded by the sum of the squared weights,
continuity/scalar-variance/projection.md (1) and (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

open scoped ProbabilityTheory

/-- The sign of the height along an axis at one site. -/
def signOf (u : Spin N) (x : Site) (σ : SpinConfiguration N) : ℝ := sign (signs u σ x)

/-- The expected conditional covariance of two readings at fixed projection. -/
def expectedCovariance (ν : ProbabilityMeasure (SpinConfiguration N)) (u : Spin N)
    (F G : SpinConfiguration N → ℝ) : ℝ :=
  ∫ σ, (ν.toMeasure[fun τ => F τ * G τ | projected u] σ -
    ν.toMeasure[F | projected u] σ * ν.toMeasure[G | projected u] σ) ∂ν.toMeasure

theorem expectedCovariance_signs (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (x y : Site) :
    expectedCovariance ν u (signOf u x) (signOf u y) =
      ∫ σ, frozenCovariance β e H u σ x y ∂ν.toMeasure := by
  have hm (x : Site) : Measurable fun ω : Site → Bool => sign (ω x) :=
    (continuous_sign x).measurable
  have h1 (b : Bool) : |sign b| ≤ 1 := (sign_abs b).le
  have hx := hν.condExp_signs hβ u hu (hm x) (B := 1) fun ω => h1 _
  have hy := hν.condExp_signs hβ u hu (hm y) (B := 1) fun ω => h1 _
  have hxy := hν.condExp_signs hβ u hu ((hm x).mul (hm y)) (B := 1) fun ω =>
    abs_le.mpr (sign_mul_mem _ _)
  refine integral_congr_ae ?_
  filter_upwards [hx, hy, hxy] with σ h₁ h₂ h₃
  exact (congrArg₂ (· - ·) h₃ (congrArg₂ (· * ·) h₁ h₂)).symm

theorem measurable_height (u : Spin N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => height u (σ x) :=
  ((continuous_height u).comp (continuous_apply x)).measurable

theorem abs_height_le (u s : Spin N) : |height u s| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]

theorem expectedCovariance_heights (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (x y : Site) :
    expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) =
      ∫ σ, amplitude u σ x * amplitude u σ y * frozenCovariance β e H u σ x y ∂ν.toMeasure := by
  have hx := hν.condExp_eq hβ u hu (measurable_height u x) (B := 1) fun σ => abs_height_le u _
  have hy := hν.condExp_eq hβ u hu (measurable_height u y) (B := 1) fun σ => abs_height_le u _
  have hm : Measurable fun σ : SpinConfiguration N => height u (σ x) * height u (σ y) :=
    (measurable_height u x).mul (measurable_height u y)
  have hxy := hν.condExp_eq hβ u hu hm (B := 1) fun σ => by
      rw [abs_mul]
      exact (mul_le_mul (abs_height_le u _) (abs_height_le u _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
  refine integral_congr_ae ?_
  filter_upwards [hx, hy, hxy] with σ h₁ h₂ h₃
  refine (congrArg₂ (· - ·) h₃ (congrArg₂ (· * ·) h₁ h₂)).symm.trans ?_
  rw [integral_frozen_measurable u β e H σ (measurable_height u x),
    integral_frozen_measurable u β e H σ (measurable_height u y),
    integral_frozen_measurable u β e H σ hm]
  have hs (ω : Site → Bool) : amplitude u σ x * sign (ω x) * (amplitude u σ y * sign (ω y)) =
      amplitude u σ x * amplitude u σ y * (sign (ω x) * sign (ω y)) := mul_mul_mul_comm _ _ _ _
  simp only [height_paint, hs]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, frozenCovariance,
    signCovariance]
  ring

theorem integrable_frozenCovariance (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (u : Spin N) (x y : Site)
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable (fun σ => frozenCovariance β e H u σ x y) ν.toMeasure :=
  .of_bound (measurable_frozenCovariance hβ e H u x y).aestronglyMeasurable 2
    (ae_of_all _ fun σ => (abs_of_nonneg (frozenCovariance_mem hβ e H u σ x y).1).trans_le
      (frozenCovariance_mem hβ e H u σ x y).2)

/-- The heights are less correlated than their signs at fixed projection. -/
theorem expectedCovariance_mem (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (x y : Site) :
    expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) ∈
      Set.Icc 0 (expectedCovariance ν u (signOf u x) (signOf u y)) := by
  rw [expectedCovariance_heights hν hβ u hu, expectedCovariance_signs hν hβ u hu]
  have h (σ : SpinConfiguration N) :
      amplitude u σ x * amplitude u σ y * frozenCovariance β e H u σ x y ∈
        Set.Icc 0 (frozenCovariance β e H u σ x y) := by
    have hx := amplitude_mem u σ x
    have hy := amplitude_mem u σ y
    have hc := (frozenCovariance_mem hβ.le e H u σ x y).1
    exact ⟨mul_nonneg (mul_nonneg hx.1 hy.1) hc, mul_le_of_le_one_left hc
      ((mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1))⟩
  exact ⟨integral_nonneg fun σ => (h σ).1, integral_mono_of_nonneg (ae_of_all _ fun σ => (h σ).1)
    (integrable_frozenCovariance hβ.le e H u x y ν) (ae_of_all _ fun σ => (h σ).2)⟩

/-- The variance of a weighted sum of signs at frozen amplitudes. -/
theorem variance_law (β η : ℝ) (a : Site → ℝ) (S : Finset Site) (c : Site → ℝ) :
    (∫ ω, ((∑ x ∈ S, c x * sign (ω x)) -
      ∫ ω', ∑ x ∈ S, c x * sign (ω' x) ∂(law β η a).toMeasure)^2 ∂(law β η a).toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * signCovariance β η a x y := by
  let μ := law β η a
  let W (ω : Site → Bool) := ∑ x ∈ S, c x * sign (ω x)
  let m := ∫ ω, W ω ∂μ.toMeasure
  have hW : Continuous W := continuous_finsetSum _ fun x _ => (continuous_sign x).const_mul _
  have hs (x : Site) : Integrable (fun ω => c x * sign (ω x)) μ.toMeasure :=
    integral_test μ ((continuous_sign x).const_mul _)
  have hp (x y : Site) : Integrable (fun ω => c x * c y * (sign (ω x) * sign (ω y))) μ.toMeasure :=
    integral_test μ (((continuous_sign x).mul (continuous_sign y)).const_mul _)
  have hm : m = ∑ x ∈ S, c x * ∫ ω, sign (ω x) ∂μ.toMeasure := by
    unfold m W
    rw [integral_finsetSum _ fun x _ => hs x]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  have h2 : (∫ ω, W ω ^ 2 ∂μ.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * ∫ ω, sign (ω x) * sign (ω y) ∂μ.toMeasure := by
    have he (ω : Site → Bool) : W ω ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S, c x * c y * (sign (ω x) * sign (ω y)) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [he]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hp x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hp x y]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  have h3 : (∫ ω, (W ω - m)^2 ∂μ.toMeasure) = (∫ ω, W ω ^ 2 ∂μ.toMeasure) - m^2 := by
    have i1 : Integrable (fun ω => W ω ^ 2) μ.toMeasure := integral_test μ (hW.pow 2)
    have i2 : Integrable (fun ω => 2*m * W ω) μ.toMeasure :=
      (integral_test μ hW).const_mul (2*m)
    have i3 : Integrable (fun ω => W ω ^ 2 - 2*m * W ω) μ.toMeasure := i1.sub i2
    calc
      _ = ∫ ω, W ω ^ 2 - 2*m * W ω + m^2 ∂μ.toMeasure :=
        integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = _ := by
        rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
          integral_const, probReal_univ, one_smul]
        change _ - 2*m*m + m^2 = _
        ring
  change (∫ ω, (W ω - m)^2 ∂μ.toMeasure) = _
  rw [h3, h2, hm, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [signCovariance]
  ring

/-- The conditional variance of a sum of heights is the form of the expected
conditional covariances. -/
theorem IsSelectedState.integral_sq_frozen (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (u : Spin N) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (S : Finset Site) (b : Site → ℝ) :
    let T := fun σ : SpinConfiguration N => ∑ x ∈ S, b x * height u (σ x)
    (∫ σ, (T σ - ν.toMeasure[T | projected u] σ)^2 ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, b x * b y *
        expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) := by
  intro T
  have hT : Measurable T := Finset.measurable_sum _ fun x _ => (measurable_height u x).const_mul _
  have hTb (σ : SpinConfiguration N) : |T σ| ≤ ∑ x ∈ S, |b x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_height_le u _)
  let g (σ : SpinConfiguration N) := ∫ τ, T τ ∂(frozenLaw u β e H σ).toMeasure
  have hg : Measurable g :=
    ((stronglyMeasurable_frozen u hβ.le e H hT).mono (projected_le u)).measurable
  have hgb (σ : SpinConfiguration N) : |g σ| ≤ ∑ x ∈ S, |b x| := by
    refine (norm_integral_le_of_norm_le_const (f := T) (C := ∑ x ∈ S, |b x|)
      (ae_of_all _ fun τ => hTb τ)).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hsq : Measurable fun σ => (T σ - g σ)^2 := (hT.sub hg).pow_const 2
  have hi : Integrable (fun σ => (T σ - g σ)^2) ν.toMeasure := by
    refine .of_bound hsq.aestronglyMeasurable ((2 * ∑ x ∈ S, |b x|)^2) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (by linarith only [hTb σ, hgb σ])
  have h1 : (∫ σ, (T σ - ν.toMeasure[T | projected u] σ)^2 ∂ν.toMeasure) =
      ∫ σ, (T σ - g σ)^2 ∂ν.toMeasure :=
    integral_congr_ae ((hν.condExp_eq hβ u hu hT hTb).mono fun σ hσ =>
      congrArg (fun z => (T σ - z)^2) hσ.symm)
  have hp (σ : SpinConfiguration N) (ω : Site → Bool) :
      T (paint u σ ω) = ∑ x ∈ S, b x * amplitude u σ x * sign (ω x) :=
    Finset.sum_congr rfl fun x _ => by rw [height_paint, mul_assoc]
  have h2 (σ : SpinConfiguration N) :
      (∫ τ, (T τ - g τ)^2 ∂(frozenLaw u β e H σ).toMeasure) =
        ∑ x ∈ S, ∑ y ∈ S, b x * b y * (amplitude u σ x * amplitude u σ y *
          frozenCovariance β e H u σ x y) := by
    rw [integral_frozen_measurable u β e H σ hsq]
    have hge (ω : Site → Bool) : g (paint u σ ω) = ∫ ω', ∑ x ∈ S, b x * amplitude u σ x *
        sign (ω' x) ∂(law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).toMeasure := by
      unfold g
      rw [frozenLaw_of_projection (projection_paint u σ ω) β e H,
        integral_frozen_measurable u β e H σ hT]
      simp only [hp]
    simp only [hge, hp]
    rw [variance_law]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [frozenCovariance]
      ring
  have hint (x y : Site) : Integrable (fun σ => b x * b y * (amplitude u σ x * amplitude u σ y *
      frozenCovariance β e H u σ x y)) ν.toMeasure := by
    have hm : Measurable fun σ => amplitude u σ x * amplitude u σ y *
        frozenCovariance β e H u σ x y :=
      ((measurable_amplitude u x).mul (measurable_amplitude u y)).mul
        (measurable_frozenCovariance hβ.le e H u x y)
    refine ((integrable_frozenCovariance hβ.le e H u x y ν).mono hm.aestronglyMeasurable
      (ae_of_all _ fun σ => ?_)).const_mul _
    have hx := amplitude_mem u σ x
    have hy := amplitude_mem u σ y
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (mul_nonneg hx.1 hy.1)]
    exact (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)
  rw [h1, hν.integral_eq hβ u hu hi]
  simp only [h2]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hint x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, expectedCovariance_heights hν hβ u hu]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
