module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Associate
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The covariance of a bounded local function of the signs with an arbitrary
function of other signs, in terms of the square norm of the latter. The local
function is replaced by its conditional mean given the other signs. The square
norm of this mean is again a covariance of two bounded functions,
continuity/scalar-variance/average.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign

open MeasureTheory
open Mark (Axes)
open Local (pairCovariance values)
open scoped Classical

variable {N : ℕ+} {A D : Finset Site} {β : ℝ} {E : Axes N} {η : SpinConfiguration N}
  {f g : Signs → ℝ}

/-- The signs in `A` as a σ-algebra. -/
@[instance_reducible] def signsIn (A : Finset Site) : MeasurableSpace Signs :=
  MeasurableSpace.comap (values A) inferInstance

theorem signsIn_le (A : Finset Site) : signsIn A ≤ (inferInstance : MeasurableSpace Signs) :=
  (Local.continuous_values A).measurable.comap_le

theorem readsSigns_of_measurable (h : StronglyMeasurable[signsIn A] f) : ReadsSigns f A :=
  fun _ _ he => h.factorsThrough (Prod.ext (funext fun i => (he i.val i.property).1)
    (funext fun i => (he i.val i.property).2))

theorem stronglyMeasurable_of_reads (h : ReadsSigns f A) : StronglyMeasurable[signsIn A] f := by
  have he : f = (fun c => f (Local.fill (A := A) c)) ∘ values A :=
    funext fun p => (Local.Reads.fill_values h p).symm
  rw [he]
  exact ((measurable_of_countable _).comp (comap_measurable (values A))).stronglyMeasurable

/-- A bounded function has a version of its mean given the signs in `A` which
reads only these signs and has the same bound. -/
theorem exists_mean (P : Measure Signs) [IsProbabilityMeasure P] (hg : Continuous g)
    (hC : ∀ ω, |g ω| ≤ 1) (A : Finset Site) :
    ∃ h : Signs → ℝ, ReadsSigns h A ∧ (∀ ω, |h ω| ≤ 1) ∧
      ∀ f, ReadsSigns f A → ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * h ω ∂P := by
  have hgi : Integrable g P := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  let h₀ := P[g | signsIn A]
  let h (ω : Signs) : ℝ := max (-1) (min 1 (h₀ ω))
  have hr₀ : ReadsSigns h₀ A := readsSigns_of_measurable stronglyMeasurable_condExp
  have hb : ∀ᵐ ω ∂P, |h₀ ω| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hC)
  refine ⟨h, fun ω ζ he => by simp only [h, hr₀ ω ζ he], fun ω => abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun f hf => ?_⟩
  obtain ⟨B, _, hB⟩ := Local.Reads.exists_bound hf
  have h1 := condExp_stronglyMeasurable_mul_of_bound (signsIn_le A)
    (stronglyMeasurable_of_reads hf) hgi B (ae_of_all P hB)
  have h2 := integral_condExp (μ := P) (f := f * g) (signsIn_le A)
  refine Eq.trans h2.symm (integral_congr_ae ?_)
  filter_upwards [h1, hb] with ω h3 h4
  rw [h3, Pi.mul_apply]
  have h5 := abs_le.mp h4
  simp only [h]
  rw [min_eq_right h5.2, max_eq_right h5.1]

/-- The covariance through the square norm of one factor and the two-point
functions between the two sets of sites. -/
theorem abs_signCov_le_sqrt (hβ : 0 ≤ β) (hf : ReadsSigns f A) (hg : ReadsSigns g D)
    (hC : ∀ ω, |g ω| ≤ 1) : |signCov β E η f g| ≤
      √(∫ ω, f ω ^ 2 ∂signLaw β E η) * √(∑ x ∈ A, ∑ y ∈ D, pairCovariance β 0 E η x y) := by
  let P := signLaw β E η
  have hf' : Continuous f := Local.Reads.continuous hf
  have hg' : Continuous g := Local.Reads.continuous hg
  obtain ⟨h, hh, hh1, he⟩ := exists_mean P hg' hC A
  have hh' : Continuous h := Local.Reads.continuous hh
  have hi {k : Signs → ℝ} (hk : Continuous k) : Integrable k P := integrable_signs hk η
  have h1 : ∫ ω, g ω ∂P = ∫ ω, h ω ∂P := by
    simpa using he (fun _ => 1) fun _ _ _ => rfl
  let c := ∫ ω, h ω ∂P
  have hcov (k : Signs → ℝ) (hk : ReadsSigns k A) :
      signCov β E η k g = ∫ ω, k ω * (h ω - c) ∂P := by
    have hk' : Continuous k := Local.Reads.continuous hk
    have e1 : ∫ ω, k ω * (h ω - c) ∂P = ∫ ω, k ω * h ω ∂P - (∫ ω, k ω ∂P) * c := by
      have i1 : Integrable (fun ω => k ω * h ω) P := hi (hk'.mul hh')
      have i2 : Integrable (fun ω => k ω * c) P := hi (hk'.mul continuous_const)
      simp only [mul_sub]
      rw [integral_sub i1 i2, integral_mul_const]
    rw [e1, signCov, ← he k hk, h1]
  have hsq : ∫ ω, (h ω - c) ^ 2 ∂P = signCov β E η h g := by
    have hz : ∫ ω, c * (h ω - c) ∂P = 0 := by
      rw [integral_const_mul, integral_sub (hi hh') (hi continuous_const), integral_const,
        probReal_univ, one_smul]
      simp [c]
    have i1 : Integrable (fun ω => h ω * (h ω - c)) P := hi (hh'.mul (hh'.sub continuous_const))
    have i2 : Integrable (fun ω => c * (h ω - c)) P :=
      hi (continuous_const.mul (hh'.sub continuous_const))
    rw [hcov h hh, ← sub_zero (∫ ω, h ω * (h ω - c) ∂P), ← hz, ← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h2 : signCov β E η h g ≤ ∑ x ∈ A, ∑ y ∈ D, pairCovariance β 0 E η x y := by
    have := abs_signCov_le (E := E) (η := η) hβ hh hh1 hg hC
    rw [one_mul, one_mul] at this
    exact (le_abs_self _).trans this
  have h3 := FixedCenter.Large.Cylinder.sq_integral_mul_le (ρ := P) hf' (hh'.sub (continuous_const (y := c)))
  rw [hcov f hf, ← Real.sqrt_mul (integral_nonneg fun ω => sq_nonneg _)]
  refine Real.abs_le_sqrt (h3.trans (mul_le_mul_of_nonneg_left ?_
    (integral_nonneg fun ω => sq_nonneg _)))
  exact hsq.trans_le h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign
end
