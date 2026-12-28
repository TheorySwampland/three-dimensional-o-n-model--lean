module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Spectrum
public import NonzeroQFT.HankelLaplaceUnique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Coherence of the finite spectra with different delays. An ordinary
Laplace measure may have infinite mass. A single positive delay makes
it finite, so pushforward by exp(-E) reduces uniqueness to the compact
monomial moment problem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set
open scoped ENNReal

variable {σ τ : Measure ℝ} {r t : ℝ}

def damping (σ : Measure ℝ) (r : ℝ) :=
  σ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(r * x))))

private theorem meas_damping (r : ℝ) :
    Measurable (fun x => ENNReal.ofReal (Real.exp (-(r * x)))) := by fun_prop

theorem damping_ae {p : ℝ → Prop} :
    (∀ᵐ x ∂damping σ r, p x) ↔ ∀ᵐ x ∂σ, p x := by
  rw [damping, ae_withDensity_iff (meas_damping _)]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, Real.exp_pos, true_implies]

theorem damping_zero (σ : Measure ℝ) : damping σ 0 = σ := by
  simp [damping, ← Pi.one_def]

theorem damping_add (σ : Measure ℝ) (r t : ℝ) :
    damping (damping σ r) t = damping σ (r + t) := by
  rw [damping, damping, ← withDensity_mul _ (meas_damping _) (meas_damping _), damping]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem damping_injective (r : ℝ) : Function.Injective (fun σ => damping σ r) := by
  intro μ ν he
  simpa only [damping_add, add_neg_cancel, damping_zero] using
    congrArg (fun σ => damping σ (-r)) he

theorem damping_finite :
    IsFiniteMeasure (damping σ r) ↔ Integrable (fun x => Real.exp (-(r * x))) σ := by
  rw [← integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero,
    damping, integrable_withDensity_iff_integrable_smul' (meas_damping _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_one]

theorem laplace_damping (σ : Measure ℝ) (r t : ℝ) :
    laplace (damping σ r) t = laplace σ (r + t) := by
  unfold laplace damping
  rw [integral_withDensity_eq_integral_toReal_smul (meas_damping _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

private abbrev UnitInterval := Icc (0 : ℝ) 1

private def exponent (x : ℝ) : UnitInterval :=
  ⟨Real.exp (-max x 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem exponent_measurable : Measurable exponent :=
  (show Continuous (fun x : ℝ => Real.exp (-max x 0)) by fun_prop).subtype_mk _ |>.measurable

private def logEnergy (x : UnitInterval) := -Real.log x.val

private theorem recover (hσ : ∀ᵐ x ∂σ, 0 ≤ x) : (σ.map exponent).map logEnergy = σ := by
  rw [Measure.map_map (show Measurable logEnergy by unfold logEnergy; fun_prop)
    exponent_measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hσ] with x hx
  simp only [Function.comp_apply, logEnergy, exponent, max_eq_left hx, Real.log_exp, neg_neg, id_eq]

private theorem monomial (hσ : ∀ᵐ x ∂σ, 0 ≤ x) (n : ℕ) :
    (∫ x : UnitInterval, (x : ℝ) ^ n ∂(σ.map exponent)) = laplace σ n := by
  rw [integral_map (f := fun x : UnitInterval => (x : ℝ) ^ n) exponent_measurable.aemeasurable
    (continuous_subtypeVal.pow n).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hσ] with x hx
  simp only [exponent, max_eq_left hx, ← Real.exp_natCast_mul, mul_neg]

theorem finite_laplace_ext [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (hσ : ∀ᵐ x ∂σ, 0 ≤ x) (hτ : ∀ᵐ x ∂τ, 0 ≤ x)
    (he : ∀ n : ℕ, laplace σ n = laplace τ n) : σ = τ := by
  have hm : σ.map exponent = τ.map exponent := by
    let M : FiniteMeasure UnitInterval := ⟨σ.map exponent, inferInstance⟩
    let N : FiniteMeasure UnitInterval := ⟨τ.map exponent, inferInstance⟩
    have hh : M = N := NonzeroQFT.unitInterval_eq_of_moments
      (fun n => (monomial hσ n).trans ((he n).trans (monomial hτ n).symm))
    exact congrArg FiniteMeasure.toMeasure hh
  exact (recover hσ).symm.trans ((congrArg (fun ρ : Measure UnitInterval => ρ.map logEnergy) hm).trans
    (recover hτ))

theorem laplace_ext (hσ : ∀ᵐ x ∂σ, 0 ≤ x) (hτ : ∀ᵐ x ∂τ, 0 ≤ x)
    (hi : Integrable (fun x => Real.exp (-(1 * x))) σ)
    (hj : Integrable (fun x => Real.exp (-(1 * x))) τ)
    (he : ∀ r : ℝ, 0 < r → laplace σ r = laplace τ r) : σ = τ := by
  have := damping_finite.mpr hi
  have := damping_finite.mpr hj
  apply damping_injective 1
  refine finite_laplace_ext (damping_ae.mpr hσ) (damping_ae.mpr hτ) ?_
  intro n
  rw [laplace_damping, laplace_damping]
  exact he _ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
