module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Clip

/-! # Integrated cutoff error against the mixed reference channel -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open Signs Signs.Tail

variable (μ : Channel.State) (X : ℝ) (D : Finset White.Tag) (A L : Finset Tag)
    (q : ℕ)

def cost (σ : Channel.Field) (p : Output) : ℝ :=
  (likelihood X D A σ p + 1) * Tail.loss L q σ

theorem cost_nonneg (σ : Channel.Field) (p : Output) : 0 ≤ cost X D A L q σ p :=
  mul_nonneg (add_nonneg (likelihood_pos ..).le zero_le_one) (loss_nonneg ..)

theorem continuous_cost (p : Output) : Continuous fun σ => cost X D A L q σ p :=
  ((continuous_likelihood ..).add continuous_const).mul (continuous_loss L q)

theorem measurable_cost : Measurable (Function.uncurry (cost X D A L q)) :=
  ((measurable_likelihood ..).add measurable_const).mul
    ((continuous_loss L q).measurable.comp measurable_fst)

def fee (p : Output) : ℝ := ∫ σ, cost X D A L q σ p ∂μ.toMeasure

theorem fee_nonneg (p : Output) : 0 ≤ fee μ X D A L q p :=
  integral_nonneg fun _ => cost_nonneg ..

theorem measurable_fee : Measurable (fee μ X D A L q) :=
  (measurable_cost X D A L q).stronglyMeasurable.integral_prod_left'.measurable

theorem cost_mass (σ : Channel.Field) :
    (∫⁻ p, ENNReal.ofReal (cost X D A L q σ p) ∂referenceLaw) =
      2 * ENNReal.ofReal (Tail.loss L q σ) := by
  have hm : Measurable fun p => ENNReal.ofReal (likelihood X D A σ p) :=
    ((measurable_likelihood X D A).comp measurable_prodMk_left).ennreal_ofReal
  simp only [cost,ENNReal.ofReal_mul' (loss_nonneg ..),
    ENNReal.ofReal_add (likelihood_pos ..).le zero_le_one,ENNReal.ofReal_one]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hm,likelihood_mass]
  simp [one_add_one_eq_two]

theorem fee_mass :
    (∫⁻ p, ENNReal.ofReal (fee μ X D A L q p) ∂referenceLaw) =
      2 * ENNReal.ofReal (∫ σ, Tail.loss L q σ ∂μ.toMeasure) := by
  have he (p : Output) : ENNReal.ofReal (fee μ X D A L q p) =
      ∫⁻ σ, ENNReal.ofReal (cost X D A L q σ p) ∂μ.toMeasure :=
    ofReal_integral_eq_lintegral_ofReal
      ((continuous_cost ..).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun _ => cost_nonneg ..)
  have hm : Measurable (Function.uncurry fun p σ => ENNReal.ofReal (cost X D A L q σ p)) :=
    ((measurable_cost ..).comp measurable_swap).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [cost_mass]
  rw [lintegral_const_mul _ (continuous_loss ..).measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal
      ((continuous_loss L q).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun _ => loss_nonneg ..)]

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
