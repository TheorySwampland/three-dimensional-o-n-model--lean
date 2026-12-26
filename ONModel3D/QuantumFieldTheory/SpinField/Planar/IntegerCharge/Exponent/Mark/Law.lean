module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two labelled choices of partner for the distinguished leg
give a finite measure with the original four-point mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram.XY (evaluation fourier)
open StatisticalMechanics.PhaseDiagram.XY.Current (monomial_mul monomial_single)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (x t u v : I)

instance finite_single : IsFiniteMeasure (single g x t u v) :=
  isFiniteMeasure_withDensity_ofReal
    (Chain.Adaptive.integrable_leg g (q := 1) zero_le_one v x u t).hasFiniteIntegral

instance finite_paired : IsFiniteMeasure (paired g x t u v) := by
  unfold paired
  infer_instance

theorem integral_single (F : History I → ℝ) :
    (∫ s, F s ∂single g x t u v) =
      ∫ s, F s * response g (s 0) u t ∂Marked.law g 1 v x := by
  have hm : Measurable (fun s : History I => ENNReal.ofReal (response g (s 0) u t)) :=
    ((continuous_response g u t).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
  rw [single, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  simp only [ENNReal.toReal_ofReal (response_nonneg ..), smul_eq_mul, mul_comm (F _)]

private theorem single_mass :
    (single g x t u v).real Set.univ =
      ∫ s, response g (s 0) u t ∂Marked.law g 1 v x := by
  simpa only [integral_const, smul_eq_mul, mul_one, one_mul] using
    integral_single g x t u v (fun _ => 1)

theorem mass : (paired g x t u v).real Set.univ =
    fourier g.charge g.coupling (evaluation x * evaluation t / (evaluation u * evaluation v)) := by
  rw [paired, measureReal_add_apply, single_mass, single_mass,
    ← Chain.Adaptive.pair_follow g (q := 1) zero_le_one u v x t, Sector.residual_comm,
    Sector.residual_one]
  simp only [monomial_mul, monomial_single, pow_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
