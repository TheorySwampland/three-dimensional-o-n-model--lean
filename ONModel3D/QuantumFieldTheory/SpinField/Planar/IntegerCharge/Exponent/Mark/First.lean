module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Joint

/-! Switching the integrated time to the distinguished path produces
one half of each of the two labelled pair responses. The term joining
the two negative endpoints is left outside the occupation integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram.XY (evaluation fourier)
open Bridge.Occupation (time time_bound time_measurable time_eq)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (x t u v y : I)

private theorem integrable_time : Integrable (time y) (single g x t u v) := by
  refine Integrable.of_bound (time_measurable y).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun s =>
    (Real.norm_of_nonneg (time_bound y s).1).trans_le (time_bound y s).2

private theorem first_single :
    (∫ s, time y s ∂single g x t u v) =
      (∫ s, pairResponse g (s 0) v x y ∂Marked.law g 1 u t) / 2 := by
  rw [integral_single, ← integral_div, Chain.switch_time g zero_le_one le_rfl]
  refine integral_congr_ae ?_
  filter_upwards [Marked.law_bound g v x zero_le_one] with s hs
  rw [time_eq hs.1 hs.2]
  rfl

theorem first :
    (fourier g.charge g.coupling (dipole x t u v y) -
      response g 1 u v * fourier g.charge g.coupling
        (evaluation x * evaluation t / (evaluation y * evaluation y))) / 2 ≤
      ∫ s, time y s ∂paired g x t u v := by
  rw [paired, integral_add_measure (integrable_time g x t u v y) (integrable_time g t x u v y),
    first_single, first_single, ← add_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (joint g x t u v y)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
