module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Series
public import Mathlib.RingTheory.PowerSeries.Exp

/-! An additive constant in the exponent multiplies both finite sums by the same formal exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Finset

namespace Center

open UniqueCFT.Report (Law)
open Meet.Taylor (series response partition)
open PowerSeries (C coeff rescale)

variable {Ω : Type} [Fintype Ω] (P : Law Ω) (L X : Ω → ℝ)

theorem series_exp : series P L X =
    ∑ x, C (P.mass x * X x) * rescale (L x) (PowerSeries.exp ℝ) := by
  ext n
  rw [Meet.Taylor.series_coeff,Law.mean,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,
    map_div₀,map_one,map_natCast]
  ring

theorem series_shift (a : ℝ) :
    series P (fun x => L x + a) X = series P L X * rescale a (PowerSeries.exp ℝ) := by
  rw [series_exp,series_exp,sum_mul]
  exact sum_congr rfl fun x _ => by rw [mul_assoc,PowerSeries.exp_mul_exp_eq_exp_add]

theorem response_shift (a : ℝ) :
    response P (fun x => L x + a) X = response P L X := by
  have hn : partition P (fun x => L x + a) ≠ 0 := fun h => by
    have hz := Meet.Taylor.partition_unit P (fun x => L x + a)
    rw [h,map_zero] at hz
    exact zero_ne_one hz
  apply mul_right_cancel₀ hn
  rw [Meet.Taylor.multiply,series_shift,partition,series_shift,← mul_assoc]
  exact congrArg (· * rescale a (PowerSeries.exp ℝ)) (Meet.Taylor.multiply P L X).symm

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
