module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Quadratic

/-! The cost of two remaining legs at a first exit. The four-point
term rejoins into an insertion with a double at the starting point.
The error is an ordinary loop visiting the same exit set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

abbrev leg (x y : I) (r : I → ℝ) := ENNReal.ofReal (response G r x y)

omit [DecidableEq I] in
theorem leg_measurable (x y : I) : Measurable (leg G x y) :=
  (continuous_response G x y).measurable.ennreal_ofReal

omit [DecidableEq I] in
theorem leg_mono {r : I → ℝ} (h : r ≤ q) (x y : I) :
    leg G x y r ≤ leg G x y q :=
  ENNReal.ofReal_le_ofReal (response_mono G h _ _)

private theorem linear {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x^2 ≤ z * (x+y)) :
    x ≤ z + y := by
  by_contra! hn
  have h₀ : 0 < x+y := by linarith
  have h₁ := mul_lt_mul_of_pos_right (by linarith only [hn] : z < x-y) h₀
  nlinarith only [h,h₁,sq_nonneg y]

theorem two_legs (x y z a : I) (r : I → ℝ) :
    leg G x a r * leg G y z r ≤
      ENNReal.ofReal (four G y x z a r) + leg G z a r * leg G y x r := by
  unfold leg
  rw [mul_comm (ENNReal.ofReal (response G r x a)),
    mul_comm (ENNReal.ofReal (response G r z a)),
    ← ENNReal.ofReal_mul (response_nonneg ..),← ENNReal.ofReal_mul (response_nonneg ..),
    ← ENNReal.ofReal_add (four_nonneg ..) (mul_nonneg (response_nonneg ..) (response_nonneg ..))]
  exact ENNReal.ofReal_le_ofReal (linear (mul_nonneg (response_nonneg ..) (response_nonneg ..))
    (four_nonneg ..) (two_copy G r y x z a))

theorem arm (hq : 0 ≤ q) {x z : I} (hz : D z) (ha : D a) :
    enter G q x D (fun j r => leg G x a r * leg G j z r) ≤
      ENNReal.ofReal (four G x x z a q) + leg G z a q * visit G q x x D := by
  rw [visit_self G hq,← four_rejoin G hq hz ha,
    ← enter_mul G _ (fun j => (continuous_response G j x).measurable.ennreal_ofReal),
    ← enter_add G (fun j => (four_continuous G j x z a).measurable.ennreal_ofReal)
      (fun j => (continuous_response G j x).measurable.ennreal_ofReal.const_mul (leg G z a q))]
  exact enter_mono G hq fun j _ r _ hr _ =>
    (two_legs G x j z a r).trans (add_le_add le_rfl (mul_le_mul_left (leg_mono G hr z a) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
