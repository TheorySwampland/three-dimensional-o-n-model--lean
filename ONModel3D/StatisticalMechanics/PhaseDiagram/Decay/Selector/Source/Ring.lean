module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Density

/-! A second radial window, disjoint from the central ball. Subtracting
two plateaux and normalizing gives an annular density whose exterior potential
is the same Newton kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain (cap newton)
open Hit (mass density)
open scoped Classical ENNReal Topology


variable {r : ℝ} {x : Space}

theorem annular_nonneg (hr : 0 < r) (x : Space) : 0 ≤ cap (4 * r) x - cap (2 * r) x := by
  rcases le_total ‖x‖ (4 * r) with h | h
  · rw [Chain.cap_one (by positivity) h]
    exact sub_nonneg.mpr (Chain.cap_le_one _ _)
  · rw [Chain.cap_zero (by positivity : 0 < 2 * r) (by linarith : 3 / 2 * (2 * r) ≤ ‖x‖),
      sub_zero]
    exact Chain.cap_nonneg _ _

theorem annular_pos (hr : 0 < r) : 0 < mass (4 * r) - mass (2 * r) := by
  have h4 : 0 < 4 * r := by positivity
  have h2 : 0 < 2 * r := by positivity
  have hc (s : ℝ) := (Hit.contDiff_cap_three s).continuous
  rw [mass, mass, ← integral_sub ((hc _).integrable_of_hasCompactSupport (Hit.compact_cap_zero h4))
    ((hc _).integrable_of_hasCompactSupport (Hit.compact_cap_zero h2))]
  let x : Space := EuclideanSpace.single 0 (4 * r)
  have hx : ‖x‖ = 4 * r := by simp [x, hr.le]
  refine ((hc _).sub (hc _)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((Hit.compact_cap_zero h4).sub (Hit.compact_cap_zero h2)) (annular_nonneg hr) (x := x) ?_
  change cap (4 * r) x - cap (2 * r) x ≠ 0
  rw [Chain.cap_one h4 hx.le, Chain.cap_zero h2 (by linarith : 3 / 2 * (2 * r) ≤ ‖x‖), sub_zero]
  exact one_ne_zero

/-- Annular density concentric with the density of radius `r`. -/
def ring (r : ℝ) (x : Space) : ℝ :=
  (mass (4 * r) - mass (2 * r))⁻¹ * (cap (4 * r) x - cap (2 * r) x)

theorem continuous_ring (r : ℝ) : Continuous (ring r) :=
  continuous_const.mul ((Hit.contDiff_cap_three _).continuous.sub (Hit.contDiff_cap_three _).continuous)

theorem ring_zero_inside (hr : 0 < r) (hx : ‖x‖ ≤ 2 * r) : ring r x = 0 := by
  rw [ring, Chain.cap_one (by positivity : 0 < 4 * r) (by linarith : ‖x‖ ≤ 4 * r),
    Chain.cap_one (by positivity) hx, sub_self, mul_zero]

theorem ring_zero_outside (hr : 0 < r) (hx : 6 * r ≤ ‖x‖) : ring r x = 0 := by
  rw [ring, Chain.cap_zero (by positivity : 0 < 4 * r) (by linarith : 3 / 2 * (4 * r) ≤ ‖x‖),
    Chain.cap_zero (by positivity : 0 < 2 * r) (by linarith : 3 / 2 * (2 * r) ≤ ‖x‖),
    sub_self, mul_zero]

theorem newton_cap (hr : 0 < r) (hx : 3 / 2 * r < ‖x‖) :
    newton (cap r) x = mass r * ‖x‖⁻¹ := by
  rw [← Hit.newton_density hr hx]
  simp only [newton, density, mul_assoc, integral_const_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Hit.mass_pos hr).ne', one_mul]

theorem newton_ring (hr : 0 < r) (hx : 6 * r < ‖x‖) : newton (ring r) x = ‖x‖⁻¹ := by
  have h4 : 0 < 4 * r := by positivity
  have h2 : 0 < 2 * r := by positivity
  have hi {t : ℝ} (ht : 0 < t) :=
    Hit.integrable_newton (Hit.contDiff_cap_three _).continuous (Hit.compact_cap_zero ht) x
  have h1 : newton (ring r) x = (mass (4 * r) - mass (2 * r))⁻¹ *
      (newton (cap (4 * r)) x - newton (cap (2 * r)) x) := by
    simp only [newton, ring, mul_assoc, sub_mul, integral_const_mul, integral_sub (hi h4) (hi h2)]
  rw [h1, newton_cap h4 (by linarith : 3 / 2 * (4 * r) < ‖x‖),
    newton_cap h2 (by linarith : 3 / 2 * (2 * r) < ‖x‖), ← sub_mul, inv_mul_cancel_left₀
      (annular_pos hr).ne']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end
