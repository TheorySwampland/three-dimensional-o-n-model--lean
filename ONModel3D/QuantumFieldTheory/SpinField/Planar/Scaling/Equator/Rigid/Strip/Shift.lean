module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Log
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Flattening the two strip edges gives Lebesgue measure and the
sum of two logarithmic increments. Polarization shows the same second
moment at every angle, including both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set

def energy : ℝ := ∫ x, step 1 x ^ 2

theorem energy_pos : 0 < energy := by
  rw [energy, integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) step_one]
  refine lt_of_lt_of_le (show 0 < volume (Ioi (0 : ℝ)) from
    isOpen_Ioi.measure_pos volume nonempty_Ioi) (measure_mono ?_)
  intro x hx
  have hp : 0 < step 1 x := sub_pos.mpr (Real.log_lt_log hx (by linarith))
  exact (pow_pos hp 2).ne'

private theorem rescale {a : ℝ} (ha : a ≠ 0) :
    (fun x => step 1 (a⁻¹ * x) ^ 2) =ᵐ[volume] fun x => step a x ^ 2 := by
  filter_upwards [Measure.ae_ne _ 0, Measure.ae_ne _ (-a)] with x hx hx'
  have hn : x + a ≠ 0 := mt eq_neg_of_add_eq_zero_left hx'
  rw [step, step, show a⁻¹ * x + 1 = a⁻¹ * (x + a) by rw [mul_add, inv_mul_cancel₀ ha],
    Real.log_mul (inv_ne_zero ha) hn, Real.log_mul (inv_ne_zero ha) hx, add_sub_add_left_eq_sub]

theorem step_integrable (a : ℝ) : Integrable (fun x => step a x ^ 2) := by
  by_cases ha : a = 0
  · simp [step, ha]
  exact (step_one.comp_mul_left' (inv_ne_zero ha)).congr (rescale ha)

theorem step_energy (a : ℝ) : (∫ x, step a x ^ 2) = |a| * energy := by
  by_cases ha : a = 0
  · simp [step, ha]
  rw [← integral_congr_ae (rescale ha)]
  exact Measure.integral_comp_inv_mul_left (fun x => step 1 x ^ 2) a

/-- The flattened shift at angle c, in the coordinate x = c + 1/(z-1). -/
def shift (c x : ℝ) := step (1 - c) x + step (-c) x

theorem measurable_shift : Measurable (fun p : ℝ × ℝ => shift p.1 p.2) := by
  unfold shift step
  fun_prop

private theorem polar (c : ℝ) :
    (fun x => shift c x ^ 2) =
      (fun x => 2 * (step (1 - c) x ^ 2 + step (-c) x ^ 2)) -
      (fun x => step 1 (x + -c) ^ 2) := by
  funext x
  have he : step 1 (x + -c) = step (1 - c) x - step (-c) x := by
    rw [step, step, step, show x + -c + 1 = x + (1 - c) by ring]
    ring
  rw [Pi.sub_apply, he, shift]
  ring

private theorem translated (c : ℝ) : Integrable (fun x => step 1 (x + -c) ^ 2) :=
  (measurePreserving_add_right volume (-c)).integrable_comp_of_integrable step_one

theorem shift_integrable (c : ℝ) : Integrable (fun x => shift c x ^ 2) := by
  rw [polar]
  exact (((step_integrable _).add (step_integrable _)).const_mul 2).sub (translated c)

theorem shift_energy {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : (∫ x, shift c x ^ 2) = energy := by
  have hi : Integrable (fun x => 2 * (step (1 - c) x ^ 2 + step (-c) x ^ 2)) :=
    ((step_integrable _).add (step_integrable _)).const_mul 2
  rw [polar, integral_sub' hi (translated c),
    integral_const_mul, integral_add (step_integrable _) (step_integrable _), step_energy,
    step_energy, integral_add_right_eq_self (fun x => step 1 x ^ 2),
    abs_of_nonneg (sub_nonneg.mpr hc.2), abs_neg, abs_of_nonneg hc.1]
  unfold energy
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
