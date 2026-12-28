module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Growth
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quarter-turn estimate for two groups of field legs

The first group stays fixed. A rotation by half the relative angle
puts both sets of legs inside the open Lee–Yang cone.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics Stiffness.Slab Real MeasureTheory
open scoped Topology

variable {V E K : Type} [Fintype V] [Fintype E] [Fintype K]
  {u v : E → V} {J : E → ℝ} {κ : K → V} {g d : K → ℝ}

private theorem leg_period (hd : ∀ k, d k = 0 ∨ d k = -1) (z : ℂ) (n : ℤ) :
    legValue (N := 2) 0 1 u v J κ g d (z + n * (2 * (π : ℂ))) =
      legValue (N := 2) 0 1 u v J κ g d z := by
  refine integral_congr_ae (ae_of_all _ fun σ => congrArg Complex.exp ?_)
  rw [legAction, legAction]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rcases hd k with h | h
  · simp [h]
  · simp only [h, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_add_int_mul_two_pi,
      Complex.sin_add_int_mul_two_pi]

private theorem leg_balance (z : ℂ) :
    legValue (N := 2) 0 1 u v J κ g d z =
      legValue (N := 2) 0 1 u v J κ g (fun k => d k - -1 / 2) z := by
  rw [← zero_add z, legValue_gauge (by decide) (fun _ => -1 / 2), zero_add]
  refine integral_congr_ae (ae_of_all _ fun σ => congrArg Complex.exp ?_)
  simp [gaugeAction, legAction]

private theorem leg_strip (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k)
    (hd : ∀ k, d k = 0 ∨ d k = -1)
    (hs : ∀ x, ∃ k, κ k = x ∧ 0 < g k)
    (z : ℂ) (hz : |z.re| < π) :
    legValue (N := 2) 0 1 u v J κ g d z ≠ 0 := by
  rw [leg_balance]
  apply legValue_ne_zero (by decide) hJ hg hs
  intro k
  rw [abs_mul, show |d k - -1 / 2| = 1 / 2 from by
    rcases hd k with h | h <;> norm_num [h]]
  linarith only [hz]

theorem two_leg_bound [DecidableEq V]
    (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k)
    (hd : ∀ k, d k = 0 ∨ d k = -1)
    (hs : ∀ x, ∃ k, κ k = x ∧ 0 < g k) :
    ‖legValue (N := 2) 0 1 u v J κ g d 0‖ ≤
      Real.exp (2 * legCurvature (N := 2) 0 1 u v J κ g d (legTotal κ g)) *
        ‖legValue (N := 2) 0 1 u v J κ g d (π / 2)‖ := by
  obtain ⟨f, hf, he⟩ := exists_defect
    (differentiable_legValue (N := 2) (i := 0) (j := 1) (u := u) (v := v)
      (J := J) (κ := κ) (g := g) (d := d)) (legValue_neg (by decide)) (leg_period hd)
  exact orthogonal_le hf he (located_of_strip he (leg_strip hJ hg hd hs))
    (angular_growth he hJ hg hd) second_legValue

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
