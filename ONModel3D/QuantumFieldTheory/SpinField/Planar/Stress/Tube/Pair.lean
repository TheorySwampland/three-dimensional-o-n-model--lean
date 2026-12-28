module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pairing opposite values of the free angle removes the linear contribution.
The same pairing gives a lower bound for the excess of the aligned density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

open Hole Real

variable {F : Circle → ℝ} {K C : ℝ}

private theorem scalar_pair {a b q : ℝ} (h : a * b ≤ q ^ 2) (hq : 0 < q)
    (ha : a ≤ exp (2 * C) * q) (hb : b ≤ exp (2 * C) * q) :
    a + b ≤ 2 * (exp (2 * C ^ 2) * q) := by
  let M := exp (2 * C) * q
  have hM : 0 < M := mul_pos (exp_pos _) hq
  have hi : M * (exp (-(2 * C)) * q) = q ^ 2 := by
    unfold M
    rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul, sq]
  have hu : a + b ≤ M + exp (-(2 * C)) * q := by
    apply le_of_mul_le_mul_left _ hM
    rw [mul_add M M, hi]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr ha : 0 ≤ M - a)
      (sub_nonneg.mpr hb : 0 ≤ M - b)]
  refine hu.trans ?_
  have hc := cosh_le_exp_half_sq (2 * C)
  rw [cosh_eq, show (2 * C) ^ 2 / 2 = 2 * C ^ 2 by ring] at hc
  unfold M
  linarith only [mul_le_mul_of_nonneg_right hc hq.le]

theorem pair_upper (h : Profile F K) (hK : K ≤ C) (z : Circle) :
    F z + F (-z) ≤ 2 * (exp (2 * C ^ 2) * F quarter) := by
  have hu (a : Circle) : F a ≤ exp (2 * C) * F quarter := by
    refine ((h.mono (z := 1) (w := a) (re_interval a).2).trans h.parallel).trans ?_
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hK zero_le_two)) (h.positive _).le
  exact scalar_pair (h.pair z) (h.positive _) (hu _) (hu _)

theorem pair_linear (h : Profile F K) (z : Circle) :
    F z + F (-z) ≤ F 1 + F quarter := by
  rcases le_total (XY.re z) 0 with hz | hz
  · rw [add_comm]
    exact add_le_add (h.mono (re_interval _).2) (h.mono hz)
  · exact add_le_add (h.mono (re_interval _).2)
      (h.mono (by rw [neg_re, quarter_re]; exact neg_nonpos.mpr hz))

theorem slope_lower (h : Profile F K) {t : ℝ} (ht : t ≤ K) :
    (1 + t) * F quarter ≤ F 1 := by
  have hs := h.slope 1 quarter (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [one_re, quarter_re, sub_zero, mul_one] at hs
  exact (mul_le_mul_of_nonneg_right (add_le_add_right ht 1) (h.positive _).le).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
