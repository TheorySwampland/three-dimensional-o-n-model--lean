module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Energy.Definition
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corrected radial energy and its derivative

The coefficient of the angular deficit remains positive throughout the
interval. The lower-order radial terms are absorbed by a fourth-power
weight and the primitive of the known magnetic error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Filter
open scoped Topology

namespace EnergyData

variable {N H L N' H' : ℝ → ℝ} {Δ C r : ℝ}

/-- The three summands are nonnegative on the positive interval. -/
def energy (N H : ℝ → ℝ) (Δ C : ℝ) (r : ℝ) : ℝ :=
  (1 + 90 * r ^ 4) * N r / r ^ 6 + 540 * H r / r ^ 2 +
    (1080 * C / (4 * Δ - 2)) * r ^ (4 * Δ - 2)

/-- Common-denominator form of the derivative. -/
def rate (N H N' H' : ℝ → ℝ) (Δ C : ℝ) (r : ℝ) : ℝ :=
  ((1 + 90 * r ^ 4) * (r * N' r - 6 * N r) + 360 * r ^ 4 * N r +
    540 * r ^ 5 * H' r + 1080 * r ^ 4 * (C * r ^ (4 * Δ) - H r)) / r ^ 7

theorem hasDerivAt_energy (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    HasDerivAt (energy N H Δ C) (rate N H N' H' Δ C r) r := by
  obtain ⟨_, _, _, _, _, hn, hh, _⟩ := h.atRadius r hr hr'
  have hd : 0 < 4 * Δ - 2 := by linarith only [h.lower]
  have hw := ((hasDerivAt_pow 4 r).const_mul (90 : ℝ)).const_add (1 : ℝ)
  have hu := (hw.mul hn).div (hasDerivAt_pow 6 r) (pow_ne_zero _ hr.ne')
  have hv := (hh.const_mul 540).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')
  have hp := (Real.hasDerivAt_rpow_const (p := 4 * Δ - 2) (Or.inl hr.ne')).const_mul
    (1080 * C / (4 * Δ - 2))
  convert (hu.add hv).add hp using 1 <;> try rfl
  simp only [rate, show 4 * Δ - 2 - 1 = 4 * Δ - (3 : ℕ) by norm_num; ring,
    Real.rpow_sub_natCast hr.ne']
  norm_num
  field_simp
  ring

private theorem gram_gain (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    L r ≤ r * N' r - 6 * N r + 180 * r ^ 4 * N r + 270 * r ^ 5 * H' r := by
  obtain ⟨hn, _, _, hh, hl, _, _, hg⟩ := h.atRadius r hr hr'
  have hp : 0 ≤ 1 - 40 * r ^ 4 := by
    linarith only [pow_le_pow_left₀ hr.le hr' 4]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + 20 * r ^ 4)
  linarith only [hg, mul_nonneg hp hl, mul_nonneg (pow_nonneg hr.le 8) hn,
    mul_nonneg (pow_nonneg hr.le 9) hh]

theorem deficit_le_rate (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) : L r / r ^ 7 ≤ rate N H N' H' Δ C r := by
  obtain ⟨hn, _, hu, hh, hl, _, _, _⟩ := h.atRadius r hr hr'
  let w := 1 + 90 * r ^ 4
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hw' : w ≤ 2 := by
    unfold w
    linarith only [pow_le_pow_left₀ hr.le hr' 4]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le 7)
  refine (le_mul_of_one_le_left hl hw).trans ((mul_le_mul_of_nonneg_left
    (h.gram_gain hr hr') (zero_le_one.trans hw)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right hw' (mul_nonneg (pow_nonneg hr.le 4) hn)
  have h₂ := mul_le_mul_of_nonneg_right hw' (mul_nonneg (pow_nonneg hr.le 5) hh)
  have h₃ := mul_nonneg (pow_nonneg hr.le 4) (sub_nonneg.mpr hu)
  linarith only [h₁, h₂, h₃, congrArg (· * (r * N' r - 6 * N r)) (show w = 1 + 90 * r ^ 4 from rfl)]

end EnergyData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end
