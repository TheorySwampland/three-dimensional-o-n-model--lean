module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Balancing the two geometric errors at the square root of the
length. The same fifth-root bound works throughout the angular range. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set

/-- A single retreat works for both pieces of the straight-arm error. -/
theorem balance {α h : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hh : h ∈ Ioc (0:ℝ) (1/128)) :
    ∃ ε ∈ Ioo (0:ℝ) (1/8),
      h ^ (1 - α) * ε ^ (-1 - α) + ε ^ ((1 - α) / 2) ≤ 2 * h ^ (1/5:ℝ) := by
  have hp := hh.1
  have hu := hh.2
  have hs : h ≤ 1 := hu.trans (by norm_num)
  refine ⟨h ^ (1/2:ℝ), ⟨Real.rpow_pos_of_pos hp _,?_⟩,?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    linarith only [hu]
  rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hp hs (by linarith only [ha.2]))
    (Real.rpow_le_rpow_of_exponent_ge hp hs (by linarith only [ha.2]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
