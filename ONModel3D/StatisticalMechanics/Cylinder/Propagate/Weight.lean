module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Scaled
public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Slope
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Origin
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Scale
import Mathlib.Tactic

/-! On a sufficiently short power window, both errors in the normalized
differential equation can be absorbed by the high-field Taylor error. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (lower upper lower_pos upper_pos)

variable {N L : ℕ+} {M : ℕ} [NeZero M] {β ρ m t d : ℝ}

theorem inverse_bound (L : ℕ+) (hd : 0 < d) :
    1 / upper d L ≤ (L.val:ℝ)^(-d/2) := by
  rw [one_div,← Excess.lower_eq,lower]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (by linarith)

theorem cube_bound (L : ℕ+) (hd : d < 1/1000) :
    upper d L ^ 3 * (L.val:ℝ)^(-(1/100):ℝ) ≤ (L.val:ℝ)^(-d/2) := by
  have hp := width_pos L
  rw [upper, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (by norm_num; linarith)

theorem linear_bound (L : ℕ+) (hd : d < 1/1000) :
    upper d L * (L.val:ℝ)^(-(1/200):ℝ) ≤ (L.val:ℝ)^(-d/2) := by
  rw [upper, ← Real.rpow_add (width_pos L)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (by linarith)

theorem last_interval (h : 2 ≤ upper d L) :
    Set.Icc (upper d L / 4) (upper d L) ⊆ Set.Icc (lower d L) (2 * upper d L) := by
  apply Set.Icc_subset_Icc
  · rw [Excess.lower_eq,inv_le_iff_one_le_mul₀ (upper_pos d L)]
    nlinarith
  · linarith

theorem origin (L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (M : ℕ) [NeZero M] (ht : 0 < t) {j : Fin N} (hj : j ≠ 0) :
    scaledSpectrum N L β ρ m M t j 0 = magnetic N L β ρ m M t / m / t := by
  rw [scaledSpectrum,spectrum_zero L β hρ hm M ht hj,Shape.field]
  have := width_pos L
  field_simp

theorem rate_le (L : ℕ+) (hd : d < 1/1000) (hd' : 0 < d)
    {B C : ℝ} (hc : 0 ≤ C) :
    32 * B^2 / upper d L + 4 * upper d L ^ 3 * (C * (L.val:ℝ)^(-(1/100):ℝ)) ≤
      (32 * B^2 + 4*C) * (L.val:ℝ)^(-d/2) := by
  have h := mul_le_mul_of_nonneg_left (inverse_bound L hd') (by positivity : 0 ≤ 32 * B^2)
  have h' := mul_le_mul_of_nonneg_left (cube_bound L hd) (by positivity : 0 ≤ 4*C)
  convert add_le_add h h' using 1 <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
