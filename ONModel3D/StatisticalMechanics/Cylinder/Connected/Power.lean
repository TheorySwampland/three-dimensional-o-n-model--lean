module

public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Connected
import Mathlib.Tactic

/-! Integer powers of the hundredth root keep the estimates at the block scale
and their losses under Cauchy–Schwarz in the same units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open Filter Shape
open scoped Topology
open Excess (lower upper)

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r n : ℕ} [NeZero r]

def hundredth (L : ℕ+) := (L.val : ℝ) ^ (1/100 : ℝ)

theorem hundredth_ge (L : ℕ+) : 1 ≤ hundredth L :=
  Real.one_le_rpow (by exact_mod_cast L.pos) (by norm_num)

theorem hundredth_pos (L : ℕ+) : 0 < hundredth L :=
  zero_lt_one.trans_le (hundredth_ge L)

theorem hundredth_pow (L : ℕ+) : hundredth L ^ 100 = L.val := by
  rw [hundredth, ← Real.rpow_mul_natCast (width_pos L).le]
  norm_num

theorem block_size (L : ℕ+) : (L.val:ℝ) ^ (9/10:ℝ) = hundredth L ^ 90 := by
  rw [hundredth, ← Real.rpow_mul_natCast (width_pos L).le]
  norm_num

theorem block_le (hn : (n:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ)) : n ≤ L.val := by
  have h : (n : ℝ) ≤ L.val := hn.trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast L.pos) (by norm_num))
  exact_mod_cast h

theorem block_scale (L : ℕ+) (r : ℕ) (C : ℝ) :
    C * volume L r * (L.val:ℝ) ^ (19/20:ℝ) = C * r * hundredth L ^ 395 := by
  have h : (L.val:ℝ) ^ (19/20:ℝ) = hundredth L ^ 95 := by
    rw [hundredth, ← Real.rpow_mul_natCast (width_pos L).le]
    norm_num
  rw [volume, h, ← hundredth_pow L]
  ring

theorem error_scale (L : ℕ+) :
    hundredth L ^ 399 = (L.val : ℝ) ^ (4 - 1/100 : ℝ) := by
  rw [hundredth, ← Real.rpow_mul_natCast (width_pos L).le]
  norm_num

theorem upper_le (hd : δ < 1/1000) (L : ℕ+) : upper δ L ≤ hundredth L :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (by linarith only [hd])

theorem relative_limit (hd : δ < 1/1000) :
    Tendsto (fun L => upper δ L ^ 2 / hundredth L) widths (𝓝 0) := by
  have h : 0 < 1/100 - δ * 2 := by linarith only [hd]
  refine (((tendsto_rpow_atTop h).comp Skew.width_limit).inv_tendsto_atTop).congr fun L => ?_
  change ((L.val : ℝ) ^ (1/100 - δ * 2))⁻¹ = _
  rw [upper, hundredth, Real.rpow_sub (width_pos L), inv_div,
    ← Real.rpow_mul_natCast (width_pos L).le]
  norm_num

theorem spectrum_bound (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/1000)
    {C : ℝ} (hC : 0 < C) {i : Fin N} {k : Frequency}
    (hi : |scaledSpectrum N L β ρ m r t i k| ≤ C * upper δ L / height k ^ 2) :
    |spectrum N L β ρ m r t i k| ≤ (C * m^2 / ρ) * hundredth L ^ 201 / height k ^ 2 := by
  have hp := width_pos L
  have hh := height_pos k
  rw [scaledSpectrum, abs_mul, abs_of_pos (by positivity : 0 < ρ / m^2),
    abs_div, abs_of_pos (by positivity : 0 < (L.val:ℝ)^2)] at hi
  have h := hi.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper_le hd L) hC.le) (sq_nonneg _))
  rw [← hundredth_pow L] at h
  have hx := hundredth_pos L
  field_simp at h ⊢
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
