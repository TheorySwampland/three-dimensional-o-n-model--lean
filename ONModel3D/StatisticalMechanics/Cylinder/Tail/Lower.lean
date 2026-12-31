module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Scale
import Mathlib.Tactic

/-! The entire factor-four interval at the upper field stays a
positive power above the inverse-square scale. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open Filter
open Excess (upper)

variable {ρ m δ : ℝ}

theorem lower_field (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ L in Shape.widths, ∀ t ∈ Set.Icc (upper δ L / 4) (upper δ L),
      (L.val:ℝ)^(-2+δ/2) ≤ Shape.field L ρ m t := by
  filter_upwards [(Excess.upper_far (half_pos hδ)).eventually_ge_atTop (4*m/ρ)] with L hu t ht
  have hp := Shape.width_pos L
  have he := (div_le_iff₀ hρ).mp hu
  have hs := mul_le_mul_of_nonneg_right he (Excess.upper_pos (δ/2) L).le
  have hh : upper δ L = upper (δ/2) L * upper (δ/2) L := by
    rw [upper,upper,← Real.rpow_add hp,add_halves]
  rw [hh] at ht
  rw [Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_two,Shape.field]
  change ((L.val:ℝ)^2)⁻¹ * upper (δ/2) L ≤ _
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_left ht.1 hρ.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
