module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Column

/-! The total price of passing from the unnormalized short-distance
estimate to the local magnetic columns is polynomial in the external
scale, with exponent independent of the elimination order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Filter
open Critical.Interaction (radius)

namespace Table

variable {N : ℕ} {s w Δ κ : ℝ} {P : FieldLaw 2}

theorem lower (hg : Relative (Reheat.profile P)) (N : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ x : Table N s, s ^ (-(3:ℝ)) ≤ x.denominator P := by
  obtain ⟨c,hc,h⟩ := hg.denominator (show 0 < (N:ℝ)+1 by positivity)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c⁻¹] with s hs hsc x
  have hp := zero_lt_one.trans_le hs
  have hr := (div_pos hp (by positivity : 0 < (N:ℝ)+1)).trans_le x.gap.1
  have he := h s _ hs (div_pos hr hp) ((div_le_iff₀' hp).mpr x.gap.2)
  rw [mul_div_cancel₀ _ hp.ne'] at he
  refine le_trans ?_ he
  rw [show -(3:ℝ) = -1 + -2 by norm_num,Real.rpow_add hp,
    Real.rpow_neg hp.le, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hp hc).mpr hsc) (by positivity)

theorem upper (x : Table N s) (A : Finset (Fin (2*x.n))) (hs : 1 ≤ s)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1) (hκ : 0 ≤ κ) (hw : s ^ (-(N:ℝ)) ≤ w) :
    x.multiplier A Δ κ w ≤ s ^ (2*(N:ℝ)^2) := by
  have hp := zero_lt_one.trans_le hs
  have hn : (A.card:ℝ) ≤ 2*N := by
    have hm := (Finset.card_le_univ A).trans_eq (Fintype.card_fin (2*x.n))
    exact_mod_cast hm.trans (Nat.mul_le_mul_left 2 x.size)
  have he : Δ * A.card ≤ 2*N := (mul_le_of_le_one_left (Nat.cast_nonneg _) hΔ').trans hn
  refine (div_le_div₀ zero_le_one (weight_le_one x.factors hκ) (by positivity)
    (Real.rpow_le_rpow (by positivity) hw (mul_nonneg hΔ (Nat.cast_nonneg A.card)))).trans ?_
  rw [one_div,← Real.rpow_mul hp.le,← Real.rpow_neg hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hs
    (by linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)])

theorem costs (x : Table N s) (A : Finset (Fin (2*x.n))) (hs : 1 ≤ s)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1) (hκ : 0 ≤ κ) (hw : s ^ (-(N:ℝ)) ≤ w)
    (hz : s ^ (-(3:ℝ)) ≤ x.denominator P) :
    x.multiplier A Δ κ w / x.denominator P ≤ s ^ (2*(N:ℝ)^2 + 3) ∧
      x.multiplier A Δ κ w ≤ s ^ (2*(N:ℝ)^2 + 3) := by
  have hp := zero_lt_one.trans_le hs
  have hh := x.upper A hs hΔ hΔ' hκ hw
  refine ⟨(div_le_div₀ (by positivity) hh (by positivity) hz).trans_eq ?_,
    hh.trans (Real.rpow_le_rpow_of_exponent_le hs (by linarith))⟩
  rw [Real.rpow_add hp,Real.rpow_neg hp.le,div_inv_eq_mul]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
