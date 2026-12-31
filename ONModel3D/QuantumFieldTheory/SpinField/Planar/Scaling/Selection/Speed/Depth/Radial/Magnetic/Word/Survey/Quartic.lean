module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Radius

/-! A quartic annulus also pays errors whose logarithms grow
quadratically. The interaction range need only fit inside a gap,
so the quadratic radius estimate still suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Filter
open scoped Topology

theorem quartic_gap (d n : ℕ) :
    ∀ᶠ j : ℕ in atTop, n*(max 1 j)^2 ≤ (max 1 j)^4/(d+1) := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually (gap_zoom d n)
  filter_upwards [h,eventually_ge_atTop 1] with j hj hj'
  have hp : 1 ≤ j^2 := one_le_pow₀ hj'
  rw [max_eq_right hp] at hj
  rw [max_eq_right hj',show (4:ℕ) = 2*2 by decide,pow_mul]
  exact hj

theorem quartic_small {c C B : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hB : 1 ≤ B) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      4*(2*(C*(1+((max 1 j : ℕ):ℝ)^4)^2 *
        Real.exp (-(c * (((max 1 j)^4/(4*(k+1)) : ℕ):ℝ))))) ≤ (B⁻¹)^j := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually (gap_small hc hC hB k)
  filter_upwards [h,eventually_ge_atTop 1] with j hj hj'
  have hp : 1 ≤ j^2 := one_le_pow₀ hj'
  rw [max_eq_right hp,Nat.cast_pow,← pow_mul,← pow_mul] at hj
  rw [max_eq_right hj']
  exact hj.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hB)
    (le_self_pow₀ hj' (by decide : (2:ℕ) ≠ 0)))

theorem quartic_room {b : ℕ} (hb : 1 < (b:ℝ)) (D g : ℕ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ W : ℕ,
      ⌊(b:ℝ)^j*r⌋₊ < W * b * (g*(max 1 j)^4) →
      2 * Nat.sqrt (D*b^j) ≤ ((max 1 j)^4/(4*(k+1))) * W := by
  have hh := quartic_gap (4*k+3) 1
  rw [show 4*k+3+1 = 4*(k+1) by ring] at hh
  filter_upwards [hh,sqrt_room hb D g hr] with j hj hn W hW
  rw [one_mul] at hj
  have he : W * b * (g*(max 1 j)^4) =
      (max 1 j)^2 * W * (b * (g*(max 1 j)^2)) := by ring
  rw [he] at hW
  exact (lt_of_mul_lt_mul_right (hn.trans_lt hW) (Nat.zero_le _)).le.trans
    (Nat.mul_le_mul_right _ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
