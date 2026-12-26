module

public import ONModel3D.StatisticalMechanics.Susceptibility.Tile.Volume

/-! Inverse block volume is the chosen field. The field legs and the
eighth-power seed estimate together cost fourteen logarithms of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tile

open Filter
open PhaseDiagram (DyadicTorus)
open scoped Topology

variable {C R h t : ℝ}

/-- After the volume limit, two units of field cost from the finite bound
and one from comparison with the zero-field gain remain. -/
theorem log_weight_limit {r : ℕ} {f : ℕ → ℝ} {p g w : ℝ} (hw : 0 < w)
    (hf : Tendsto f atTop (𝓝 p)) (hp : p ≤ g + h)
    (hb : ∀ᶠ k : ℕ in atTop, r ≤ k ∧
      w ^ ((2^(k-r) : ℕ)^3) * Real.exp (-(2 * h * Fintype.card (DyadicTorus k))) ≤
        Real.exp ((Fintype.card (DyadicTorus k) : ℝ) * f k)) :
    Real.log w ≤ (4 * (2:ℝ)^r)^3 * (g + h + 2*h) := by
  have ht := (hf.add_const (2*h)).const_mul ((4 * (2:ℝ)^r)^3)
  refine (ge_of_tendsto ht (hb.mono fun _ hk => log_weight_le hk.1 hw hk.2)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by positivity)

def cost (C : ℝ) : ℝ := max 14 (7 * Real.log 4 + Real.log C + 3)

theorem cost_pos (C : ℝ) : 0 < cost C :=
  (by norm_num : (0:ℝ) < 14).trans_le (le_max_left _ _)

theorem log_weight (hC : 0 < C) (hR : 0 < R) (t : ℝ) :
    Real.log ((((4 * R)^3)⁻¹)^2 / 4 * Real.exp (|t| * R) * (1 / (C * R^8))) =
      |t| * R - 14 * Real.log R - 7 * Real.log 4 - Real.log C := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_exp, Real.log_div (by positivity) (by norm_num),
    Real.log_pow, Real.log_inv, Real.log_pow, Real.log_mul (by norm_num) hR.ne',
    Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hC.ne' (by positivity),
    Real.log_pow]
  push_cast
  ring

theorem unit_field (hC : 0 < C) (hR : 1 ≤ R) {g : ℝ}
    (hb : Real.log ((((4 * R)^3)⁻¹)^2 / 4 * Real.exp (|t| * R) * (1 / (C * R^8))) ≤
      (4 * R)^3 * (g + ((4 * R)^3)⁻¹ + 2 * ((4 * R)^3)⁻¹)) :
    |t| * R - cost C * (1 + Real.log R) ≤ (4 * R)^3 * g := by
  have hp := zero_lt_one.trans_le hR
  have h₁ : 7 * Real.log 4 + Real.log C + 3 ≤ cost C := le_max_right _ _
  have h₂ := mul_le_mul_of_nonneg_right (show 14 ≤ cost C from le_max_left _ _)
    (Real.log_nonneg hR)
  have h₃ : (4 * R)^3 * ((4 * R)^3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [log_weight hC hp] at hb
  linarith only [hb, h₁, h₂, h₃]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tile
end
