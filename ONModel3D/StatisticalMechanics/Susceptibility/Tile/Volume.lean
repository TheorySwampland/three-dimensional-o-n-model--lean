module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Scale

/-! Divide the logarithm of the finite chessboard inequality by its number
of blocks. Each block has side four times the active radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tile

open PhaseDiagram (DyadicTorus)

theorem volume {r k : ℕ} (hr : r ≤ k) :
    (Fintype.card (DyadicTorus k) : ℝ) =
      (((2^(k-r) : ℕ)^3 : ℕ) : ℝ) * (4 * (2:ℝ)^r)^3 := by
  rw [FixedCenter.Moderate.Anisotropy.card_torus]
  push_cast
  have he : (2:ℝ)^k = 2^(k-r) * 2^r := by rw [← pow_add, Nat.sub_add_cancel hr]
  rw [pow_add, he]
  ring

theorem log_weight_le {r k : ℕ} (hr : r ≤ k) {w h p : ℝ} (hw : 0 < w)
    (hb : w ^ ((2^(k-r) : ℕ)^3) * Real.exp (-(2 * h * Fintype.card (DyadicTorus k))) ≤
      Real.exp ((Fintype.card (DyadicTorus k) : ℝ) * p)) :
    Real.log w ≤ (4 * (2:ℝ)^r)^3 * (p + 2*h) := by
  have he := Real.log_le_log (mul_pos (pow_pos hw _) (Real.exp_pos _)) hb
  rw [Real.log_mul (pow_pos hw _).ne' (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp, Real.log_exp, volume hr] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (((2^(k-r) : ℕ)^3 : ℕ) : ℝ) by positivity)
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tile
