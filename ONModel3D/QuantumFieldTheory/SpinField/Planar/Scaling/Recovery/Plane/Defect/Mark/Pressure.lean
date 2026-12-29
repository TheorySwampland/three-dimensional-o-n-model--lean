module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Chess.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Critical
import Mathlib.Tactic.Ring

/-! The flat pressure lower bound at the period of the doubled chessboard. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Filter
open Scaling.Equator.Loop.Time.Light.Slab
open Scaling.Equator.Loop.Time.Light.Slab.Chess (period)
open Balance.Heat.Board.Space (flat flat_data)
open scoped Matrix.Norms.L2Operator

theorem pressure (j k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let m := 2 * 2 ^ j
    let N := period m k
    ∀ᶠ n in atTop,
      Real.exp (((((k + 1 : ℕ) : ℝ) ^ 2) * Flat.pressure - δ) * (m : ℝ) ^ 2) ≤
        ‖flat n N N‖ := by
  let m : ℕ := 2 * 2 ^ j
  let N := period m k
  change ∀ᶠ n in atTop,
    Real.exp (((((k + 1 : ℕ) : ℝ) ^ 2) * Flat.pressure - δ) * (m : ℝ) ^ 2) ≤
      ‖flat n N N‖
  have hm : 0 < m := by dsimp [m]; positivity
  have harea : Flat.area N N - δ * (m : ℝ) ^ 2 =
      ((((k + 1 : ℕ) : ℝ) ^ 2) * Flat.pressure - δ) * (m : ℝ) ^ 2 := by
    simp only [Flat.area, show N.val = m * (k + 1) from rfl, Nat.cast_mul]
    ring
  filter_upwards [Flat.log_norm_lower N N (show 0 < δ * (m : ℝ) ^ 2 by positivity)]
    with n hn
  rw [(flat_data n N N).2.1, ← Real.exp_log (Flat.layer_norm_pos n N N),
    Real.exp_le_exp, ← harea]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
