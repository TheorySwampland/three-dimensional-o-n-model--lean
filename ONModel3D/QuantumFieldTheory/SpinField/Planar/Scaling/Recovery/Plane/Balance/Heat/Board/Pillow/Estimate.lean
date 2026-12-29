module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pressure terms cancel against the removed area. The remaining
errors control the short spatial cost and the relative heat moment. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Scaling.Equator.Loop.Time.Light.Slab
open scoped Matrix.Norms.L2Operator

theorem short_cost {K C u t m r w v p X Y z y ρ F : ℝ}
    (hK : 0 ≤ K) (ht : t ≤ C * r) (hu : u ≤ 1) (hm : 0 ≤ m) (hr : m ≤ r)
    (hX : X = Y + 4 * w * v) (hz : |Real.log z - X * t * p| ≤ K * t + u * m)
    (hy : |Real.log y - Y * t * p| ≤ K * t + u * m)
    (hf : |Real.log F - t * w * v * p| ≤ u * m)
    (hn : 0 ≤ Real.log F - v * Real.log ρ) :
    Real.log y + 4 * v * Real.log ρ - Real.log z ≤ 2 * ((K * C + 3) * r) := by
  have hz' := (abs_le.mp hz).1
  have hy' := (abs_le.mp hy).2
  have hf' := (abs_le.mp hf).2
  rw [hX] at hz'
  have hcost : Real.log y + 4 * v * Real.log ρ - Real.log z ≤ 2 * (K * t + 3 * (u * m)) := by
    nlinarith only [hz', hy', hf', hn]
  have hu' : u * m ≤ r := (mul_le_mul_of_nonneg_right hu hm).trans (by simpa using hr)
  have ht' := mul_le_mul_of_nonneg_left ht hK
  nlinarith only [hcost, hu', ht']

theorem heat_budget {n : ℕ} {T w M U V : ℕ+} {K C u r s ε X Y z y : ℝ}
    (hK : 0 ≤ K) (ht : (T.val : ℝ) ≤ C * r) (hu : u ≤ 1) (he : u ≤ ε / 4)
    (hr : (M.val : ℝ) ≤ r) (hQ : ∃ q : ℕ, U.val = 4 * q ∧ V.val = 2 * q)
    (hs : (M.val : ℝ) ≤ V.val * s) (hX : X = Y + 4 * (w.val : ℝ) * V.val)
    (hz : |Real.log z - X * T.val * Flat.pressure| ≤ K * T.val + u * M.val)
    (hy : |Real.log y - Y * T.val * Flat.pressure| ≤ K * T.val + u * M.val)
    (hf : |Real.log (Flat.Z n V T w) - (T.val : ℝ) * w.val * V.val * Flat.pressure| ≤ u * M.val)
    (hn : 0 ≤ Real.log (Flat.Z n V T w) - V.val * Real.log ‖Flat.layer n T w‖)
    (hm : Real.log (Flat.Z n M T w) - M.val * Real.log ‖Flat.layer n T w‖ ≤ u * M.val) :
    Space.Price n T w M U V z y (K * C + 3) r s ε := by
  have hM : 0 < (M.val : ℝ) := Nat.cast_pos.mpr M.pos
  have hu₀ : 0 ≤ u := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hf) hM
  refine ⟨hQ, hs, short_cost hK ht hu hM.le hr hX hz hy hf hn, ?_⟩
  calc
    _ ≤ u * (M.val : ℝ) := hm
    _ ≤ u * r := mul_le_mul_of_nonneg_left hr hu₀
    _ ≤ (ε / 4) * r := mul_le_mul_of_nonneg_right he (hM.le.trans hr)
    _ = ε * r / 4 := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
