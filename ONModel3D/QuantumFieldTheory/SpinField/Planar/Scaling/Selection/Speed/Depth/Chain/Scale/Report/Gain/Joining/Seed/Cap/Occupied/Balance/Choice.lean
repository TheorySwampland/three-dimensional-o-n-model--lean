module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Balance.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A continuous collar integral can be tested on individual readings.
Keep one reading with sufficiently large value per unit charge, then
normalize it exactly. No discretization of the middle graph is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset
open Real (exp)
open scoped Classical

variable {c : ℕ → ℝ} {m K n d : ℕ} {u B H p X : ℝ} {y : ℂ}

theorem Seam.empty (hH : 0 ≤ H) : Seam c K m u H n 0 := by
  exact ⟨Unit,∅,fun _ => 0,fun _ => 0,fun _ => 0,0,le_rfl,by simp,
    by simpa using hH,by simp,by simp⟩

theorem Seam.choose (hB : 0 ≤ B) (hp : 0 ≤ p) (hy : y ≠ 0)
    (hr : Retained c K m u B 0 (n+d) p y)
    (h : |X| * (B*p*exp d) ≤ H * ‖y‖) : Seam c K m u H n X := by
  let z := (X:ℂ)/y
  have ht : B*(‖z‖*p)*exp d ≤ H := by
    rw [show ‖z‖ = |X|/‖y‖ from by rw [show z = (X:ℂ)/y from rfl,norm_div,
      Complex.norm_real,Real.norm_eq_abs]]
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ (norm_pos_iff.mpr hy)).mpr h)
    ring
  refine ⟨Unit,{()},fun _ => d,fun _ => ‖z‖*p,fun _ => z*y,B,hB,
    fun _ _ => mul_nonneg (norm_nonneg _) hp,by simpa using ht,fun _ _ => hr.resize z,?_⟩
  rw [sum_singleton]
  exact (div_mul_cancel₀ (X:ℂ) hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
