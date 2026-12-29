module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Cost.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Transform
import Mathlib.Tactic.Ring

/-! A normalized heat expansion keeps a subexponential trace-norm cost
after a common operator acts on both sides of each coefficient. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem estimate {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ s > (0:ℝ), ∀ {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
      {d : ℝ}, 0 ≤ d → ∀ (α : J → ℝ) (X : J → Matrix I I ℝ) (D : Matrix I I ℝ) (z : ℝ),
      (∀ j, 0 ≤ α j) → 0 < z →
      (∀ j, nuclear (X j) ≤ Real.exp (C*d)) → ‖D‖ ≤ Real.exp (C*d) →
      1 / √z ≤ Real.exp (C*d) → 0 ≤ reflected (adjusted X α D z) →
      (reflected (adjusted X α D z)).trace = 1 →
      (∑ j, nuclear (adjusted X α D z j)) ≤ Real.exp (ε*d) * ∑ j, (α j)^s := by
  obtain ⟨s,hs,hcost⟩ := cost hε (show 0 ≤ 4*C from mul_nonneg (by norm_num) hC)
  refine ⟨s,hs,?_⟩
  intro I J _ _ _ d hd α X D z hα hz hX hD hinv hpos htrace
  refine hcost hd univ α (fun j => nuclear (adjusted X α D z j))
    (fun j _ => hα j) (fun j _ => entry _ hpos htrace j) ?_
  intro j _
  let E := Real.exp (C*d)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hD' : ‖D‖^2 ≤ E^2 := pow_le_pow_left₀ (norm_nonneg _) hD _
  have hDX : ‖D‖^2 * nuclear (X j) ≤ E^2 * E :=
    mul_le_mul hD' (hX j) (nuclear_nonneg _) (sq_nonneg _)
  calc
    nuclear (adjusted X α D z j) ≤ √(α j) / √z * (‖D‖^2 * nuclear (X j)) :=
      nuclear_adjusted X α D z j hz
    _ = √(α j) * ((1 / √z) * (‖D‖^2 * nuclear (X j))) := by
      rw [one_div,div_eq_mul_inv,mul_assoc]
    _ ≤ √(α j) * (E * (E^2 * E)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hinv hDX (mul_nonneg (sq_nonneg _) (nuclear_nonneg _)) hE)
        (Real.sqrt_nonneg _)
    _ = √(α j) * Real.exp ((4*C)*d) := by
      simp only [E,pow_two,← Real.exp_add]
      congr 2
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
