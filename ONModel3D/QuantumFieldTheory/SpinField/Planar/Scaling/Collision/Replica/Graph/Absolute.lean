module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Angle

/-! Taking absolute values in the oriented-current expansion preserves
the charge constraint. Only the signs of the couplings are lost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open XY.Current (direction rate sector hasSum_coefficient)

variable {I E : Type}

private theorem abs_sector [Fintype E] (q : E → XY.Charge I) (A : E → ℝ)
    (p : XY.Charge I) (m : XY.Current.Arrow E → ℕ) :
    ‖sector (direction q) (rate A) p m‖ = sector (direction q) (rate |A|) p m := by
  unfold sector
  split
  · rw [Real.norm_eq_abs, XY.Current.weight, XY.Current.weight, Finset.abs_prod]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m d).factorial)]
    simp [rate, abs_div]
  · exact norm_zero

theorem abs_coefficient_le [Fintype I] [Fintype E] (q : E → XY.Charge I)
    (A : E → ℝ) (p : XY.Charge I) : |XY.coefficient q A p| ≤ XY.coefficient q |A| p := by
  rw [← Real.norm_eq_abs]
  exact (hasSum_coefficient q A p).norm_le_of_bounded (hasSum_coefficient q |A| p)
    (fun m => (abs_sector q A p m).le)

theorem coupling_abs (g : Graph I E) (v : I → ℝ) : |coupling g v| = coupling g |v| := by
  funext e
  rcases e with x | i
  · exact abs_of_nonneg (g.nonneg x.2)
  · change |2 * v i| = 2 * |v i|
    rw [abs_mul, abs_of_nonneg zero_le_two]

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem abs_physical_le (v : I → ℝ) (p n : List (Bool × I)) :
    |physical g v p n| ≤ physical g |v| p n := by
  rw [physical_signed, physical_signed, abs_div, abs_of_nonneg (sq_nonneg (vacuum g 1)), ← coupling_abs]
  exact div_le_div_of_nonneg_right (abs_coefficient_le _ _ _) (sq_nonneg _)

theorem abs_mass_le (v : I → ℝ) : |mass g v| ≤ mass g |v| :=
  abs_physical_le g v [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
