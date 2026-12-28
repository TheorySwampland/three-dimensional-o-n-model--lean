module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder

/-! Ginibre comparison along the segment removing a fixed set of couplings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics.PhaseDiagram.XY
open Critical.AxialComparison (compare_endpoints)

variable {I E : Type} [Fintype I] [Fintype E] {A B d : E → ℝ}

theorem partition_product (q : E → Charge I) (hd : 0 ≤ d) (hB : d ≤ B) (hA : B ≤ A) :
    partition q (A - d) 1 * partition q B 1 ≤
      partition q (B - d) 1 * partition q A 1 := by
  have h := compare_endpoints
    (fun t => (log_partition_deriv q B d 1 t).sub (log_partition_deriv q A d 1 t)) (by
      intro t ht
      rw [neg_sub_neg, sub_nonneg]
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hd e)
      exact comparison q (fun i => (decrease_mem hd hB ht i).1)
        (fun i => sub_le_sub (hA i) le_rfl) 1 (q e) 1)
  have hs (C : E → ℝ) : decrease C d 1 = C - d := by
    funext e
    simp [decrease]
  simp only [Pi.sub_apply, decrease_zero, hs] at h
  rw [← Real.log_div (partition_pos _ _ _).ne' (partition_pos _ _ _).ne',
    ← Real.log_div (partition_pos _ _ _).ne' (partition_pos _ _ _).ne',
    Real.log_le_log_iff (div_pos (partition_pos _ _ _) (partition_pos _ _ _))
      (div_pos (partition_pos _ _ _) (partition_pos _ _ _)),
    div_le_div_iff₀ (partition_pos _ _ _) (partition_pos _ _ _), mul_comm] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
