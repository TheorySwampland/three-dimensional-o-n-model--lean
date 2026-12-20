module

public import ONModel3D.StatisticalMechanics.Prism.Transfer

/-! Exponential bound for the transfer moments used in the spectral
representation of ising-ii/prism/layer.md, lines 43–59, and
prism/sampling.md, lines 18–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  (A : Transfer X)

def scale : ℝ := ‖A.T‖ + 1

theorem scale_pos : 0 < A.scale := add_pos_of_nonneg_of_pos (norm_nonneg A.T) one_pos

theorem norm_pairing_le (f g : C(X, ℝ)) : ‖A.pairing f g‖ ≤ ‖f‖ * ‖g‖ := by
  unfold pairing
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖g‖)
    (ae_of_all _ fun x => ?_)).trans_eq (by rw [probReal_univ, mul_one])
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]

theorem norm_evolve_le_scale (f : C(X, ℝ)) : ‖A.evolve f‖ ≤ ‖f‖ * A.scale := by
  rw [mul_comm]
  apply (ContinuousMap.norm_le _ (mul_nonneg A.scale_pos.le (norm_nonneg _))).mpr
  intro x
  exact (A.norm_pairing_le (A.T x) f).trans (mul_le_mul_of_nonneg_right
    ((A.T.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

theorem norm_state_le_scale (n : ℕ) : ‖A.state n‖ ≤ ‖A.b‖ * A.scale ^ n := by
  induction n with
  | zero => simp [state_zero]
  | succ n ih =>
    rw [state_succ, pow_succ, ← mul_assoc]
    exact (A.norm_evolve_le_scale _).trans (mul_le_mul_of_nonneg_right ih A.scale_pos.le)

theorem partition_le_scale (n : ℕ) : A.partition n ≤ ‖A.b‖ ^ 2 * A.scale ^ n := by
  rw [sq, mul_assoc]
  exact (Real.le_norm_self _).trans ((A.norm_pairing_le A.b (A.state n)).trans
    (mul_le_mul_of_nonneg_left (A.norm_state_le_scale n) (norm_nonneg _)))

theorem bounded_scaled (n : ℕ) : |A.partition n / A.scale ^ n| ≤ ‖A.b‖ ^ 2 := by
  have hp := pow_pos A.scale_pos n
  rw [abs_of_pos (div_pos (A.partition_pos n) hp), div_le_iff₀ hp]
  exact A.partition_le_scale n

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
end
