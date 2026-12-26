module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Partition

/-! Combining the label and partition estimates gives a single likelihood
bound, polynomial in the local center and arrow cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable {i : Side E} {k k' : Side E → ℝ} {c c' : Side E × Fin m → ℝ}

variable [Fintype E] [Fintype V]

theorem Close.bound (h : Close Δ d i k k' c c') (u v : E → V) (t : E → ℝ)
    (n : Flow (Side E)) (hC : 0 ≤ C) (hi : k' i ≤ 2*C) (hK : (Arrow.total n i : ℝ) ≤ K) :
    Chain.normal u v k c t n / Chain.partition u v k c 0 ≤
      Real.exp (L C K * d) * (Chain.normal u v k' c' t n / Chain.partition u v k' c' 0) := by
  have hx := Chain.partition_pos u v h.hk h.hc 0
  have hy := Chain.partition_pos u v h.hk' h.hc' 0
  have hn := Chain.normal_nonneg u v h.hk' h.hc' t n
  have hu : fee (Arrow.total n i) + cap C*3 ≤ L C K :=
    (add_le_add (fee_mono (Nat.cast_nonneg _) hK) le_rfl).trans
      (fee_add_cap hC ((Nat.cast_nonneg _).trans hK))
  rw [← mul_div_assoc, div_le_div_iff₀ hx hy]
  refine (mul_le_mul (h.normal_le u v t n) (h.symm.partition_le u v hC hi) hy.le
    (mul_nonneg (Real.exp_pos _).le hn)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul, mul_assoc (Real.exp (L C K * d))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu h.distance))
    (mul_nonneg hn hx.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
