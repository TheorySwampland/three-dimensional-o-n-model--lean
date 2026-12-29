module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power
public import UniqueCFT.Entropy.Mutual.Tensor

/-! Tensoring two transfer matrices multiplies their spectral bounds
and their normalized heat traces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Matrix
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {S : Matrix I I ℝ} {T : Matrix J J ℝ}

theorem tensor_resolution (d : Resolution S) (e : Resolution T)
    {L K : ℝ} (hL : 0 < L) (_hK : 0 < K) (hd : ∀ i, d.val i ≤ L) (he : ∀ j, e.val j ≤ K) :
    ∃ f : Resolution (S ⊗ₖ T), ∀ x, f.val x ≤ L * K :=
  ⟨d.tensor e, fun x => mul_le_mul (hd x.1) (he x.2) (e.nonneg x.2) hL.le⟩

theorem tensor_power (S : Matrix I I ℝ) (T : Matrix J J ℝ) (m : ℕ) :
    (S ⊗ₖ T) ^ m = (S ^ m) ⊗ₖ (T ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
  | succ m ih => rw [pow_succ, ih, pow_succ S, pow_succ T, mul_kronecker_mul]

theorem relative_product (S : Matrix I I ℝ) (T : Matrix J J ℝ) (L K : ℝ) (m : ℕ) :
    ((S ⊗ₖ T) ^ m).trace / (L * K) ^ m =
      (S ^ m).trace / L ^ m * ((T ^ m).trace / K ^ m) := by
  rw [tensor_power, trace_kronecker, mul_pow, div_mul_div_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
