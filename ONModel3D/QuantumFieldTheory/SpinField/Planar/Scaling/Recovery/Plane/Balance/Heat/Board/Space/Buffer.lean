module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
import Mathlib.Tactic.Ring

/-! Buffering both board ends inserts the corresponding heat powers.
At a zero middle gap the resulting trace controls the reflected reads. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype J] [DecidableEq J] {T : Matrix J J ℝ}

def buffer (A : J → Matrix I I ℝ) (T : Matrix J J ℝ) (b : ℕ) (j : J) : Matrix I I ℝ :=
  ∑ i, (T ^ b) j i • A i

theorem glue (A : J → Matrix I I ℝ) (hT : T.IsHermitian) (b g : ℕ) :
    Board.sew (buffer A T b) (T ^ g) = Board.sew A (T ^ (2 * b + g)) := by
  have hsymm : (T ^ b)ᵀ = T ^ b := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hT.pow b).eq
  have hpow : (T ^ b)ᵀ * (T ^ g * T ^ b) = T ^ (2 * b + g) := by
    rw [hsymm, ← pow_add, ← pow_add, show b + (g + b) = 2 * b + g by omega]
  rw [← hpow]
  ext ⟨i, j⟩ ⟨k, l⟩
  let f (p q : J × J) := (T ^ g) p.1 p.2 *
    (((T ^ b) p.1 q.1 * A q.1 i k) * ((T ^ b) p.2 q.2 * A q.2 j l))
  calc
    _ = ∑ p, ∑ q, f p q := by
      simp only [Board.sew, buffer, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        kronecker_apply, Fintype.sum_prod_type, f]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ q, ∑ p, f p q := Finset.sum_comm
    _ = _ := by
      simp only [Board.sew, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply,
        Fintype.sum_prod_type, f, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem sew_one (A : J → Matrix I I ℝ) : Board.sew A 1 = reflected A := by
  unfold Board.sew reflected
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

variable [Fintype I] [DecidableEq I]

theorem bound (A : J → Matrix I I ℝ) (hT : T.IsHermitian) (b : ℕ)
    (hp : 0 ≤ Board.sew A (T ^ (2 * b))) :
    Board.Bound (buffer A T b) (Board.sew A (T ^ (2 * b))).trace := by
  let B := buffer A T b
  have he : reflected B = Board.sew A (T ^ (2 * b)) := by
    simpa only [pow_zero, add_zero, sew_one] using glue A hT b 0
  have hpB : 0 ≤ reflected B := he ▸ hp
  have htrace : nuclear (reflected B) = (reflected B).trace := by
    have hsymm : (reflected B)ᵀ = reflected B := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hpB.posSemidef.isHermitian.eq
    rw [nuclear, hsymm, CFC.sqrt_unique rfl hpB]
  intro Z hZ
  have hread : (reflected B * (Z ⊗ₖ Z)).trace = ∑ i, (B i * Z).trace ^ 2 := by
    simp only [reflected, Matrix.sum_mul, trace_sum, ← mul_kronecker_mul, trace_kronecker, pow_two]
  rw [← he]
  change (∑ i, (B i * Z).trace ^ 2) ≤ _
  rw [← hread]
  exact (le_abs_self _).trans ((trace_test _ _ (kron_contraction hZ hZ)).trans_eq htrace)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
