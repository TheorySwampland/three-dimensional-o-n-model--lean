module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Major
import Mathlib.Tactic.Ring

/-! Dominate the full heat witness by positive pieces on separate time ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

open UniqueCFT.Entropy.SSA (Resolution)


variable {I : Type} [Fintype I] [DecidableEq I] {T Z : Matrix (D I) (D I) ℝ}
  (d : Resolution T)

def cost (a : ℕ) (p : D I × D I) : ℝ := 2*d.val p.1^a*d.val p.2^a

theorem cost_nonneg (a : ℕ) (p : D I × D I) : 0 ≤ cost d a p :=
  mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (d.nonneg _) _)) (pow_nonneg (d.nonneg _) _)

theorem cost_sum (a : ℕ) : ∑ p, cost d a p = 2 * (T^a).trace ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [cost,← Finset.mul_sum,← Finset.sum_mul,Heat.Board.trace_power d]
  ring

theorem cap_endpoint (i : D I) : UnitEnd (cap (endpoint d i)) :=
  ⟨cap_nonneg _,cap_unit (endpoint_unit d i)⟩

variable {K U : Type} [Fintype K] [DecidableEq K] (V : Matrix U (D I × K) ℝ)

omit [DecidableEq I] in
theorem piece_nonneg {A B : Matrix I I ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ piece V A B := by
  have h := kron_nonneg (kron_nonneg hA hB) (show 0 ≤ (1 : Matrix K K ℝ) from zero_le_one)
  unfold piece
  rw [← conjTranspose_eq_transpose_of_trivial V]
  exact (h.posSemidef.mul_mul_conjTranspose_same V).nonneg

theorem witness_le (a : ℕ) (ht : 0 ≤ reshuffle T) (hz : Z ∈ ball I) :
    witness V (T^(2*a)) Z ≤ ∑ p : D I × D I, (cost d a p)^2 •
      piece V (cap (endpoint d p.1)) (cap (endpoint d p.2)) := by
  let S (p : D I × D I) := cap (endpoint d p.1) ⊗ₖ cap (endpoint d p.2)
  have hm := reshuffle_pow ht (2*a)
  have hr := reshuffle_mul (reshuffle_mul hm hz.1) hm
  have hu : reshuffle (T^(2*a)*Z*T^(2*a)) ≤ ∑ p, (cost d a p)^2 • S p := by
    rw [Fintype.sum_prod_type]
    exact major (endpoint d) (fun i => d.val i^a) (coordinate d Z)
      (coordinate_bound d hz) hr (expansion d Z a)
  have hk := kron_mono hr hu (show 0 ≤ (1 : Matrix K K ℝ) from zero_le_one) le_rfl
  have hs : (∑ p, (cost d a p)^2 • S p) ⊗ₖ (1 : Matrix K K ℝ) =
      ∑ p, (cost d a p)^2 • (S p ⊗ₖ (1 : Matrix K K ℝ)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,Matrix.smul_apply,kronecker_apply,smul_eq_mul,
      Finset.sum_mul,mul_assoc]
  rw [hs] at hk
  have he := (Matrix.le_iff.mp hk).mul_mul_conjTranspose_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,conjTranspose_eq_transpose_of_trivial] at he
  simpa only [piece,witness,S,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using
    Matrix.le_iff.mpr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
