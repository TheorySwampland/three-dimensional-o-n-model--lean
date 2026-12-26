module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Half
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! Basic Euclidean operator norm estimates for the finite transverse transfer matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open scoped Matrix.Norms.L2Operator
variable [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem D_psd (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) : (D L β x w).PosSemidef := by
  rw [D, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem norm_D (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    ‖D L β x w‖ = ‖Q L β x w‖ ^ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Q L β x w)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem norm_Q_pos (L : ℕ+) (β : ℝ) (x : P → Spin N) {w : P → ℝ} (h : ∃ u, w u ≠ 0) :
    0 < ‖Q L β x w‖ := by
  obtain ⟨u, hu⟩ := h
  let s : Row P L := fun _ => u
  have hw : weight w s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hu
  refine norm_pos_iff.mpr fun hz => ?_
  have he : Q L β x w s s ≠ 0 := mul_ne_zero (mul_ne_zero hw hw) (Real.exp_pos _).ne'
  exact he (congrArg (fun A : Mat P L => A s s) hz)

theorem norm_shift_le (P : Type) [Fintype P] [DecidableEq P] {L : ℕ+} (d : ZMod L.val) :
    ‖shift P d‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (shift P d)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, shift_orthogonal, ← sq] at h
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← h, one_pow, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

theorem norm_insert_le (x : P → Spin N) (f : Spin N → ℝ) (hf : ∀ s, |f s| ≤ 1) (u : Square L) :
    ‖insert x f u‖ ≤ 1 := by
  rw [insert, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => by rw [Real.norm_eq_abs]; exact hf _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
