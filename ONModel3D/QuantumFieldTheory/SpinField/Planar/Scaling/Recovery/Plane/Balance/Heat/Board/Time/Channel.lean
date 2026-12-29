module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Channel.Loop
import Mathlib.Data.Fin.Tuple.Basic

/-! An active density entry is a thermal loop with two ordered active words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix
open scoped Kronecker

variable {I J K : Type} [Fintype K]

/-- The two active readings share a common idle label in each layer. -/
def pair (A : I × K → Matrix J J ℝ) (ij : I × I) : Matrix (J × J) (J × J) ℝ :=
  ∑ k, A (ij.1,k) ⊗ₖ A (ij.2,k)

variable [Fintype J] [DecidableEq J]

private theorem interval_succ (A : I → Matrix J J ℝ) (L : ℕ) (w : Fin (L+1) → I) :
    interval A (L+1) w = A (w 0) * interval A L (fun t => w t.succ) := by
  simp only [interval, List.ofFn_succ, List.prod_cons]

theorem channel_slab (A : I × K → Matrix J J ℝ) (L : ℕ) (i j : Fin L → I) :
    channel (slab A L) i j = interval (pair A) L (fun t => (i t,j t)) := by
  change (∑ k : Fin L → K, interval A L (fun t => (i t,k t)) ⊗ₖ
    interval A L (fun t => (j t,k t))) = _
  induction L with
  | zero =>
    simp only [interval, List.ofFn_zero, List.prod_nil, Fintype.sum_unique, one_kronecker_one]
  | succ L ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => K)).sum_comp, Fintype.sum_prod_type,
      interval_succ, ← ih, pair, Matrix.sum_mul]
    simp only [interval_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      mul_kronecker_mul, Matrix.mul_sum]

variable [Fintype I]

/-- Use the full reflection during a gap and the fixed active readings elsewhere. -/
def flag (A : I × K → Matrix J J ℝ) : Option (I × I) → Matrix (J × J) (J × J) ℝ
  | none => reflected A
  | some ij => pair A ij

theorem active_entry (A : I × K → Matrix J J ℝ) (hA : ∀ p, (A p).IsHermitian)
    (L g : ℕ) (i j k l : Fin L → I) :
    active A L g (i,j) (k,l) =
      (interval (flag A) (2*L+2*g)
        (loop L g (fun p => (i p,k p)) (fun p => (j p,l p)))).trace := by
  have hSymm (p : I × K) : (A p)ᵀ = A p := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hA p).eq
  have hPair (x : I × I) : (pair A x).IsHermitian := by
    change (pair A x)ᴴ = pair A x
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [pair, transpose_sum, ← kroneckerMap_transpose, hSymm]
  have hT : (reflected A)ᵀ = reflected A := by
    simp only [reflected, transpose_sum, ← kroneckerMap_transpose, hSymm]
  rw [active, density_entry, channel_slab A L i k, channel_slab A L j l,
    reflected_interval, transpose_pow, hT, ← interval_reverse (pair A) hPair, loop_interval]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
