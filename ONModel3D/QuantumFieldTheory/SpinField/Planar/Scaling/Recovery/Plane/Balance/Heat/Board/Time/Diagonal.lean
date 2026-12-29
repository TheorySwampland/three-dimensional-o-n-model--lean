module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Cycle
import Mathlib.Tactic.Ring

/-! Physical weights for active and inactive layers after closing the time legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix
open scoped Kronecker

variable {X I J K : Type} [Fintype I] [Fintype K]

/-- The diagonal weight sums all labels in a gap and the idle labels at an active layer. -/
def diagonal (c : X → ℝ) (a : X → I × K → ℝ) : Option (I × I) → X × X → ℝ
  | none, u => c u.1 * c u.2 * (∑ z, a u.1 z * a u.2 z)
  | some ij, u => c u.1 * c u.2 * (∑ k, a u.1 (ij.1,k) * a u.2 (ij.2,k))

variable [Fintype X] (c : X → ℝ) (v : X → J → ℝ) (a : X → I × K → ℝ)

omit [Fintype I] [Fintype K] in
private theorem sum_layer {Y : Type} [Fintype Y] (f g : Y → I × K) (j k : J × J) :
    (∑ y, (Layer.layer c v a (f y) ⊗ₖ Layer.layer c v a (g y)) j k) =
      ∑ u : X × X, (c u.1 * c u.2 * (∑ y, a u.1 (f y) * a u.2 (g y))) *
        (v u.1 j.1 * v u.2 j.2) * (v u.1 k.1 * v u.2 k.2) := by
  rcases j with ⟨j₁,j₂⟩
  rcases k with ⟨k₁,k₂⟩
  simp only [kronecker_apply, Layer.layer, Matrix.of_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem flag_diagonal (p : Option (I × I)) (j k : J × J) :
    flag (Layer.layer c v a) p j k =
      ∑ u : X × X, diagonal c a p u *
        (v u.1 j.1 * v u.2 j.2) * (v u.1 k.1 * v u.2 k.2) := by
  cases p with
  | none =>
    rw [flag, reflected, Matrix.sum_apply]
    exact sum_layer c v a id id j k
  | some ij =>
    rw [flag, pair, Matrix.sum_apply]
    exact sum_layer c v a (fun z => (ij.1,z)) (fun z => (ij.2,z)) j k

variable [Fintype J] [DecidableEq J]

theorem trace_diagonal {m : ℕ} [NeZero m] (w : Fin m → Option (I × I)) :
    (interval (flag (Layer.layer c v a)) m w).trace =
      ∑ x : Fin m → X × X, (∏ t, diagonal c a (w t) (x t)) *
        ∏ t, ((∑ j, v (x t).1 j * v (x (t+1)).1 j) *
              (∑ j, v (x t).2 j * v (x (t+1)).2 j)) := by
  let V (u : X × X) (j : J × J) := v u.1 j.1 * v u.2 j.2
  have hinner (x y : X × X) :
      (∑ j, V x j * V y j) =
        (∑ j, v x.1 j * v y.1 j) * (∑ j, v x.2 j * v y.2 j) := by
    simp only [V, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [interval, trace_gram _ (fun t => diagonal c a (w t)) V
    (fun t => flag_diagonal c v a (w t))]
  simp_rw [hinner]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
