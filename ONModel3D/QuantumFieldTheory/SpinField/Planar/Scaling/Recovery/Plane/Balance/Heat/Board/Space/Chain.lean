module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Spectrum
public import Mathlib.Analysis.Matrix.Order
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Cycle
import Mathlib.Tactic.Ring

/-! A chain of real Gram layers can be expanded over its physical
spin tables. Closing the virtual legs gives the ordinary transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open Critical.Tail.Layer (sum_cons)
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} [Fintype X]

def chain (V : X → Y → ℝ) (c : X → ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun i j => ∑ x, c x * V x i * V x j

variable [Fintype Y]

private def path (V : X → Y → ℝ) (c : X → ℝ) {n : ℕ} (u : Fin (n + 1) → X) (i j : Y) : ℝ :=
  (∏ k, c (u k)) * V (u 0) i * V (u (Fin.last n)) j *
    ∏ k : Fin n, ∑ y, V (u k.castSucc) y * V (u k.succ) y

omit [Fintype X] in
private theorem path_cons (V : X → Y → ℝ) (c : X → ℝ) {n : ℕ} (x : X)
    (u : Fin (n + 1) → X) (i j : Y) :
    (∑ y, c x * V x i * V x y * path V c u y j) = path V c (Fin.cons x u) i j := by
  let w : Fin (n + 2) → X := Fin.cons x u
  have hcoeff : (∏ k, c (w k)) = c x * ∏ k, c (u k) := by
    simpa only [w, Fin.cons_zero, Fin.cons_succ] using Fin.prod_univ_succ (fun k => c (w k))
  have hstep :
      (∏ k : Fin (n + 1), ∑ y, V (w k.castSucc) y * V (w k.succ) y) =
        (∑ y, V x y * V (u 0) y) * ∏ k : Fin n, ∑ y, V (u k.castSucc) y * V (u k.succ) y := by
    simpa only [w, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ] using
      Fin.prod_univ_succ (fun k : Fin (n + 1) => ∑ y, V (w k.castSucc) y * V (w k.succ) y)
  change _ = path V c w i j
  unfold path
  rw [hcoeff, hstep]
  simp only [w, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

variable [DecidableEq Y]

private theorem pow_path (V : X → Y → ℝ) (c : X → ℝ) (n : ℕ) (i j : Y) :
    (chain V c ^ (n + 1)) i j = ∑ u : Fin (n + 1) → X, path V c u i j := by
  induction n generalizing i with
  | zero =>
    calc
      _ = ∑ x : X, path V c (fun _ : Fin 1 => x) i j := by
        simp only [Nat.zero_add, pow_one, chain, Matrix.of_apply, path, pow_zero, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Fintype.sum_equiv (Equiv.funUnique (Fin 1) X).symm _ _ fun _ => rfl
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    calc
      _ = ∑ y, ∑ x, ∑ u : Fin (n + 1) → X, c x * V x i * V x y * path V c u y j := by
        simp only [ih]
        simp only [chain, Matrix.of_apply, Finset.sum_mul_sum]
      _ = ∑ x, ∑ u : Fin (n + 1) → X, ∑ y, c x * V x i * V x y * path V c u y j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by simp only [path_cons]

theorem chain_pow (V : X → Y → ℝ) (c : X → ℝ) (b : ℕ) (h : 0 < b) (i j : Y) :
    (chain V c ^ b) i j =
      ∑ u : Fin b → X, (∏ k, c (u k)) * V (u ⟨0,h⟩) i * V (u ⟨b-1,by omega⟩) j *
        ∏ k : Fin (b-1), (∑ y, V (u ⟨k,by omega⟩) y * V (u ⟨k+1,by omega⟩) y) := by
  cases b with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n =>
    simp only [Nat.succ_sub_one]
    exact pow_path V c n i j

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private def weighted (V : X → Y → ℝ) (d : X → ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => d x * V x y

omit [Fintype Y] [DecidableEq Y] in
private theorem chain_gram (V : X → Y → ℝ) (d : X → ℝ) :
    chain V (fun x => d x ^ 2) = (weighted V d)ᵀ * weighted V d := by
  ext i j
  simp only [chain, weighted, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype Y] [DecidableEq Y] in
theorem chain_posSemidef (V : X → Y → ℝ) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    (chain V c).PosSemidef := by
  have he : (fun x => (Real.sqrt (c x)) ^ 2) = c := funext fun x => Real.sq_sqrt (hc x)
  rw [← he, chain_gram, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

theorem chain_price [DecidableEq X] (V : X → Y → ℝ) (d : X → ℝ) (B : Matrix X X ℝ)
    (he : ∀ x z, B x z = d x * (∑ y, V x y * V z y) * d z) :
    ‖chain V (fun x => d x ^ 2)‖ = ‖B‖ ∧
      ∀ m : ℕ, 0 < m → ((chain V (fun x => d x ^ 2)) ^ m).trace = (B ^ m).trace := by
  have hB : weighted V d * (weighted V d)ᵀ = B := by
    ext x z
    rw [he]
    simp only [weighted, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [chain_gram, ← hB]
  exact ⟨Layer.norm_swap _, fun m hm => Matrix.trace_mul_pow_comm_of_ne_zero _ _ hm.ne'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
