module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import Mathlib.Tactic.Ring

/-! # The interior and boundary weights of a marked spatial strip -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

open Recovery.Plane.Balance.Heat.Board
open scoped Classical


namespace Stretch

open NonGaussian (betaChi)
open Space (spread openEdge cylinder horizontal lowerSite upperSite lastSite)

variable (n : ℕ) (T d : ℕ+)

private def half (x : Space.Strip n T d) : ℝ :=
  Kernel.half betaChi (Angular.canonical n) (· + (1,0)) (· + (0,1))
    (spread n T d x) / Real.sqrt (Fintype.card (Flat.Layer n T (2*d)))

private theorem half_sq (x : Space.Strip n T d) :
    Space.flatWeight n T (2*d) (spread n T d x) = half n T d x ^ 2 := by
  rw [half, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Space.flatWeight,
    div_eq_mul_inv, mul_comm]

private theorem leg_entry (x i : Space.Strip n T d) :
    leg n T d i (spread n T d x) = ((openEdge x i * half n T d x : ℝ) : ℂ) := by
  simp only [leg, Matrix.submatrix_apply, Matrix.map_apply, id_eq, Space.gram,
    Matrix.of_apply, Space.spread_legs, openEdge, half, mul_div_assoc]

private theorem edge_entry (x y : Space.Strip n T d) :
    Flat.layer n T (2*d) (spread n T d x) (spread n T d y) =
      ((half n T d x * half n T d y * Space.join x y : ℝ) : ℂ) := by
  rw [← leg_gram, Matrix.mul_apply, ← Space.link]
  simp only [Matrix.conjTranspose_apply, leg_entry, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Complex.ofReal_mul]; ring

private theorem split_square (u : ℕ+) (f : Fin u.val → ℝ) :
    (∏ k, f k ^ 2) =
      f 0 * (∏ k, f (lowerSite u k)) * (∏ k, f (upperSite u k)) * f (lastSite u) := by
  rw [Finset.prod_pow, pow_two, Space.width_prod_first u f]
  have hv := Space.width_prod_last u f
  rw [Space.width_prod_first u f] at hv
  conv_lhs => rhs; rw [hv]
  ring

/-- At the two open boundaries a half row is supplied by the Gram
factor. The other half of each row comes from the adjacent step. -/
theorem weight (u : ℕ+) (i j : Space.Strip n T d) (U : Space.Rect n T.val d u) :
    let x := fun k => spread n T d (fun a => U a k)
    leg n T d i (x 0) *
      (∏ k, Flat.layer n T (2*d) (x (lowerSite u k)) (x (upperSite u k))) *
      (leg n T d)ᴴ (x (lastSite u)) j =
        ((cylinder U * openEdge (horizontal U false) i * openEdge (horizontal U true) j : ℝ) : ℂ) := by
  let z := fun k => fun a => U a k
  have hz : horizontal U false = z 0 := rfl
  have hz' : horizontal U true = z (lastSite u) :=
    funext fun a => congrArg (U a) (Space.endpoint_last u)
  have hc := Space.cylinder_rows n T d u U
  simp only [half_sq] at hc
  rw [split_square u (fun k => half n T d (z k))] at hc
  dsimp only
  rw [hz,hz',← hc]
  simp only [Matrix.conjTranspose_apply, leg_entry, edge_entry, Complex.star_def,
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_prod,Finset.prod_mul_distrib,z]
  ring

end Stretch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
