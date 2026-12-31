module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch.Leg

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Sheet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import Mathlib.Tactic.Ring

/-! Open the thermal cylinder over physical spin tables with the signed middle intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Inner (Family middle)
open Equator.Loop.Time.Light.Slab.Chess (openPath)
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (spread horizontal lowerSite upperSite lastSite retain)
open Strip.Board.Space (openEdge cylinder cover strip)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Classical

variable (β : Length.Band)

open Equator.Loop.Time.Light.Slab.Inner.Stretch (split_square)

variable (n : ℕ) (T d : ℕ+)

private def half (x : Space.Strip n T d) : ℝ :=
  Kernel.half (β : ℝ) (Angular.canonical n) (· + (1,0)) (· + (0,1))
    (spread n T d x) / Real.sqrt (Fintype.card (Flat.Layer n T (2*d)))

private theorem half_sq (x : Space.Strip n T d) :
    Strip.Board.Space.flatWeight β n T (2*d) (spread n T d x) = half β n T d x ^ 2 := by
  rw [half, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Strip.Board.Space.flatWeight]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

private theorem leg_entry (x i : Space.Strip n T d) :
    leg β n T d i (spread n T d x) = ((openEdge β x i * half β n T d x : ℝ) : ℂ) := by
  simp only [leg, Matrix.submatrix_apply, Matrix.map_apply, id_eq, Strip.Board.Space.gram,
    Matrix.of_apply, Strip.Board.Space.spread_legs, openEdge, half, mul_div_assoc]

private theorem edge_entry (x y : Space.Strip n T d) :
    Strip.Flat.layer β n T (2*d) (spread n T d x) (spread n T d y) =
      ((half β n T d x * half β n T d y * Strip.Board.Space.join β x y : ℝ) : ℂ) := by
  rw [← leg_gram, Matrix.mul_apply, ← Strip.Board.Space.link]
  simp only [Matrix.conjTranspose_apply, leg_entry, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Complex.ofReal_mul]; ring

/-- At the two open boundaries a half row is supplied by the Gram
factor. The other half of each row comes from the adjacent step. -/
theorem weight (u : ℕ+) (i j : Space.Strip n T d) (U : Space.Rect n T.val d u) :
    let x := fun k => spread n T d (fun a => U a k)
    leg β n T d i (x 0) *
      (∏ k, Strip.Flat.layer β n T (2*d) (x (lowerSite u k)) (x (upperSite u k))) *
      (leg β n T d)ᴴ (x (lastSite u)) j =
        ((cylinder β U * openEdge β (horizontal U false) i * openEdge β (horizontal U true) j : ℝ) : ℂ) := by
  let z := fun k => fun a => U a k
  have hz : horizontal U false = z 0 := rfl
  have hz' : horizontal U true = z (lastSite u) :=
    funext fun a => congrArg (U a) (Space.endpoint_last u)
  have hc := Strip.Board.Space.cylinder_rows β n T d u U
  simp only [half_sq] at hc
  rw [split_square u (fun k => half β n T d (z k))] at hc
  dsimp only
  rw [hz,hz',← hc]
  simp only [Matrix.conjTranspose_apply, leg_entry, edge_entry, Complex.star_def,
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_prod,Finset.prod_mul_distrib,z]
  ring

private theorem sum_entry (k : ℕ) (f : (Fin (k+1) → Flat.Layer n T (2*d)) → ℂ)
    (i j : Space.Strip n T d) :
    (leg β n T d * openPath (Strip.Flat.layer β n T (2*d)) k f * (leg β n T d)ᴴ) i j =
      ∑ x : Fin (k+1) → Flat.Layer n T (2*d),
        leg β n T d i (x 0) *
          ((∏ w : Fin k, Strip.Flat.layer β n T (2*d) (x w.castSucc) (x w.succ)) * f x) *
          (leg β n T d)ᴴ (x (Fin.last k)) j := by
  let G := (Strip.Board.Space.gram β n T (2*d)).map Complex.ofReal
  let e := spread n T d
  have h (W : Matrix (Flat.Layer n T (2*d)) (Flat.Layer n T (2*d)) ℂ) :
      (leg β n T d * W * (leg β n T d)ᴴ) i j = (G * W * Gᴴ) (e i) (e j) := by
    simp only [G, e, leg, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq]
  rw [h,Chess.openPath_mul_apply]
  rfl

/-- The physical sum over the doubled spatial rectangle is the kernel
with the central rows marked and the remaining rows unchanged. -/
theorem entry (u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (F : Family n) (i j : Space.Strip n T d) :
    let P := (Strip.Board.Space.strip β n T d).map Complex.ofReal
    (P^l * Strip.Inner.operator β F T d h (leg β n T d) * P^l) i j =
      ∑ U : Space.Rect n T.val d u,
        ((cylinder β U * openEdge β (horizontal U false) i * openEdge β (horizontal U true) j : ℝ) : ℂ) *
          Strip.Inner.value β F T d h (middle n T d u h l he U) := by
  let w : ℕ+ := ⟨l+h+l+1,Nat.succ_pos _⟩
  have hu : u = w := Subtype.ext (by change u.val = l+h+l+1; omega)
  subst u
  dsimp only
  rw [extend,sum_entry]
  let e : Space.Rect n T.val d w ≃ (Fin (l+h+l+1) → Flat.Layer n T (2*d)) :=
    Space.rows n T d w
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← weight β n T d w i j U]
  have hmid :
      (fun x : Fin (h+1) => e U ⟨l+x.val,by omega⟩) = middle n T d w h l he U := rfl
  rw [hmid,← mul_assoc, mul_right_comm]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch
end
