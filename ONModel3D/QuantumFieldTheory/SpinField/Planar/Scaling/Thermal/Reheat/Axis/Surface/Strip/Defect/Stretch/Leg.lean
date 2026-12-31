module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Weight

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue

/-! Factor the thermal transfer through the open column labels and extend both margins. -/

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

variable (n : ℕ) (T d : ℕ+)

/-- The actual opened Gram leg, with exposed columns arranged as
two faces facing in opposite directions. -/
def leg : Matrix (Space.Strip n T d) (Flat.Layer n T (2*d)) ℂ :=
  ((Strip.Board.Space.gram β n T (2*d)).map Complex.ofReal).submatrix (Space.spread n T d) id

theorem leg_gram : (leg β n T d)ᴴ * leg β n T d = Strip.Flat.layer β n T (2*d) := by
  rw [← Strip.Board.Space.gram_complex]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Space.spread n T d)]
  rfl

theorem gram_leg : leg β n T d * (leg β n T d)ᴴ =
    (Strip.Board.Space.strip β n T d).map Complex.ofReal := by
  ext i j
  simp only [leg,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
    id_eq,Matrix.map_apply,Strip.Board.Space.strip,← Strip.Board.Space.gram_mul_transpose,Matrix.transpose_apply,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]


/-- Multiply the two unmarked ends before opening the physical rows. -/
theorem extend (h l : ℕ) (F : Family n) :
    let G := leg β n T d
    let P := (Strip.Board.Space.strip β n T d).map Complex.ofReal
    P ^ l * Strip.Inner.operator β F T d h G * P ^ l =
      G * openPath (Strip.Flat.layer β n T (2*d)) (l+h+l)
        (fun x => Strip.Inner.value β F T d h (fun i => x ⟨l+i.val, by omega⟩)) * Gᴴ := by
  let G := leg β n T d
  let K := Strip.Flat.layer β n T (2*d)
  let W := openPath K h (Strip.Inner.value β F T d h)
  let P := (Strip.Board.Space.strip β n T d).map Complex.ofReal
  have hp : P^l * G = G * K^l := by
    dsimp only [P,K,G]
    rw [← gram_leg, Matrix.mul_pow_mul, leg_gram]
  have hq : Gᴴ * P^l = K^l * Gᴴ := by
    dsimp only [P,K,G]
    rw [← gram_leg, ← Matrix.mul_pow_mul, leg_gram]
  have hk : ∀ i j, K i j ≠ 0 := fun i j =>
    Kernel.complexTransfer_ne_zero (β : ℝ) (Angular.canonical n) _ _ i j
  change P^l * (G * W * Gᴴ) * P^l = _
  calc
    _ = (P^l * G) * W * (Gᴴ * P^l) := by simp only [Matrix.mul_assoc]
    _ = G * (K^l * W * K^l) * Gᴴ := by rw [hp,hq]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← Chess.openPath_blank K l hk]
      dsimp only [W]
      rw [Chess.openPath_mul, Chess.openPath_mul]
      simp only [one_mul,mul_one,K,G]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch
end
