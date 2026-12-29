module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Attach
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue

/-! # Open Gram legs at the two ends of a marked strip -/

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


/-- Rows of the central open segment, read in the left sheet and its
reflected partner. The two margins have the same length. -/
def middle (n : ℕ) (T d u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (U : Space.Rect n T.val d u) : Fin (h+1) → Flat.Layer n T (2*d) :=
  fun y => Space.spread n T d (fun x => U x ⟨l+y.val,by omega⟩)

namespace Stretch

variable (n : ℕ) (T d : ℕ+)

/-- The actual opened Gram leg, with exposed columns arranged as
two faces facing in opposite directions. -/
def leg : Matrix (Space.Strip n T d) (Flat.Layer n T (2*d)) ℂ :=
  ((Space.gram n T (2*d)).map Complex.ofReal).submatrix (Space.spread n T d) id

theorem leg_gram : (leg n T d)ᴴ * leg n T d = Flat.layer n T (2*d) := by
  rw [← Space.gram_complex]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Space.spread n T d)]
  rfl

theorem gram_leg : leg n T d * (leg n T d)ᴴ =
    (Space.strip n T d).map Complex.ofReal := by
  ext i j
  simp only [leg,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
    id_eq,Matrix.map_apply,Space.strip,← Space.gram_mul_transpose,Matrix.transpose_apply,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]

open NonGaussian (betaChi)

/-- Multiply the two unmarked ends before opening the physical rows. -/
theorem extend (h l : ℕ) (F : Family n) :
    let G := leg n T d
    let P := (Space.strip n T d).map Complex.ofReal
    P ^ l * F.operator T d h G * P ^ l =
      G * openPath (Flat.layer n T (2*d)) (l+h+l)
        (fun x => F.value T d h (fun i => x ⟨l+i.val, by omega⟩)) * Gᴴ := by
  let G := leg n T d
  let K := Flat.layer n T (2*d)
  let W := openPath K h (F.value T d h)
  let P := (Space.strip n T d).map Complex.ofReal
  have hp : P^l * G = G * K^l := by
    dsimp only [P,K,G]
    rw [← gram_leg, Matrix.mul_pow_mul, leg_gram]
  have hq : Gᴴ * P^l = K^l * Gᴴ := by
    dsimp only [P,K,G]
    rw [← gram_leg, ← Matrix.mul_pow_mul, leg_gram]
  have hk : ∀ i j, K i j ≠ 0 := fun i j =>
    Kernel.complexTransfer_ne_zero betaChi (Angular.canonical n) _ _ i j
  change P^l * (G * W * Gᴴ) * P^l = _
  calc
    _ = (P^l * G) * W * (Gᴴ * P^l) := by simp only [Matrix.mul_assoc]
    _ = G * (K^l * W * K^l) * Gᴴ := by rw [hp,hq]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← Chess.openPath_blank K l hk]
      dsimp only [W]
      rw [Chess.openPath_mul, Chess.openPath_mul]
      simp only [one_mul,mul_one,K,G]

end Stretch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
