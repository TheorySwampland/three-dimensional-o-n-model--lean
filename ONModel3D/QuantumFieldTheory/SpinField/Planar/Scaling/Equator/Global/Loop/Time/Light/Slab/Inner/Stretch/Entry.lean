module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path

/-! # Each marked cylinder entry as a sum over physical spin tables -/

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

open Space (spread openEdge cylinder horizontal)
variable (n : ℕ) (T d : ℕ+)

private theorem sum_entry (k : ℕ) (f : (Fin (k+1) → Flat.Layer n T (2*d)) → ℂ)
    (i j : Space.Strip n T d) :
    (leg n T d * openPath (Flat.layer n T (2*d)) k f * (leg n T d)ᴴ) i j =
      ∑ x : Fin (k+1) → Flat.Layer n T (2*d),
        leg n T d i (x 0) *
          ((∏ w : Fin k, Flat.layer n T (2*d) (x w.castSucc) (x w.succ)) * f x) *
          (leg n T d)ᴴ (x (Fin.last k)) j := by
  let G := (Space.gram n T (2*d)).map Complex.ofReal
  let e := spread n T d
  have h (W : Matrix (Flat.Layer n T (2*d)) (Flat.Layer n T (2*d)) ℂ) :
      (leg n T d * W * (leg n T d)ᴴ) i j = (G * W * Gᴴ) (e i) (e j) := by
    simp only [G, e, leg, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq]
  rw [h,Chess.openPath_mul_apply]
  rfl

/-- The physical sum over the doubled spatial rectangle is the kernel
with the central rows marked and the remaining rows unchanged. -/
theorem entry (u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (F : Family n) (i j : Space.Strip n T d) :
    let P := (Space.strip n T d).map Complex.ofReal
    (P^l * F.operator T d h (leg n T d) * P^l) i j =
      ∑ U : Space.Rect n T.val d u,
        ((cylinder U * openEdge (horizontal U false) i * openEdge (horizontal U true) j : ℝ) : ℂ) *
          F.value T d h (middle n T d u h l he U) := by
  let w : ℕ+ := ⟨l+h+l+1,Nat.succ_pos _⟩
  have hu : u = w := Subtype.ext (by change u.val = l+h+l+1; omega)
  subst u
  dsimp only
  rw [extend,sum_entry]
  let e : Space.Rect n T.val d w ≃ (Fin (l+h+l+1) → Flat.Layer n T (2*d)) :=
    Space.rows n T d w
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← weight n T d w i j U]
  have hmid :
      (fun x : Fin (h+1) => e U ⟨l+x.val,by omega⟩) = middle n T d w h l he U := rfl
  rw [hmid,← mul_assoc, mul_right_comm]
  rfl

end Stretch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
