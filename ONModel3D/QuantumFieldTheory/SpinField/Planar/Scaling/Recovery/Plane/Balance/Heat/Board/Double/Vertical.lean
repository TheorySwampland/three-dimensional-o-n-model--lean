module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Vertical.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular
import Mathlib.Tactic.Ring

/-! Closing the two sets of vertical bond legs restores the usual
transfer on the entire angular layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open Matrix NonGaussian
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

variable {X : Type} [Fintype X] (d : Double X)

theorem close_eq (n : ℕ) :
    Matrix.reindex (d.joined n) (d.joined n)
        (Layer.link (Layer.legs n) (d.diagonal n) *
          (Layer.link (Layer.legs n) (d.diagonal n))ᵀ) =
      Board.transfer n (d.step 0) (d.step 1) := by
  have hcard : Fintype.card (X → Angular.Bits n) = Fintype.card (d.SpinTable n) ^ 2 := by
    rw [← Fintype.card_congr (d.joined n), Fintype.card_prod, pow_two]
  ext x y
  let u := (d.joined n).symm x
  let v := (d.joined n).symm y
  have hx : d.joined n u = x := (d.joined n).apply_symm_apply x
  have hy : d.joined n v = y := (d.joined n).apply_symm_apply y
  change (Layer.link (Layer.legs n) (d.diagonal n) *
    (Layer.link (Layer.legs n) (d.diagonal n))ᵀ) u v =
      (Fintype.card (X → Angular.Bits n) : ℝ)⁻¹ *
        (Kernel.half betaChi (Angular.canonical n) (d.step 0) (d.step 1) x *
          Kernel.vertical betaChi (Angular.canonical n) x y *
          Kernel.half betaChi (Angular.canonical n) (d.step 0) (d.step 1) y)
  rw [Layer.close]
  have hlegs (a b : d.SpinTable n) :
      (∑ j : d.SpinTable n, Layer.legs n a j * Layer.legs n b j) =
        Kernel.vertical betaChi (Angular.canonical n) a b := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (Layer.legs_eq n a b)
    ext j
    simp only [Finset.mem_univ]
  have hvertical :
      Kernel.vertical betaChi (Angular.canonical n) u.1 v.1 *
          Kernel.vertical betaChi (Angular.canonical n) u.2 v.2 =
        Kernel.vertical betaChi (Angular.canonical n) x y := by
    have h := (Layer.vertical_split n d.side d.rev d.flip d.involutive u v).symm
    change _ = Kernel.vertical betaChi (Angular.canonical n) (d.joined n u) (d.joined n v) at h
    rwa [hx, hy] at h
  calc
    _ = d.diagonal n u * d.diagonal n v *
        Kernel.vertical betaChi (Angular.canonical n) x y :=
      congrArg (d.diagonal n u * d.diagonal n v * ·)
        ((congrArg₂ (· * ·) (hlegs u.1 v.1) (hlegs u.2 v.2)).trans hvertical)
    _ = _ := by
      rw [diagonal, diagonal, hx, hy, hcard, Nat.cast_pow, ← inv_pow]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
