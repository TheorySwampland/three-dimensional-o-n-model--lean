module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Norm
import Mathlib.Tactic.Ring

/-! # Closing both faces of a marked cylinder with real boundary data -/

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

variable {J X S : Type} [Fintype J] [Fintype X] [Fintype S]

theorem quad_sum (T : Matrix J J ℂ) (w : S → ℝ) (f : S → J → ℝ) :
    quad T (fun i => ∑ s, w s * f s i) (fun i => ∑ s, w s * f s i) =
      ∑ s, ∑ t, ((w s * w t : ℝ) : ℂ) * quad T (f s) (f t) := by
  simp only [quad,Finset.sum_mul_sum]
  simp only [Complex.ofReal_sum,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.ofReal_mul]
  ring

theorem quad_kernel (T : Matrix J J ℂ) (a : X → ℝ) (p q : X → J → ℝ) (f : X → ℂ)
    (h : ∀ i j, T i j = ∑ s, ((a s * p s i * q s j : ℝ) : ℂ) * f s) (x y : J → ℝ) :
    quad T x y =
      ∑ s, ((a s * (∑ i, p s i * x i) * (∑ j, q s j * y j) : ℝ) : ℂ) * f s := by
  simp only [quad,h,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : a s * (∑ i, p s i * x i) * (∑ j, q s j * y j) =
      ∑ i, ∑ j, a s * (p s i * x i) * (q s j * y j) := by
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul_sum]
  rw [he]
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.ofReal_mul]
  ring

open Space (strip cover retain horizontal cylinder openEdge)

theorem cover_entry (n : ℕ) (T d u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (F : Family n) (p q : Space.Label n T.val d) :
    let P := (strip n T d).map Complex.ofReal
    quad (P^l * F.operator T d h (leg n T d) * P^l) (retain p) (retain q) =
      ∑ U : Space.Rect n T.val d u,
        ((cylinder U * cover p (horizontal U false) * cover q (horizontal U true) : ℝ) : ℂ) *
          F.value T d h (middle n T d u h l he U) := by
  dsimp only
  rw [quad_kernel _ (X := Space.Rect n T.val d u) cylinder
    (fun U => openEdge (horizontal U false)) (fun U => openEdge (horizontal U true))
    (fun U => F.value T d h (middle n T d u h l he U)) (entry n T d u h l he F)]
  simp only [Space.attach]

end Stretch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
