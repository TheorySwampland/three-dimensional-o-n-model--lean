module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Bond

/-! Geometry of an oriented doubled layer. An internal edge is
traversed backwards on the other copy. A crossing edge connects a
site to its own mirror and carries one open angular index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator

structure Double (X : Type) where
  side : X → Bool
  rev : X ≃ X
  flip (x : X) : side (rev x) = !side x
  involutive : Function.Involutive rev
  step : Fin 2 → X → X
  reverse (j : Fin 2) (x : X) : step j (rev (step j x)) = rev x
  bridge (j : Fin 2) (x : X) : side (step j x) ≠ side x → step j x = rev x

namespace Double

variable {X : Type} (d : Double X)

abbrev Site := {x : X // d.side x = false}

abbrev Cut (j : Fin 2) := {x : X // d.side (d.step j x) ≠ d.side x}

def origin (x : X) : d.Site :=
  if h : d.side x = false then ⟨x,h⟩ else
    ⟨d.rev x,by rw [d.flip,Bool.eq_true_of_not_eq_false h]; rfl⟩

def bind (j : Fin 2) (x : d.Cut j) : d.Site := d.origin x.val

theorem origin_left {x : X} (hx : d.side x = false) : (d.origin x).val = x := by
  rw [origin,dite_eq_left hx]

theorem origin_right {x : X} (hx : d.side x = true) : (d.origin x).val = d.rev x := by
  rw [origin,dite_eq_right (by simp [hx])]

theorem origin_rev (x : X) : d.origin (d.rev x) = d.origin x := by
  apply Subtype.ext
  cases h : d.side x with
  | false =>
    rw [d.origin_right (by rw [d.flip,h]; rfl),d.involutive,d.origin_left h]
  | true =>
    rw [d.origin_left (by rw [d.flip,h]; rfl),d.origin_right h]

def reverseEdge (j : Fin 2) : X ≃ X where
  toFun x := d.rev (d.step j x)
  invFun x := d.rev (d.step j x)
  left_inv x := by simp only [d.reverse,d.involutive x]
  right_inv x := by simp only [d.reverse,d.involutive x]

abbrev SpinTable (n : ℕ) := d.Site → Angular.Bits n
abbrev Ports (n : ℕ) (j : Fin 2) := d.Cut j → Angular.Bits n

def bond (n : ℕ) (a b : Angular.Bits n) : ℝ :=
  Kernel.bond betaChi (Angular.canonical n a) (Angular.canonical n b)

theorem bond_comm (n : ℕ) (a b : Angular.Bits n) : bond n a b = bond n b a := by
  rw [bond,bond,Kernel.bond,Kernel.bond,real_inner_comm]

def internal (n : ℕ) (j : Fin 2) (u : d.SpinTable n) (x : X) : ℝ :=
  if d.side x = false ∧ d.side (d.step j x) = false then
    bond n (u (d.origin x)) (u (d.origin (d.step j x))) else 1

end Double
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
