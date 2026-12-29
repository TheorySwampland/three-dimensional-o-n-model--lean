module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Rect
import Mathlib.Tactic.Positivity

/-! A local defect removes a rectangle and its four incident faces.
The two outside rows on each axis remain in physical order. The
deleted spins retain their normalized counting measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

set_option synthInstance.maxSize 1024

structure Ends (n : ℕ) (S d u : ℕ+) where
  x : Bool → Line n S.val u
  y : Bool → Line n S.val d

variable {n : ℕ} {S d u : ℕ+}

def removed (A : Rect n S.val d u) (e : Ends n S d u) : ℝ :=
  body A * (∏ s, Space.join (vertical A s) (e.x s)) *
    (∏ s, Space.join (horizontal A s) (e.y s))

def fill (p : Bool → Label n S.val d) (e : Ends n S d u) : ℝ :=
  (∏ s, idle (e.x s)) * (∏ s, cover (p s) (e.y s))

def charge (h : Ends n S d u → ℝ) (A : Rect n S.val d u) (e : Ends n S d u) : ℝ :=
  (Fintype.card (Rect n S.val d u) : ℝ)⁻¹ * h e / removed A e

private theorem bond_pos (x y : Angular.Bits n) : 0 < Double.bond n x y :=
  Real.exp_pos _

private theorem across_pos {m : ℕ} (x y : Double.Column n m) : 0 < Double.across x y :=
  Finset.prod_pos fun _ _ => mul_pos (bond_pos ..) (bond_pos ..)

private theorem site_pos (x : Double.Column n S.val) : 0 < Double.siteWeight x := by
  have hc : 0 < (Fintype.card (Angular.Bits n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact Finset.prod_pos fun _ _ =>
    mul_pos (pow_pos (inv_pos.mpr hc) 2) (mul_pos (bond_pos ..) (bond_pos ..))

private theorem inside_pos {w : ℕ+} (x : Line n S.val w) : 0 < inside x :=
  Finset.prod_pos fun _ _ => across_pos _ _

private theorem join_pos {w : ℕ+} (x y : Line n S.val w) : 0 < Space.join x y :=
  Finset.prod_pos fun _ _ => across_pos _ _

theorem removed_pos (A : Rect n S.val d u) (e : Ends n S d u) : 0 < removed A e := by
  have hb : 0 < body A :=
    mul_pos (mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => site_pos (A i j))
      (Finset.prod_pos fun j _ => inside_pos (w := d) (fun i => A i j)))
        (Finset.prod_pos fun i _ => inside_pos (A i))
  exact mul_pos (mul_pos hb (Finset.prod_pos fun s _ => join_pos (vertical A s) (e.x s)))
    (Finset.prod_pos fun s _ => join_pos (horizontal A s) (e.y s))

theorem delete (h : Ends n S d u → ℝ) (A : Rect n S.val d u) (e : Ends n S d u) :
    removed A e * charge h A e = (Fintype.card (Rect n S.val d u) : ℝ)⁻¹ * h e :=
  mul_div_cancel₀ _ (removed_pos A e).ne'

theorem integrate (h : Ends n S d u → ℝ) (e : Ends n S d u) :
    (∑ A : Rect n S.val d u, removed A e * charge h A e) = h e := by
  have hc : 0 < (Fintype.card (Rect n S.val d u) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [delete,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ hc.ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
