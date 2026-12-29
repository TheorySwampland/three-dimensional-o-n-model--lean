module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Layer
import Mathlib.Data.Fintype.BigOperators

/-! Real local weights on a pair of sheets. A marked crossing carries
the two prescribed Gram labels. An idle crossing joins the sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open scoped Classical

abbrev Pair (n : ℕ) := Angular.Bits n × Angular.Bits n

def parallel (n : ℕ) (x y : Pair n) : ℝ := bond n x.1 y.1 * bond n x.2 y.2

def endWeight (n : ℕ) (p : Option (Pair n)) (x : Pair n) : ℝ :=
  match p with
  | none => bond n x.1 x.2
  | some y => Layer.gram n x.1 y.1 * Layer.gram n x.2 y.2

variable {X : Type} (d : Double X) (n : ℕ)

abbrev Tables := d.SpinTable n × d.SpinTable n

abbrev Signs (j : Fin 2) := Option (d.Ports n j × d.Ports n j)

def mark (j : Fin 2) (p : d.Signs n j) (x : d.Cut j) : Option (Pair n) :=
  p.map fun u => (u.1 x,u.2 x)

def row (u : d.Tables n) (x : d.Site) : Pair n := (u.1 x,u.2 x)

def edge (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) (x : X) : ℝ :=
  if h : d.side (d.step j x) ≠ d.side x then
    endWeight n (d.mark n j p ⟨x,h⟩) (d.row n u (d.origin x))
  else if d.side x = false then
    parallel n (d.row n u (d.origin x)) (d.row n u (d.origin (d.step j x)))
  else 1

private theorem edge_factor (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) (x : X) :
    d.edge n j p u x = d.internal n j u.1 x * d.internal n j u.2 x *
      (if h : d.side (d.step j x) ≠ d.side x then
        endWeight n (d.mark n j p ⟨x,h⟩) (d.row n u (d.origin x)) else 1) := by
  by_cases h : d.side (d.step j x) ≠ d.side x
  · have hn : ¬ (d.side x = false ∧ d.side (d.step j x) = false) :=
      fun a => h (a.2.trans a.1.symm)
    simp only [edge,dite_eq_left h,internal,ite_eq_right hn,one_mul]
  · have he := not_ne_iff.mp h
    rw [edge,dite_eq_right h,dite_eq_right h,internal,internal,he,mul_one]
    by_cases hx : d.side x = false <;> simp [hx,parallel,row]

variable [Fintype X]

def ends (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) : ℝ :=
  ∏ x : d.Cut j, endWeight n (d.mark n j p x) (d.row n u (d.bind j x))

theorem edge_product (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) :
    (∏ x, d.edge n j p u x) =
      (∏ x, d.internal n j u.1 x) * (∏ x, d.internal n j u.2 x) * d.ends n j p u := by
  simp only [edge_factor,Finset.prod_mul_distrib]
  rw [Fintype.prod_dite,Finset.prod_const_one,mul_one]
  rfl

theorem ends_idle (j : Fin 2) (u : d.Tables n) :
    d.ends n j none u = Kernel.vertical betaChi (Angular.canonical n)
      (u.1 ∘ d.bind j) (u.2 ∘ d.bind j) := rfl

theorem ends_marked (j : Fin 2) (p : d.Ports n j × d.Ports n j) (u : d.Tables n) :
    d.ends n j (some p) u = Layer.legs n (u.1 ∘ d.bind j) p.1 *
      Layer.legs n (u.2 ∘ d.bind j) p.2 := by
  simp only [ends,endWeight,mark,Option.map_some,row,Layer.legs,Finset.prod_mul_distrib,
    Function.comp_apply]

theorem ends_sum (p : d.Signs n 1) (u : d.Tables n) :
    let a := Layer.openLegs n (d.bind 1) (d.bind 0)
    (match p with
    | none => ∑ z, a u.1 z * a u.2 z
    | some ij => ∑ k, a u.1 (ij.1,k) * a u.2 (ij.2,k)) =
      d.ends n 1 p u * d.ends n 0 none u := by
  intro a
  cases p with
  | none =>
    exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
      (Layer.openLegs_eq n (d.bind 1) (d.bind 0) u.1 u.2)
  | some ij =>
    rw [ends_marked,ends_idle,← Layer.legs_eq,Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun k _ => ?_
    dsimp only [a,Layer.openLegs]
    exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
end
