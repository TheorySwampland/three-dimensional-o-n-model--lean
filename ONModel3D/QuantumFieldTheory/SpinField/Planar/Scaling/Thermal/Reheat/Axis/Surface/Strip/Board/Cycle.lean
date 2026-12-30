module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Cycle
import Mathlib.Tactic.Ring

/-! Thermal spin expansion of a periodic flagged word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double

open Matrix Finset
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Double (Pair mark mass)

def parallel (n : ℕ) (x y : Pair n) : ℝ := bond β n x.1 y.1 * bond β n x.2 y.2

def endWeight (n : ℕ) (p : Option (Pair n)) (x : Pair n) : ℝ :=
  match p with
  | none => bond β n x.1 x.2
  | some y => Layer.gram β n x.1 y.1 * Layer.gram β n x.2 y.2

variable {X : Type} (d : Double X) (n : ℕ)

def edge (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) (x : X) : ℝ :=
  if h : d.side (d.step j x) ≠ d.side x then
    endWeight β n (d.mark n j p ⟨x,h⟩) (d.row n u (d.origin x))
  else if d.side x = false then
    parallel β n (d.row n u (d.origin x)) (d.row n u (d.origin (d.step j x)))
  else 1

private theorem edge_factor (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) (x : X) :
    edge β d n j p u x = internal β d n j u.1 x * internal β d n j u.2 x *
      (if h : d.side (d.step j x) ≠ d.side x then
        endWeight β n (d.mark n j p ⟨x,h⟩) (d.row n u (d.origin x)) else 1) := by
  by_cases h : d.side (d.step j x) ≠ d.side x
  · have hn : ¬ (d.side x = false ∧ d.side (d.step j x) = false) :=
      fun a => h (a.2.trans a.1.symm)
    simp only [edge,dite_eq_left h,internal,ite_eq_right hn,one_mul]
  · have he := not_ne_iff.mp h
    rw [edge,dite_eq_right h,dite_eq_right h,internal,internal,he,mul_one]
    by_cases hx : d.side x = false <;> simp [hx,parallel,Planar.Recovery.Plane.Balance.Heat.Board.Double.row]

variable [Fintype X]

def ends (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) : ℝ :=
  ∏ x : d.Cut j, endWeight β n (d.mark n j p x) (d.row n u (d.bind j x))

theorem edge_product (j : Fin 2) (p : d.Signs n j) (u : d.Tables n) :
    (∏ x, edge β d n j p u x) =
      (∏ x, internal β d n j u.1 x) * (∏ x, internal β d n j u.2 x) * ends β d n j p u := by
  simp only [edge_factor,Finset.prod_mul_distrib]
  rw [Fintype.prod_dite,Finset.prod_const_one,mul_one]
  rfl

theorem ends_idle (j : Fin 2) (u : d.Tables n) :
    ends β d n j none u = Kernel.vertical (β : ℝ) (Angular.canonical n)
      (u.1 ∘ d.bind j) (u.2 ∘ d.bind j) := rfl

theorem ends_marked (j : Fin 2) (p : d.Ports n j × d.Ports n j) (u : d.Tables n) :
    ends β d n j (some p) u = Layer.legs β n (u.1 ∘ d.bind j) p.1 *
      Layer.legs β n (u.2 ∘ d.bind j) p.2 := by
  simp only [ends,endWeight,mark,Option.map_some,Planar.Recovery.Plane.Balance.Heat.Board.Double.row,Layer.legs,Finset.prod_mul_distrib,
    Function.comp_apply]

theorem ends_sum (p : d.Signs n 1) (u : d.Tables n) :
    let a := Layer.openLegs β n (d.bind 1) (d.bind 0)
    (match p with
    | none => ∑ z, a u.1 z * a u.2 z
    | some ij => ∑ k, a u.1 (ij.1,k) * a u.2 (ij.2,k)) =
      ends β d n 1 p u * ends β d n 0 none u := by
  intro a
  cases p with
  | none =>
    exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
      (Layer.openLegs_eq β n (d.bind 1) (d.bind 0) u.1 u.2)
  | some ij =>
    rw [ends_marked,ends_idle,← Layer.legs_eq,Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun k _ => ?_
    dsimp only [a,Layer.openLegs]
    exact mul_mul_mul_comm _ _ _ _

theorem layer_product (p : d.Signs n 1) (u : d.Tables n) :
    Time.diagonal (weight β d n) (Layer.openLegs β n (d.bind 1) (d.bind 0)) p u =
    (∏ _x : d.Site, mass n) * (∏ x, edge β d n 0 none u x) * (∏ x, edge β d n 1 p u x) := by
  have hs := ends_sum β d n p u
  rw [Planar.Recovery.Plane.Balance.Heat.Board.Double.mass_product d n,edge_product β d,edge_product β d]
  cases p <;> dsimp only [Time.diagonal] at hs ⊢ <;> rw [hs] <;> unfold weight <;> ring

theorem vertical_product (u v : d.Tables n) :
    ((∑ j : d.SpinTable n, Layer.legs β n u.1 j * Layer.legs β n v.1 j) *
      (∑ j : d.SpinTable n, Layer.legs β n u.2 j * Layer.legs β n v.2 j)) =
    ∏ a, parallel β n (d.row n u a) (d.row n v a) := by
  have leg (x y : d.SpinTable n) :
      (∑ j : d.SpinTable n, Layer.legs β n x j * Layer.legs β n y j) =
        Kernel.vertical (β : ℝ) (Angular.canonical n) x y := by
    exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (Layer.legs_eq β n x y)
  rw [leg,leg]
  simp only [parallel,Finset.prod_mul_distrib]
  rfl

variable {m : ℕ} [NeZero m]

def cycle (p : Fin m → d.Signs n 1) (u : Fin m → d.Tables n) : ℝ :=
  ∏ t, (∏ a, mass n * parallel β n (d.row n (u t) a) (d.row n (u (t+1)) a)) *
    (∏ x, edge β d n 0 none (u t) x) * (∏ x, edge β d n 1 (p t) (u t) x)

theorem trace_cycle (p : Fin m → d.Signs n 1) :
    (Time.interval (Time.flag (layer β d n)) m p).trace = ∑ u, cycle β d n p u := by
  unfold layer
  rw [Time.trace_diagonal]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [layer_product,vertical_product,cycle,Finset.prod_mul_distrib]
  ring

theorem active_cycle (L g : ℕ) [NeZero (2*L+2*g)] (i j k l : Fin L → d.Ports n 1) :
    Time.active (layer β d n) L g (i,j) (k,l) =
      ∑ u, cycle β d n (Time.loop L g (fun t => (i t,k t)) (fun t => (j t,l t))) u := by
  rw [Time.active_entry _ (layer_hermitian β d n),trace_cycle β d]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double
end
