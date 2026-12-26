module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Density
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Ends
import Mathlib.Tactic

/-! A gap with n unused vertices has n+1 transition factors. Marginalizing
these vertices leaves precisely the stationary kernel at time n+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Increment (density)

def close (β : ℝ) (y : Layer N L) (s : Path N L n) :=
  density β n s * P N L β 1 (s (Fin.last n)) y

theorem close_continuous (β : ℝ) (y : Layer N L) (n : ℕ) :
    Continuous (close (n := n) β y) := by
  have hi : Continuous (fun s : Path N L n => (s (Fin.last n), y)) := by fun_prop
  have hp := (continuous_P N L β 1).comp hi
  have h := (Increment.continuous_density N L β n).mul hp
  exact h

def corridor (β : ℝ) (x y : Layer N L) (z : Fin n → Layer N L) :=
  close β y (Fin.cons x z : Path N L n)

theorem corridor_continuous (β : ℝ) (x y : Layer N L) (n : ℕ) :
    Continuous (corridor (n := n) β x y) := by
  have hc : Continuous (fun z : Fin n → Layer N L => (Fin.cons x z : Path N L n)) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact continuous_const
    simp only [Fin.cons_succ]; exact continuous_apply j
  exact (close_continuous β y n).comp hc

theorem corridor_cons (β : ℝ) (x y w : Layer N L) (z : Fin n → Layer N L) :
    corridor β x y (Fin.cons w z : Fin (n+1) → Layer N L) =
      P N L β 1 x w * corridor β w y z := by
  rw [corridor, close, density_cons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, mul_assoc]
  rfl

theorem integral_corridor (β : ℝ) (x y : Layer N L) (n : ℕ) :
    (∫ z : Fin n → Layer N L, corridor β x y z ∂Measure.pi (fun _ => law N L β)) =
      P N L β (n+1) x y := by
  induction n generalizing x with
  | zero =>
    simp only [corridor, close, density, Fin.prod_univ_zero, one_mul, Fin.last_zero, Fin.cons_zero,
      integral_const, probReal_univ, one_smul]
  | succ n ih =>
    rw [FixedCenter.Large.Cylinder.integral_cons _ (corridor_continuous β x y _),
      show n+1+1 = 1 + (n+1) from Nat.add_comm _ 1, P_add β Nat.one_pos (Nat.succ_pos _)]
    simp only [corridor_cons, integral_const_mul, ih]

theorem tail_density (β : ℝ) (x : Layer N L) (z : Fin n → Layer N L) (t : Path N L m) :
    let w : Path N L (n+m) := Fin.append (n := m+1) z t
    P N L β 1 x (w 0) * density β (n+m) w =
      corridor β x (t 0) z * density β m t := by
  have he := density_append β (Fin.cons x z : Path N L n) t
  rw [Fin.append_cons, density_cast β (show n+1+m = n+m+1 by omega), density_cons] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
