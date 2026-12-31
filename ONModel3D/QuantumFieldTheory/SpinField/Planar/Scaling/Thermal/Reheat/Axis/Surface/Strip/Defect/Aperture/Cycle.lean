module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Cycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Diagonal

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Diagonal

import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Path
import Mathlib.Tactic.Ring

/-! Combine paired angular weights and expand a marked cycle at any temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024

namespace Side

open Equator.Loop.Time.Lower.Duality.Side (diagonal_tensor_sum real_star)
open Planar.Recovery.Plane.Balance

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

/-- The inactive column sums both ports. An active column leaves the marked port fixed. -/
def coreWeight : Option (d.Ports n 1 × d.Ports n 1) → d.SpinTable n × d.SpinTable n → ℝ
  | none, u => (Strip.Board.Double.diagonal β d n u)^2
  | some (i,j), u =>
    Strip.Board.Double.weight β d n u.1 * Strip.Board.Double.weight β d n u.2 *
      Kernel.vertical (β : ℝ) (Angular.canonical n) (u.1 ∘ d.bind 0) (u.2 ∘ d.bind 0) *
      Strip.Board.Layer.legs β n (u.1 ∘ d.bind 1) i * Strip.Board.Layer.legs β n (u.2 ∘ d.bind 1) j

theorem cap_eq :
    doubledCap (capMatrix β d n) = (Matrix.diagonal (Strip.Board.Double.diagonal β d n)).map Complex.ofReal := by
  simp only [doubledCap, capMatrix, real_star]
  rw [diagonal_tensor_sum (cap β d n) (cap β d n)]
  congr 2
  funext u
  exact cap_pair β d n u.1 u.2

theorem slice_pair (u v : d.SpinTable n) :
    (∑ r, slice β d n r u * slice β d n r v) = coreWeight β d n none (u,v) := by
  rw [coreWeight, ← Strip.Board.Double.weight_eq β d n u v, Finset.mul_sum]
  exact Finset.sum_congr (by ext; simp) fun r _ =>
    mul_mul_mul_comm (Strip.Board.Double.weight β d n u) _ (Strip.Board.Double.weight β d n v) _

theorem slice_marked (i j : d.Ports n 1) (u v : d.SpinTable n) :
    (∑ r, slice β d n (i,r) u * slice β d n (j,r) v) = coreWeight β d n (some (i,j)) (u,v) := by
  rw [coreWeight, ← Strip.Board.Layer.legs_eq β n]
  simp only [Finset.sum_mul, Finset.mul_sum, slice, Strip.Board.Layer.openLegs]
  exact Finset.sum_congr (by ext; simp) fun r _ => by ring

theorem core_eq (p : Option (d.Ports n 1 × d.Ports n 1)) :
    flagged (sliceMatrix β d n) p = (Matrix.diagonal (coreWeight β d n p)).map Complex.ofReal := by
  cases p with
  | none =>
    simp only [flagged, doubledCap, sliceMatrix, real_star]
    rw [diagonal_tensor_sum (slice β d n) (slice β d n)]
    congr 2
    funext u
    exact slice_pair β d n u.1 u.2
  | some p =>
    rcases p with ⟨i,j⟩
    simp only [flagged, sliceMatrix, real_star]
    rw [diagonal_tensor_sum (fun r => slice β d n (i,r)) (fun r => slice β d n (j,r))]
    congr 2
    funext u
    exact slice_marked β d n i j u.1 u.2

def base (u v : d.Tables n) : ℝ :=
  vertical β d n u.1 v.1 * vertical β d n u.2 v.2

def cycle {m : ℕ} (p : Fin m → d.Signs n 1) (V : Fin m → d.Tables n → d.Tables n → ℂ) : ℂ :=
  (List.ofFn (fun t : Fin m => Matrix.of (fun u v : d.Tables n =>
    ((coreWeight β d n (p t) u * base β d n u v : ℝ) : ℂ) * V t u v))).prod.trace

theorem core_product (p : d.Signs n 1) (u : d.Tables n) :
    coreWeight β d n p u =
      (∏ _x : d.Site, Double.mass n) * (∏ x, Strip.Board.Double.edge β d n 0 none u x) * (∏ x, Strip.Board.Double.edge β d n 1 p u x) := by
  rw [← Strip.Board.Double.layer_product β d n p u]
  cases p with
  | none => exact (Strip.Board.Double.weight_eq β d n u.1 u.2).symm
  | some p =>
    rcases p with ⟨i,j⟩
    rw [← slice_marked β d n i j u.1 u.2]
    simp only [Time.diagonal, slice, Finset.mul_sum]
    exact Finset.sum_congr (by ext; simp) fun r _ =>
      mul_mul_mul_comm (Strip.Board.Double.weight β d n u.1) _ (Strip.Board.Double.weight β d n u.2) _

theorem base_product (u v : d.Tables n) :
    base β d n u v = ∏ a, Strip.Board.Double.parallel β n (d.row n u a) (d.row n v a) := by
  simp only [base, vertical_apply, Strip.Board.Double.parallel, Finset.prod_mul_distrib]
  rfl

theorem cycle_eq {m : ℕ} [NeZero m] (p : Fin m → d.Signs n 1)
    (V : Fin m → d.Tables n → d.Tables n → ℂ) :
    cycle β d n p V =
      ∑ U : Fin m → d.Tables n, ((Strip.Board.Double.cycle β d n p U) : ℂ) * ∏ t, V t (U t) (U (t+1)) := by
  rw [cycle, StatisticalMechanics.FixedCenter.Large.Fold.trace_ofFn]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, ← Complex.ofReal_prod]
  have h : (∏ t, coreWeight β d n (p t) (U t) * base β d n (U t) (U (t+1))) = Strip.Board.Double.cycle β d n p U := by
    rw [Strip.Board.Double.cycle]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [core_product, base_product, Finset.prod_mul_distrib]
    ring
  rw [Finset.prod_mul_distrib] at h
  rw [h]

end Side

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
