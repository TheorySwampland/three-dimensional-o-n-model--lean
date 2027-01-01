module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Cut
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A block composition records the full degree in the input point
and the number of slots in the outer multilinear coefficient. Both
are retained even when the first exceeds the truncation index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Finset PowerSeries WordJet
open FormalMultilinearSeries (compPartialSumTarget compPartialSumSource mem_compPartialSumTarget_iff
  mem_compPartialSumSource_iff compChangeOfVariables_sum compChangeOfVariables_length
  compChangeOfVariables_blocksFun)
open Marginal
open scoped Classical

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k j : ℕ}

def curve (k : ℕ) (R : FormalMultilinearSeries ℝ X X) (x : X) (t : ℝ) :=
  ∑ j : Fin k, t^(j.val+1) • R (j.val+1) (fun _ => x)

def read (b : ℝ) (f : E →L[ℝ] ℝ) (F : FormalMultilinearSeries ℝ X E) (x : X) : Direction :=
  PowerSeries.mk fun j => if j = 0 then b else f (F j (fun _ => x))

theorem read_zero (b : ℝ) (f : E →L[ℝ] ℝ) (F : FormalMultilinearSeries ℝ X E) (x : X) :
    coeff 0 (read b f F x) = b := by rw [read,coeff_mk,ite_eq_left rfl]

theorem read_succ (b : ℝ) (f : E →L[ℝ] ℝ) (F : FormalMultilinearSeries ℝ X E) (x : X)
    (j : ℕ) :
    coeff (j+1) (read b f F x) = f (F (j+1) (fun _ => x)) := by
  rw [read,coeff_mk,ite_eq_right (Nat.succ_ne_zero _)]

abbrev Block := Σ j, Composition j

def indices (k : ℕ) : Finset Block := compPartialSumTarget 1 (k+1) (k+1)

def collect (k : ℕ) (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (x : X) : Grade.Pair :=
  ∑ u ∈ indices k, f (F.compAlongComposition R u.2 (fun _ => x)) •
    Grade.basis u.1 u.2.length

theorem grade (k : ℕ) (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (x : X) : collect k F R f x ∈ Grade.span k := by
  refine (Grade.span k).sum_mem fun u hu =>
    (Grade.span k).smul_mem _ (Grade.generator u.2.length_le ?_)
  have hb := (mem_compPartialSumTarget_iff.mp hu).2.2
  calc
    u.1 = ∑ i, u.2.blocksFun i := u.2.sum_blocksFun.symm
    _ ≤ ∑ _i : Fin u.2.length, k := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (hb i)
    _ = k*u.2.length := by simp [Nat.mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
