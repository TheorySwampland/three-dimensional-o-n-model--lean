module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Trial.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Triple
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-! One and three inner labels on an active free row. The
assignment and normalization use the same state for every charge
on both sheets, including the moving label of the far trial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Collision.Odd QFTInfra.Foundation
open Replica (tags)
open Replica.Free (Dose Legs)
open Collision.Ring (Stack)
open Terminal (tags_append)
open Cloud (atom table points Stage spot value sample)
open Pole (trialAt normalRatio tip remote sum_normalize_at)
open List (replicate)

variable {ν : State} {R : ℝ}

section

variable (hν : Active ν) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ) (P N : List Dose)

include hν

theorem folded_empty_at (X Y : Legs) :
    exterior P N (fun p q => foldedAt Stack.empty ν z n Γ B p q X Y) =
      raw ν z n ((tags true X).map atom) ((tags true Y).map atom)
        ((tags false X).map atom) ((tags false Y).map atom) P N / normalAt Γ B N.length := by
  rw [raw_atom, ← exterior_div]
  refine exterior_congr fun p q _ hq => ?_
  simp only [foldedAt, avg, read_empty hν, tags_append, blend, hq.length_eq]

theorem averageSingle_empty_at (p : Site) :
    averageSingleAt Stack.empty ν z n Γ B P N p =
      raw ν z n [atom p] [] [] [] P N / normalAt Γ B N.length :=
  folded_empty_at hν z n Γ B P N [(true,p)] []

theorem averageTriple_empty_at (u : ℝ) (p q v : Site) :
    averageTripleAt Stack.empty ν z n Γ B P N u p q v =
      raw ν z n [atom p, atom q] [atom v] [] [] P N / normalAt Γ B N.length / Γ.rate u := by
  simp only [averageTripleAt, tripleAt, exterior_div, folded_empty_at hν]
  rfl

end

private theorem table_three (ν : State) (z : UnitFn) (n : ℕ) (X V : Dose) (P N : List Dose) :
    (Cloud.sum X fun p => Cloud.sum X fun q => Cloud.sum V fun v =>
      (table ν z n (atom p :: atom q :: P) (atom v :: N)).re) =
        (table ν z n (X :: X :: P) (V :: N)).re := by
  simp only [Cloud.table_sample, sample, Cloud.sum_atom]
  refine congrArg (Cloud.sum X) (funext fun p => congrArg (Cloud.sum X) (funext fun q => ?_))
  simpa only [Cloud.sum_draw] using Cloud.sum_comm V (Cloud.draw P) (fun v t =>
    sample N (fun s => Cloud.site ν z n (p :: q :: t) (v :: s)))

theorem averageTriple_sum_at (hν : Active ν) (z : UnitFn) (n : ℕ)
    (Γ : Ring.Gauge) (R : ℝ) (P N : List Dose) (u : ℝ) (X V : Dose) :
    (Cloud.sum X fun p => Cloud.sum X fun q => Cloud.sum V fun v =>
      averageTripleAt Ring.Stack.empty ν z n Γ R P N u p q v) =
      raw ν z n [X, X] [V] [] [] P N / normalAt Γ R N.length / Γ.rate u := by
  simp only [averageTriple_empty_at hν, raw, blend, div_eq_mul_inv, Cloud.sum_mul,
    Cloud.sum_finsetSum, List.cons_append, List.nil_append, table_three]

theorem trial_eq_at (hν : Active ν) (z : UnitFn) (Γ : Ring.Gauge)
    (k : ℕ) (hR : 0 < R) (p : Stage → Site) (a : Stage) :
    trialAt ν z Γ k R p a = normalRatio Γ R k * Pole.sum 0
      (fun j => value ν z (fun b => atom (p b) :: points (replicate j tip) b)
        (points (replicate (j+1) (remote R))) a / Γ.radial R ^ (j+1))
      (fun j => value ν z (points (replicate j tip)) (points (replicate j (remote R))) a /
        Γ.radial R ^ j) k := by
  rw [trialAt, averageSingle_empty_at hν, Collision.Odd.raw]
  simp only [points, List.map_replicate, List.length_replicate, Collision.Odd.normalAt]
  rw [Collision.Odd.blend_replicate, Collision.Odd.repeated_active_of_replicate _ _ _ _ _
    (fun i j hij => table_zero hν z a.2 (by simpa using hij))]
  simpa only [List.cons_append, List.nil_append, value, points, List.map_replicate] using
    sum_normalize_at Γ hR
      (fun j => (table ν z a.2 (atom (p a) :: replicate j (spot tip a))
        (replicate (j+1) (spot (remote R) a))).re)
      (fun j => (table ν z a.2 (replicate j (spot tip a)) (replicate j (spot (remote R) a))).re) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
