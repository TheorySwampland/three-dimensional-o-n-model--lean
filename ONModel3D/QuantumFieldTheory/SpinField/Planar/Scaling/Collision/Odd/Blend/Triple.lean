module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Draw both positive sites independently from the same window.
The negative site can be drawn before or after the exterior sites
because all the sums at fixed mesh are finite. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Replica.Free (Dose)
open Cloud (Stage cluster points spot table atom sample)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

private theorem table_three (ν : State) (z : UnitFn) (n : ℕ) (X V : Dose) (P N : List Dose) :
    (Cloud.sum X fun p => Cloud.sum X fun q => Cloud.sum V fun v =>
      (table ν z n (atom p :: atom q :: P) (atom v :: N)).re) =
        (table ν z n (X :: X :: P) (V :: N)).re := by
  simp only [Cloud.table_sample, sample, Cloud.sum_atom]
  refine congrArg (Cloud.sum X) (funext fun p => congrArg (Cloud.sum X) (funext fun q => ?_))
  simpa only [Cloud.sum_draw] using Cloud.sum_comm V (Cloud.draw P) (fun v t =>
    sample N (fun s => Cloud.site ν z n (p :: q :: t) (v :: s)))

theorem averageTriple_sum_at (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (Γ : Ring.Gauge) (R : ℝ) (P N : List Dose) (u : ℝ) (X V : Dose) :
    (Cloud.sum X fun p => Cloud.sum X fun q => Cloud.sum V fun v =>
      averageTripleAt Ring.Stack.empty ν z n Γ R P N u p q v) =
      raw ν z n [X, X] [V] [] [] P N / normalAt Γ R N.length / Γ.rate u := by
  simp only [averageTriple_empty_at hν, raw, blend, div_eq_mul_inv, Cloud.sum_mul,
    Cloud.sum_finsetSum, List.cons_append, List.nil_append, table_three]

theorem averageTriple_sum (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (Δ R : ℝ) (P N : List Dose) (u : ℝ) (X V : Dose) :
    (Cloud.sum X fun p => Cloud.sum X fun q => Cloud.sum V fun v =>
      averageTriple Ring.Stack.empty ν z n Δ R P N u p q v) =
      raw ν z n [X, X] [V] [] [] P N / normal Δ R N.length / Ring.factor Δ u :=
  averageTriple_sum_at hν z n (Ring.homogeneous Δ) R P N u X V

theorem tendsto_averageTriple (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (R u : ℝ) {a : Point 2} {P N : List (Point 2)}
    (hd : ([0,0] ++ P).Disjoint ([a] ++ N)) :
    Tendsto (fun s : Stage => Cloud.sum (spot 0 s) fun p => Cloud.sum (spot 0 s) fun q =>
      Cloud.sum (spot a s) fun v => averageTriple Ring.Stack.empty ν z s.2 Δ R
        (points P s) (points N s) u p q v) (cluster : Filter Stage)
      (𝓝 (response ν z Δ R [0,0] [a] P N / Ring.factor Δ u)) := by
  refine ((tendsto_response h hg R hd).div_const (Ring.factor Δ u)).congr fun s => ?_
  simp only [averageTriple_sum h.free, points, List.map_cons, List.map_nil, List.length_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
