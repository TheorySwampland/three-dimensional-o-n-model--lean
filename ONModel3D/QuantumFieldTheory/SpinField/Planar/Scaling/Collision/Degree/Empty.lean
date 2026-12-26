module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Empty.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! The empty stack limit follows from a single exterior assignment
average for each allocation of the two endpoint charges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open Filter QFTInfra.Foundation
open List (replicate)
open Cloud (Stage cluster points)
open Collision.Ring (Stack)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {P N : List (Point 2)}

theorem empty_term (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (hn : 0 ∉ N) (i j : ℕ) :
    Tendsto (fun a : Stage => Odd.exterior (points P a) (points N a) fun p n =>
      Odd.avg p n (fun U V => Evolution.read ν z Stack.empty false a U V i j))
      (cluster : Filter Stage) (𝓝 (term ν z P N i j)) := by
  have hs (k : ℕ) : (replicate k (0 : Point 2) ++ P).Disjoint ([] ++ N) := by
    rw [List.nil_append, List.disjoint_append_left]
    refine ⟨?_, hd⟩
    intro x hx hy
    rw [List.eq_of_mem_replicate hx] at hy
    exact hn hy
  refine (Odd.tendsto_blend h hg (hs i) (hs j)).congr fun a => ?_
  rw [read_empty h.free]
  simp only [points, List.map_replicate, List.map_nil]

/-- The initial reading is the sum of the same-copy and different-copy
coefficients paired with the two components of the channel. -/
theorem empty_limit (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (hn : 0 ∉ N) (v : ℝ × ℝ) :
    Tendsto (fun a => folded ν z Stack.empty a P N v) (cluster : Filter Stage)
      (𝓝 (same ν z P N * v.1 + different ν z P N * v.2)) := by
  have ht := empty_term h hg hd hn
  refine ((((ht 2 0).add (ht 0 2)).mul_const v.1).add
    (((ht 1 1).const_mul 2).mul_const v.2)).congr fun a => ?_
  unfold folded Evolution.channel Evolution.combine
  simp only [Nat.zero_add, Evolution.weight, Bool.false_eq_true, ite_false,
    Odd.avg_add, Odd.avg_const_mul, Odd.exterior_add, Odd.exterior_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
