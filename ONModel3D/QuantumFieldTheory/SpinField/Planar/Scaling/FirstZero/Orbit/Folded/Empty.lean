module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Blend
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Empty.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! The two copies sample the same exterior on the prescribed tail.
For each choice of central charges the empty stack gives the blend of
the two joint readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open List (replicate)
open Cloud (Stage points)
open Degree (folded)
open Collision.Ring (Stack)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {P N : List (Point 2)}

theorem empty_term_on (U : Tail) (h : SeparatedBound ν z)
    (hd : P.Disjoint N) (hn : 0 ∉ N) (i j : ℕ) :
    Tendsto (fun a : Stage => Odd.exterior (points P a) (points N a) fun p n =>
      Odd.avg p n (fun X Y => Evolution.read ν z Stack.empty false a X Y i j))
      (stage U : Filter Stage) (𝓝 (term U ν z P N i j)) := by
  have hs (k : ℕ) : (replicate k (0 : Point 2) ++ P).Disjoint ([] ++ N) := by
    rw [List.nil_append, List.disjoint_append_left]
    refine ⟨?_, hd⟩
    intro x hx hy
    rw [List.eq_of_mem_replicate hx] at hy
    exact hn hy
  refine (Leg.tendsto_blend_on U h (hs i) (hs j)).congr fun a => ?_
  rw [Degree.read_empty h.free]
  simp only [points, List.map_replicate, List.map_nil]

theorem empty_limit_on (U : Tail) (h : SeparatedBound ν z)
    (hd : P.Disjoint N) (hn : 0 ∉ N) (v : ℝ × ℝ) :
    Tendsto (fun a => folded ν z Stack.empty a P N v) (stage U : Filter Stage)
      (𝓝 (same U ν z P N * v.1 + different U ν z P N * v.2)) := by
  have ht := empty_term_on U h hd hn
  refine ((((ht 2 0).add (ht 0 2)).mul_const v.1).add
    (((ht 1 1).const_mul 2).mul_const v.2)).congr fun a => ?_
  unfold folded Evolution.channel Evolution.combine
  simp only [Nat.zero_add, Evolution.weight, Bool.false_eq_true, ite_false,
    Odd.avg_add, Odd.avg_const_mul, Odd.exterior_add, Odd.exterior_const_mul]
  ring

theorem empty_term (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (hn : 0 ∉ N) (i j : ℕ) :
    Tendsto (fun a : Stage => Odd.exterior (points P a) (points N a) fun p n =>
      Odd.avg p n (fun X Y => Evolution.read ν z Stack.empty false a X Y i j))
      (stage U : Filter Stage) (𝓝 (term U ν z P N i j)) := by
  have _ := hg
  exact empty_term_on U h.separated hd hn i j

theorem empty_limit (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (hn : 0 ∉ N) (v : ℝ × ℝ) :
    Tendsto (fun a => folded ν z Stack.empty a P N v) (stage U : Filter Stage)
      (𝓝 (same U ν z P N * v.1 + different U ν z P N * v.2)) := by
  have _ := hg
  exact empty_limit_on U h.separated hd hn v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded
