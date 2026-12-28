module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Empty.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! At zero signed dose the two copies are independent, with their common row and independent assignments of exterior legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage)
open Degree (folded sampled sampled_table)
open Cloud (Stage points spot sample tags_legs sample_const_mul sample_mul)
open List (replicate)
open Replica (tags)
open Replica.Free (Dose Legs)
open Collision.Evolution (read draw test_power)
open Collision.Ring (Stack)
open scoped Topology

section
variable {ν : State}

private theorem read_split (hν : Active ν) (z : UnitFn)
    (a : Stage) (U V : Legs) (i j : ℕ) :
    read ν z Stack.empty false a U V i j =
      sampled ν z a.2 (replicate i (spot 0 a)) (tags true U) (tags true V) *
      sampled ν z a.2 (replicate j (spot 0 a)) (tags false U) (tags false V) := by
  rw [Evolution.read, test_power]
  simp only [draw, Vertical.center, Bool.false_eq_true, ite_false, Return.Odd.read_empty hν,
    Terminal.tags_append, tags_legs, Bool.true_eq_false, ite_true, List.nil_append,
    List.append_nil, sample_const_mul, sample_mul, sampled]

/-- Splitting the exterior assignments commutes with independently
sampling the positive endpoint windows on the two copies. -/
private theorem read_empty (hν : Active ν) (z : UnitFn) (a : Stage)
    (P N : List Dose) (i j : ℕ) :
    Collision.Odd.exterior P N (fun p n => Collision.Odd.avg p n (fun U V => read ν z Stack.empty false a U V i j)) =
      Collision.Odd.raw ν z a.2 (replicate i (spot 0 a)) [] (replicate j (spot 0 a)) [] P N := by
  have hs := Collision.Odd.sample_tags_pair P N (fun p q r s =>
    sampled ν z a.2 (replicate i (spot 0 a)) p q *
    sampled ν z a.2 (replicate j (spot 0 a)) r s)
  simp only [sample_const_mul, sample_mul] at hs
  rw [Collision.Odd.raw, Collision.Odd.blend]
  simp only [List.nil_append, sampled_table]
  rw [← hs, ← Collision.Odd.exterior_div]
  refine Collision.Odd.exterior_congr fun p n hp hn => ?_
  simp only [Collision.Odd.avg, read_split hν, hp.length_eq, hn.length_eq]

end

variable {ν : Path} {z : UnitFn} {P N : List (Point 2)}

theorem empty_term_on (U : Tail) (h : SeparatedBound ν z U)
    (hd : P.Disjoint N) (hn : 0 ∉ N) (i j : ℕ) :
    Tendsto (fun a : Stage => Collision.Odd.exterior (points P a) (points N a) fun p n =>
      Collision.Odd.avg p n (fun X Y => Evolution.read (ν a.2) z Stack.empty false a X Y i j))
      (stage U : Filter Stage) (𝓝 (term U ν z P N i j)) := by
  have hs (k : ℕ) : (replicate k (0 : Point 2) ++ P).Disjoint ([] ++ N) := by
    rw [List.nil_append, List.disjoint_append_left]
    refine ⟨?_, hd⟩
    intro x hx hy
    rw [List.eq_of_mem_replicate hx] at hy
    exact hn hy
  refine (Leg.tendsto_blend_on U h (hs i) (hs j)).congr fun a => ?_
  rw [read_empty (h.free a.2)]
  simp only [points, List.map_replicate, List.map_nil]

theorem empty_limit_on (U : Tail) (h : SeparatedBound ν z U)
    (hd : P.Disjoint N) (hn : 0 ∉ N) (v : ℝ × ℝ) :
    Tendsto (fun a => folded (ν a.2) z Stack.empty a P N v) (stage U : Filter Stage)
      (𝓝 (same U ν z P N * v.1 + different U ν z P N * v.2)) := by
  have ht := empty_term_on U h hd hn
  refine ((((ht 2 0).add (ht 0 2)).mul_const v.1).add
    (((ht 1 1).const_mul 2).mul_const v.2)).congr fun a => ?_
  unfold folded Evolution.channel Evolution.combine
  simp only [Nat.zero_add, Evolution.weight, Bool.false_eq_true, ite_false,
    Collision.Odd.avg_add, Collision.Odd.avg_const_mul, Collision.Odd.exterior_add, Collision.Odd.exterior_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded
