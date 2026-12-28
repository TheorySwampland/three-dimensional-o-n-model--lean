module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Triple

/-! The averaged triple converges to the normalized leg response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage)
open Cloud (Stage points spot)
open scoped Topology

variable {ν : Path} {z : UnitFn} {P N : List (Point 2)}

variable {A B C D : List (Point 2)}

private theorem tendsto_append_points (U : Tail) (h : SeparatedBound ν z U)
    (hd : (A ++ P).Disjoint (B ++ N)) (p : List (Point 2)) (hp : p ⊆ P)
    (q : List (Point 2)) (hq : q ⊆ N) : Tendsto
      (fun a : Stage => (Cloud.table (ν a.2) z a.2 (points A a ++ points p a) (points B a ++ points q a)).re)
      (stage U : Filter Stage) (𝓝 (joint U ν z (A ++ p) (B ++ q))) := by
  have hs : (A ++ p).Disjoint (B ++ q) := by
    intro i hi hj
    exact hd (List.mem_append.mpr ((List.mem_append.mp hi).imp_right fun e => hp e))
      (List.mem_append.mpr ((List.mem_append.mp hj).imp_right fun e => hq e))
  refine (tendsto_joint_on U h hs).congr fun a => ?_
  simp only [Cloud.value, points, List.map_append]

theorem tendsto_blend_on (U : Tail) (h : SeparatedBound ν z U)
    (h₁ : (A ++ P).Disjoint (B ++ N)) (h₂ : (C ++ P).Disjoint (D ++ N)) :
    Tendsto (fun a : Stage => Collision.Odd.raw (ν a.2) z a.2 (points A a) (points B a) (points C a) (points D a)
      (points P a) (points N a)) (stage U : Filter Stage)
      (𝓝 (Collision.Odd.blend (joint U ν z) A B C D P N)) :=
  tendsto_raw_of_on U (tendsto_append_points U h h₁) (tendsto_append_points U h h₂)

theorem tendsto_response_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (R : ℝ) (hd : (A ++ P).Disjoint (B ++ N)) :
    Tendsto (fun a : Stage => Collision.Odd.raw (ν a.2) z a.2 (points A a) (points B a) [] []
      (points P a) (points N a) / Collision.Odd.normalAt Γ R N.length) (stage U : Filter Stage)
      (𝓝 (responseAt U ν z Γ R A B P N)) := by
  have h₂ : ([] ++ P).Disjoint ([] ++ N) := fun {_} hi hj =>
    hd (List.mem_append_right _ hi) (List.mem_append_right _ hj)
  exact (tendsto_blend_on U h hd h₂).div_const _

theorem tendsto_averageTriple_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (R u : ℝ) {a : Point 2} {P N : List (Point 2)}
    (hd : ([0,0] ++ P).Disjoint ([a] ++ N)) :
    Tendsto (fun s : Stage => Cloud.sum (spot 0 s) fun p => Cloud.sum (spot 0 s) fun q =>
      Cloud.sum (spot a s) fun v => Collision.Odd.averageTripleAt Ring.Stack.empty (ν s.2) z s.2 Γ R
        (points P s) (points N s) u p q v) (stage U : Filter Stage)
      (𝓝 (responseAt U ν z Γ R [0,0] [a] P N / Γ.rate u)) := by
  refine ((tendsto_response_at U h Γ R hd).div_const (Γ.rate u)).congr fun s => ?_
  simp only [Return.Odd.averageTriple_sum_at (h.free s.2), points, List.map_cons, List.map_nil, List.length_map]

variable {X Y : List (Point 2)} {v : Point 2}

theorem tendsto_probe_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge) (B : ℝ)
    (hd : ([0,0] ++ X).Disjoint ([v] ++ Y)) :
    Tendsto (probeAt ν z Γ B X Y v) (stage U : Filter Stage)
      (𝓝 (responseAt U ν z Γ B [0,0] [v] X Y / Γ.rate ‖v‖)) :=
  tendsto_averageTriple_at U h Γ B ‖v‖ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
