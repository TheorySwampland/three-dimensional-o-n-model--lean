module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Triple

/-! Both copies of each exterior assignment are sampled at the same
stage of the chosen tail. The finite average then passes through the
limit, including the three marked sites of the empty stack. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Replica.Free (Dose)
open Cloud (Stage points spot)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {P N : List (Point 2)}

/-- The inner windows can be chosen separately in each copy. Only
the exterior words must be sampled using the canonical windows. -/
theorem tendsto_raw_of_on (T : Tail) {A B C D : Stage → List Dose} {U V W Z : List (Point 2)}
    (h₁ : ∀ p ⊆ P, ∀ q ⊆ N, Tendsto
      (fun a : Stage => (Cloud.table ν z a.2 (A a ++ points p a) (B a ++ points q a)).re)
      (stage T : Filter Stage) (𝓝 (joint T ν z (U ++ p) (V ++ q))))
    (h₂ : ∀ p ⊆ P, ∀ q ⊆ N, Tendsto
      (fun a : Stage => (Cloud.table ν z a.2 (C a ++ points p a) (D a ++ points q a)).re)
      (stage T : Filter Stage) (𝓝 (joint T ν z (W ++ p) (Z ++ q)))) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 (A a) (B a) (C a) (D a) (points P a) (points N a))
      (stage T : Filter Stage) (𝓝 (Odd.blend (joint T ν z) U V W Z P N)) := by
  simp only [Odd.raw, points, Odd.blend_exterior_map]
  unfold Odd.blend
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  exact (h₁ _ (Odd.tags_assign_subset true P σ) _ (Odd.tags_assign_subset true N τ)).mul
    (h₂ _ (Odd.tags_assign_subset false P σ) _ (Odd.tags_assign_subset false N τ))

alias tendsto_raw_of := tendsto_raw_of_on

variable {A B C D : List (Point 2)}

private theorem tendsto_append_points (U : Tail) (h : SeparatedBound ν z)
    (hd : (A ++ P).Disjoint (B ++ N)) (p : List (Point 2)) (hp : p ⊆ P)
    (q : List (Point 2)) (hq : q ⊆ N) : Tendsto
      (fun a : Stage => (Cloud.table ν z a.2 (points A a ++ points p a) (points B a ++ points q a)).re)
      (stage U : Filter Stage) (𝓝 (joint U ν z (A ++ p) (B ++ q))) := by
  have hs : (A ++ p).Disjoint (B ++ q) := by
    intro i hi hj
    exact hd (List.mem_append.mpr ((List.mem_append.mp hi).imp_right fun e => hp e))
      (List.mem_append.mpr ((List.mem_append.mp hj).imp_right fun e => hq e))
  refine (tendsto_joint_on U h hs).congr fun a => ?_
  simp only [Cloud.value, points, List.map_append]

theorem tendsto_blend_on (U : Tail) (h : SeparatedBound ν z)
    (h₁ : (A ++ P).Disjoint (B ++ N)) (h₂ : (C ++ P).Disjoint (D ++ N)) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 (points A a) (points B a) (points C a) (points D a)
      (points P a) (points N a)) (stage U : Filter Stage)
      (𝓝 (Odd.blend (joint U ν z) A B C D P N)) :=
  tendsto_raw_of_on U (tendsto_append_points U h h₁) (tendsto_append_points U h h₂)

theorem tendsto_response_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge)
    (R : ℝ) (hd : (A ++ P).Disjoint (B ++ N)) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 (points A a) (points B a) [] []
      (points P a) (points N a) / Odd.normalAt Γ R N.length) (stage U : Filter Stage)
      (𝓝 (responseAt U ν z Γ R A B P N)) := by
  have h₂ : ([] ++ P).Disjoint ([] ++ N) := fun {_} hi hj =>
    hd (List.mem_append_right _ hi) (List.mem_append_right _ hj)
  exact (tendsto_blend_on U h hd h₂).div_const _

theorem tendsto_averageTriple_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge)
    (R u : ℝ) {a : Point 2} {P N : List (Point 2)}
    (hd : ([0,0] ++ P).Disjoint ([a] ++ N)) :
    Tendsto (fun s : Stage => Cloud.sum (spot 0 s) fun p => Cloud.sum (spot 0 s) fun q =>
      Cloud.sum (spot a s) fun v => Odd.averageTripleAt Ring.Stack.empty ν z s.2 Γ R
        (points P s) (points N s) u p q v) (stage U : Filter Stage)
      (𝓝 (responseAt U ν z Γ R [0,0] [a] P N / Γ.rate u)) := by
  refine ((tendsto_response_at U h Γ R hd).div_const (Γ.rate u)).congr fun s => ?_
  simp only [Odd.averageTriple_sum_at h.free, points, List.map_cons, List.map_nil, List.length_map]

theorem tendsto_blend (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (h₁ : (A ++ P).Disjoint (B ++ N)) (h₂ : (C ++ P).Disjoint (D ++ N)) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 (points A a) (points B a) (points C a) (points D a)
      (points P a) (points N a)) (stage U : Filter Stage)
      (𝓝 (Odd.blend (joint U ν z) A B C D P N)) := by
  have _ := hg
  exact tendsto_blend_on U h.separated h₁ h₂

theorem tendsto_response (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (R : ℝ) (hd : (A ++ P).Disjoint (B ++ N)) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 (points A a) (points B a) [] []
      (points P a) (points N a) / Odd.normal Δ R N.length) (stage U : Filter Stage)
      (𝓝 (response U ν z Δ R A B P N)) := by
  have _ := hg
  exact tendsto_response_at U h.separated (Ring.homogeneous Δ) R hd

theorem tendsto_averageTriple (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (R u : ℝ) {a : Point 2} {P N : List (Point 2)}
    (hd : ([0,0] ++ P).Disjoint ([a] ++ N)) :
    Tendsto (fun s : Stage => Cloud.sum (spot 0 s) fun p => Cloud.sum (spot 0 s) fun q =>
      Cloud.sum (spot a s) fun v => Odd.averageTriple Ring.Stack.empty ν z s.2 Δ R
        (points P s) (points N s) u p q v) (stage U : Filter Stage)
      (𝓝 (response U ν z Δ R [0,0] [a] P N / Ring.factor Δ u)) := by
  have _ := hg
  exact tendsto_averageTriple_at U h.separated (Ring.homogeneous Δ) R u hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
