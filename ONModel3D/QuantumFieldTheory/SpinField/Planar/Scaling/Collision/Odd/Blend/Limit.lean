module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Limit.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result

/-! For each assignment the two charged words are opposite-sign
separated. Take both limits on the same filter before summing the
finitely many assignments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter QFTInfra.Foundation
open Replica.Free (Dose)
open Cloud (Stage cluster joint points table)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {P N : List (Point 2)}

/-- The inner windows can be chosen separately in each copy. Only
the exterior words must be sampled using the canonical windows. -/
theorem tendsto_raw_of {A B C D : Stage → List Dose} {U V W Z : List (Point 2)}
    (h₁ : ∀ p ⊆ P, ∀ q ⊆ N, Tendsto
      (fun a : Stage => (table ν z a.2 (A a ++ points p a) (B a ++ points q a)).re)
      (cluster : Filter Stage) (𝓝 (joint ν z (U ++ p) (V ++ q))))
    (h₂ : ∀ p ⊆ P, ∀ q ⊆ N, Tendsto
      (fun a : Stage => (table ν z a.2 (C a ++ points p a) (D a ++ points q a)).re)
      (cluster : Filter Stage) (𝓝 (joint ν z (W ++ p) (Z ++ q)))) :
    Tendsto (fun a : Stage => raw ν z a.2 (A a) (B a) (C a) (D a) (points P a) (points N a))
      (cluster : Filter Stage) (𝓝 (blend (joint ν z) U V W Z P N)) := by
  simp only [raw, points, blend_exterior_map]
  unfold blend
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  exact (h₁ _ (tags_assign_subset true P σ) _ (tags_assign_subset true N τ)).mul
    (h₂ _ (tags_assign_subset false P σ) _ (tags_assign_subset false N τ))

variable {A B C D : List (Point 2)}

private theorem tendsto_append_points (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : (A ++ P).Disjoint (B ++ N)) (p : List (Point 2)) (hp : p ⊆ P)
    (q : List (Point 2)) (hq : q ⊆ N) : Tendsto
      (fun a : Stage => (table ν z a.2 (points A a ++ points p a) (points B a ++ points q a)).re)
      (cluster : Filter Stage) (𝓝 (joint ν z (A ++ p) (B ++ q))) := by
  have hs : (A ++ p).Disjoint (B ++ q) := by
    intro i hi hj
    exact hd (List.mem_append.mpr ((List.mem_append.mp hi).imp_right fun e => hp e))
      (List.mem_append.mpr ((List.mem_append.mp hj).imp_right fun e => hq e))
  refine (Cloud.tendsto_joint h hg hs).congr fun a => ?_
  simp only [Cloud.value, points, List.map_append]

theorem tendsto_blend (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (h₁ : (A ++ P).Disjoint (B ++ N)) (h₂ : (C ++ P).Disjoint (D ++ N)) :
    Tendsto (fun a : Stage => raw ν z a.2 (points A a) (points B a) (points C a) (points D a)
      (points P a) (points N a)) (cluster : Filter Stage)
      (𝓝 (blend (joint ν z) A B C D P N)) :=
  tendsto_raw_of (tendsto_append_points h hg h₁) (tendsto_append_points h hg h₂)

theorem tendsto_response (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (R : ℝ) (hd : (A ++ P).Disjoint (B ++ N)) :
    Tendsto (fun a : Stage => raw ν z a.2 (points A a) (points B a) [] []
      (points P a) (points N a) / normal Δ R N.length) (cluster : Filter Stage)
      (𝓝 (response ν z Δ R A B P N)) := by
  have h₂ : ([] ++ P).Disjoint ([] ++ N) := fun {_} hi hj =>
    hd (List.mem_append_right _ hi) (List.mem_append_right _ hj)
  exact (tendsto_blend h hg hd h₂).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
