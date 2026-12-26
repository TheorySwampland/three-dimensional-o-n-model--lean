module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Collapse.Draw

/-! Keep the exterior assignments indexed by the same Boolean lists
as the two groups collapse. The two copies give one draw each, so the
terminal counts apply before dividing by the number of assignments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open Filter QFTInfra.Foundation
open Cloud (joint)
open Replica (tags)
open Replica.Probe (assign)
open Pole (tip)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private noncomputable def place (u : ℝ) (s : Bool) : Point 2 :=
  if s then u • tip else (1-u) • tip

private theorem map_tags (u : ℝ) (s t : Bool) (k : ℕ)
    (σ : Fin (replicate k t).length → Bool) :
    (tags s (assign (replicate k t) σ)).map (place u) =
      replicate (tags s (assign (replicate k t) σ)).length (place u t) :=
  (congrArg (List.map (place u)) (Terminal.tags_replicate s k t σ)).trans List.map_replicate

private theorem tags_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (a m n : ℕ) (s : Bool)
    (σ : Fin (replicate m true).length → Bool) (τ : Fin (replicate n false).length → Bool) :
    Tendsto (fun u => joint ν z
      (replicate a 0 ++ (tags s (assign (replicate m true) σ)).map (place u))
      ((tags s (assign (replicate n false) τ)).map (place u))) (𝓝[>] 0)
      (𝓝 (Terminal.draw b ((tags s (assign (replicate m true) σ)).length + a)
        (tags s (assign (replicate n false) τ)).length)) := by
  refine (draw_limit h hg hu hb a _ _).congr fun u => ?_
  rw [map_tags,map_tags]
  rfl

theorem term_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (k a c : ℕ) :
    Tendsto (fun u => term ν z (left k u) (right k u) a c) (𝓝[>] 0)
      (𝓝 (Terminal.total b (replicate k true) (replicate (k+2) false) a c / 2^(k+(k+2)))) := by
  have hl (u : ℝ) : left k u = (replicate k true).map (place u) := by
    rw [List.map_replicate]
    rfl
  have hr (u : ℝ) : right k u = (replicate (k+2) false).map (place u) := by
    rw [List.map_replicate]
    rfl
  simp only [term,hl,hr,Odd.blend_exterior_map,List.nil_append,List.length_replicate,Terminal.total]
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  exact (tags_limit h hg hu hb a k (k+2) true σ τ).mul (tags_limit h hg hu hb c k (k+2) false σ τ)

theorem same_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (k : ℕ) :
    Tendsto (fun u => same ν z (left k u) (right k u)) (𝓝[>] 0)
      (𝓝 (Terminal.same b k / 2^(k+(k+2)))) := by
  have ht := (term_limit h hg hu hb k 2 0).add (term_limit h hg hu hb k 0 2)
  rw [← add_div,Terminal.total_same _ (by simp),List.length_replicate] at ht
  exact ht

theorem different_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (k : ℕ) :
    Tendsto (fun u => different ν z (left k u) (right k u)) (𝓝[>] 0)
      (𝓝 (Terminal.different b k / 2^(k+(k+2)))) := by
  have ht := (term_limit h hg hu hb k 1 1).const_mul 2
  rw [← mul_div_assoc,Terminal.total_different _ (by simp),List.length_replicate] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
