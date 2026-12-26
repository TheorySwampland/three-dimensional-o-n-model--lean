module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Collapse.Draw
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Collapse

/-! The two exterior groups collapse at the origin and the unit tip.
On each copy unequal charges vanish, while equal charges read exactly
the unit coefficient of the selected sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Degree (left right place map_tags near_replicate)
open Cloud (Close)
open Pole (tip tip_ne_zero tip_apply)
open Replica (tags)
open Replica.Probe (assign)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {U : Tail}

theorem draw_limit_at (h : SampleAt ν S z μ Γ U) (a i j : ℕ) :
    Tendsto (fun u : ℝ => joint U ν z (replicate a 0 ++ replicate i (u • tip))
      (replicate j ((1-u) • tip))) (𝓝[>] 0) (𝓝 (Terminal.draw (unitReading μ) (i+a) j)) := by
  have hd : (replicate (i+a) 0).Disjoint (replicate j tip) := by
    intro x hx hy
    exact tip_ne_zero ((List.eq_of_mem_replicate hy).symm.trans (List.eq_of_mem_replicate hx))
  have hr : Resolved U ν z (replicate (i+a) 0) (replicate j tip) := by
    simpa only [List.append_nil] using
      resolved_slab_at h (x := 0) (y := tip) (X := []) (Y := [])
        (by simp [tip_apply]) (by simp) (by simp) (i+a) j
  have he : joint U ν z (replicate (i+a) 0) (replicate j tip) =
      Terminal.draw (unitReading μ) (i+a) j := by
    by_cases hij : i+a = j
    · subst j
      rw [joint_collision_on h.toSnapshot _ tip_ne_zero.symm, Terminal.draw_self]
      rfl
    · rw [Terminal.draw_of_ne _ hij]
      exact joint_unbalanced_sep U h.toSeparatedBound hd
        (by simpa only [List.length_replicate] using hij)
  rw [← he]
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine hr.tendsto_joint_at h hd ?_ ?_
  · intro δ hδ
    have hs := ht.smul (tendsto_const_nhds (x := tip))
    rw [zero_smul] at hs
    filter_upwards [near_replicate hs i hδ] with u hu
    rw [Nat.add_comm i a, ← List.replicate_append_replicate]
    exact (Close.refl hδ _).append hu
  · intro δ hδ
    have hs := (ht.const_sub 1).smul (tendsto_const_nhds (x := tip))
    rw [sub_zero, one_smul] at hs
    exact near_replicate hs j hδ

private theorem tags_limit_at (h : SampleAt ν S z μ Γ U) (a m n : ℕ) (s : Bool)
    (σ : Fin (replicate m true).length → Bool) (τ : Fin (replicate n false).length → Bool) :
    Tendsto (fun u => joint U ν z
      (replicate a 0 ++ (tags s (assign (replicate m true) σ)).map (place u))
      ((tags s (assign (replicate n false) τ)).map (place u))) (𝓝[>] 0)
      (𝓝 (Terminal.draw (unitReading μ) ((tags s (assign (replicate m true) σ)).length + a)
        (tags s (assign (replicate n false) τ)).length)) := by
  refine (draw_limit_at h a _ _).congr fun u => ?_
  rw [map_tags, map_tags]
  rfl

theorem term_limit_at (h : SampleAt ν S z μ Γ U) (k a c : ℕ) :
    Tendsto (fun u => term U ν z (left k u) (right k u) a c) (𝓝[>] 0)
      (𝓝 (Terminal.total (unitReading μ) (replicate k true) (replicate (k+2) false)
        a c / 2^(k+(k+2)))) := by
  have hl (u : ℝ) : left k u = (replicate k true).map (place u) := by
    rw [List.map_replicate]
    rfl
  have hr (u : ℝ) : right k u = (replicate (k+2) false).map (place u) := by
    rw [List.map_replicate]
    rfl
  simp only [term, hl, hr, Odd.blend_exterior_map, List.nil_append, List.length_replicate,
    Terminal.total]
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  exact (tags_limit_at h a k (k+2) true σ τ).mul (tags_limit_at h c k (k+2) false σ τ)

theorem same_limit_at (h : SampleAt ν S z μ Γ U) (k : ℕ) :
    Tendsto (fun u => same U ν z (left k u) (right k u)) (𝓝[>] 0)
      (𝓝 (Terminal.same (unitReading μ) k / 2^(k+(k+2)))) := by
  have ht := (term_limit_at h k 2 0).add (term_limit_at h k 0 2)
  rw [← add_div, Terminal.total_same _ (by simp), List.length_replicate] at ht
  exact ht

theorem different_limit_at (h : SampleAt ν S z μ Γ U) (k : ℕ) :
    Tendsto (fun u => different U ν z (left k u) (right k u)) (𝓝[>] 0)
      (𝓝 (Terminal.different (unitReading μ) k / 2^(k+(k+2)))) := by
  have ht := (term_limit_at h k 1 1).const_mul 2
  rw [← mul_div_assoc, Terminal.total_different _ (by simp), List.length_replicate] at ht
  exact ht

theorem draw_limit (h : Sample ν S z μ Δ U) (a i j : ℕ) :
    Tendsto (fun u : ℝ => joint U ν z (replicate a 0 ++ replicate i (u • tip))
      (replicate j ((1-u) • tip))) (𝓝[>] 0) (𝓝 (Terminal.draw (unitReading μ) (i+a) j)) :=
  draw_limit_at h.general a i j

theorem term_limit (h : Sample ν S z μ Δ U) (k a c : ℕ) :
    Tendsto (fun u => term U ν z (left k u) (right k u) a c) (𝓝[>] 0)
      (𝓝 (Terminal.total (unitReading μ) (replicate k true) (replicate (k+2) false)
        a c / 2^(k+(k+2)))) :=
  term_limit_at h.general k a c

theorem same_limit (h : Sample ν S z μ Δ U) (k : ℕ) :
    Tendsto (fun u => same U ν z (left k u) (right k u)) (𝓝[>] 0)
      (𝓝 (Terminal.same (unitReading μ) k / 2^(k+(k+2)))) :=
  same_limit_at h.general k

theorem different_limit (h : Sample ν S z μ Δ U) (k : ℕ) :
    Tendsto (fun u => different U ν z (left k u) (right k u)) (𝓝[>] 0)
      (𝓝 (Terminal.different (unitReading μ) k / 2^(k+(k+2)))) :=
  different_limit_at h.general k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded
