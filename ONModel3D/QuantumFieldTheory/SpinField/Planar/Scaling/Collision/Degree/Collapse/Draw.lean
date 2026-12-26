module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity

/-! On either copy the positive legs approach zero and the negative
ones approach the unit tip. The separated groups allow repetitions,
including the fixed positive legs already at zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open Filter QFTInfra.Foundation
open Cloud (Close Resolved joint)
open Pole (tip tip_ne_zero tip_apply)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private theorem near_replicate {f : ℝ → Point 2} {x : Point 2}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), Close δ (replicate k (f u)) (replicate k x) := by
  filter_upwards [Metric.tendsto_nhds.mp hf δ hδ] with u hu
  refine Cloud.close_replicate_iff.mpr ⟨List.length_replicate,?_⟩
  intro y hy
  rwa [List.eq_of_mem_replicate hy]

theorem draw_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (a i j : ℕ) :
    Tendsto (fun u : ℝ => joint ν z (replicate a 0 ++ replicate i (u • tip))
      (replicate j ((1-u) • tip))) (𝓝[>] 0) (𝓝 (Terminal.draw b (i+a) j)) := by
  have hd : (replicate (i+a) 0).Disjoint (replicate j tip) := by
    intro x hx hy
    exact tip_ne_zero ((List.eq_of_mem_replicate hy).symm.trans (List.eq_of_mem_replicate hx))
  have hr : Resolved ν z (replicate (i+a) 0) (replicate j tip) := by
    simpa only [List.append_nil] using
      Cloud.resolved_slab h hg hu hb (x := 0) (y := tip) (X := []) (Y := [])
        (by simp [tip_apply]) (by simp) (by simp) (i+a) j
  have he : joint ν z (replicate (i+a) 0) (replicate j tip) = Terminal.draw b (i+a) j := by
    by_cases hij : i+a = j
    · subst j
      rw [Cloud.joint_collision h hg hb _ tip_ne_zero.symm,(Pole.unit_tip Δ).kernel,
        one_pow,mul_one,Terminal.draw_self]
    · rw [Terminal.draw_of_ne _ hij]
      exact Cloud.joint_unbalanced h.toRegular hg hd (by simpa only [List.length_replicate] using hij)
  rw [← he]
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine hr.tendsto_joint h hg hd ?_ ?_
  · intro δ hδ
    have hs := ht.smul (tendsto_const_nhds (x := tip))
    rw [zero_smul] at hs
    filter_upwards [near_replicate hs i hδ] with u hu
    rw [Nat.add_comm i a,← List.replicate_append_replicate]
    exact (Close.refl hδ _).append hu
  · intro δ hδ
    have hs := (ht.const_sub 1).smul (tendsto_const_nhds (x := tip))
    rw [sub_zero,one_smul] at hs
    exact near_replicate hs j hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
