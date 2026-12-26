module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Ranked.Basic

/-! The pure remote column converges along every filter for which
the radius diverges. The local position and its weight do not occur
in that column, and the positive list can have repeated entries. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Collision.Ring (factor)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private theorem remote_column (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (X : List (Point 2)) :
    Tendsto (fun R => Cloud.joint ν z X (replicate X.length (remote R)) /
      factor Δ R ^ X.length) atTop (𝓝 (b X.length)) := by
  obtain ⟨B,hB⟩ := (X.finite_toSet.image (fun x => ‖x‖)).bddAbove
  have hX (x : Point 2) (hx : x ∈ X) : ‖x‖ ≤ max B 0 :=
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have ha : axis 1 ≠ 0 := norm_pos_iff.mp ((axis_norm 1).trans_gt zero_lt_one)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (max B 0),
    Cloud.estimate_far h hb X.length ha ((1/2 : ℝ) • tip) (max B 0) (half_pos hε)]
    with R hR hr
  have hd : X.Disjoint (replicate X.length (remote R)) := by
    intro x hx hy
    have hh := hX x hx
    rw [List.eq_of_mem_replicate hy] at hh
    exact hR.not_ge ((le_remote R).trans hh)
  have hn (x : Point 2) (hx : x ∈ replicate X.length (remote R)) :
      dist x ((1/2 : ℝ) • tip + R • axis 1) ≤ max B 0 := by
    rw [List.eq_of_mem_replicate hx, remote, dist_self]
    exact le_max_right _ _
  have he := hr X _ rfl List.length_replicate hX hn
  rw [axis_kernel, one_pow, mul_one] at he
  have hf := pow_pos (Ring.factor_pos Δ ((le_max_right B 0).trans_lt hR)) X.length
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, mul_comm (ε/2)]
  exact he.joint_le h hg hd (mul_pos hf (half_pos hε)).le

theorem tendsto_ranked_remote {I : Type} [DecidableEq I] (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hb : CollisionLaw μ Δ b)
    (x : I → Point 2) (p : I) (P : List I) {ι : Type*} {L : Filter ι}
    {R t : ι → ℝ} {v : ι → Point 2} (hr : Tendsto R L atTop) :
    Tendsto (fun a => ranked ν z Δ (R a) (t a) x p (v a) P (replicate P.length p))
      L (𝓝 (b P.length : ℂ)) := by
  have ht := (remote_column h hg hb (P.map x)).comp hr
  rw [List.length_map] at ht
  exact ht.ofReal.congr fun a => (ranked_remote ν z Δ (R a) (t a) x p (v a) P P.length).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
